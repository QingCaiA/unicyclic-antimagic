"""Check explicit local antimagic total labelings. Run with Python 3.10+.

Only the standard library is needed. The finite tests supplement the proofs.
Each leaf pair is (label of the pendant edge, label of the leaf vertex).
The sign of a base label specifies the order used when lifting copies.
"""

from dataclasses import dataclass


def check(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


@dataclass
class Template:
    vertices: list[int]                   # x, y, z, then any other hubs
    edges: list[tuple[int, int, int]]     # (endpoint, endpoint, signed label)
    leaves: list[list[tuple[int, int]]]   # one list per nonleaf vertex

    @property
    def order(self) -> int:
        return len(self.vertices) + sum(map(len, self.leaves))


def verify(g: Template, c: int, target: int, balanced: bool = False):
    """Visit each label once. Accumulate weights from incident edges."""
    r = len(g.vertices)
    check(len(g.leaves) == len(g.edges) == r, "wrong graph size")
    check(c >= 1 and (balanced or c == 1), "invalid copy count")
    core_edges = {(u, v) for u, v, _ in g.edges}
    expected_edges = {(0, 1), (0, 2), (1, 2)} | {(0, v) for v in range(3, r)}
    check(core_edges == expected_edges, "wrong nonleaf edges")
    limit = 2 * c * g.order
    used = bytearray(limit + 1)
    colors = set()
    leaf_colors = set()
    for j in range(1, c + 1):
        def assign(a: int) -> int:
            value = (a - 1) * c + j if a > 0 else (-a) * c + 1 - j
            check(1 <= value <= limit, "out-of-range label")
            check(not used[value], "repeated label")
            used[value] = 1
            return value

        weights = [assign(a) for a in g.vertices]
        incident = [[a] for a in g.vertices]
        for u, v, a in g.edges:
            label = assign(a)
            for vertex in (u, v):
                weights[vertex] += label
                incident[vertex].append(a)
        for u, pairs in enumerate(g.leaves):
            adjacent_colors = set()
            for edge, leaf in pairs:
                e, v = assign(edge), assign(leaf)
                weights[u] += e
                incident[u].append(edge)
                adjacent_colors.add(e + v)
                if balanced:
                    check(edge * leaf < 0 and e + v == limit + 1,
                          "incorrect lifted leaf pair")
            check(weights[u] not in adjacent_colors, "equal weights on pendant edge")
            leaf_colors.update(adjacent_colors)
        for u, v in core_edges:
            check(weights[u] != weights[v], "equal weights on nonleaf edge")
        if balanced:
            for value, terms in zip(weights, incident):
                d = len(terms)
                check(2 * sum(a > 0 for a in terms) == d, "unbalanced signs")
                expected = c * sum(map(abs, terms)) - d * (c - 1) // 2
                check(value == expected, "incorrect lifted weight")
        colors.update(weights)
    check(used.count(1) == limit, "missing label")
    colors.update(leaf_colors)
    check(len(colors) == target, "wrong number of weights")
    return weights, leaf_colors


def triangle(k: int, delta: int) -> Template:
    """Construct T(k,k,k+delta), including the four small cases."""
    if (k, delta) == (1, 1):
        return Template([1, 2, 14], [(0, 1, 3), (0, 2, 4), (1, 2, 5)],
                        [[(8, 12)], [(10, 6)], [(9, 11), (13, 7)]])
    if (k, delta) == (2, 1):
        return Template([2, 8, 16], [(0, 1, 1), (0, 2, 7), (1, 2, 9)],
                        [[(5, 20), (6, 19)], [(3, 18), (4, 17)],
                         [(15, 10), (14, 11), (13, 12)]])
    if (k, delta) == (1, 0):
        return Template([4, 5, 6], [(0, 1, 1), (0, 2, 2), (1, 2, 3)],
                        [[(7, 11)], [(9, 12)], [(10, 8)]])
    if (k, delta) == (2, 0):
        return Template([2, 4, 18], [(0, 1, 1), (0, 2, 3), (1, 2, 5)],
                        [[(7, 17), (9, 15)], [(6, 16), (8, 14)],
                         [(10, 12), (11, 13)]])
    check(k >= 3 and delta in (0, 1), "unsupported triangle parameters")
    N = 2 * (3 + 3 * k + delta)
    # Numerical checks of the inequalities in the three-weight obstruction.
    a_max = N + 6
    b_min = (2 * k + 5) * (2 * k + 6) // 2 + 1 - a_max
    check(b_min - N >= 9 and 9 * k + 6 > a_max, "triangle lower bound")
    start = 7
    leaves = []
    for count in (k, k, k + delta):
        leaves.append([(e, N + 7 - e) for e in range(start, start + count)])
        start += count
    return Template([1, 2, 3], [(0, 1, 4), (0, 2, 5), (1, 2, 6)], leaves)


def general(t: int, c: int) -> Template:
    """Build one signed template and check the bounds for c copies."""
    check(t >= 0 and c >= 1, "invalid parameters")
    B = 4 * (t + 3)
    D = [2 * B**i for i in range(t + 2)]
    M = D[-1]
    groups = [(d, M // d) for d in D[1:-1]]
    R = 3 + sum(size for _, size in groups)
    n = (t + 3) * M - 2 * R
    N = 2 * c * n
    for lo, hi in zip(D, D[1:]):
        check(hi * (c * M + 1) > 2 * lo * N, "separation inequality")

    # Reserve the middle six labels for the triangle.
    vertices = [0, 0, 0]
    edges = [(0, 1, n - 2), (0, 2, n - 1), (1, 2, n)]
    leaves = [[] for _ in range(R)]
    pair_sum = 2 * n + 1
    first = 1
    for d, size in groups:
        # Split this group's interval into pairs of equal sum.
        stop = first + size * (d - 2)
        low, high = first, stop - 1
        for _ in range(size):
            u = len(vertices)
            spoke = (n - R) + u - 2
            edges.append((0, u, spoke))
            vertices.append(-(pair_sum - spoke))
            for _ in range((d - 2) // 2):
                leaves[u].append((low, -(pair_sum - low)))
                leaves[u].append((-high, pair_sum - high))
                low += 1
                high -= 1
        check(low == high + 1, "group interval not exhausted")
        first = stop

    sums = [0, 0, 0]
    for u, v, label in edges:
        sums[u] += label
        if v < 3:
            sums[v] += label
    for u, fixed in enumerate((R, 3, 3)):
        # The vertex, triangle edges and spokes all carry positive signs.
        check(fixed <= M // 2, "too many fixed positive signs")
        for i in range(M - fixed):
            sign = 1 if i < M // 2 - fixed else -1
            leaves[u].append((sign * first, -sign * (pair_sum - first)))
            sums[u] += first
            first += 1
    for rank, u in enumerate(sorted(range(3), key=sums.__getitem__), 1):
        vertices[u] = n + rank
    g = Template(vertices, edges, leaves)
    check(g.order == n and first == n - R + 1, "order or leaf count")
    return g


def bare_triangles(c: int) -> None:
    """Check the separate three-weight construction for c triangles."""
    used = []
    for j in range(1, c + 1):
        xy, xz, yz = j, c + j, 4 * c + 1 - 2 * j
        x, y, z = 4 * c + 2 - 2 * j, 4 * c + j, 5 * c + j
        used.extend((x, y, z, xy, xz, yz))
        weights = {x + xy + xz, y + xy + yz, z + xz + yz}
        check(weights == {5 * c + 2, 8 * c + 1, 10 * c + 1}, "triangle weights")
    check(sorted(used) == list(range(1, 6 * c + 1)), "triangle label set")


def main() -> None:
    for c in range(1, 101):
        bare_triangles(c)
    print("PASS: disjoint triangles, 1 to 100 copies")
    for k in (1, 2):
        for delta in (0, 1):
            verify(triangle(k, delta), 1, 3)
    for k in range(3, 31):
        for delta in (0, 1):
            g = triangle(k, delta)
            weights, leaf_colors = verify(g, 1, 4)
            check(leaf_colors == {2 * g.order + 7}, "wrong leaf weight")
            if (k, delta) == (3, 1):
                leaf_weight, = leaf_colors
                print(f"T(3,3,4): {g.order} vertices, {g.order} edges, "
                      f"labels 1..{2 * g.order}")
                print(f"  weights (x,y,z) = {tuple(weights)}, "
                      f"all leaves = {leaf_weight}, 4 distinct weights")
    print("PASS: 60 triangle labelings with attached leaves")
    for t, c in [(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2)]:
        g = general(t, c)
        verify(g, c, t + 4, balanced=True)
        print(f"PASS: t={t}, c={c}, {c * g.order} vertices, {t + 4} weights")


if __name__ == "__main__":
    main()
