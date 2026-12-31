# Unbounded local antimagic total chromatic number on unicyclic graphs

For each integer *s* ≥ 3, there is a connected unicyclic graph *H* of diameter at most four such that the local antimagic total chromatic number of *cH* is *s* for every positive integer *c*. The same graph works for all copy counts, with one label set shared across the disjoint copies.

**Literature update · 24 December 2026.** The 12-vertex counterexample to Lau’s Conjecture 3.1, a triangle with three leaves at each vertex, was already reported in [trureturing issue 43368](https://github.com/the-omega-institute/trureturing/issues/43368#issuecomment-7624464483).

> **Lean 4.19.0 kernel checks passed.** [Claim-by-claim register](FORMAL.md) · [Counterexamples](Unicyclic/Triangle.lean) · [Main theorems](Unicyclic/Results.lean) · [Axiom reports](verification/statements.txt) · [Kernel replay](verification/replay.txt)
>
> Run `python check.py --fetch` to reproduce the formal checks. The original manuscript is preserved below. The numerical examples are separate from the proofs.

[中文版](README.zh-CN.md) · [Research note (PDF)](note.pdf) · [Verification code](verify.py)

[Gee-Choon Lau, Conjecture 3.1, p. 13, arXiv:2612.16288v1](https://arxiv.org/pdf/2612.16288v1#page=13) predicts a local antimagic total chromatic number of 3 for every connected unicyclic tripartite graph and for finite disjoint unions of such graphs.

A triangle with **3, 3 and 4 leaves** at its three vertices has ordinary chromatic number 3 and local antimagic total chromatic number **4**. This refutes the conjecture.

There is no finite replacement for the proposed bound. For each integer $s\ge 3$ we construct a connected graph $H$ with just one cycle, a triangle, such that

$$
\chi_{\mathrm{lat}}(cH)=s \quad \text{for every integer } c\ge 1.
$$

Here $cH$ means $c$ disjoint copies with **one shared label set**. The same $H$ works for all $c$. Each component has diameter at most four.

## 1. A counterexample you can check by hand

A total labeling uses each number from $1$ to $N=|V|+|E|$ exactly once on the vertices and edges together. The weight of a vertex is its own label plus all incident edge labels. Adjacent weights must differ. We minimize the number of distinct weights, denoted by $\chi_{\mathrm{lat}}$.

Let $T(a,b,d)$ be a triangle $xyz$ with $a,b,d$ new leaves at $x,y,z$ respectively. It is connected, has a unique cycle, and is 3-chromatic since a proper coloring of the triangle extends to the leaves.

![A full total labeling of T(3,3,4), with weights 34, 45, 72 at the triangle and 33 at every leaf.](triangle.svg)

**Why three weights fail.** Suppose $T(3,3,4)$ has just three weights $A<B<C$. All three occur on the triangle. Here $N=26$.

1. Each of the ten leaves contributes its own label and its edge label. These 20 labels are distinct, so the leaf weights sum to at most $7+8+\cdots+26=330$. Every leaf has weight at least $A$, and the leaves at the vertex of weight $A$ have more. Thus $A<33$, so $A\le32$.
2. The two triangle vertices of weights $A,B$ each use at least six labels. Only their common edge is counted twice. Thus $A+B\ge(1+\cdots+11)+1=67$, giving $B\ge35$.
3. Every leaf at the vertex of weight $A$ has weight at least $B$. Its own label is at most 26, so its edge label is at least 9. Three such edges and the three remaining triangle terms already give $A\ge9+10+11+1+2+3=36$, a contradiction.

**Four weights suffice.** Use vertex labels $(1,2,3)$ and edge labels $(4,5,6)$ in the order $xy,xz,yz$. Use pendant edges $7,8,9$ at $x$, $10,11,12$ at $y$ and $13,14,15,16$ at $z$. Give the leaf on edge $e$ the label $33-h(e)$. The triangle weights are $34,45,72$ and every leaf has weight $33$.

### The threshold for two families

For $k\ge3$ and $\delta\in\{0,1\}$ we have $\chi_{\mathrm{lat}}(T(k,k,k+\delta))=4$. In particular $T(3,3,3)$ gives a 12-vertex example.

Indeed, $N=6k+6+2\delta$. Under a three-weight labeling, the mean leaf weight is at most $N+7$ by summing the largest $N-6$ labels. As before, $A<N+7$, so $A\le6k+14$. The two smallest triangle weights satisfy

$$
A+B\ge\frac{(2k+5)(2k+6)}{2}+1=2k^2+11k+16.
$$

Consequently each pendant edge at the vertex of weight $A$ has label at least $B-N\ge2k^2-k-6\ge9$. Hence $A\ge9k+6>6k+14$. For the upper bound keep triangle labels $1$ through $6$ as above, assign pendant edges consecutively from 7 in vertex order, and pair each with a leaf to sum to $N+7$. The triangle weights strictly increase, starting at $10+k(k+13)/2>N+7$.

For $k=1,2$ both families have value 3. The following certificates list each pendant pair as (edge, leaf).

| $k,\delta$ | $x,y,z$ | $xy,xz,yz$ | At $x$ | At $y$ | At $z$ | Triangle weights |
|---|---|---|---|---|---|---|
| 1,0 | 4,5,6 | 1,2,3 | (7,11) | (9,12) | (10,8) | 14,18,21 |
| 1,1 | 1,2,14 | 3,4,5 | (8,12) | (10,6) | (9,11) (13,7) | 16,20,45 |
| 2,0 | 2,4,18 | 1,3,5 | (7,17) (9,15) | (6,16) (8,14) | (10,12) (11,13) | 22,24,47 |
| 2,1 | 2,8,16 | 1,7,9 | (5,20) (6,19) | (3,18) (4,17) | (15,10) (14,11) (13,12) | 21,25,74 |

## 2. Realizing every value, for any number of copies

**Value 3.** Take $H$ to be a triangle. In copy $j$ for $1\le j\le c$, set

$$
(h(xy),h(xz),h(yz))=(j,c+j,4c+1-2j),\qquad
(h(x),h(y),h(z))=(4c+2-2j,4c+j,5c+j).
$$

The third edge and first vertex interleave the odd and even labels in $[2c+1,4c]$. The other four blocks complete a bijection. Each triangle has weights $5c+2,8c+1,10c+1$.

**Value $t+4$ for $t\ge0$.** Set

$$
b=4(t+3),\qquad D_i=2b^i\quad(0\le i\le t+1),\qquad M=D_{t+1}.
$$

Start with a triangle $xyz$. For each $i=1,\ldots,t$, join $M/D_i$ new vertices to $x$ by one edge each. Call these vertices group $i$ and these edges spokes. Write $p=\sum_{i=1}^t M/D_i$ and $R=3+p$. Add private leaves so each triangle vertex has $M$ terms in its weight and each group-$i$ vertex has $D_i$ terms. A term means a vertex label or an incident edge label. Thus $x$ receives $M-3-p$ leaves, $y,z$ each receive $M-3$, and a group-$i$ vertex receives $D_i-2$.

The geometric sum gives $p<M/[2(b-1)]$, so $3+p\le M/2$. The graph $H$ is unicyclic and 3-chromatic. Every vertex is within two edges of $x$. The $R$ non-leaves induce $R$ edges. Counting the $(t+3)M$ terms at the non-leaves gives the order $n$ and the global label count $N$ as

$$
n=(t+3)M-2R,\qquad N=2cn<2c(t+3)M.
$$

### Lower bound by averaging

All leaves have weight at most $D_0N=2N$. Across the $c$ copies the vertices in group $i$ are pairwise nonadjacent. Their weights use $cM$ **distinct** labels in total, because an edge cannot join two of them. Their maximum is therefore at least their mean, which is at least

$$
\frac{cM(cM+1)/2}{cM/D_i}=\frac{D_i(cM+1)}2>D_{i-1}N.
$$

The last step uses $b(cM+1)/2>N$. Each such maximum is at most $D_iN$. Thus the $t$ maxima and a leaf yield $t+1$ distinct weights.

In each copy select a lightest triangle vertex. These $c$ vertices also use $cM$ distinct labels. Their maximum is at least $M(cM+1)/2>D_tN$. In the copy attaining that maximum, **all three** triangle vertices exceed $D_tN$. They are mutually adjacent, giving three further weights.

### Matching upper bound

First label one copy. Write $L=n-R$ for the number of leaves.

* Use $1,\ldots,L$ on the pendant edges, with each leaf completing the sum $2n+1$. Give each group a consecutive interval of pendant edge labels of the required size. Pair its smallest with its largest, its second smallest with its second largest, and so on. Give each group-$i$ vertex $(D_i-2)/2$ pairs. Distribute the remaining pendant edge labels at the triangle.
* The middle $2R$ labels form $R$ pairs summing to $2n+1$. Use one pair on each spoke and its group vertex. Within a group all weights now agree.
* Use three of the six remaining labels on the triangle edges. Order the triangle vertices by nondecreasing incident edge sums, breaking ties arbitrarily. Assign the last three labels in increasing order along that ordering. The resulting triangle weights are distinct.

To label all copies, give each object a sign. Use positive signs on triangle vertices, triangle edges and spokes, and negative signs on group vertices. At each group vertex choose half its pendant edges positive. At each triangle vertex take enough positive pendant edges to make exactly $M/2$ positive terms, possible since $3+p\le M/2$. All other pendant edges are negative. Give each leaf the opposite sign to its edge.

In copy $j$ replace each old label $a$ by $(a-1)c+j$ for a positive sign and $ac+1-j$ for a negative sign. Each block of $c$ labels is used once. Every weight $w$ with $d$ terms has equally many terms of either sign, so it becomes

$$
cw-\frac{d(c-1)}2
$$

in every copy. Thus there is one leaf weight, at most one weight per group, and three triangle weights. The lower-bound estimates separate the groups from each other and from the leaves. The three triangle weights are distinct and the same across copies, so all three exceed every group weight. This proves validity and equality.

For fixed $c$ the order $v=cn$ satisfies $\log v\sim t\log t$, since $R=O(M)$ and $M=2[4(t+3)]^{t+1}$. Along this family $\chi_{\mathrm{lat}}\sim\log v/\log\log v$.

## 3. Why diameter four matters

For $t\ge1$ two leaves at different group vertices are distance four apart. In contrast, a connected unicyclic graph of diameter at most three has at most seven non-leaves. Its cycle has length at most seven. For cycle length at least four, a vertex two steps off the cycle would be at least four steps from some cycle vertex. For a triangle, the maximum depth is two and at most one vertex at depth one can have children, since children of different parents would be at least four steps apart.

If there are $L$ leaves, label them and their edges in pairs summing to $2L+1$ using $1,\ldots,2L$. Label the other edges next, then assign increasing remaining labels to non-leaves ordered by nondecreasing incident edge sum. All non-leaves have distinct weights exceeding $2L+1$ when $L>0$. This gives a uniform bound of eight. Hence four is the smallest diameter permitting unbounded values in this class.

## Verification and scope

Run **python verify.py** with Python 3.10 or newer. The script constructs finite examples and checks the labels and weights. The inequalities above prove the lower bounds for arbitrary labelings. No optimality claim rests on a search.

* [Lau (2026), version 1, pp. 1 and 13](https://arxiv.org/pdf/2612.16288v1#page=13) gives the definition and Conjecture 3.1. The conclusion here concerns that version.
* [Kurniawati et al. (2019), Theorem 2.3, pp. 5–7](https://doi.org/10.1088/1742-6596/1306/1/012047) give bounds of 3 and 4 for odd cycles with an equal, positive even number of leaves at each vertex. Their proof includes the closing edge of the cycle. Section 1 above determines which bound is attained for triangles. [Slamin et al. (2020), Corollary 5](https://www.mdpi.com/2073-8994/12/11/1843) treats the more restrictive **super** labeling variant.
* [Lau, Schaffer and Shiu (2023), Theorem 2.2](https://www.opuscula.agh.edu.pl/vol43/6/art/opuscula_math_4341.pdf#page=3) gives unbounded examples using isolated vertices. [Brondani and França (2026), §5](https://arxiv.org/pdf/2610.22783#page=6) separate individual degrees for edge labelings of trees. Our proof averages over independent groups for total labelings and balances the labels across copies.

Research note dated 12 December 2026. Developed with OpenAI Codex, including the proofs, code and checks. Posted for independent review. No peer review or claim of worldwide priority is implied.
