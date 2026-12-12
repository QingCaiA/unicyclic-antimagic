# Lean verification register / 形式化核验清单

**All ten groups of mathematical claims passed the Lean 4.19.0 kernel checks.** This register compares the [original manuscript](https://github.com/QingCaiA/unicyclic-antimagic/tree/32066f073430eefa40ef751548589500e1043a63) with the formal statements. The original 4-page PDF and figure remain unchanged. The checked claims concern [Lau's preprint, version 1, p. 13](https://arxiv.org/pdf/2612.16288v1#page=13).

**原研究稿的十组数学主张均通过 Lean 内核检查。** 下表逐项对应原中英文 README、摘要、正文和图示。文献优先权、论文发表状况以及外部文献的正确性不属于形式化证明的结论。

[Statements and axiom reports](verification/statements.txt) · [Kernel replay](verification/replay.txt) · [Build log](verification/build.txt) · [Source hashes](verification/inputs.sha256)

## Claim map

All names below are in the Lean namespace `LAT`. Page numbers refer to [note.pdf](note.pdf). Click the source column for the corresponding Lean file. The exact statements printed by Lean are in [statements.txt](verification/statements.txt).

| ID | Claim in the original text | Lean sources and declaration names | Result |
|---|---|---|---|
| A | Both §1, p. 1. For arbitrary nonnegative a, b, d, the graph T(a,b,d) has order a+b+d+3, is connected, has a unique triangle as its cycle and has ordinary chromatic number 3. | [TriangleCommon](Unicyclic/TriangleCommon.lean) `Triangle.T_structure`, [Unions](Unicyclic/Unions.lean) `Triangle.T_cycle` | PASS |
| B | Abstract, both §1, p. 1 and [figure](triangle.svg). All 26 labels of T(3,3,4), weights 34, 45, 72 and 33, the sum bound 330 and the contradiction 36 ≤ A ≤ 32. The minimum is 4. | [Triangle](Unicyclic/Triangle.lean) `Triangle.example_13`, `Triangle.leaf_sum_13`, `Triangle.conjecture_3_1_false`. [TriangleLower](Unicyclic/TriangleLower.lean) `Triangle.obstruction_13`, `Triangle.lightest_36` | PASS |
| C | Both §1, p. 2. For all positive k and δ in {0,1}, both families have minimum 3 when k ≤ 2, and 4 otherwise. Includes all four small tables and T(3,3,3) of order 12. | [Triangle](Unicyclic/Triangle.lean) `Triangle.classification`, `Triangle.exact_T`, `Triangle.example_12`. [Small](Unicyclic/TriangleSmall.lean) `Triangle.small_10`, `Triangle.small_11`, `Triangle.small_20`, `Triangle.small_21`. [Lower](Unicyclic/TriangleLower.lean) `Triangle.first_two`, `Triangle.at_least_four`. [Upper](Unicyclic/TriangleUpper.lean) `Triangle.four_weight`, `Triangle.four_order`, `Triangle.four_certificate`. [Transport](Unicyclic/TriangleTransport.lean) `Triangle.exact_relabel` | PASS |
| D | Both §2, p. 3. The explicit three-weight labeling of c disjoint triangles works for every c ≥ 1 with a shared label set. | [TriangleCopies](Unicyclic/TriangleCopies.lean) `Triangle.copy_legal`, `Triangle.copy_weight`, `Triangle.exact_copies` | PASS |
| E | Both §2, p. 3. All t ≥ 0. Group sizes, geometric sum, term counts, n, N, unique triangle, ordinary chromatic number and radius bound. | [Family](Unicyclic/Family.lean) `Family.terms_product`, `Family.geom`, `Family.room`, `Family.tri_terms`, `Family.hub_terms`, `Family.size`. [Unions](Unicyclic/Unions.lean) `Family.nonleaf_count`, `Family.label_count`. [Structure](Unicyclic/Structure.lean) `parent_triangle_cycle`, `parent_periodic_iff`, `parent_three_chromatic`, `parent_radius_two` | PASS |
| F | Both §2, p. 3. Every legal proper labeling on c copies uses at least t+4 weights. Independent groups give distinct ranges and some entire triangle lies above them. | [Average](Unicyclic/Average.lean) `average`. [Separation](Unicyclic/Separation.lean) `Family.sep`, `Family.group_high`, `Family.core_high`. [Palette](Unicyclic/Palette.lean) `Family.representatives`, `Family.lower` | PASS |
| G | Both §2, p. 4. Pairing the two ends of each group's interval, balancing signs and expanding labels gives exactly t+4 weights for every positive c. | [Interval](Unicyclic/Interval.lean) `Interval.group_pair`, `Interval.group_covers`, `Interval.assignment_legal`, `Interval.assignment_uniform`, `interval_upper`. [Upper](Unicyclic/Upper.lean) `Upper.balanced`. [Lift](Unicyclic/Lift.lean) `legal_expand`, `wt_lift`. [Realize](Unicyclic/Realize.lean) `Family.realize`, `Family.all_copies`, `Family.exact` | PASS |
| H | Abstract, introductions, both §2, pp. 3–4. For each s ≥ 3 one H works for **every** c ≥ 1. Both the connected and the general disjoint-union assertions fail. | [Results](Unicyclic/Results.lean) `Family.graph`, `spectrum`, `refute_for_each_count`. [Unions](Unicyclic/Unions.lean) `general_union_false` allows the vertex types of distinct components to differ. [Triangle](Unicyclic/Triangle.lean) `Triangle.conjecture_3_1_false` | PASS |
| I | Both §2, final paragraph, absent from the PDF. For fixed positive c, R = O(M), log v ~ t log t and χ_lat ~ log v / log log v along the constructed family. | [Family](Unicyclic/Family.lean) `Family.size_bounds`. [Asymptotic](Unicyclic/Asymptotic.lean) `growth`. [Limits](Unicyclic/Limits.lean) `Family.R_bigO`, `Family.limits`, `Family.attained_limits`. The two ratios tend to 1 for the actual graph orders and exact minima. | PASS |
| J | Both §3, pp. 2–3. Diameter 4 for t ≥ 1. If diameter ≤ 3, cycle length ≤ 7, the stated depth restrictions hold, at most seven vertices are non-leaves, and eight weights suffice. Four is the minimum diameter bound permitting unbounded values. | [Structure](Unicyclic/Structure.lean) `parent_hub_leaves_distance`. [Geometry](Unicyclic/DiameterGeometry.lean) `cycle_length_le_seven`, `depth_one_of_long_cycle`, `depth_at_most_two`, `unique_offcycle_nonleaf`. [Diameter](Unicyclic/Diameter.lean) `labeling_le_nonleaves_succ`, `diameter_three_upper`. [Representation](Unicyclic/Representation.lean) `ordinary_diameter_three_upper`. [Results](Unicyclic/Results.lean) `unbounded_diameter_four`, `diameter_threshold` | PASS |

## Definition checks

* [Basic.lean](Unicyclic/Basic.lean) indexes the edge joining x to p(x) by x. Orient the unique cycle cyclically and direct other edges towards it. The vertices and edges together form `Bool × V`. The first tag is false for vertices, true for edges. [Representation.lean](Unicyclic/Representation.lean) proves both directions of `ordinary_unicyclic_iff` for nonempty finite connected simple undirected graphs with as many edges as vertices. `ordinary_diam_iff` compares with walks, `ordinary_nonleaves_eq` with degrees, and `exact_orientation_iff` proves independence of orientation.
* A label is a natural number. `Legal` requires injectivity into the positive interval ending at twice the vertex count. `Legal.exhausts` proves surjectivity. `weight_as_neighbor_sum` and `proper_iff_adjacent` verify incidence and adjacency. `Exact p s` requires both a witness with at most s weights and a lower bound for **every** legal proper labeling. `Exact.attained` and `Exact.unique` identify the actual minimum.
* The triangle edge lists use cyclic order xy, yz, xz. The manuscript tables use xy, xz, yz. For the figure this gives 4, 6, 5 in Lean. The notation `m` in [Family.lean](Unicyclic/Family.lean) means M/2. A zero-based index i represents group i+1. `h` counts leaf **pairs**. [Formula.lean](Unicyclic/Formula.lean) expands the weights of all four vertex types. The lift identity is multiplied by two to keep it integral.
* The quantifier order is visible in `spectrum`. Both `Exact p s` and `∀ c, 0 < c → Exact (copies p c) s` are inside the same existential. In the latter, all labels live on `Bool × (Fin c × V)`. No component can reuse another component's label. Ordinary 3-chromaticity implies tripartiteness, so these examples also refute the claim if tripartite graphs are allowed to be bipartite.

## Reproduce the checks

Install Lean via elan and have Git and Python 3.10+ on PATH. Run from this repository's root. The [toolchain](lean-toolchain) pins Lean 4.19.0 and the [Lake manifest](lake-manifest.json) locks Mathlib and all transitive packages. The optional fetch step requests the modules actually imported by the project from the Mathlib binary cache.

```sh
python check.py --fetch
```

With dependencies available, the direct proof commands are

```sh
lake build
lake env lean Check.lean
lake env lean --run Replay.lean
```

Run `python check.py --record` to regenerate the records after a successful check. [check.py](check.py) also checks pinned package commits, the source set, and the number of individual reports. Timings, build order, and paths may vary. [verify.py](verify.py) is an independent finite example checker. The Lean project does not call it.

## Trust and audit

* [Check.lean](Check.lean) prints the definitions, theorem types and 90 individual axiom reports. Small finite cases use reduction in the Lean kernel. No result uses native evaluation as a proof.
* [Replay.lean](Replay.lean) reads the project modules and builds a separate environment containing their external libraries only. Lean's `Environment.replay` rechecks the project's logical declarations in that environment. A separate transitive audit runs over all declarations and reports each theorem, including private lemmas and generated equations. The only permitted logical axioms are Lean's `propext`, `Classical.choice` and `Quot.sound`.
* The replay rejects project axioms, partial declarations, unexpected unsafe entries, missing claims, and logical references to compiler-only entries. Lean emits runtime code for pattern matching with names ending in `._cstage1` or `._cstage2`. Those compiler entries are absent from the fresh logical environment. The replay records their count and checks that no logical declaration uses them.
* The trust base includes Lean's kernel and the pinned external dependencies. The replay targets this project's proof modules. It does not rederive all of Mathlib from source. A kernel check establishes the specified mathematical statements. It does not adjudicate bibliographic priority or constitute external peer review.

## 中文复核说明

上表 A 至 J 分别覆盖图与标号的定义、13 点反例、两族完整分类及四个小例、任意份三角形、一般构造与计数、下界、上界、主定理及两种猜想、两个渐近等价式和直径阈值。Lean 中以有向父函数给无向边编号，已证明这与普通单圈图的表示等价，改换取向不会改变最优值。程序中的三角边顺序为 xy、yz、xz，因此图中 4、5、6 对应代码里的 4、6、5。

有 Lean、Git 和 Python 3.10 以上版本的环境可以在仓库根目录执行 `python check.py --fetch`。检查记录中的定理数包含辅助引理和自动生成的等式，不能据此推算原创结论的数量。所有原文数学主张按上表核对，未用有限测试代替全称命题。
