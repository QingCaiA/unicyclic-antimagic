# Formal verification register / 形式化核验清单

Baseline: [32066f0](https://github.com/QingCaiA/unicyclic-antimagic/tree/32066f073430eefa40ef751548589500e1043a63). The original English and Chinese text, PDF and diagram are retained for comparison. **All rows currently await kernel verification.** Python tests do not certify any row.

原论文、中英文说明及图示保留用于核对。目前所有条目均待证明助手内核验证。下表按原文列出目标，不能把计算样例当作证明。

| ID | Source in the baseline | Claim to verify | Status |
|---|---|---|---|
| A | Both §1, PDF 1 | Graph model, connectedness, unique triangle, ordinary chromatic number 3 for arbitrary T(a,b,d) | pending |
| B | Both §1, PDF 1, figure | T(3,3,4), order 13, the 26-label witness and weights 34,45,72,33, impossibility of three weights, counterexample to Lau 3.1 | pending |
| C | Both §1, PDF 2 | All k≥1, δ=0 or 1, exact threshold 3/4, four small certificates and T(3,3,3) of order 12 | pending |
| D | Both §2, PDF 3 | For every c≥1 the disjoint union of c triangles with shared labeling has exact value 3 | pending |
| E | Both §2, PDF 3 | For every t≥0 the published graph parameters, sizes, connectedness, sole triangle, ordinary chromatic number and radius bound | pending |
| F | Both §2, PDF 3 | For all t≥0, c≥1 the group averaging obstruction and three heavy triangle weights imply ≥t+4 | pending |
| G | Both §2, PDF 4 | One-copy equalization, balanced labeling across c copies, upper bound t+4 | pending |
| H | Abstract, both introductions and §2, PDF 3–4 | For each s≥3 there exists one H working for every c≥1, exact value s, diameter ≤4, unboundedness, both parts of Lau 3.1 | pending |
| I | Both §2 only | For each fixed c≥1, log v ~ t log t and χ_lat ~ log v / log log v as t tends to infinity | pending |
| J | Both §3, PDF 2–3 | Diameter exactly 4 for t≥1. For all connected unicyclic graphs of diameter ≤3, cycle length ≤7, ≤7 non-leaves, universal leaf-pair upper bound and χ_lat ≤8. Diameter threshold | pending |

Source context and external references describe other authors' work. The register concerns the mathematical claims of this note. No priority or peer-review claim is made.
