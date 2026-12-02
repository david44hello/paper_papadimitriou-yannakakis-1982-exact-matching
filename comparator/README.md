# Comparing the Lean statements

The challenge states all 35 formalized claims and supporting ingredients of the paper in `ExactMatching/Paper/Statements.lean`: Theorem 1, Theorem 2(a)–(c), Corollary 1, Remark 1, Lemma 2.1, Lemma 2.2 (including the unconditional root-finding circuit existence theorem `ki04_cor_7_4`), Proposition 3.1 (including the unconditional alternating-clow-sequence Pfaffian circuit construction), Remark 2, and all supporting proof steps and coverage links. Each challenge theorem has an open proof (`sorry`), and the challenge module imports strictly `ExactMatching.Defs.*` (no proof modules). The solution in the Lean directory supplies proofs depending strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with 34 declarations carrying zero assumed literature hypotheses (32 proved self-contained plus Corollary 1's 2 declarations proved via the locally checked Apache-2.0 upstream `[A26]` real-field permanent lower-bound proof `Paper.Rate` ported from `anthropics/formal-math` `11b6c7e3`) and only Remark 1's `rem_1_tradeoff` taking the explicit assumed unrefereed hypothesis `O26_Thm_1_1`.

To run the comparison on Linux with Git, elan, and bubblewrap, start at the root of the checked-out repository:

```sh
set -eu
comparison_dir=$(mktemp -d)
git archive HEAD:lean | tar -xf - -C "$comparison_dir"
cp comparator/ExactMatching/Paper/Challenge.lean "$comparison_dir/ExactMatching/Paper/Challenge.lean"
cp comparator/comparator.json "$comparison_dir/comparator.json"
cd "$comparison_dir"
lake exe cache get
lake --no-cache comparator --config=comparator.json --paranoid
```

To select an external `nanoda 0.4.32` binary in place of the bundled checker during a comparator run, omit `enable_nanoda` (or set `"enable_nanoda": false`) and add `"external_kernels": { "nanoda": ["/path/to/nanoda_bin"] }` to `comparator.json`.

Lake compares all 35 declarations and checks the solution across all enabled kernels. A successful run ends with `Your solution is okay!`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
