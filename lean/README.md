# Deterministic Exact Matching in Subexponential Time: formalization in Lean 4

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_papadimitriou-yannakakis-1982-exact-matching).

This directory contains a Lean 4 formalization of the mathematical claims of the paper (35 declarations in `ExactMatching.Paper`), every one depending strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom `axiom` declarations and zero `sorry`s in the proof library (the separate statement-comparison challenge files carry intentional `sorry` blanks for `lake comparator`):

- **32 declarations** are proved self-contained with zero external hypotheses (Lemma 2.1, Lemma 2.2, `ki04_cor_7_4`, Theorem 1's test correctness and evaluation-point bounds under the paper's stated permanent lower bound `HypothesisH c μ₀`, Proposition 3.1 including the unconditional alternating-clow-sequence Pfaffian circuit construction, Theorem 2(a)–(c)'s decision and witness-recovery ingredients under `HypothesisH c μ₀`, and Remark 2).
- **2 declarations** (Corollary 1: `cor_1_a26_implies_H` establishing `∃ c μ₀, HypothesisH c μ₀`, and `cor_1_implication` establishing PIT test correctness and evaluation-point bounds) are proved from Lean's three standard axioms alone via a **locally checked** Apache-2.0 Lean 4.35.0 port of the 301-module real-field permanent lower-bound proof `Paper.Rate` (`Paper.thm_main`) from `anthropics/formal-math` commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5` lifted from `ℚ` to `ℝ` (`ExactMatching/Proofs/A26RealBridge.lean`; see [THIRD_PARTY_A26_NOTICE.md](THIRD_PARTY_A26_NOTICE.md)). This locally checked upstream proof is distinct from an assumed literature hypothesis, though `[A26]` itself has not yet undergone human refereeing.
- **1 declaration** (Remark 1: `rem_1_tradeoff`) takes `[O26]` Theorem 1.1 (`O26_Thm_1_1`, UNREFEREED) as an explicit assumed literature hypothesis.

Deterministic Turing-machine running-time bounds (10 clauses, including Theorem A(a)–(b)), the standalone `[O26] -> H(c)` paragraph after Corollary 1, and randomized/parallel complexity remarks (`RNC`, `RP`, `coRP` in Table 1) are outside this formalization.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the statement guide, provenance, proof architecture, and verification procedure.

## How to verify

Install [elan](https://github.com/leanprover/elan) (the toolchain is pinned in `lean-toolchain`), then from this directory run:

```bash
./scripts/check.sh
```

A successful run ends with:

```text
Checked 35 Lean declarations against the three permitted standard axioms.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
