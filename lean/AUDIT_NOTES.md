# Audit notes

This document records the scope, proof provenance, explicit assumed hypotheses, and route differences for the Lean 4 formalization of *Deterministic Exact Matching in Subexponential Time* (v2.20).

## Axioms, locally checked upstream proof, and explicit assumed hypotheses

Every one of the 35 checked declarations in `ExactMatching/Paper/Statements.lean` depends strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom `axiom` declarations and zero `sorry`s in the proof library (`ExactMatching/`, `Ov/`, `Nc/`, `NS1/`, `Paper/`). The separate statement-comparison challenge files (`lean/RegistryChallenge.lean` with 5 open targets and `comparator/ExactMatching/Paper/Challenge.lean` with 35 open targets) carry intentional `sorry` blanks as inputs for `lake comparator`.

- **32 declarations (self-contained, zero external hypotheses):** Lemma 2.1, Lemma 2.2, `ki04_cor_7_4 : KI04_Cor_7_4` (coupled division-free quadratic Newton iteration and Strassen homogenization, removing `[KI04]` Corollary 7.4 completely), Theorem 1 (test correctness, evaluation-point bound, and all six supporting steps under the paper's stated permanent lower bound `HypothesisH c μ₀`), Proposition 3.1 (group-ring Tutte–Pfaffian identity, wire expansion, and the division-free alternating-clow-sequence Pfaffian circuit construction `pfaffian_clow_circuit_exists`, removing `[MSV04]`), Theorem 2(a)–(c) (decision, witness recovery, self-reduction, and cyclic embeddings under `HypothesisH c μ₀`), and Remark 2.
- **2 declarations (proved via locally checked upstream `[A26]` proof, zero assumed hypotheses):** Corollary 1's `cor_1_a26_implies_H` (`∃ c μ₀, HypothesisH c μ₀`) and `cor_1_implication` (PIT test correctness and evaluation-point bounds). Both discharge `hA26 : A26_MainTheorem` by bridging (`ExactMatching/Proofs/A26RealBridge.lean`) to the locally compiled Apache-2.0 port of `Paper.Rate` (`Paper.thm_main`, 301 modules under `Ov/`, `Nc/`, `NS1/`, `Paper/`) from `anthropics/formal-math` pinned commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5` (all 301 files carry mechanical Lean `v4.35.0` `module` headers and 15 also carry mechanical `v4.33.1 → v4.35.0` API updates, each marked with an Apache-2.0 §4(b) modification comment; see [THIRD_PARTY_A26_NOTICE.md](THIRD_PARTY_A26_NOTICE.md)). `ExactMatching/Defs/` imports neither `[A26]` nor `[O26]`. Because the upstream proof is checked locally by Lean's kernel, it is distinct from an assumed literature hypothesis; scientifically, `[A26]` has not yet undergone human refereeing.
- **1 declaration (explicit assumed UNREFEREED literature hypothesis):** `rem_1_tradeoff` takes `O26_Thm_1_1` (**UNREFEREED**: OpenAI, *Circuit lower bounds for Hamiltonian cycle and the permanent*, preprint, November 24, 2026, Theorem 1.1, pp. 1–2) as an explicit named hypothesis (`ExactMatching/Defs/CitedHypotheses.lean`), verified mechanically by `scripts/audit.py`.

## Scope (items not formalized)

- **Deterministic Turing-machine running-time clauses** (`thm_A_part_a_time`, `thm_A_part_b_time`, `thm_1_time`, `thm_2a_time`, `thm_2b_time`, `thm_2c_time`, `cor_1_time`, `rem_1_time`, `lem_2_1_time`, `prop_3_1_time`): not formalized here; the release bounds evaluation counts and circuit sizes, and does not implement and count the bit operations of these algorithms on a Turing machine. (Note: the header comment of `ExactMatching/Paper/Statements.lean` retains an older shorthand phrase without affecting any mathematical statement or proof.) Discharging `hA26` in Corollary 1 removes the assumed permanent lower bound only for test correctness, witness recovery, and evaluation-point counts, not for running-time bounds.
- **Standalone `[O26] -> H(c)` paragraph after Corollary 1** (`cor_1_o26_implies_H`): not formalized (hand-proved alternative route via `[O26]` outside the Corollary 1 environment; the circuit-model inclusion `step_rem1_computes_to_o26` and base-change inequality `step_rem1_ln_vs_log2` are proved separately, while Remark 1's sharper tradeoff is formalized directly as `rem_1_tradeoff` given `O26_Thm_1_1`).
- **Randomized and parallel complexity classes** (`cov_tab1_rnc_rp`: `RNC`, `RP`, `coRP` in Table 1): not formalized (no randomized or parallel complexity in Lean's library).

## Proof modules

- `ExactMatching/Defs/{Circuits,Design,PitAlgorithm,PfaffianMatching,CitedHypotheses}.lean`: trust surface (all definitions and explicit hypothesis types).
- `ExactMatching/Proofs/Design.lean`: Lemma 2.1 (`lem_2_1_irred_exists`, `lem_2_1_design`).
- `ExactMatching/Proofs/CircuitsTransfer.lean`: `paperPerm_eq_perm`, `step_2_2_nonvanishing`, `step_2_2_model_transfer`, `step_rem1_computes_to_o26`.
- `ExactMatching/Proofs/StrassenHomog.lean`, `KI04Newton.lean`: unconditional proof of `KI04_Cor_7_4` (`ki04_cor_7_4`) via Vandermonde Hasse-derivative extraction, coupled division-free quadratic Newton iteration modulo `(z_1, ..., z_m)^{2^k}`, and Strassen homogenization up to degree `d`.
- `ExactMatching/Proofs/Reconstruction.lean`: hybrid argument, coefficient bit-length bounds, and Lemma 2.2 (`lem_2_2_reconstruction`).
- `ExactMatching/Proofs/PitBounds.lean`, `PitMain.lean`, `Remark1O26.lean`: Theorem 1, Corollary 1, Remark 1, and all quantitative PIT bounds.
- `Ov/`, `Nc/`, `NS1/`, `Paper/` (301 modules) + `ExactMatching/Proofs/A26RealBridge.lean`: Lean `v4.35.0` module-system port of `anthropics/formal-math` `11b6c7e3` `Paper.Rate` (`Paper.thm_main`) and size-preserving `ℚ ↪ ℝ` circuit lift (`computes_map`, `computes_perm_real_of_paperPerm_rat`, `hypothesisH_exists_proved`, `cor_1_pit_without_hA26_proved`).
- `ExactMatching/Proofs/PfaffianPairingHelpers.lean`, `PfaffianClowAlgebra.lean`, `PfaffianClowDP.lean`: unconditional `[MSV04]` alternating-clow-sequence Pfaffian algebra and $O(k^4)$ division-free $\{0, \pm 1\}$-constant circuit (`pfaffian_clow_circuit_exists`).
- `ExactMatching/Proofs/PfaffianIdentity.lean`, `WireExpansion.lean`, `MatchingReductions.lean`, `MatchingMain.lean`: Proposition 3.1, Theorem 2(a)–(c), and Remark 2.

## Route differences

- Proposition 3.1's division-free Pfaffian circuit (`pfaffian_clow_circuit_exists`) is proved from Lean's three standard axioms alone via the 3-index alternating-clow-sequence DP and sign-reversing involution (`dpCircuit` of size $\le 27 k^4$), rather than taking Mahajan–Subramanya–Vinay (2004) as an external hypothesis.
- The rational circuit-existence consequence of `[KI04]` Corollary 7.4 (`ki04_cor_7_4 : KI04_Cor_7_4`, excluding the cited corollary's probabilistic running-time guarantee and finite-field case, neither of which is needed by Lemma 2.2) is proved from Lean's three standard axioms alone via Vandermonde-interpolated Hasse derivatives, coupled division-free quadratic Newton iteration, and Strassen homogenization (`O((s + d + a + 2)^6)` gates), rather than invoking Kaltofen's probabilistic factoring algorithm.
- Corollary 1 (`cor_1_a26_implies_H`, `cor_1_implication`) uses the real-field specialization `Paper.thm_main` of `[A26]` (locally checked in Lean 4) combined with a size-preserving `ℚ ↪ ℝ` circuit lift (`Rat.castHom ℝ`), which suffices to establish `∃ c μ₀, HypothesisH c μ₀` over `ℚ` without requiring the positive-characteristic or border-complexity appendices of `[A26]`.

## Replay coverage

- Per-module `.olean` replay (`scripts/kernel_replay.sh` part (a)) checks every `ExactMatching` module via `leanchecker`.
- Whole-library export replay (`scripts/kernel_replay.sh` part (b)) exports every safe `ExactMatching` declaration together with its full transitive dependency closure — including all used safe declarations from the imported `[A26]` modules (`Ov/`, `Nc/`, `NS1/`, `Paper/`, containing zero `unsafe`/`partial` definitions) and Mathlib — and checks that export from an empty environment across all 6 independent checkers (`leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda` including `nanoda 0.4.32`, `con-leche`, `con-ron`).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
