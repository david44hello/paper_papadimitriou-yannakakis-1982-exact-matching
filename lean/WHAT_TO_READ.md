# Guide to the Lean 4 formalization

This guide summarizes the Lean 4 formalization of *Deterministic Exact Matching in Subexponential Time* (v2.20), its definitions, its proof provenance and explicit assumed hypothesis, its proof architecture, and its verification procedure.

## 1. Definitions and trust surface

All definitions and cited hypothesis types appearing in the theorem statements live in `ExactMatching/Defs/` (zero custom `axiom` declarations):

- `ExactMatching/Defs/Circuits.lean`: integer arithmetic circuits (`IntCircuit n`), strictly division-free rational circuits (`RatCircuit m`), `[A26]` circuit evaluation (`Computes`), `[O26]` exact circuit evaluation (`O26ExactComputes`), permanent polynomials (`paperPerm`, `perm`), `IsMultilinear`, `CoeffBitBound`, and `expTwo`.
- `ExactMatching/Defs/Design.lean`: explicit finite-field polynomial-graph design parameters (`designR`, `designQ`, `designL`, `designT`), explicit sets `designSets`, and the Nisan–Wigderson polynomial map `nwMap`.
- `ExactMatching/Defs/PitAlgorithm.lean`: Ryser's permanent formula (`ryserPerm`), Theorem 1 parameters (`pitMu`, `pitM`, `pitB`, `pitEvalPointCount`), explicit small-input (`pitSmallTest`) and large-input (`pitLargeTest`) mod-$2^B$ PIT tests, and Remark 1 `[O26]` parameters (`o26Mu`, `o26M`, `o26LargeTest`, `o26EvalPointCount`).
- `ExactMatching/Defs/PfaffianMatching.lean`: ordered pairings (`OrderedPairing k`), Pfaffian (`pfaffian`), universal skew-symmetric Pfaffian (`universalPfaffian`), perfect matchings (`IsPerfectMatching`), integral group-ring Tutte matrix (`tutteMatrix`, `groupRingPoly`), edge-deletion self-reduction (`selfReduce`), Exact Matching and bounded-weight cyclic embeddings (`exactMatchingLabel`, `boundedWeightLabel`), and Remark 2 interpolation matrix (`interpMatrix`, `weightFiberPoly`).
- `ExactMatching/Defs/CitedHypotheses.lean`: permanent lower bound `HypothesisH c μ₀`, the proved `KI04_Cor_7_4` proposition, the `A26_MainTheorem` proposition, and the remaining assumed unrefereed hypothesis proposition `O26_Thm_1_1`.

## 2. Axioms, locally checked upstream proof, and explicit assumed hypothesis

Zero custom `axiom` declarations and zero `sorry`s exist anywhere in the project. Every checked declaration in `ExactMatching/Paper/Statements.lean` depends strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **32 of 35 declarations (self-contained, zero external hypotheses):** Lemma 2.1, Lemma 2.2, Theorem 1 (test correctness, evaluation-point bound, and all supporting steps under `HypothesisH c μ₀`), Proposition 3.1 (including `pfaffian_clow_circuit_exists`, removing `[MSV04]`), Theorem 2(a)–(c) (decision, witness recovery, self-reduction, and embeddings under `HypothesisH c μ₀`), Remark 2, and `ki04_cor_7_4 : KI04_Cor_7_4` (removing `[KI04]` Corollary 7.4).
- **2 of 35 declarations (locally checked upstream `[A26]` proof, zero assumed hypotheses):** Corollary 1's `cor_1_a26_implies_H` (`∃ c μ₀, HypothesisH c μ₀`) and `cor_1_implication` are proved from Lean's three standard axioms alone via `ExactMatching/Proofs/A26RealBridge.lean` and the locally compiled Apache-2.0 Lean 4.35.0 module-system port of `Paper.Rate` (`Paper.thm_main`, 301 modules under `Ov/`, `Nc/`, `NS1/`, `Paper/`) from `anthropics/formal-math` pinned commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5` (286 files carry only mechanical `module` headers; 15 also carry mechanical `v4.33.1 → v4.35.0` API compatibility updates; every modified file carries an Apache-2.0 §4(b) modification comment; see [THIRD_PARTY_A26_NOTICE.md](THIRD_PARTY_A26_NOTICE.md)). `ExactMatching/Defs/` itself imports neither `[A26]` nor `[O26]`. This locally checked upstream proof is distinct from an assumed literature hypothesis; scientifically, `[A26]` has not yet undergone human refereeing.
- **1 of 35 declarations (explicit assumed UNREFEREED literature hypothesis):** `rem_1_tradeoff` takes **`O26_Thm_1_1`** (**UNREFEREED**: OpenAI, *Circuit lower bounds for Hamiltonian cycle and the permanent*, preprint, November 24, 2026, Theorem 1.1, pp. 1–2) as an explicit named hypothesis, verified mechanically by `scripts/audit.py`.

## 3. Main statements and scope

All 35 formalized declarations live in `ExactMatching/Paper/Statements.lean` and are indexed in `CLAIM_MAP.tsv` (48 rows covering v2.20) and `AUDIT.md`:

- **Theorem A** (`thm_A_part_a_time`, `thm_A_part_b_time`): deterministic running-time summary is not formalized (no time-bounded computation in Lean's library); its underlying mathematical ingredients are covered by Corollary 1, Theorem 1, Theorem 2(a)–(c), and Remark 1 below.
- **Lemma 2.1** (`lem_2_1_irred_exists`, `lem_2_1_design`): PROVED (self-contained).
- **Root-finding circuit existence** (`ki04_cor_7_4 : KI04_Cor_7_4`): PROVED (self-contained).
- **Lemma 2.2** (`lem_2_2_reconstruction`, `step_2_2_nonvanishing`, `step_2_2_model_transfer`): PROVED (self-contained).
- **Theorem 1** (`thm_1_test_correct`, `thm_1_eval_points`, plus all 6 supporting steps): PROVED (self-contained, under the paper's stated `HypothesisH c μ₀`).
- **Proposition 3.1** (`prop_3_1_pfaffian_identity`, `prop_3_1_cyclic_rank_bound`, `pfaffian_clow_circuit_exists`, `prop_3_1_wire_expansion`, `prop_3_1_pfaffian_circuit`): PROVED (self-contained).
- **Theorem 2(a)–(c)** (`thm_2a_decision_witness`, `thm_2b_decision_witness`, `thm_2c_decision_witness`, plus all 4 reduction/embedding steps): PROVED (self-contained, under the paper's stated `HypothesisH c μ₀`).
- **Corollary 1** (`cor_1_a26_implies_H`, `cor_1_implication`): PROVED from Lean's three standard axioms alone via the locally checked upstream `[A26]` `Paper.Rate` proof (`11b6c7e3`) and `A26RealBridge` (zero assumed hypotheses).
- **Standalone `[O26] -> H(c)` paragraph after Corollary 1** (`cor_1_o26_implies_H`): not formalized (hand-proved alternative route outside Corollary 1).
- **Remark 1** (`rem_1_tradeoff`, plus `step_rem1_ln_vs_log2`, `step_rem1_computes_to_o26`): tradeoff PROVED GIVEN `O26_Thm_1_1` (UNREFEREED); both supporting steps PROVED (self-contained).
- **Remark 2** (`rem_2_interpolation`): PROVED (self-contained).

**Items not formalized:** Deterministic Turing-machine running-time bounds (`thm_A_part_a_time`, `thm_A_part_b_time`, `thm_1_time`, `thm_2a_time`, `thm_2b_time`, `thm_2c_time`, `cor_1_time`, `rem_1_time`, `lem_2_1_time`, `prop_3_1_time`: no time-bounded computation in Lean's library), the standalone `[O26] -> H(c)` paragraph after Corollary 1 (`cor_1_o26_implies_H`), and randomized/parallel complexity remarks (`cov_tab1_rnc_rp`: `RNC`, `RP`, `coRP` in Table 1: no randomized or parallel complexity in Lean's library).

## 4. Route differences

- Proposition 3.1's division-free $\{0, \pm 1\}$-constant Pfaffian circuit (`pfaffian_clow_circuit_exists`) is proved from Lean's three standard axioms alone in `ExactMatching/Proofs/PfaffianClowAlgebra.lean` and `ExactMatching/Proofs/PfaffianClowDP.lean` via the 3-index alternating-clow-sequence dynamic program and an explicit 3-case sign-reversing involution (`dpCircuit` of size at most $27 k^4$), rather than taking Mahajan–Subramanya–Vinay (2004) as an external hypothesis.
- `[KI04]` Corollary 7.4 (`ki04_cor_7_4 : KI04_Cor_7_4`) is proved from Lean's three standard axioms alone in `ExactMatching/Proofs/StrassenHomog.lean` and `ExactMatching/Proofs/KI04Newton.lean` via Vandermonde Hasse-derivative extraction, coupled division-free quadratic Newton iteration modulo `(z_1, ..., z_m)^{2^k}`, and Strassen homogenization up to degree `d` (`O((s + d + a + 2)^6)` gates), rather than invoking Kaltofen's probabilistic factoring algorithm.
- Corollary 1 (`cor_1_a26_implies_H`, `cor_1_implication`) specializes the locally checked real-field permanent lower bound `Paper.thm_main` of `[A26]` (`anthropics/formal-math` `11b6c7e3`) to `ℚ` via a size-preserving `Rat.castRingHom ℝ` circuit lift (`ExactMatching/Proofs/A26RealBridge.lean`), avoiding the positive-characteristic and border-complexity appendices of `[A26]`.

## 5. Verification

Verification procedure (Lean `v4.35.0`, Mathlib `v4.35.0`):

- **Build and axiom audit (`./scripts/check.sh`):** Runs `scripts/build.py`, which builds all 324 local modules (`Ov/`, `Nc/`, `NS1/`, `Paper/`, and `ExactMatching/`) sequentially in topological order with zero `sorry`s and zero custom `axiom` declarations, then runs `python3 scripts/audit.py` to verify all 35 declarations depend strictly on `[propext, Classical.choice, Quot.sound]` (34 declarations with zero assumed literature hypotheses — 32 self-contained + 2 via the locally checked `[A26]` `Paper.Rate` proof — and 1 declaration `rem_1_tradeoff` with explicit assumed unrefereed hypothesis `O26_Thm_1_1`).
- **Independent kernel replay (`./scripts/kernel_replay.sh`):** Part (a) performs per-module `.olean` replay (`leanchecker`) across all `ExactMatching` modules. Part (b) exports every safe `ExactMatching` constant together with its full transitive dependency closure — including all used safe declarations from the imported `[A26]` (`Ov/`, `Nc/`, `NS1/`, `Paper/`, which contain zero `unsafe`/`partial` definitions) and Mathlib — and replays that export from an empty environment through all 6 independent checkers (`leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean`, `nanoda` including `nanoda 0.4.32`, `con-leche`, `con-ron`).
- **Statement comparison (`comparator/README.md`):** Runs `lake --no-cache comparator --config=comparator.json` in both standard and `--paranoid` modes (including `nanoda 0.4.32` via `external_kernels.nanoda`) against the minimal-mode `Challenge.lean` across all 35 target declarations.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
