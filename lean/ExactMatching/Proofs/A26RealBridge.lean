/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
-/
module

public import ExactMatching.Defs.Circuits
public import ExactMatching.Proofs.CircuitsTransfer
public import ExactMatching.Proofs.PitMain
public import ExactMatching.Proofs.KI04Newton
import Paper.Rate

@[expose] public section

/-!
# Real-field permanent lower bound bridge (`Paper.thm_main` to `HypothesisH`)

Lifts arithmetic circuits over `ℚ` to arithmetic circuits over `ℝ` without increasing gate count,
specializes `_root_.Paper.thm_main` (the real-field permanent lower bound) to `paperPerm ℚ μ`,
and derives `∃ c μ₀, HypothesisH c μ₀` together with the Corollary 1 PIT test correctness and
evaluation-point bound without an external `A26_MainTheorem` hypothesis.
-/

namespace ExactMatching.Proofs

open scoped BigOperators

/-- Applying a ring homomorphism `φ : R →+* S` to the coefficients of every gate preserves
computability in the arithmetic circuit model `Computes` with the same gate count `s`. -/
theorem computes_map {R S : Type*} {V : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {f : MvPolynomial V R} {s : ℕ} (h : Computes f s) :
    Computes (MvPolynomial.map φ f) s := by
  rcases h with ⟨l, hl, k, hk, rfl⟩
  refine ⟨fun i => MvPolynomial.map φ (l i), ?_, k, hk, rfl⟩
  intro m hm
  rcases hl m hm with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
  · exact Or.inl ⟨v, by dsimp only; rw [hv, MvPolynomial.map_X]⟩
  · exact Or.inr (Or.inl ⟨φ a, by dsimp only; rw [ha, MvPolynomial.map_C]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by dsimp only; rw [hadd, map_add]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by dsimp only; rw [hmul, map_mul]⟩))

/-- Mapping coefficients preserves the generic permanent polynomial `perm`. -/
theorem map_perm_eq {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (μ : ℕ) :
    MvPolynomial.map φ (perm R μ) = perm S μ := by
  simp only [perm, map_sum, map_prod, MvPolynomial.map_X]

/-- Every `s`-gate `ℚ`-circuit for `paperPerm ℚ μ` yields an `s`-gate `ℝ`-circuit for `perm ℝ μ`. -/
theorem computes_perm_real_of_paperPerm_rat {μ s : ℕ}
    (h : Computes (paperPerm ℚ μ) s) :
    Computes (perm ℝ μ) s := by
  rw [paperPerm_eq_perm_proved ℚ μ] at h
  have hmap := computes_map (Rat.castHom ℝ) h
  rwa [map_perm_eq (Rat.castHom ℝ) μ] at hmap

/-- Real-field specialization of `[A26]` (`_root_.Paper.thm_main`) directly establishes
`HypothesisH c μ₀` over `ℚ` for some `c > 0` and `μ₀ ≥ 1`. -/
theorem hypothesisH_exists_proved :
    ∃ (c : ℝ) (μ₀ : ℕ), HypothesisH c μ₀ := by
  obtain ⟨c, hc, m₀, hm₀⟩ := _root_.Paper.thm_main
  refine ⟨c, max 1 m₀, hc, le_max_left 1 m₀, ?_⟩
  intro μ hμ s hcomp
  have hreal : Computes (perm ℝ μ) s := computes_perm_real_of_paperPerm_rat hcomp
  exact hm₀ μ (le_trans (le_max_right 1 m₀) hμ) s hreal

/-- Corollary 1 PIT test correctness and evaluation-point count bound proved directly from
`hypothesisH_exists_proved` and `KI04Newton.ki04_cor_7_4_proved`, with no `A26_MainTheorem`
hypothesis. -/
theorem cor_1_pit_without_hA26_proved :
    ∃ (c : ℝ) (μ₀ : ℕ), HypothesisH c μ₀ ∧
      ∃ (A s₀ : ℕ) (K : ℝ), 1 ≤ A ∧ 4 ≤ s₀ ∧ 0 < K ∧
        (∀ s ≥ s₀,
          Real.logb 2 s < (pitM A μ₀ s : ℝ) ∧
          pitM A μ₀ s < s ∧
          2 ≤ pitM A μ₀ s ∧
          s * pitMu A μ₀ s + 1 ≤ s ^ 2) ∧
        (∀ (s : ℕ) (_hs : 2 ≤ s) (C : IntCircuit s),
          C.encodingLength ≤ s →
          C.evalPoly.totalDegree ≤ s →
          CoeffBitBound C.evalPoly s →
          (s < s₀ → (pitSmallTest s C ↔ C.evalPoly = 0)) ∧
          (∀ (_hge : s₀ ≤ s) (hm : 2 ≤ pitM A μ₀ s)
             (hcard : ∀ i : Fin s, (designSets (pitM A μ₀ s) s hm i).card = pitM A μ₀ s),
             pitLargeTest A μ₀ s hm hcard C ↔ C.evalPoly = 0)) ∧
        (∀ s ≥ 2,
          (pitEvalPointCount A μ₀ s₀ s : ℝ) * ((2 : ℝ) ^ pitMu A μ₀ s) * ((s : ℝ) ^ 4) ≤
            expTwo (expTwo (K * (Real.logb 2 s) ^ (3 / 4 : ℝ)))) := by
  obtain ⟨c, μ₀, hH⟩ := hypothesisH_exists_proved
  exact ⟨c, μ₀, hH, thm_1_test_correct_proved ExactMatching.Proofs.KI04Newton.ki04_cor_7_4_proved c μ₀ hH⟩

end ExactMatching.Proofs
