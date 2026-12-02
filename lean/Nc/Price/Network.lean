/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Modified on 2026-12-01 (added Lean 4 module header for v4.35.0 module-system
compatibility) from anthropics/formal-math (vp-vnp/) commit
11b6c7e3c927df2658f513b6b68ea7f8929c62c5.
-/
module

public import Paper.Prices

@[expose] public section

/-!
# Products of wires
-/

namespace Nc.Price

open Ov Ov.Ten Finset

variable {K : Type} [Field K] {I : Type} [Fintype I] [DecidableEq I] (F : Spec K I)

section Wires

variable {E : Type} [Fintype E] [DecidableEq E]

/-- A product of wires: one of size n e from a e to b e for every e. -/
def wires (K : Type) [Field K] (a b : E → I) (n : E → ℕ) : Ten K I :=
  Ten.prod fun e => wire K (n e) (a e) (b e)

theorem F_wires (a b : E → I) {n : E → ℕ} (hn : ∀ e, 1 ≤ n e) :
    F.F (wires K a b n) = ∏ e, (n e : ℝ) ^ F.e (a e) (b e) := by
  rw [wires, F.prod]
  exact Finset.prod_congr rfl fun e _ => F.wire_eq _ _ (hn e)

end Wires

end Nc.Price
