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

public import Nc.Vp.Gen
public import Nc.Flag.Cases
public import Nc.Tower.Tower
public import Nc.Tow.FromPrice
public import Nc.CaseI.Lower

@[expose] public section

/-!
# Near pairs and laws at the vertices of the towers
-/

set_option linter.unusedSectionVars false

namespace Nc.Vp

open Finset Nc.Price Nc.Tow Nc.CaseI
open Nc.Tower (U x NN ee tower card_U sum_NN npair npair_sym x_mul_self x_ne_one)

/-- One end of a near pair of U h. -/
abbrev cNear {h : ℕ} [NeZero h] (ν : NN h) : U h := ν.1.2

/-- The other end of a near pair of U h. -/
abbrev dNear {h : ℕ} [NeZero h] (ν : NN h) : U h := x h ν.1.1 * ν.1.2

/-- The laws at the vertices of the tower of U h with parameter n. -/
noncomputable def towFlag {F : Type} [CommRing F] {h : ℕ} [NeZero h]
    (VL : VLaws F (cNear (h := h)) (dNear (h := h)) 1 (2 ^ ee h)) (h2 : 2 ≤ h) (n : ℕ) :
    FlagLaws F (tower h n h2) :=
  VL.toFlag (tower h n h2) (Equiv.refl (U h)) (Equiv.refl (NN h)) fun _ => rfl

end Nc.Vp
