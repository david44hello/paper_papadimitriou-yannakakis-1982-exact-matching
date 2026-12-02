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

public import Nc.Price.Basic

@[expose] public section

/-!
# The flat case, in the form in which the later sections use it
-/

namespace Nc.Flag

open Nc.Price

/-- The flat case: all finite families of points of Euclidean spaces, with their distances, are prices. -/
def CaseOne (K : Type) [Field K] : Prop :=
  ∀ (k : ℕ) (V : Type) [Finite V] (E : V → EuclideanSpace ℝ (Fin k)),
    IsPrice K fun a b => dist (E a) (E b)

end Nc.Flag
