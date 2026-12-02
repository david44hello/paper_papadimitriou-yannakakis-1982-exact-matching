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

public import Nc.Cut.Units
public import Nc.Tape.Refine

@[expose] public section

/-!
# The bits of a unit
-/

namespace Nc

/-- The bits of a unit. -/
def uwBits {ub : ℕ} : UW ub → List Bool
  | none => []
  | some w => List.ofFn w

end Nc
