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

public import Nc.Cat.Core

@[expose] public section

/-!
# Formal midpoints

A helper for Proposition prop:space (Paper/Curvature.lean): the terms that name the iterated midpoints.
-/

open Filter Topology Finset

namespace Cat

/-- Formal midpoints. -/
inductive Term (V : Type) : Type
  | of : V → Term V
  | mid : Term V → Term V → Term V

namespace Term

variable {V : Type}

/-- The depth of a term. -/
def depth : Term V → ℕ
  | of _ => 0
  | mid s t => max s.depth t.depth + 1

/-- The first letter of a term. -/
def base : Term V → V
  | of v => v
  | mid s _ => s.base

/-- Where the terms of depth at most `n+1` stand when a new point is added for every pair of terms of depth at most `n`. -/
def place (n : ℕ) (s : Term V) : Term V ⊕ (Term V × Term V) :=
  if s.depth ≤ n then Sum.inl s else
    match s with
    | of v => Sum.inl (of v)
    | Term.mid a b => Sum.inr (a, b)

end Term

end Cat
