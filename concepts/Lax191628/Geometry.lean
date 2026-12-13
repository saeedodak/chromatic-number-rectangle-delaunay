import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
---
title: Increasing covers and empty rectangles
type: definition
---
For points with distinct coordinates, an increasing cover is an increasing
pair with empty open rectangle between the endpoints. An independent set
contains no such pair in either order. For a permutation, a proper rectangle
colouring separates any two distinct points isolated by a closed axis-parallel
rectangle in the real plane. The indices of the permutation label its points.
-/

namespace Lax191628.Geometry

variable {V D : Type} [LinearOrder D] {n : ℕ}

def Cover (x y : V → D) (p q : V) : Prop :=
  x p < x q ∧ y p < y q ∧
  ¬ ∃ r, x p < x r ∧ x r < x q ∧ y p < y r ∧ y r < y q

def Independent (x y : V → D) (s : Finset V) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, ¬ Cover x y p q

def Isolated (π : Equiv.Perm (Fin n)) (p q : Fin n) : Prop :=
  p ≠ q ∧ ∃ a b c d : ℝ, ∀ i : Fin n,
    ((i.val : ℝ) ∈ Set.Icc a b ∧ ((π i).val : ℝ) ∈ Set.Icc c d) ↔ i = p ∨ i = q

def Proper {r : ℕ} (π : Equiv.Perm (Fin n)) (f : Fin n → Fin r) : Prop :=
  ∀ p q, Isolated π p q → f p ≠ f q

end Lax191628.Geometry
