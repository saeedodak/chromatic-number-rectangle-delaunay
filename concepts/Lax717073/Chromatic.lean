import Lax717073.Geometry
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.Order.Floor.Semiring

/-!
---
title: Chromatic number of the rectangle Delaunay graph
type: theorem
---
Join two labels when a closed axis-parallel rectangle isolates their two
points. For every sufficiently large $n$, some permutation of $n$ labels
gives a graph of chromatic number at least $\exp(c\log n/\log\log n)$.
Rounding up expresses the real bound as an integer.
-/

namespace Lax717073.Chromatic
open Geometry Real

def graph {n : ℕ} (π : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) where
  Adj := Isolated π
  symm := by
    constructor
    rintro p q ⟨hne,a,b,c,d,h⟩
    exact ⟨hne.symm,a,b,c,d,fun i => (h i).trans or_comm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Bound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ π : Equiv.Perm (Fin n),
      (⌈exp (c * log n / log (log n))⌉₊ : ℕ) ≤ (graph π).chromaticNumber

axiom chromatic : Bound

end Lax717073.Chromatic
