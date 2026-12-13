import Lax191628.Geometry

/-!
---
title: Chromatic lower bound for rectangle Delaunay graphs
type: theorem
---
For some absolute $c>0$ and all sufficiently large $n$, there is a
permutation of $n$ elements whose increasing cover graph has independence
number at most $n\exp(-c\log n/\log\log n)$. The same permutation gives an
$n$-point set whose rectangle Delaunay graph requires at least
$\exp(c\log n/\log\log n)$ colours.
-/

namespace Lax191628.LowerBound
open Geometry Real

def Holds : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ π : Equiv.Perm (Fin n),
      (∀ s : Finset (Fin n), Independent id π s →
        (s.card : ℝ) ≤ n * exp (-(c * log n / log (log n)))) ∧
      (∀ (r : ℕ) (f : Fin n → Fin r), Proper π f →
        exp (c * log n / log (log n)) ≤ (r : ℝ))

axiom lowerBound : Holds

end Lax191628.LowerBound
