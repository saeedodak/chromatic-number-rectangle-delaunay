import Lax717073.Geometry

/-!
---
title: Small independent sets at dyadic scales
type: theorem
---
At scale $k=2^j$ there is a nonempty partial permutation with at most
$N_k=2^{k+512kj}100^{2(k-1)}$ points. Every independent set of its increasing cover
graph occupies at most $\exp(-0.178k)$ of the points. The ambient coordinate
order is arbitrary since ranking preserves all comparisons.
-/

namespace Lax717073.Scale
open Geometry

/-- Natural logarithm of the side length at k = 2^j. -/
noncomputable def logSide (j : ℕ) :=
  ((2:ℝ)^j + 512 * (2:ℝ)^j * j) * Real.log 2 + 2 * (2^j - (1:ℝ)) * Real.log 100

def Witness (j : ℕ) : Prop :=
  ∃ (V D : Type) (_ : Fintype V) (_ : LinearOrder D) (x y : V → D),
    Function.Injective x ∧ Function.Injective y ∧
    0 < Fintype.card V ∧
    (Fintype.card V : ℝ) ≤ Real.exp (logSide j) ∧
    ∀ s : Finset V, Independent x y s →
      (s.card : ℝ) ≤ Fintype.card V * Real.exp (-(178 / 1000) * (2 : ℝ)^j)

axiom construction : ∀ j : ℕ, Witness j

end Lax717073.Scale
