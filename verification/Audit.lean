import Lax191628Proofs
import Lean.Util.CollectAxioms

open Lax191628 Lax191628Proofs Real

/-- Compose the proofs directly, bypassing all Lax statement declarations. -/
theorem permutationBound : LowerBound.Holds := reduction Lax191628Proofs.construction

theorem rectangleBound :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ π : Equiv.Perm (Fin n),
        (⌈exp (c * log n / log (log n))⌉₊ : ℕ) ≤ (Chromatic.graph π).chromaticNumber :=
  ofProper permutationBound

#print axioms Lax191628Proofs.construction
#print axioms permutationBound
#print axioms rectangleBound

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for t in [``Lax191628Proofs.construction, ``permutationBound, ``rectangleBound] do
    for ax in (← collectAxioms t) do
      unless allowed.contains ax do throwError m!"Unexpected axiom {ax} in {t}"
