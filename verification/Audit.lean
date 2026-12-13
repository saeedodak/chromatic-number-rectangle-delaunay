import Lax717073Proofs
import Lean.Util.CollectAxioms

open Lax717073 Lax717073Proofs Real

/-- Compose the proofs directly, bypassing all Lax statement declarations. -/
theorem permutationBound : LowerBound.Holds := reduction Lax717073Proofs.construction

theorem rectangleBound :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ π : Equiv.Perm (Fin n),
        (⌈exp (c * log n / log (log n))⌉₊ : ℕ) ≤ (Chromatic.graph π).chromaticNumber :=
  ofProper permutationBound

#print axioms Lax717073Proofs.construction
#print axioms permutationBound
#print axioms rectangleBound

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for t in [``Lax717073Proofs.construction, ``permutationBound, ``rectangleBound] do
    for ax in (← collectAxioms t) do
      unless allowed.contains ax do throwError m!"Unexpected axiom {ax} in {t}"
