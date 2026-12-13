import Lax191628Proofs.Density
import Lax191628Proofs.Comparison

open Finset Real
open scoped BigOperators
noncomputable section
namespace Lax191628Proofs
set_option linter.unusedSectionVars false

variable {D X Z : Type} [Fintype D] [LinearOrder D] [Nonempty D] [Fintype X] [Nonempty X]

lemma energy_nn (u : D → ℝ) : 0 ≤ energy u := sum_nonneg fun _ _ => sq_nonneg _

lemma op_normalize {p : Model D D X Z} {l : ℝ}
    (h : ∀ (z : X → Z) (u v : D → ℝ), (∀ a, 0 ≤ u a) → (∀ b, 0 ≤ v b) →
      energy u + energy v = size D →
      2 * (𝔼 x, dot (p x (some (z x))) fun a b => u a * v b) ≤ l * size D) : Op p l := by
  intro z u v hu hv
  rcases (add_nonneg (energy_nn u) (energy_nn v)).eq_or_lt with he|he
  · have eq (a : D) : u a = 0 := by
      have hh : u a ^ 2 ≤ energy u :=
        single_le_sum (f := fun i => u i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
      nlinarith [energy_nn v]
    simp [eq,dot,← he]
  let r := √(size D / (energy u + energy v))
  have hr : 0 < r := sqrt_pos.2 (div_pos (size_pos _) he)
  have heq : r^2 * (energy u + energy v) = size D := by
    rw [show r^2 = _ from sq_sqrt (div_pos (size_pos D) he).le, div_mul_cancel₀ _ he.ne']
  have hh := h z (fun a => r*u a) (fun b => r*v b) (fun _ => mul_nonneg hr.le (hu _))
    (fun _ => mul_nonneg hr.le (hv _)) (by simp_rw [energy, mul_pow, ← mul_sum]; rw [← mul_add]; exact heq)
  have e (x : X) : dot (p x (some (z x))) (fun a b => r*u a * (r*v b)) =
      r^2 * dot (p x (some (z x))) (fun a b => u a * v b) := by
    unfold dot
    simp_rw [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [e, ← mul_expect] at hh
  apply le_of_mul_le_mul_left _ (pow_pos hr 2)
  rw [← heq] at hh
  linarith

lemma cap {a b T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < T) :
    a*b ≤ min a T * min b T + (a^2*b + a*b^2) / T := by
  have hh := mul_nonneg (le_min ha ht.le) (le_min hb ht.le)
  by_cases h : a ≤ T
  · by_cases g : b ≤ T
    · rw [min_eq_left h, min_eq_left g]
      exact le_add_of_nonneg_right (by positivity)
    · apply le_add_of_nonneg_of_le hh
      apply (le_div_iff₀ ht).mpr
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge g) (mul_nonneg ha hb), mul_nonneg (sq_nonneg a) hb]
  · apply le_add_of_nonneg_of_le hh
    apply (le_div_iff₀ ht).mpr
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) (mul_nonneg ha hb), mul_nonneg ha (sq_nonneg b)]

lemma l1le (u : D → ℝ) (hu : energy u ≤ size D) : ∑ a, u a ≤ size D := by
  have hh := sum_le_sum (s := univ) (fun a _ => show 2*u a ≤ 1 + u a^2 by
    nlinarith [sq_nonneg (u a - 1)])
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at hh
  unfold energy size at *
  linarith

lemma uncap {p : Model D D X Z} {g T l R l' : ℝ} (h : Valid p) (hg : Flat p g)
    (hg0 : 0 ≤ g) (ht : 0 < T) (hl : 0 ≤ l)
    (bd : ∀ (z : X → Z) (u v : D → ℝ), (∀ a, 0 ≤ u a ∧ u a ≤ T) →
      (∀ a, 0 ≤ v a ∧ v a ≤ T) →
      2 * (𝔼 x, dot (p x (some (z x))) fun a b => u a * v b) ≤ l * (energy u + energy v) + R)
    (arith : l * size D + R + 2 * (g * (size D * size D / T)) ≤ l' * size D) :
    Op p l' := by
  apply op_normalize
  intro z u v hu hv eq
  let U (a : D) := min (u a) T
  let W (a : D) := min (v a) T
  have eu : energy U ≤ energy u := sum_le_sum fun i _ =>
    pow_le_pow_left₀ (le_min (hu _) ht.le) (min_le_left _ _) _
  have ev : energy W ≤ energy v := sum_le_sum fun i _ =>
    pow_le_pow_left₀ (le_min (hv _) ht.le) (min_le_left _ _) _
  have hb := bd z U W (fun _ => ⟨le_min (hu _) ht.le, min_le_right _ _⟩)
    (fun _ => ⟨le_min (hv _) ht.le, min_le_right _ _⟩)
  let err (a b : D) := (u a ^ 2 * v b + u a * v b ^ 2) / T
  have pos (a b : D) : 0 ≤ err a b := by unfold err; have := hu a; have := hv b; positivity
  have he (x : X) :
      dot (p x (some (z x))) (fun a b => u a * v b) ≤
      dot (p x (some (z x))) (fun a b => U a * W b) + dot (p x none) err := by
    unfold dot
    simp_rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have hh := mul_le_mul_of_nonneg_left (cap (hu i) (hv j) ht) (h.pos x (some (z x)) i j)
    rw [mul_add] at hh
    exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_right (h.sub _ _ _ _) (pos i j)) _)
  have e1 : (𝔼 x, dot (p x none) err) ≤ g * (size D * size D / T) := by
    unfold dot
    simp_rw [expect_sum_comm, ← expect_mul]
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hg i j) (pos i j)) ?_
    simp_rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ hg0
    simp_rw [err, div_eq_mul_inv, ← sum_mul, sum_add_distrib, ← mul_sum, ← sum_mul]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ ht.le
    change energy u * (∑ j, v j) + (∑ i, u i) * energy v ≤ _
    have hv' := l1le v (by linarith [energy_nn u])
    have hu' := l1le u (by linarith [energy_nn v])
    linarith [congrArg (fun r => r * size D) eq, mul_le_mul_of_nonneg_left hv' (energy_nn u), mul_le_mul_of_nonneg_right hu' (energy_nn v)]
  have he' := avg_mono he
  rw [expect_add_distrib] at he'
  linarith [mul_le_mul_of_nonneg_left ((add_le_add eu ev).trans_eq eq) hl]

end Lax191628Proofs
