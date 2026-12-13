import Lax191628Proofs.Padding
import Mathlib.Tactic.FieldSimp

namespace Lax191628Proofs
open Lax191628.Scale
open Real Lax191628 Lax191628.Geometry

lemma side_lower {j : ℕ} (hj : 1 ≤ j) : (2:ℝ)^j ≤ logSide j := by
  have h2 := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at h2
  have h₂ : (1:ℝ)/2 ≤ log 2 := by linarith
  have h₃ : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h₄ : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  unfold logSide
  linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (2:ℝ)^j + 512 * 2^j * j by positivity),
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (2:ℝ)^j by positivity),
    mul_nonneg (sub_nonneg.mpr h₄) (log_pos (show (1:ℝ) < 100 by norm_num)).le]

lemma side_upper {j : ℕ} (hj : 2 ≤ j) : logSide j ≤ 520 * (2:ℝ)^j * j * log 2 := by
  have h1 := log_le_log (by norm_num : (0:ℝ) < 100) (by norm_num : (100:ℝ) ≤ 2^7)
  rw [log_pow] at h1
  norm_num at h1
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  have h₃ : (2:ℝ) ≤ j := by exact_mod_cast hj
  have h₄ : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  unfold logSide
  linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr h₄),
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (2:ℝ)^j * log 2 by positivity),
    mul_pos (show 0 < (2:ℝ)^j by positivity) h₂]


lemma bracket {x : ℝ} (hx : logSide 5 ≤ x) :
    ∃ j : ℕ, 5 ≤ j ∧ logSide j ≤ x ∧ x < logSide (j+1) := by
  classical
  have he : ∃ j : ℕ, 5 ≤ j ∧ x < logSide j := by
    obtain ⟨m, hm⟩ := exists_nat_gt x
    refine ⟨m + 5, by omega, ?_⟩
    apply hm.trans_le
    refine le_trans ?_ (side_lower (by omega))
    exact_mod_cast (show m ≤ 2^(m+5) by have h := Nat.lt_two_pow_self (n := m+5); omega)
  have hs := Nat.find_spec he
  have h5 : 5 < Nat.find he := lt_of_le_of_ne hs.1 (by
    intro e
    exact (not_lt.mpr hx) (e.symm ▸ hs.2))
  refine ⟨Nat.find he - 1, by omega, le_of_not_gt fun h =>
    Nat.find_min he (by omega : Nat.find he - 1 < Nat.find he) ⟨by omega, h⟩, ?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  exact hs.2

lemma rate {x : ℝ} {j : ℕ} (hj : 5 ≤ j) (hl : logSide j ≤ x) (hu : x < logSide (j+1)) :
    2 * exp (-(178 / 1000) * (2 : ℝ)^j) ≤ exp (-(1 / 100000 * x / log x)) := by
  have hj' : (5 : ℝ) ≤ j := by exact_mod_cast hj
  have hk : (32 : ℝ) ≤ 2 ^ j := by
    calc
      _ = (2 : ℝ) ^ 5 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hj
  have hx : (2 : ℝ) ^ j ≤ x := (side_lower (by omega)).trans hl
  have hlog : (j : ℝ) / 2 ≤ log x := by
    have h2 := log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at h2
    have h := log_le_log (by positivity) hx
    rw [log_pow] at h
    nlinarith
  have hlog' : 0 < log x := by linarith
  have hx' : 1 / 100000 * x / log x ≤ (2 : ℝ)^j / 20 := by
    apply (div_le_iff₀ hlog').mpr
    have hb : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    replace hu := hu.trans_le ((side_upper (by omega)).trans
      ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (mul_one _)))
    rw [pow_succ, Nat.cast_add, Nat.cast_one] at hu
    nlinarith [mul_le_mul_of_nonneg_right hlog (show (0 : ℝ) ≤ 2^j by positivity)]
  rw [← log_le_iff_le_exp (by positivity), log_mul (by norm_num) (exp_pos _).ne', log_exp]
  linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

theorem reduction (construction : ∀ j, Scale.Witness j) : LowerBound.Holds := by
  obtain ⟨m,hm⟩ := exists_nat_gt (exp (logSide 5))
  refine ⟨1/100000, by norm_num, m, fun n hn => ?_⟩
  have hm' := hm.trans_le (show (m : ℝ) ≤ n by exact_mod_cast hn)
  have np := (exp_pos _).trans hm'
  obtain ⟨j,hj,hl,hu⟩ := bracket ((le_log_iff_exp_le np).mpr hm'.le)
  obtain ⟨V,D,_,_,x,y,hx,hy,hp,hs,h⟩ := construction j
  have hle : Fintype.card V ≤ n := by exact_mod_cast hs.trans ((le_log_iff_exp_le np).mp hl)
  obtain ⟨π,hπ⟩ := pad x y hx hy hp hle (by positivity) h
  have hi : ∀ s, Independent id π s →
      (s.card : ℝ) ≤ n * exp (-(1 / 100000 * log n / log (log n))) := by
    intro s h'
    refine (hπ s h').trans ?_
    rw [mul_comm 2 (n : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (rate hj hl hu) (by positivity)
  exact ⟨π, hi, colors (hp.trans_le hle) hi⟩

end Lax191628Proofs
