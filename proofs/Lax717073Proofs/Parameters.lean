import Lax717073Proofs.Truncation
import Lax717073Proofs.Asymptotic

open Real
noncomputable section
namespace Lax717073Proofs
open Lax717073.Scale

def scale (k : ℕ) := (2 : ℝ)^k
def density (k : ℕ) := (10000/9801 : ℝ) * (9801/10000)^k
def rateOp (k : ℕ) := (81/82 : ℝ) * (82/100)^k
def width (k : ℕ) := (2^k : ℕ)^512
def samples (k : ℕ) := (2^k : ℕ)^120

lemma scale_ge {k : ℕ} (hk : 1 ≤ k) : 2 ≤ scale k :=
  (show (2 : ℝ) = 2^1 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) hk)

lemma op_slack {k : ℕ} (hk : 1 ≤ k) :
    rateOp k ^ 2 + 1 / (scale k)^16 ≤ rateOp (k+k) := by
  have hs := scale_ge hk
  have hp : 0 < scale k := by linarith
  have hh : (1:ℝ) ≤ scale k * (82/100)^k := by
    unfold scale
    rw [← mul_pow]
    exact one_le_pow₀ (by norm_num)
  have he : (2:ℝ)^14 ≤ scale k^14 := pow_le_pow_left₀ (by norm_num) hs _
  have hx : (2:ℝ)^14 ≤ (scale k*(82/100)^k)^2 * scale k^14 :=
    he.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hh))
  unfold rateOp
  rw [pow_add, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith

lemma entropy_cost {s d v L m : ℝ} (hs : 2 ≤ s) (hd : 0 < d) (hl : 0 < L)
    (hprod : L*(v+d) ≤ 2*s^6*d^2) (hm : m = 100*s^512) :
    ∃ t : ℝ, 0 < t ∧ (s^120)^2 * (d*L) ≤
      t * (d*m*d/s^24) - t^2 * (d*m*((v+d)*((s^48)^2)^2)) := by
  have sp : 0 < s := by linarith
  have mp : 0 < m := hm.symm ▸ (by positivity : 0 < 100*s^512)
  let a := (s^120)^2 * (d*L)
  let e := d*m*d/s^24
  let W := d*m*((v+d)*((s^48)^2)^2)
  have ap : 0 < a := by unfold a; positivity
  have ep : 0 < e := by unfold e; positivity
  have hh : 4 * a * W ≤ e^2 := by
    have hc : 4*s^480*(L*(v+d)) ≤ d^2*m := by
      refine (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 4*s^480)).trans ?_
      rw [hm, show 4*s^480*(2*s^6*d^2) = 8*s^486*d^2 by ring]
      have h := pow_le_pow_right₀ (by linarith : 1 ≤ s) (by decide : 486 ≤ 512)
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg d), show 0 ≤ s^512*d^2 by positivity]
    unfold e W a
    rw [div_pow, le_div_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_right hc (show 0 ≤ d^2*m by positivity) using 1 <;> ring
  refine ⟨2*a/e, by positivity, ?_⟩
  change a ≤ 2*a/e * e - (2*a/e)^2*W
  rw [div_mul_cancel₀ _ ep.ne', div_pow, div_mul_eq_mul_div, le_sub_comm,
    div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hh ap.le]

lemma count_cost {H D Z : Type} [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
    [Fintype Z] {L A : ℝ} (hz : size Z ≤ exp L) (ha : size H * (size D * L) ≤ A) :
    (Fintype.card (H → D → Z) : ℝ) ≤ exp A := by
  rw [Fintype.card_fun, Fintype.card_fun, Nat.cast_pow, Nat.cast_pow]
  apply le_trans _ (exp_le_exp.mpr ha)
  unfold size at *
  rw [exp_nat_mul, exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hz _) _

lemma op_cost {k : ℕ} {d m n g : ℝ} (hk : 1 ≤ k) (hd : 0 < d) (hm : 0 < m)
    (hn : 0 < n) (hn' : (d*m)^2 ≤ n) (hg : g*n ≤ (scale k)^24) :
    rateOp k ^ 2 * n +
      4 * (m * (d*m*d*(2*(scale k^48)^2/scale k^120) + d*m*d/scale k^24)) +
      2 * (g*(n*n/scale k^48)) ≤ rateOp (k+k) * n := by
  have hp := scale_ge hk
  have hs : 0 < scale k := by linarith
  have hh : g*(n*n/scale k^48) ≤ n/scale k^24 := by
    field_simp
    nlinarith
  have eq : m * (d*m*d*(2*(scale k^48)^2/scale k^120) + d*m*d/scale k^24) =
      3 * ((d*m)^2 / scale k^24) := by field_simp; ring
  rw [eq]
  have small : 14 / (scale k)^24 ≤ 1 / (scale k)^16 := by
    have h8 : 2^8 ≤ scale k^8 := pow_le_pow_left₀ (by norm_num) hp 8
    field_simp
    linarith
  have he := (add_le_add_right small (rateOp k ^ 2)).trans (op_slack hk)
  have h := mul_le_mul_of_nonneg_right he hn.le
  rw [add_mul, div_mul_eq_mul_div, mul_div_assoc] at h
  linarith [div_le_div_of_nonneg_right hn' (show 0 ≤ scale k^24 by positivity)]

/-- Exact side length at k = 2^j leaves, in natural logarithms. -/
lemma growth {j : ℕ} {d : ℝ} (hd : 0 < d) (h : log d = logSide j) :
    log ((d * (100 * scale (2^j)^512))^2) = logSide (j+1) := by
  unfold scale
  rw [log_pow, log_mul hd.ne' (by positivity), h, log_mul (by norm_num) (by positivity),
    log_pow, log_pow]
  unfold logSide
  push_cast
  rw [pow_succ]
  ring

end Lax717073Proofs
