import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

open Finset Real Function
open scoped BigOperators
noncomputable section
namespace Lax717073Proofs

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

lemma avg_prod (f : A × B → ℝ) :
    (𝔼 x, f x) = 𝔼 a, 𝔼 b, f (a,b) := by
  rw [← univ_product_univ, expect_product]

lemma avg_mono {f g : A → ℝ} (h : ∀ i, f i ≤ g i) : (𝔼 i, f i) ≤ 𝔼 i, g i :=
  expect_le_expect fun i _ => h i

lemma avg_le [Nonempty A] {f : A → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : (𝔼 i, f i) ≤ a :=
  expect_le univ_nonempty fun i _ => h i

variable [Nonempty A] [Nonempty B]

lemma avg_update [DecidableEq I] (i : I) (f : (I → A) → ℝ) :
    (𝔼 x, 𝔼 a, f (update x i a)) = 𝔼 x, f x := by
  let sw (p : (I → A) × A) := (update p.1 i p.2, p.1 i)
  have inv : Involutive sw := by intro p; simp [sw]
  have h := Fintype.expect_equiv (inv.toPerm)
    (fun p => f (sw p).1) (fun p => f p.1) (fun _ => rfl)
  simpa only [avg_prod, Fintype.expect_const] using h

lemma avg_pi [DecidableEq I] (i : I) (f : A → ℝ) :
    (𝔼 x : I → A, f (x i)) = 𝔼 a, f a := by
  rw [← avg_update i (fun x => f (x i))]
  simp

lemma exp_avg (f : A → ℝ) : exp (𝔼 x, f x) ≤ 𝔼 x, exp (f x) := by
  let a := 𝔼 x, f x
  have h := avg_mono (fun x => mul_le_mul_of_nonneg_right (add_one_le_exp (f x - a)) (exp_pos a).le)
  simp_rw [← exp_add, sub_add_cancel] at h
  rw [← expect_mul, expect_add_distrib, expect_sub_distrib,
    Fintype.expect_const, Fintype.expect_const] at h
  simpa [a] using h

/-- Exponential moment bound at scale t. -/
def SG (f : A → ℝ) (t v : ℝ) : Prop :=
  (𝔼 x, exp (t * (f x - 𝔼 a, f a))) ≤ exp (t ^ 2 * v)

lemma bounded {f : A → ℝ} {c : ℝ} (h : ∀ x y, f x - f y ≤ c)
    {t : ℝ} (ht : 0 ≤ t) : SG f t (c^2) := by
  let g (x : A) := t * (f x - 𝔼 a, f a)
  have hg (x : A) : |g x| ≤ t * c := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hh := avg_le (fun a => h a x)
      rw [expect_sub_distrib, Fintype.expect_const] at hh
      unfold g
      nlinarith
    · have hh := avg_le (fun a => h x a)
      rw [expect_sub_distrib, Fintype.expect_const] at hh
      exact mul_le_mul_of_nonneg_left hh ht
  change (𝔼 x, exp (g x)) ≤ _
  by_cases hh : t*c ≤ 1
  · have h' (x : A) : exp (g x) ≤ g x + 1 + (t*c)^2 := by
      have ha := (abs_le.mp (abs_exp_sub_one_sub_id_le ((hg x).trans hh))).2
      nlinarith [sq_le_sq' (abs_le.mp (hg x)).1 (abs_le.mp (hg x)).2]
    have hz : (𝔼 x, g x) = 0 := by
      unfold g
      rw [← mul_expect, expect_sub_distrib, Fintype.expect_const, sub_self, mul_zero]
    apply (avg_mono h').trans
    rw [expect_add_distrib, expect_add_distrib, hz, Fintype.expect_const, Fintype.expect_const]
    nlinarith [add_one_le_exp (t^2*c^2)]
  · refine avg_le fun x => exp_le_exp.mpr ?_
    have := (abs_le.mp (hg x)).2
    nlinarith [show 1 < t*c by linarith]

omit [Nonempty A] in
lemma sg_avg {t v : ℝ} (f : B → A → ℝ) (h : ∀ b, SG (f b) t v) :
    SG (fun a => 𝔼 b, f b a) t v := by
  unfold SG
  rw [expect_comm (f := fun a b => f b a)]
  refine le_trans ?_ (avg_le h)
  unfold SG at h
  change _ ≤ 𝔼 b, 𝔼 a, exp (t * (f b a - 𝔼 x, f b x))
  rw [expect_comm (f := fun b a => exp (t * (f b a - 𝔼 x, f b x)))]
  apply avg_mono
  intro a
  rw [← expect_sub_distrib, mul_expect]
  apply exp_avg

omit [Nonempty A] in
lemma sg_pair {f : A × B → ℝ} {t v w : ℝ}
    (h : ∀ a, SG (fun b => f (a,b)) t w) (g : ∀ b, SG (fun a => f (a,b)) t v) :
    SG f t (v+w) := by
  have hh := sg_avg _ g
  unfold SG at hh ⊢
  rw [avg_prod, avg_prod f, mul_add, exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (exp_pos _).le)
  rw [expect_mul]
  apply avg_mono
  intro a
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h a) (exp_pos _).le)
  rw [mul_expect]
  apply avg_mono
  intro b
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

/-- Tensorization over independent uniform coordinates, by deleting one coordinate at a time. -/
lemma sg_pi [DecidableEq I] {t v : ℝ} (f : (I → A) → ℝ)
    (step : ∀ i x, SG (fun a => f (update x i a)) t v) :
    SG f t (Fintype.card I * v) := by
  suffices hh : ∀ (u : Finset I) (g : (I → A) → ℝ),
      (∀ x y, (∀ i ∈ u, x i = y i) → g x = g y) →
      (∀ i ∈ u, ∀ x, SG (fun a => g (update x i a)) t v) →
      SG g t (u.card * v) from by
    simpa using hh univ f (fun x y h => congrArg f (funext fun i => h i (mem_univ i)))
      (fun i _ => step i)
  intro u
  induction u using Finset.induction_on with
  | empty =>
    intro g h _
    apply avg_le
    intro x
    have e : (𝔼 y, g y) = g x := (expect_congr rfl fun y _ => h y x (by simp)).trans
      (Fintype.expect_const _)
    simp [e]
  | @insert i u hi ih =>
    intro g dep ok
    let m (x : I → A) := 𝔼 a, g (update x i a)
    have md (x y : I → A) (he : ∀ j ∈ u, x j = y j) : m x = m y := by
      refine expect_congr rfl fun a _ => dep _ _ ?_
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp
      · have hji : j ≠ i := by rintro rfl; contradiction
        simp [hji, he j hj]
    have mo (j : I) (hj : j ∈ u) (x : I → A) :
        SG (fun a => m (update x j a)) t v := by
      have hji : j ≠ i := by rintro rfl; contradiction
      have hb (b : A) := ok j (mem_insert_of_mem hj) (update x i b)
      unfold m
      simp_rw [update_comm hji]
      exact sg_avg _ hb
    have ii := ih m md mo
    unfold SG at ii ⊢
    have em : (𝔼 x, m x) = 𝔼 x, g x := avg_update i g
    rw [← em, ← avg_update i, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, mul_add, exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ii (exp_pos _).le)
    rw [expect_mul]
    refine avg_mono fun x => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ok i (mem_insert_self _ _) x) (exp_pos _).le)
    rw [mul_expect]
    apply avg_mono
    intro a
    rw [← exp_add]
    apply le_of_eq
    congr 1
    change t * (g _ - _) = _ + t * (g _ - m x)
    ring


/-- The selected index may depend on the entire outcome. -/
lemma max_bound {t v e : ℝ} (f : A → I → ℝ) (sel : A → I)
    (ht : 0 < t) (h : ∀ i, SG (fun a => f a i) t v)
    (hc : (Fintype.card I : ℝ) ≤ exp (t * e - t^2*v)) :
    (𝔼 a, f a (sel a)) ≤ (𝔼 a, 𝔼 b, f b (sel a)) + e := by
  let g (a : A) (i : I) := t * (f a i - 𝔼 b, f b i)
  have he : exp (𝔼 a, g a (sel a)) ≤ exp (t*e) := by
    refine (exp_avg _).trans ?_
    have h1 (a : A) := single_le_sum (f := fun i => exp (g a i))
      (fun i _ => (exp_pos _).le) (mem_univ (sel a))
    refine (avg_mono h1).trans ?_
    rw [expect_sum_comm]
    have h2 : (∑ i, 𝔼 a, exp (g a i)) ≤ ∑ _i : I, exp (t^2*v) := sum_le_sum fun i _ => h i
    refine h2.trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans_eq
      (by rw [← exp_add, sub_add_cancel])
  unfold g at he
  rw [exp_le_exp, ← mul_expect, expect_sub_distrib] at he
  linarith [le_of_mul_le_mul_left he ht]

/-- A mean of h independent observations has mean absolute error at most 2B/√h. -/
lemma sample [DecidableEq I] [Nonempty I] (f : A → ℝ) {b q : ℝ} (hb : 0 < b) (hq : 0 < q)
    (hn : (Fintype.card I : ℝ) = q^2) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ b) :
    (𝔼 x : I → A, |(𝔼 i, f (x i)) - 𝔼 a, f a|) ≤ 2*b/q := by
  let g (x : I → A) := 𝔼 i, f (x i)
  have eg : (𝔼 x, g x) = 𝔼 a, f a := by
    unfold g
    rw [expect_comm]
    simp_rw [avg_pi _ f]
    exact Fintype.expect_const _
  have diff (i : I) (x : I → A) (a c : A) :
      g (update x i a) - g (update x i c) ≤ b / q^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm, ← hn, ← expect_sub_distrib, Fintype.card_mul_expect]
    rw [sum_eq_single i]
    · simp
      linarith [(hf a).2, (hf c).1]
    · intro j _ hj
      simp [hj]
    · simp
  let F (x : I → A) (s : Bool) := if s then g x else -g x
  let sel (x : I → A) := decide ((𝔼 a, f a) ≤ g x)
  have step (s : Bool) : SG (fun x => F x s) (q/b) (Fintype.card I * (b/q^2)^2) := by
    refine sg_pi _ fun i x => bounded (fun a c => ?_) (by positivity)
    cases s
    · simpa [F] using (show -g (update x i a) - -g (update x i c) ≤ b/q^2 by
        linarith [diff i x c a])
    · exact diff i x a c
  have hh := max_bound F sel (e := 2*b/q) (by positivity) step (by
    rw [hn]
    have he : q/b*(2*b/q) - (q/b)^2 * (q^2*(b/q^2)^2) = 1 := by field_simp; ring
    rw [he, Fintype.card_bool]
    norm_num
    linarith [add_one_le_exp 1])
  have eq (x : I → A) : |g x - 𝔼 a, f a| = F x (sel x) - 𝔼 y, F y (sel x) := by
    by_cases h : (𝔼 a, f a) ≤ g x
    · simp [sel, F, h, eg, abs_of_nonneg (sub_nonneg.mpr h)]
    · simp [sel, F, h, expect_neg_distrib, eg, abs_of_neg (sub_neg.mpr (not_le.mp h))]
      ring
  change (𝔼 x, |g x - 𝔼 a, f a|) ≤ _
  simp_rw [eq]
  rw [expect_sub_distrib]
  linarith

end Lax717073Proofs
