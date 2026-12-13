import Lax191628Proofs.Probability

open Finset Real
open scoped BigOperators
noncomputable section
namespace Lax191628Proofs

variable {X Z I A T H : Type} [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z]
  [Fintype I] [Fintype A] [Nonempty A] [Fintype T]
  [Fintype H] [Nonempty H] [DecidableEq H]

def best (f : Z → ℝ) : Z := (exists_max_image univ f univ_nonempty).choose
lemma best_le (f : Z → ℝ) (z : Z) : f z ≤ f (best f) :=
  (exists_max_image univ f univ_nonempty).choose_spec.2 z (mem_univ _)

/-- Sample one table entry per block on the opposing side. The responding side
may optimize after seeing all samples. Only the sampled table enters the entropy cost. -/
theorem replace_empirical {b q n t v e : ℝ} (hb : 0 < b) (hq : 0 < q)
    (hn : (Fintype.card H : ℝ) = q^2) (ht : 0 < t)
    (hc : (Fintype.card (H → T) : ℝ) ≤ exp (t * e - t^2*v))
    (w : X → Z → I → ℝ) (u : X → I → ℝ)
    (hw : ∀ x z i, 0 ≤ w x z i ∧ w x z i ≤ u x i)
    (hu : ∀ x, ∑ i, u x i ≤ n)
    (c : X → I → A → T → ℝ) (hcb : ∀ x i a r, 0 ≤ c x i a r ∧ c x i a r ≤ b)
    (sg : ∀ (s : H → A) (r : H → T) (z : X → Z),
      (∀ x z', ∑ i, w x z' i * (𝔼 l, c x i (s l) (r l)) ≤
        ∑ i, w x (z x) i * (𝔼 l, c x i (s l) (r l))) →
      SG (fun x => ∑ i, w x (z x) i * (𝔼 l, c x i (s l) (r l))) t v)
    {P : Type} (table : P → A → T) (p : X → P) (z : X → Z)
    {d : ℝ} (pop : ∀ (r : P) (y : X → Z),
      (𝔼 x, ∑ i, w x (y x) i * (𝔼 a, c x i a (table r a))) ≤ d) :
    (𝔼 x, ∑ i, w x (z x) i * (𝔼 a, c x i a (table (p x) a))) ≤ d + n*(2*b/q) + e := by
  let g (x : X) (i : I) (r : P) (a : A) := c x i a (table r a)
  let val (x : X) (r : P) (y : Z) := ∑ i, w x y i * (𝔼 a, g x i r a)
  let app (s : H → A) (x : X) (r : H → T) (y : Z) :=
    ∑ i, w x y i * (𝔼 l, c x i (s l) (r l))
  let F (s : H → A) (x : X) (r : H → T) := app s x r (best (app s x r))
  let tab (s : H → A) (r : P) (l : H) := table r (s l)
  have lower (x : X) : val x (p x) (z x) ≤ 𝔼 s, F s x (tab s (p x)) := by
    refine le_trans ?_ (avg_mono fun s => best_le (app s x (tab s (p x))) (z x))
    unfold app val
    rw [expect_sum_comm]
    refine sum_le_sum fun i _ => ?_
    change _ ≤ 𝔼 s : H → A, w x (z x) i * (𝔼 l, g x i (p x) (s l))
    rw [← mul_expect, expect_comm]
    simp_rw [avg_pi _ (g x i (p x)), Fintype.expect_const]
    exact le_rfl
  have upper (r : P) (x : X) :
      (𝔼 s, F s x (tab s r)) ≤ val x r (best (val x r)) + n * (2*b/q) := by
    let err (s : H → A) (i : I) := |(𝔼 l, g x i r (s l)) - 𝔼 a, g x i r a|
    have pos (i : I) : 0 ≤ u x i := (hw x (z x) i).1.trans (hw x (z x) i).2
    have bd (s : H → A) : F s x (tab s r) ≤ val x r (best (val x r)) + ∑ i, u x i * err s i := by
      let y := best (app s x (tab s r))
      refine le_trans ?_ (add_le_add_left (best_le (val x r) y) _)
      unfold val
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i _
      change w x y i * (𝔼 l, g x i r (s l)) ≤ _
      rw [← sub_le_iff_le_add', ← mul_sub]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (hw x y i).1).trans
        (mul_le_mul_of_nonneg_right (hw x y i).2 (abs_nonneg _))
    apply (avg_mono bd).trans
    rw [expect_add_distrib, Fintype.expect_const, expect_sum_comm]
    apply add_le_add_right
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hu x) (by positivity : 0 ≤ 2*b/q))
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_expect]
    exact mul_le_mul_of_nonneg_left (sample (g x i r) hb hq hn (fun a => hcb _ _ _ _)) (pos i)
  apply (avg_mono lower).trans
  rw [expect_comm]
  refine le_trans (avg_mono fun s => max_bound (F s) (fun x => tab s (p x)) ht
    (fun r => sg s r (fun x => best (app s x r)) fun x y => best_le (app s x r) y) hc) ?_
  rw [expect_add_distrib, Fintype.expect_const, expect_comm]
  apply add_le_add_left
  apply avg_le
  intro x
  rw [expect_comm]
  apply (avg_mono (upper (p x))).trans
  rw [expect_add_distrib, Fintype.expect_const]
  exact add_le_add_left (pop (p x) fun y => best (val y (p x))) _

end Lax191628Proofs
