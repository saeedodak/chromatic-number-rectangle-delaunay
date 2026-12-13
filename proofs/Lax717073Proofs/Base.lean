import Lax717073Proofs.Rule

open Real Finset
open scoped BigOperators
noncomputable section
namespace Lax717073Proofs
open Lax717073.Scale

def coin : Model Bool Bool Bool Bool := fun x z i j =>
  if x then (if i = j then 0 else 1)
  else if i = j ∧ (z = none ∨ z = some i) then 1 else 0

lemma coin_valid : Valid coin := by
  constructor
  · intro x
    cases x <;> simp [Partial, Bool.forall_bool,coin]
  · intro x z i j
    unfold coin
    split_ifs <;> simp
  · intro x z i j
    cases x <;> cases i <;> cases j <;> simp [coin] <;> split <;> simp
  · intro x s hs fr
    cases x
    · have h : ¬(s false false ∧ s true true) := by
        rintro ⟨a,b⟩
        obtain ⟨i,j,_,hi,hj,_⟩ := fr _ _ _ _ a b (by decide) (by decide)
        cases i <;> simp_all
      by_cases a : s false false
      · refine ⟨false, ?_⟩
        intro i j hij
        have := hs i j hij
        cases i <;> cases j <;> simp_all [coin]
      · refine ⟨true, ?_⟩
        intro i j hij
        have := hs i j hij
        cases i <;> cases j <;> simp_all [coin]
    · refine ⟨true, ?_⟩
      intro i j hij
      have := hs i j hij
      cases i <;> cases j <;> simp_all [coin]

lemma coin_bound (a b c d : ℝ) :
    a*b + a*d + c*b ≤ rateOp 1 * ((a^2+c^2)+(b^2+d^2)) := by
  norm_num [rateOp]
  linarith [sq_nonneg (a-b), sq_nonneg (50*a-81*d), sq_nonneg (50*b-81*c),
    sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

lemma coin_op : Op coin (rateOp 1) := by
  intro z u v _ _
  rw [expect_eq_sum_div_card,card_univ]
  simp only [dot, energy, Fintype.sum_bool, coin, Fintype.card_bool]
  cases hz : z false <;> norm_num [show (some false : Option Bool) ≠ none by decide, show (some true : Option Bool) ≠ none by decide]
  · linarith [coin_bound (u false) (v false) (u true) (v true)]
  · linarith [coin_bound (u true) (v true) (u false) (v false)]

lemma coin_tail : Concentrated coin 4 := by
  intro f b t hb ht hf
  rw [show 4*b^2 = (2*b)^2 by ring]
  refine bounded (fun x y => hf x y 2 (by norm_num) ?_) ht
  intro z g B hB hg
  have pos : 0 ≤ dot (coin y z) g :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (coin_valid.pos _ _ _ _) (hg _ _).1
  apply (sub_le_self _ pos).trans
  exact (sum_le_sum fun i _ => coin_valid.row x z i hB (f := g i) fun j => (hg i j).2).trans_eq
    (by simp)

lemma coin_stage : Stage 1 coin 4 1 (1/2) := by
  refine ⟨coin_valid, ?_, coin_tail, coin_op, ?_, ⟨1,by norm_num,by simp⟩,
    ⟨2,by norm_num,by norm_num [size],by norm_num [size]⟩, by norm_num [gamma,size],
    by norm_num,by norm_num,by norm_num⟩
  · intro a b
    cases a <;> cases b <;> norm_num [expect_eq_sum_div_card, Fintype.sum_bool, coin]
  · norm_num [density, size, mass, dot, expect_eq_sum_div_card, Fintype.sum_bool, coin]

lemma coin_sym : SymLaw coin := by
  refine ⟨Equiv.refl _, Equiv.refl _, ?_⟩
  intro x z a b
  cases a <;> cases b <;> cases x <;> cases z <;> rfl

lemma stages (j : ℕ) :
    ∃ (D X Z : Type) (_ : Fintype D) (_ : LinearOrder D) (_ : Nonempty D)
      (_ : Fintype X) (_ : Nonempty X) (_ : Fintype Z) (_ : Nonempty Z)
      (p : Model D D X Z) (V L g : ℝ), Stage (2^j) p V L g ∧ SymLaw p ∧ log (size D) = logSide j := by
  classical
  induction j with
  | zero =>
    refine ⟨Bool,Bool,Bool,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,coin,4,1,1/2,coin_stage,coin_sym,?_⟩
    norm_num [size,logSide]
  | succ j ih =>
    obtain ⟨D,X,Z,_,_,_,_,_,_,_,p,V,L,g,h,hy,hs⟩ := ih
    let q := width (2^j)
    let m := 100*q
    have q0 : 0 < q := by unfold q width; positivity
    have m0 : 0 < m := by unfold m; positivity
    let : NeZero q := ⟨q0.ne'⟩
    let : NeZero m := ⟨m0.ne'⟩
    have hm : (m : ℝ) = 100*q := by unfold m; push_cast; rfl
    have hq : (q : ℝ) = scale (2^j) ^ 512 := by simp [q,width,scale]
    obtain ⟨s,sy⟩ := paper_step (one_le_pow₀ (by decide) : 1 ≤ 2^j) h hy hm hq
    rw [pow_succ, mul_two]
    refine ⟨Axis D m, Joint D X m q, JointCodes D Z m, inferInstance,inferInstance,
      inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,_,_,_,_,s,sy,?_⟩
    rw [axis_eq,hm,hq]
    exact growth (size_pos _) hs

end Lax717073Proofs
