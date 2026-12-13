import Lax191628Proofs.Base

open Real Finset Lax191628.Geometry Lax191628
open scoped BigOperators
noncomputable section
namespace Lax191628Proofs

variable {D X Z : Type} [Fintype D] [LinearOrder D] [Nonempty D]
  [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z]

open Classical in
def points (a : Mat D D) : Finset (D × D) := univ.filter fun q => a q.1 q.2 ≠ 0

omit [LinearOrder D] [Nonempty D] in
@[simp] lemma mem_points {a : Mat D D} {q : D × D} : q ∈ points a ↔ a q.1 q.2 ≠ 0 := by
  classical
  simp [points]

omit [Nonempty D] [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z] in
lemma dot_card {p : Model D D X Z} (h : Valid p) (x : X) (z : Option Z) :
    dot (p x z) (fun _ _ => 1) = ((points (p x z)).card : ℝ) := by
  classical
  rw [points, card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  simp only
  rcases h.bit x z i j with e|e <;> simp [e]

lemma ratio_const : (82/100:ℝ) < (9801/10000) * exp (-(178/1000)) := by
  have hh := (abs_le.mp (Real.exp_bound (by norm_num : |(-(178/1000):ℝ)| ≤ 1) (by decide : 0 < 5))).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at hh
  linarith

omit [Nonempty X] in
lemma ratio {k : ℕ} {p : Model D D X Z} {V L g : ℝ} (h : Stage k p V L g) :
    ∃ x, ∀ z, ((points (p x (some z))).card : ℝ) <
        (points (p x none)).card * exp (-(178/1000) * (k:ℝ)) := by
  let f (x : X) (z : Z) := ((points (p x (some z))).card : ℝ)
  let b (x : X) := best (f x)
  have he := h.spectral b (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) (fun _ => zero_le_one)
  have ee : energy (fun _ : D => 1) = size D := by simp [energy,size]
  simp only [one_mul, dot_card h.valid, ee] at he
  have hh : (𝔼 x, f x (b x)) ≤ rateOp k * size D := by unfold f; linarith
  have strict : rateOp k < density k * exp (-(178/1000) * (k:ℝ)) := by
    unfold rateOp density
    rw [mul_comm (-(178/1000):ℝ), exp_nat_mul, mul_assoc (10000/9801:ℝ), ← mul_pow]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by norm_num)
      (pow_le_pow_left₀ (by norm_num) ratio_const.le _) (by positivity) (by positivity)
  have hl : (𝔼 x, f x (b x)) < mass p * exp (-(178/1000) * (k:ℝ)) := by
    refine hh.trans_lt ((mul_lt_mul_of_pos_right strict (size_pos _)).trans_le ?_)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h.dense (by positivity)
  unfold mass at hl
  simp_rw [dot_card h.valid, expect_mul] at hl
  by_contra! hbad
  apply hl.not_ge
  apply avg_mono
  intro x
  obtain ⟨z,hz⟩ := hbad x
  exact hz.trans (best_le (f x) z)

omit [Nonempty D] [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z] in
lemma independent_code {p : Model D D X Z} (h : Valid p) (x : X)
    (s : Finset (points (p x none)))
    (hs : Independent (fun i => i.val.1) (fun i => i.val.2) s) :
    ∃ z, s.card ≤ (points (p x (some z))).card := by
  let r (a b : D) := ∃ i ∈ s, i.val = (a,b)
  have sub : ∀ a b, r a b → p x none a b ≠ 0 := by
    rintro a b ⟨i,_,e⟩
    have := i.property
    rw [e] at this
    exact mem_points.mp this
  have free : Free (p x none) r := by
    rintro a b c d ⟨i,hi,ei⟩ ⟨j,hj,ej⟩ l m
    by_contra hn
    apply hs i hi j hj
    refine ⟨by simp [ei,ej,l], by simp [ei,ej,m], ?_⟩
    rintro ⟨u,h₁,h₂,h₃,h₄⟩
    dsimp only at h₁ h₂ h₃ h₄
    rw [ei] at h₁ h₃
    rw [ej] at h₂ h₄
    exact hn ⟨_,_,mem_points.mp u.property,h₁,h₂,h₃,h₄⟩
  obtain ⟨z,hz⟩ := h.code x r sub free
  refine ⟨z,card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn⟩
  intro i hi
  exact mem_points.mpr (by rw [hz _ _ ⟨i,hi,rfl⟩]; norm_num)

/--
---
conclusion: Lax191628.Scale.construction
---
Start with the two permutations on two points. Expand each point to a shifted
decreasing chain, then intersect independent families of rows and columns.
The code count controls the cost of choosing the opposite side adaptively.
An exponential moment estimate bounds the score after sampling. Taking
constant weights then gives an outcome with the required independence ratio.
-/
theorem construction (j : ℕ) : Scale.Witness j := by
  classical
  obtain ⟨D,X,Z,_,_,_,_,_,_,_,p,V,L,g,h,_,hd⟩ := stages j
  obtain ⟨x,hx⟩ := ratio h
  let P := points (p x none)
  have part := h.valid.geom x
  have left : Function.Injective (fun i : P => i.val.1) := by
    intro i j e
    have hi := mem_points.mp i.property
    have hj := mem_points.mp j.property
    change i.val.1 = j.val.1 at e
    rw [e] at hi
    exact Subtype.ext (Prod.ext e (part.2.1 _ _ _ hi hj))
  have right : Function.Injective (fun i : P => i.val.2) := by
    intro i j e
    have hi := mem_points.mp i.property
    have hj := mem_points.mp j.property
    change i.val.2 = j.val.2 at e
    rw [e] at hi
    exact Subtype.ext (Prod.ext (part.2.2 _ _ _ hi hj) e)
  refine ⟨P,D,inferInstance,inferInstance,_,_,left,right,?_,?_,?_⟩
  · rw [Fintype.card_coe]
    obtain ⟨z⟩ := ‹Nonempty Z›
    by_contra! h0
    have he : (points (p x none)).card = 0 := Nat.eq_zero_of_le_zero h0
    have hh := hx z
    rw [he,Nat.cast_zero,zero_mul] at hh
    exact (Nat.cast_nonneg _).not_gt hh
  · exact (Nat.cast_le.mpr (Fintype.card_le_of_injective _ left)).trans
      ((log_le_iff_le_exp (size_pos D)).mp hd.le)
  · intro s hs
    obtain ⟨z,hz⟩ := independent_code h.valid x s hs
    rw [Fintype.card_coe]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le.mpr hz).trans (hx z).le

/--
---
conclusion: Lax191628.LowerBound.lowerBound
---
Choose a dyadic scale using the size estimate. Take ordered copies, retain
exactly $n$ points, and rank their coordinates. Every colour class avoids
increasing covers since each cover is isolated by its closed bounding box.
-/
theorem lowerBound : LowerBound.Holds := reduction Scale.construction

end Lax191628Proofs
