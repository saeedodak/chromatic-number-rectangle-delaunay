import Lax717073Proofs.Composition

open Finset Function
open scoped BigOperators
noncomputable section
namespace Lax717073Proofs
set_option linter.unusedSectionVars false

variable {D E X Z : Type} [Fintype D] [Fintype E] [Fintype X] [Nonempty X]
  [LinearOrder D] [LinearOrder E] {m q : ℕ} [NeZero q]


lemma shift_at {i j : Fin m} {s : Offset q} (e : hit i s j) (f : Fin m → ℝ) :
    readShift i s f = f j := by
  unfold readShift
  rw [sum_eq_single j, if_pos e]
  · intro l _ hl
    apply if_neg
    intro el
    unfold hit at e el
    exact hl (Fin.ext (by omega))
  · simp

lemma shift_miss {i : Fin m} {s : Offset q} (e : ¬∃ j, hit i s j) (f : Fin m → ℝ) :
    readShift i s f = 0 := by
  push Not at e
  simp [readShift,e]

lemma shift_bounds (i : Fin m) (s : Offset q) (f : Fin m → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ B) :
    0 ≤ readShift i s f ∧ readShift i s f ≤ B := by
  by_cases h : ∃ j, hit i s j
  · obtain ⟨j,e⟩ := h
    rw [shift_at e]; exact hf _
  · rw [shift_miss h]; exact ⟨le_rfl,hb⟩

lemma shift_energy (s : Offset q) (f : Fin m → ℝ) :
    ∑ i, (readShift i s f)^2 ≤ ∑ j, (f j)^2 := by
  have he (i : Fin m) : (readShift i s f)^2 = readShift i s (fun j => (f j)^2) := by
    by_cases h : ∃ j, hit i s j
    · obtain ⟨j,e⟩ := h
      rw [shift_at e, shift_at e]
    · rw [shift_miss h, shift_miss h]; norm_num
  simp_rw [he, readShift]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  by_cases h : ∃ i, hit i s j
  · obtain ⟨i,e⟩ := h
    rw [sum_eq_single i, if_pos e]
    · intro l _ hl
      apply if_neg
      intro el
      unfold hit at e el
      exact hl (Fin.ext (by omega))
    · simp
  · push Not at h
    simpa [h] using sq_nonneg (f j)

lemma shift_linear (i : Fin m) (s : Offset q) (a : ℝ) (f : Fin m → ℝ) :
    readShift i s (fun j => a * f j) = a * readShift i s f := by
  simp [readShift, mul_sum, mul_ite]

lemma grow_dot (p : Model D D X Z) (x : Data D X q) (z : Option Z)
    (f : Mat (Block D m) (Block D m)) :
    dot (grow p m q x z) f = dot (p x.1 z) (fun a b =>
      ∑ i, readShift i (x.2 b) (fun j => f (toLex (a,i)) (toLex (b,j)))) := by
  unfold dot
  rw [sum_lex]
  apply sum_congr rfl
  intro a _
  simp_rw [sum_lex, grow, ite_mul, zero_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro y _; apply sum_congr rfl; intro i _
  simp only [readShift, mul_sum, mul_ite, mul_zero]
  rfl

def LocalChange (p : Model D D X Z) (x y : Data D X q) (c : ℝ) : Prop :=
  ∀ z (f : D → D → Offset q → ℝ) (b : ℝ), 0 ≤ b → (∀ i j s, 0 ≤ f i j s ∧ f i j s ≤ b) →
    dot (p x.1 z) (fun i j => f i j (x.2 j)) -
    dot (p y.1 z) (fun i j => f i j (y.2 j)) ≤ c*b

lemma local_conc {p : Model D D X Z} {v b t : ℝ} (h : Valid p) (hc : Concentrated p v)
    (f : Data D X q → ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hf : ∀ x y c, 0 ≤ c → LocalChange p x y c → f x - f y ≤ c*b) :
    SG f t ((v+size D)*b^2) := by
  rw [add_mul]
  apply sg_pair
  · intro x
    apply sg_pi
    intro i y
    rw [← one_mul (b^2), show 1*b^2 = (1*b)^2 by ring]
    refine bounded (fun a d => hf _ _ 1 zero_le_one ?_) ht
    intro z g B hB hg
    dsimp only
    unfold dot
    rw [sum_comm, sum_comm (f := fun a j => p x z a j * g a j (update y i d j)),
      ← sum_sub_distrib, sum_eq_single i]
    · rw [one_mul]
      exact (sub_le_self _ (sum_nonneg fun j _ => mul_nonneg (h.pos _ _ _ _) (hg _ _ _).1)).trans
        (h.col _ _ _ hB fun j => (hg _ _ _).2)
    · intro j _ hj
      simp [hj]
    · simp
  · intro s
    exact hc (fun x => f (x,s)) b t hb ht fun x y c h0 e =>
      hf _ _ _ h0 fun z g B hB hg => e z (fun i j => g i j (s j)) B hB fun i j => hg _ _ _

lemma grow_conc {p : Model D D X Z} {v : ℝ} (h : Valid p) (hc : Concentrated p v) :
    Concentrated (grow p m q) ((v+size D)*m^2) := by
  intro f b t hb ht hf
  rw [mul_assoc, ← mul_pow]
  refine local_conc h hc f (by positivity) ht ?_
  intro x y c h0 e
  rw [← mul_assoc]
  apply hf _ _ _ (by positivity)
  intro z g B hB hg
  rw [grow_dot, grow_dot, mul_assoc]
  refine e z (fun a d s => ∑ i, readShift i s (fun j => g (toLex (a,i)) (toLex (d,j)))) _ (by positivity) ?_
  intro a d s
  have hh (i : Fin m) := shift_bounds i s (fun j => g (toLex (a,i)) (toLex (d,j))) hB
    (fun j => hg _ _)
  exact ⟨sum_nonneg fun i _ => (hh i).1, (sum_le_sum fun i _ => (hh i).2).trans_eq (by simp)⟩

lemma cross_dot (p : Model D E X Z) (x y : D → X) (z : Option ((D → Z) × (D → Z)))
    (f : Mat (D ×ₗ E) (D ×ₗ E)) :
    dot (cross p (x,y) z) f =
      ∑ i, dot (p (x i) (z.map fun h => h.1 i)) (fun k j =>
        ∑ l, p (y k) (z.map fun h => h.2 k) i l * f (toLex (i,j)) (toLex (k,l))) := by
  unfold dot
  rw [sum_lex]
  apply sum_congr rfl
  intro i _
  simp_rw [sum_lex, cross, mul_assoc, mul_sum]
  exact sum_comm

lemma cross_flip (p : Model D E X Z) (x y : D → X) (z : Option ((D → Z) × (D → Z)))
    (f : Mat (D ×ₗ E) (D ×ₗ E)) :
    dot (cross p (x,y) z) f = dot (cross p (y,x) (z.map Prod.swap)) (fun i j => f j i) := by
  unfold dot
  rw [sum_comm]
  cases z <;> simp [cross, mul_comm]

lemma cross_change {p : Model D E X Z} (h : Valid p) (x y : D → X) (i : D)
    {a b : X} {c : ℝ} (e : Change p a b c) :
    Change (cross p) (update x i a,y) (update x i b,y) c := by
  intro z f B hB hf
  rw [cross_dot, cross_dot, ← sum_sub_distrib, sum_eq_single i]
  · simp only [update_self]
    apply e _ _ _ hB
    intro k j
    exact ⟨sum_nonneg fun _ _ => mul_nonneg (h.pos _ _ _ _) (hf _ _).1,
      h.row _ _ _ hB fun _ => (hf _ _).2⟩
  · intro j _ hj
    simp [hj]
  · simp

lemma cross_conc {p : Model D E X Z} {v : ℝ} (h : Valid p) (hc : Concentrated p v) :
    Concentrated (cross p) (2 * size D * v) := by
  intro f b t hb ht hf
  rw [show 2*size D*v*b^2 = size D*(v*b^2) + size D*(v*b^2) by ring]
  apply sg_pair
  · intro y
    apply sg_pi
    intro i x
    refine hc _ b t hb ht fun a d c h0 e => hf _ _ _ h0 ?_
    intro z g B hB hg
    rw [cross_flip, cross_flip p y]
    exact cross_change h x y i e _ _ _ hB fun _ _ => hg _ _
  · intro y
    apply sg_pi
    intro i x
    exact hc _ b t hb ht fun a d c h0 e => hf _ _ _ h0 (cross_change h x y i e)

end Lax717073Proofs
