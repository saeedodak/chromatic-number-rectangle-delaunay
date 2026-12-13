import Lax191628Proofs.Noise

open Finset
open scoped BigOperators
noncomputable section
namespace Lax191628Proofs
set_option linter.unusedSectionVars false

variable {D E X Z : Type} [Fintype D] [Fintype E] [Fintype X] [Nonempty X]
  [LinearOrder D] [LinearOrder E] {m q : ℕ} [NeZero q]

/-- Absolute value of the signed offset s - q. -/
def loss (s : Offset q) := (s.val - q) + (q - s.val)

/-- A chain loses exactly the absolute value of its shift. -/
lemma count_hits (s : Offset q) :
    (∑ i : Fin m, readShift i s (fun _ => 1)) = ((m - loss s : ℕ) : ℝ) := by
  classical
  have he (i : Fin m) : readShift i s (fun _ => 1) = if ∃ j, hit i s j then (1:ℝ) else 0 := by
    split
    · next h => obtain ⟨j,e⟩ := h; exact shift_at e _
    · next h => exact shift_miss h _
  simp_rw [he, sum_boole]
  congr 1
  let f (i : Fin (m - loss s)) : Fin m := ⟨i.val + (s.val - q), by
    have := i.isLt; unfold loss at this; omega⟩
  have card : (univ : Finset (Fin (m - loss s))).card =
      (univ.filter fun i : Fin m => ∃ j, hit i s j).card := by
    refine card_bij (fun i _ => f i) ?_ ?_ ?_
    · intro i _
      have := i.isLt
      unfold loss at this
      refine mem_filter.mpr ⟨mem_univ _, ⟨m + s.val - (f i).val - 1 - q, ?_⟩, ?_⟩
      · simp only [f]; omega
      · simp only [hit, f]; omega
    · intro i _ j _ he
      have hh := congrArg Fin.val he
      simp only [f] at hh
      exact Fin.ext (by omega)
    · intro b hb
      obtain ⟨_,j,hj⟩ := mem_filter.mp hb
      unfold hit at hj
      refine ⟨⟨b.val-(s.val-q), by unfold loss; omega⟩,mem_univ _,Fin.ext ?_⟩
      simp only [f]
      omega
  simpa using card.symm

def kept (m q : ℕ) := 𝔼 s : Offset q, ((m - loss s : ℕ) : ℝ)

lemma kept_lower (hm : (m:ℝ) = 100*q) : (99/100:ℝ)*m ≤ kept m q := by
  unfold kept
  refine le_trans (Fintype.expect_const (ι := Offset q) _).symm.le (avg_mono ?_)
  intro s
  have hh : loss s ≤ q := by unfold loss; have := s.isLt; omega
  have h1 : (m : ℝ) ≤ ((m-loss s : ℕ) : ℝ) + q := by
    exact_mod_cast (show m ≤ m-loss s+q by omega)
  linarith

lemma grow_mass (p : Model D D X Z) :
    mass (grow p m q) = mass p * kept m q := by
  unfold mass
  rw [avg_prod, expect_mul]
  refine expect_congr rfl fun x _ => ?_
  simp_rw [grow_dot, count_hits, dot, expect_sum_comm, ← mul_expect, mul_one, sum_mul]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  rw [avg_pi b (fun s : Offset q => ((m - loss s : ℕ) : ℝ))]
  rfl

lemma cross_prob (p : Model D E X Z) (a b : D ×ₗ E) :
    (𝔼 x, cross p x none a b) = (𝔼 x, p x none b.1 a.2) * (𝔼 y, p y none a.1 b.2) := by
  rw [avg_prod]
  change (𝔼 x : D → X, 𝔼 y : D → X, p (x a.1) none b.1 a.2 * p (y b.1) none a.1 b.2) = _
  rw [← Fintype.expect_mul_expect, avg_pi a.1 (fun t => p t none b.1 a.2),
    avg_pi b.1 (fun t => p t none a.1 b.2)]

lemma cross_mass (p : Model D E X Z) :
    mass (cross p) = (mass p)^2 := by
  unfold mass dot
  simp_rw [mul_one, expect_sum_comm, cross_prob]
  rw [sq, sum_lex, sum_mul]
  simp_rw [sum_lex]
  apply sum_congr rfl
  intro i _
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_comm, sum_mul]
  simp_rw [mul_sum]
  rfl

lemma grow_flat {p : Model D D X Z} {g : ℝ} (h : Valid p) (hg : Flat p g) :
    Flat (grow p m q) (g/((2:ℝ)*q+1)) := by
  intro a b
  rw [avg_prod]
  refine le_trans ?_ (div_le_div_of_nonneg_right (hg a.1 b.1) (by positivity : 0 ≤ 2*(q:ℝ)+1))
  rw [div_eq_mul_inv, expect_mul]
  apply avg_mono
  intro x
  let f (s : Offset q) := if hit a.2 s b.2 then p x none a.1 b.1 else 0
  change (𝔼 t : D → Offset q, f (t b.1)) ≤ _
  rw [avg_pi b.1 f, ← div_eq_mul_inv, le_div_iff₀' (by positivity : (0:ℝ) < 2*q+1)]
  have eq := Fintype.card_mul_expect f
  simp only [Offset,Fintype.card_fin,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at eq
  rw [eq]
  by_cases he : ∃ s : Offset q, hit a.2 s b.2
  · obtain ⟨s,hs⟩ := he
    rw [sum_eq_single s]
    · simp [f,hs]
    · intro t _ ht
      apply if_neg
      intro hx
      unfold hit at hx hs
      exact ht (Fin.ext (by omega))
    · simp
  · push Not at he
    simpa [f,he] using h.pos x none a.1 b.1

lemma cross_flat {p : Model D E X Z} {g : ℝ} (h : Valid p) (hg : Flat p g) :
    Flat (cross p) (g^2) := by
  intro a b
  rw [cross_prob, sq]
  have hp (i j) : 0 ≤ 𝔼 x, p x none i j := expect_nonneg fun _ _ => h.pos _ _ _ _
  exact mul_le_mul (hg _ _) (hg _ _) (hp _ _) ((hp a.1 b.2).trans (hg _ _))

end Lax191628Proofs
