import Lax717073Proofs.Noise

open Finset Function
open scoped BigOperators
noncomputable section
namespace Lax717073Proofs
set_option linter.unusedSectionVars false

variable {D E X Z : Type} [Fintype D] [Fintype E] [Fintype X] [Nonempty X]
  [LinearOrder D] [LinearOrder E] {m q : ℕ} [NeZero q]

lemma grow_op {p : Model D D X Z} {l : ℝ} (hl : 0 ≤ l) (h : Op p l) :
    Op (grow p m q) l := by
  intro z u v hu hv
  rw [avg_prod, expect_comm, mul_expect]
  apply avg_le
  intro s
  let U (i : Fin m) (a : D) := u (toLex (a,i))
  let V (i : Fin m) (a : D) := readShift i (s a) (fun j => v (toLex (a,j)))
  have eq (x : X) : dot (grow p m q (x,s) (some (z (x,s)))) (fun a b => u a * v b)
      = ∑ i, dot (p x (some (z (x,s)))) (fun a b => U i a * V i b) := by
    rw [grow_dot]
    simp_rw [shift_linear]
    unfold dot
    simp_rw [mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin m)))]
    exact sum_congr rfl fun a _ => sum_comm
  simp_rw [eq]
  rw [expect_sum_comm, mul_sum]
  have vp (i : Fin m) (a : D) : 0 ≤ V i a := by
    unfold V readShift
    exact sum_nonneg fun _ _ => by split; exact hv _; exact le_rfl
  have hi (i : Fin m) := h (fun x => z (x,s)) (U i) (V i) (fun _ => hu _) (vp i)
  refine (sum_le_sum (fun i _ => hi i)).trans ?_
  rw [← mul_sum, sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ hl
  unfold energy
  rw [sum_comm, sum_comm (f := fun i a => V i a ^ 2), sum_lex, sum_lex]
  apply add_le_add (le_refl _)
  apply sum_le_sum
  intro a _
  exact shift_energy (s a) (fun j => v (toLex (a,j)))

def offer (p : Model D E X Z) (u : D ×ₗ E → ℝ) (x : D → X) (z : D → Z) (i k : D) :=
  ∑ j, p (x i) (some (z i)) k j * u (toLex (i,j))

def game (p : Model D E X Z) (u v : D ×ₗ E → ℝ) (x y : D → X) (z w : D → Z) :=
  ∑ i, ∑ k, offer p u x z i k * offer p v y w k i

lemma game_swap (p : Model D E X Z) (u v : D ×ₗ E → ℝ) (x y : D → X) (z w : D → Z) :
    game p u v x y z w = game p v u y x w z := by
  unfold game
  rw [sum_comm]
  simp_rw [mul_comm]

lemma game_eq (p : Model D E X Z) (u v : D ×ₗ E → ℝ) (x y : D → X) (z w : D → Z) :
    dot (cross p (x,y) (some (z,w))) (fun a b => u a * v b) = game p u v x y z w := by
  rw [cross_dot]
  unfold dot game offer
  simp only [Option.map_some, mul_sum, sum_mul]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro k _
  rw [sum_comm]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  ring

lemma offer_bound {p : Model D E X Z} (h : Valid p) {u : D ×ₗ E → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hu : ∀ a, 0 ≤ u a ∧ u a ≤ T) (x : D → X)
    (z : D → Z) (i k : D) : 0 ≤ offer p u x z i k ∧ offer p u x z i k ≤ T :=
  ⟨sum_nonneg fun _ _ => mul_nonneg (h.pos _ _ _ _) (hu _).1, h.row _ _ _ hT fun _ => (hu _).2⟩

lemma offer_energy {p : Model D E X Z} {l : ℝ} (h : Valid p) (ho : Op p l)
    (hl : 0 < l) (u : D ×ₗ E → ℝ) (hu : ∀ a, 0 ≤ u a) (z : (D → X) → D → Z) :
    ∑ i, ∑ k, (𝔼 x, offer p u x (z x) i k)^2 ≤ l^2 * energy u := by
  unfold energy
  rw [sum_lex, mul_sum]
  refine sum_le_sum fun i _ => ?_
  let a (k : D) := 𝔼 x, offer p u x (z x) i k
  let b (j : E) := u (toLex (i,j))
  have ha (k : D) : 0 ≤ a k :=
    expect_nonneg fun x _ => sum_nonneg fun _ _ => mul_nonneg (h.pos _ _ _ _) (hu _)
  have hh : 2 * (𝔼 x, dot (p (x i) (some (z x i))) (fun k j => a k * (l * b j))) ≤
      l * (energy a + energy (fun j => l*b j)) := by
    rw [← avg_update i, mul_expect]
    apply avg_le
    intro x
    simp only [update_self]
    exact ho (fun y => z (update x i y) i) a _ ha fun _ => mul_nonneg hl.le (hu _)
  have eq (x : D → X) : dot (p (x i) (some (z x i))) (fun k j => a k * (l * b j)) =
      ∑ k, (a k * l) * offer p u x (z x) i k := by
    unfold dot offer b
    simp_rw [mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
  simp_rw [eq, expect_sum_comm, ← mul_expect] at hh
  change 2 * (∑ k, a k * l * a k) ≤ _ at hh
  simp_rw [show ∀ k, a k * l * a k = l * (a k)^2 from fun k => by ring,
    ← mul_sum, energy, mul_pow, ← mul_sum] at hh
  change ∑ k, a k ^ 2 ≤ l^2 * ∑ j, b j ^ 2
  apply le_of_mul_le_mul_left _ hl
  linarith

lemma population {p : Model D E X Z} {l : ℝ} (h : Valid p) (ho : Op p l) (hl : 0 < l)
    (u v : D ×ₗ E → ℝ) (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a)
    (z w : (D → X) → D → Z) :
    2 * (𝔼 x, 𝔼 y, game p u v x y (z x) (w y)) ≤ l^2 * (energy u + energy v) := by
  rw [mul_add]
  refine le_trans ?_ (add_le_add (offer_energy h ho hl _ hu z) (offer_energy h ho hl _ hv w))
  unfold game
  simp_rw [expect_sum_comm, ← Fintype.expect_mul_expect]
  rw [sum_comm (f := fun i k => (𝔼 x, offer p v x (w x) i k)^2), ← sum_add_distrib, mul_sum]
  apply sum_le_sum; intro i _
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum; intro j _
  nlinarith [sq_nonneg ((𝔼 x, offer p u x (z x) i j) - 𝔼 y, offer p v y (w y) j i)]

end Lax717073Proofs
