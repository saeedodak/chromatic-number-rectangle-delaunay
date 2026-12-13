import Lax717073Proofs.Population

open Finset Function Real
open scoped BigOperators
noncomputable section
namespace Lax717073Proofs
set_option linter.unusedSectionVars false

variable {D X Z Y H : Type} [Fintype D] [LinearOrder D] [Fintype X] [Nonempty X]
  [Fintype Z] [Nonempty Z] [Fintype Y] [Nonempty Y]
  [Fintype H] [Nonempty H] [DecidableEq H]
  {m q : ℕ} [NeZero m] [NeZero q]

abbrev Axis (D : Type) (m : ℕ) := Block D m ×ₗ Block D m
abbrev Side (D X : Type) (m q : ℕ) := Block D m → Data D X q
abbrev Codes (D Z : Type) (m : ℕ) := Block D m → Z
abbrev Index (D : Type) (m : ℕ) := Block D m × D × D

def weight (p : Model D D X Z) (x : Side D X m q) (z : Codes D Z m) (i : Index D m) :=
  p (x i.1).1 (some (z i.1)) i.2.1 i.2.2

def values (p : Model D D X Z) (u v : Axis D m → ℝ) (y : Y → Side D X m q)
    (i : Index D m) (s : Offset q) (a : Fin m × Y) (r : D → Z) :=
  readShift a.1 s (fun j => u (toLex (i.1,toLex (i.2.2,j)))) *
    offer (grow p m q) v (y a.2) (fun k => r k.1) (toLex (i.2.1,a.1)) i.1

def readCodes (w : Y → Codes D Z m) (a : Fin m × Y) (k : D) := w a.2 (toLex (k,a.1))

lemma rewrite_game (p : Model D D X Z) (u v : Axis D m → ℝ) (y : Y → Side D X m q)
    (x : Side D X m q) (z : Codes D Z m) (w : Y → Codes D Z m) :
    (𝔼 b, game (grow p m q) u v x (y b) z (w b)) =
    m * ∑ i, weight p x z i * (𝔼 a, values p u v y i ((x i.1).2 i.2.2) a (readCodes w a)) := by
  unfold game
  rw [expect_sum_comm, Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro i _
  simp_rw [sum_lex, expect_sum_comm, Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro k _
  have aux (j : Fin m) :
      offer (grow p m q) u x z i (toLex (k,j)) =
      ∑ d, p (x i).1 (some (z i)) k d *
        readShift j ((x i).2 d) (fun n => u (toLex (i,toLex (d,n)))) := by
    unfold offer
    rw [sum_lex]
    apply sum_congr rfl
    intro d _
    simp_rw [grow, ite_mul, zero_mul]
    simp only [readShift, mul_sum, mul_ite, mul_zero]
    rfl
  simp_rw [aux, sum_mul, expect_sum_comm, avg_prod, mul_left_comm (m : ℝ) (weight _ _ _ _)]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [show (m : ℝ) = Fintype.card (Fin m) by simp, Fintype.card_mul_expect, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_expect]
  apply expect_congr rfl
  intro b _
  rw [mul_assoc]
  rfl

lemma response_sg {p : Model D D X Z} {V B t : ℝ} (h : Valid p) (hc : Concentrated p V)
    (hb : 0 ≤ B) (ht : 0 ≤ t) (g : Index D m → Offset q → ℝ)
    (hg : ∀ i s, 0 ≤ g i s ∧ g i s ≤ B)
    (z : Side D X m q → Codes D Z m)
    (opt : ∀ x w, (∑ i, weight p x w i * g i ((x i.1).2 i.2.2)) ≤
        ∑ i, weight p x (z x) i * g i ((x i.1).2 i.2.2)) :
    SG (fun x => ∑ i, weight p x (z x) i * g i ((x i.1).2 i.2.2)) t
      (size (Block D m) * ((V + size D) * B^2)) := by
  apply sg_pi
  intro j x
  apply local_conc h hc _ hb ht
  intro a b c h0 e
  refine le_trans (sub_le_sub_left (opt (update x j b) (z (update x j a))) _) ?_
  simp only [Fintype.sum_prod_type, weight]
  rw [← sum_sub_distrib, sum_eq_single j]
  · simp only [update_self]
    exact e _ (fun i k => g (j,i,k)) _ hb (fun _ _ _ => hg _ _)
  · intro k _ hkj
    simp [hkj]
  · simp

lemma compare_side {p : Model D D X Z} {V T r t e d : ℝ} (h : Valid p) (hc : Concentrated p V)
    (hT : 0 < T) (hr : 0 < r) (ht : 0 < t) (hn : (Fintype.card H : ℝ) = r^2)
    (count : (Fintype.card (H → D → Z) : ℝ) ≤
      exp (t*e - t^2*(size (Block D m) * ((V+size D)*(T^2)^2))))
    (u v : Axis D m → ℝ) (hu : ∀ a, 0 ≤ u a ∧ u a ≤ T) (hv : ∀ a, 0 ≤ v a ∧ v a ≤ T)
    (y : Y → Side D X m q) (z : Side D X m q → Codes D Z m)
    (w : Side D X m q → Y → Codes D Z m)
    (pop : ∀ (w' : Y → Codes D Z m) (z' : Side D X m q → Codes D Z m),
      (𝔼 x, 𝔼 b, game (grow p m q) u v x (y b) (z' x) (w' b)) ≤ d) :
    (𝔼 x, 𝔼 b, game (grow p m q) u v x (y b) (z x) (w x b)) ≤
      d + m * (size (Block D m) * size D * (2*T^2/r) + e) := by
  let c (x : Side D X m q) (i : Index D m) := values p u v y i ((x i.1).2 i.2.2)
  let a (x : Side D X m q) (i : Index D m) := p (x i.1).1 none i.2.1 i.2.2
  have hw (x : Side D X m q) (w' : Codes D Z m) (i : Index D m) :
      0 ≤ weight p x w' i ∧ weight p x w' i ≤ a x i := ⟨h.pos _ _ _ _, h.sub _ _ _ _⟩
  have ha (x : Side D X m q) : ∑ i, a x i ≤ size (Block D m) * size D := by
    simp only [a, Fintype.sum_prod_type]
    exact (sum_le_sum fun i _ => h.total (x i).1 none).trans_eq (by simp [size])
  have hg (i s b f) : 0 ≤ values p u v y i s b f ∧ values p u v y i s b f ≤ T^2 := by
    unfold values
    rw [sq]
    have hh := shift_bounds b.1 s (fun j => u (toLex (i.1,toLex (i.2.2,j)))) hT.le (fun _ => hu _)
    exact ⟨mul_nonneg hh.1 (offer_bound (grow_valid h) hT.le hv _ _ _ _).1,
      mul_le_mul hh.2 (offer_bound (grow_valid h) hT.le hv _ _ _ _).2
        (offer_bound (grow_valid h) hT.le hv _ _ _ _).1 hT.le⟩
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos _)
  simp_rw [rewrite_game, ← mul_expect] at pop ⊢
  have bd := replace_empirical (b := T^2) (by positivity) hr hn ht count (weight p) a hw ha c
    (fun _ _ _ _ => hg _ _ _ _)
    (fun s r z' opt => response_sg h hc (by positivity) ht.le
      (fun i j => 𝔼 l, values p u v y i j (s l) (r l))
      (fun i j => ⟨expect_nonneg fun _ _ => (hg _ _ _ _).1, avg_le fun _ => (hg _ _ _ _).2⟩) z' opt)
    readCodes w z (d := d/m) (fun w' z' => (le_div_iff₀' hm).mpr (pop w' z'))
  refine (mul_le_mul_of_nonneg_left bd hm.le).trans_eq ?_
  rw [add_assoc, mul_add, mul_div_cancel₀ _ hm.ne']

abbrev Joint (D X : Type) (m q : ℕ) := Side D X m q × Side D X m q
abbrev JointCodes (D Z : Type) (m : ℕ) := Codes D Z m × Codes D Z m

lemma bounded_op {p : Model D D X Z} {V T r t e l : ℝ} (h : Valid p) (hc : Concentrated p V)
    (ho : Op p l) (hl : 0 < l)
    (hT : 0 < T) (hr : 0 < r) (ht : 0 < t) (hn : (Fintype.card H : ℝ) = r^2)
    (count : (Fintype.card (H → D → Z) : ℝ) ≤
      exp (t*e - t^2*(size (Block D m) * ((V+size D)*(T^2)^2))))
    (z : Joint D X m q → JointCodes D Z m)
    (u v : Axis D m → ℝ) (hu : ∀ a, 0 ≤ u a ∧ u a ≤ T) (hv : ∀ a, 0 ≤ v a ∧ v a ≤ T) :
    2 * (𝔼 x, dot (cross (grow p m q) x (some (z x))) fun a b => u a * v b) ≤
      l^2 * (energy u + energy v) + 4 * (m * (size (Block D m) * size D * (2*T^2/r) + e)) := by
  classical
  let G := grow p m q
  let R := m * (size (Block D m) * size D * (2*T^2/r) + e)
  let d := l^2 * (energy u + energy v) / 2
  let pay (y : Side D X m q) (a : Codes D Z m × (Side D X m q → Codes D Z m)) :=
    𝔼 x, game G u v x y (a.2 x) a.1
  let b (y : Side D X m q) := best (pay y)
  have first (y : Side D X m q) :
      (𝔼 x, game G u v x y (z (x,y)).1 (z (x,y)).2) ≤ pay y (b y) + R := by
    have hh := compare_side h hc hT hr ht hn count u v hu hv (fun _ : Unit => y)
      (fun x => (z (x,y)).1) (fun x _ => (z (x,y)).2) (d := pay y (b y)) (by
        intro w z'
        simpa using best_le (pay y) (w (),z'))
    simpa using hh
  have second : (𝔼 y, pay y (b y)) ≤ d + R := by
    have hh := compare_side h hc hT hr ht hn count v u hv hu id
      (fun y => (b y).1) (fun y => (b y).2) (d := d) (by
        intro w z'
        have hp := population (grow_valid (m := m) (q := q) h) (grow_op hl.le ho) hl
          v u (fun _ => (hv _).1) (fun _ => (hu _).1) z' w
        rw [add_comm (energy v)] at hp
        unfold d
        apply (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mpr
        exact hp)
    unfold pay
    simp_rw [game_swap G u v]
    exact hh
  rw [avg_prod, expect_comm]
  have eq (x y : Side D X m q) : dot (cross (grow p m q) (x,y) (some (z (x,y)))) (fun a b => u a * v b) =
      game G u v x y (z (x,y)).1 (z (x,y)).2 := game_eq G u v x y _ _
  simp_rw [eq]
  have hi := avg_mono first
  rw [expect_add_distrib, Fintype.expect_const] at hi
  change 2 * (𝔼 y, 𝔼 x, game G u v x y (z (x,y)).1 (z (x,y)).2) ≤ _ + 4*R
  unfold d at second
  linarith

end Lax717073Proofs
