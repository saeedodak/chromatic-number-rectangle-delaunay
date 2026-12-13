import Lax717073Proofs.Parameters

open Real Finset
open scoped BigOperators
noncomputable section
namespace Lax717073Proofs
set_option linter.unusedSectionVars false

variable {D X Z : Type} [Fintype D] [LinearOrder D] [Nonempty D]
  [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z]

/-- Here B is the manuscript's D_k, V is A_k, and L is the bit length. -/
def Counts (k : ℕ) (d V L : ℝ) : Prop :=
  ∃ B : ℝ, 2 ≤ B ∧ L * B = k * d ∧ V ≤ (2*(k:ℝ)-1) * d * B

def gamma (k : ℕ) := (2500 : ℝ)^k / 2500

structure Stage (k : ℕ) (p : Model D D X Z) (V L g : ℝ) : Prop where
  valid : Valid p
  spread : Flat p g
  tail : Concentrated p V
  spectral : Op p (rateOp k)
  dense : density k * size D ≤ mass p
  bits : ∃ l : ℕ, L = l ∧ Fintype.card Z = 2^l
  counts : Counts k (size D) V L
  thin : g * size D ≤ gamma k
  vp : 0 ≤ V
  lp : 0 < L
  gp : 0 ≤ g

lemma size_block (D : Type) [Fintype D] (m : ℕ) : size (Block D m) = size D * m := by
  simp [Block,size]

lemma axis_eq (D : Type) [Fintype D] (m : ℕ) :
    size (Axis D m) = (size D * m)^2 := by simp [size,Axis,Block,sq]

lemma count_step {k : ℕ} {d V L m : ℝ} (hd : 0 < d) (hm : 1 ≤ m)
    (h : Counts k d V L) :
    Counts (k+k) ((d*m)^2) (2*(d*m)*((V+d)*m^2)) (2*(d*m)*L) := by
  obtain ⟨B,hb,eq,hv⟩ := h
  have mp : 0 < m := by linarith
  refine ⟨m*B, by nlinarith, ?_, ?_⟩
  · rw [Nat.cast_add]; linarith [congrArg (fun x => 2*d*m^2*x) eq]
  · rw [Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ 2*d*m^3 by positivity),
      mul_le_mul_of_nonneg_right hb (show 0 ≤ d^2*m^3 by positivity)]

lemma count_product {k : ℕ} {d V L : ℝ} (hd : 0 < d) (hl : 0 < L)
    (h : Counts k d V L) : L*(V+d) ≤ 2*scale k^6*d^2 := by
  obtain ⟨B,hb,eq,hv⟩ := h
  have e : V+d ≤ 2*(k:ℝ)*d*B := by nlinarith
  have hk : (k : ℝ) ≤ scale k := by
    unfold scale
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hs : (k:ℝ)^2 ≤ scale k^6 :=
    (pow_le_pow_left₀ (by positivity) hk 2).trans
      (pow_le_pow_right₀ (by unfold scale; exact one_le_pow₀ (by norm_num)) (by decide))
  linarith [mul_le_mul_of_nonneg_left e hl.le, congrArg (fun x => 2*(k:ℝ)*d*x) eq,
    mul_le_mul_of_nonneg_right hs (sq_nonneg d)]

lemma gamma_step {k : ℕ} {d m q g : ℝ} (hd : 0 < d) (hq : 0 < q)
    (hm : m = 100*q) (hg : 0 ≤ g) (ht : g*d ≤ gamma k) :
    (g/(2*q+1))^2*(d*m)^2 ≤ gamma (k+k) := by
  have hi : g/(2*q+1)*(d*m) ≤ gamma k*50 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 50))
    rw [hm,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [mul_nonneg hg hd.le]
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by rw [hm]; positivity) hi 2).trans_eq ?_
  unfold gamma
  rw [pow_add]
  ring

lemma gamma_le (k : ℕ) : gamma (k+k) ≤ scale k ^ 24 := by
  unfold gamma scale
  rw [pow_add, ← sq, show ((2:ℝ)^k)^24 = ((2^12)^k)^2 by rw [← pow_mul, ← pow_mul, ← pow_mul]; ring_nf]
  have h : (2500:ℝ)^k ≤ (2^12:ℝ)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact (div_le_self (by positivity) (by norm_num)).trans (pow_le_pow_left₀ (by positivity) h _)

lemma step {p : Model D D X Z} {k m q : ℕ} [NeZero m] [NeZero q]
    {V L g : ℝ} (hk : 1 ≤ k) (h : Stage k p V L g)
    (hm : (m : ℝ) = 100*q) (hq : (q : ℝ) = scale k ^ 512) :
    Stage (k+k) (cross (grow p m q)) (2*size (Block D m)*((V+size D)*m^2))
      (2*size (Block D m)*L) ((g/(2*q+1))^2) := by
  classical
  have hd := size_pos D
  have hb := size_pos (Block D m)
  have hn := size_pos (Axis D m)
  have mq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have mp : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos _)
  have hs := scale_ge hk
  have sp : 0 < scale k := by linarith
  have hp := h.lp
  have hv := h.vp
  have prod := count_product hd hp h.counts
  obtain ⟨l,hl,hcard⟩ := h.bits
  have codes : size Z ≤ exp L := by
    rw [hl, size, hcard, Nat.cast_pow, Nat.cast_ofNat, ← mul_one (l : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
  have hv' := grow_valid (m := m) (q := q) h.valid
  have vg := cross_valid hv'
  have fg := cross_flat hv' (grow_flat h.valid h.spread)
  have hn' := axis_eq D m
  have thin := gamma_step hd mq hm h.gp h.thin
  rw [← hn'] at thin
  refine ⟨vg,fg,cross_conc hv' (grow_conc h.valid h.tail),?_,?_,?_,?_,thin,
    by positivity,by positivity,sq_nonneg _⟩
  · let r := scale k ^ 120
    have rp : 0 < r := by unfold r; positivity
    let H := Fin ((samples k)^2)
    have hne : 0 < (samples k)^2 := by unfold samples; positivity
    let : Nonempty H := ⟨⟨0,hne⟩⟩
    have hr : (Fintype.card H : ℝ) = r^2 := by
      rw [show Fintype.card H = (samples k)^2 from Fintype.card_fin _]
      simp [r,samples,scale]
    obtain ⟨t,ht,entropy⟩ := entropy_cost hs hd hp prod (hm.trans (by rw [hq]))
    rw [← size_block D m] at entropy
    have ct := count_cost (D := D) (H := H) codes (by rw [size,hr]; exact entropy :
      size H * (size D * L) ≤ t*(size (Block D m)*size D/scale k^24) -
        t^2*(size (Block D m)*((V+size D)*((scale k^48)^2)^2)))
    have lp : 0 < rateOp k := by unfold rateOp; positivity
    have bd := bounded_op h.valid h.tail h.spectral lp (by positivity : 0 < scale k^48)
      rp ht hr ct (q := q)
    refine uncap vg fg (sq_nonneg _) (by positivity) (sq_nonneg _) bd ?_
    rw [size_block]
    have gg := thin.trans (gamma_le k)
    apply op_cost hk hd mp hn _ gg
    exact hn'.symm.le
  · rw [cross_mass, grow_mass, hn']
    have dd := h.dense
    have low := kept_lower (m := m) (q := q) hm
    have dp : 0 ≤ density k * size D := by unfold density; positivity
    have mp' : 0 ≤ (99/100:ℝ)*m := by positivity
    refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg dp mp')
      (mul_le_mul dd low mp' (dp.trans dd)) 2)
    unfold density
    rw [pow_add]
    exact le_of_eq (by ring)
  · refine ⟨2 * Fintype.card (Block D m) * l, ?_, ?_⟩
    · simp [size,hl]
    · rw [Fintype.card_prod, Fintype.card_fun, hcard, ← pow_mul, two_mul,
        add_mul, pow_add, Nat.mul_comm l]
  · rw [hn',size_block]
    exact count_step hd (by exact_mod_cast (NeZero.one_le : 1 ≤ m)) h.counts

end Lax717073Proofs
