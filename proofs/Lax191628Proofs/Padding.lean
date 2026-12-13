import Lax191628.LowerBound
import Lax191628.Scale
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

namespace Lax191628Proofs
open Lax191628.Geometry Finset
variable {n : ℕ}

theorem isolated_of_cover (π : Equiv.Perm (Fin n)) {p q : Fin n} (h : Cover id π p q) :
    Isolated π p q := by
  obtain ⟨hp, hq, hn⟩ := h
  change p < q at hp
  refine ⟨hp.ne, p.val, q.val, (π p).val, (π q).val, fun i => ?_⟩
  simp only [Set.mem_Icc, Nat.cast_le, ← Fin.le_def]
  constructor
  · rintro ⟨⟨a,b⟩, c,d⟩
    by_contra! h
    exact hn ⟨i, lt_of_le_of_ne a (Ne.symm h.1), lt_of_le_of_ne b h.2,
      lt_of_le_of_ne c (π.injective.ne (Ne.symm h.1)), lt_of_le_of_ne d (π.injective.ne h.2)⟩
  · rintro (rfl | rfl) <;> simp [hp.le, hq.le]

theorem fiber_bound {A B : Type} [Fintype B] [DecidableEq B] (s : Finset A) (f : A → B)
    {b : ℝ} (h : ∀ i, ((s.filter fun a => f a = i).card : ℝ) ≤ b) :
    (s.card : ℝ) ≤ Fintype.card B * b := by
  have hc := card_eq_sum_card_fiberwise (s := s) (t := univ) (f := f) (by simp [Set.MapsTo])
  rw [hc, Nat.cast_sum]
  exact (sum_le_sum (fun i _ => h i)).trans_eq (by simp)

theorem colors {π : Equiv.Perm (Fin n)} (hn : 0 < n) {a : ℝ}
    (h : ∀ s, Independent id π s → (s.card : ℝ) ≤ n * Real.exp (-a))
    (r : ℕ) (f : Fin n → Fin r) (hf : Proper π f) : Real.exp a ≤ r := by
  have hb : ((univ : Finset (Fin n)).card : ℝ) ≤ Fintype.card (Fin r) * (n * Real.exp (-a)) := by
    refine fiber_bound univ f fun i => h _ ?_
    intro p hp q hq hc
    exact hf _ _ (isolated_of_cover _ hc) ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  rw [card_univ, Fintype.card_fin, Fintype.card_fin, Real.exp_neg, ← div_eq_mul_inv,
    ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _), mul_comm (r : ℝ)] at hb
  exact le_of_mul_le_mul_left hb (by exact_mod_cast hn : (0 : ℝ) < n)

theorem rank {D : Type} [LinearOrder D] (x : Fin n → D) (hx : Function.Injective x) :
    ∃ e : Equiv.Perm (Fin n), ∀ i j, e i < e j ↔ x i < x j := by
  classical
  let e := Equiv.ofInjective x hx
  let : Fintype (Set.range x) := Fintype.ofEquiv _ e
  let o := Fintype.orderIsoFinOfCardEq (Set.range x)
    ((Fintype.card_congr e.symm).trans (Fintype.card_fin n))
  exact ⟨e.trans o.symm.toEquiv, fun i j => o.symm.lt_iff_lt⟩

theorem ranked {D : Type} [LinearOrder D] (x y : Fin n → D)
    (hx : Function.Injective x) (hy : Function.Injective y) {b : ℝ}
    (h : ∀ s, Independent x y s → (s.card : ℝ) ≤ b) :
    ∃ π : Equiv.Perm (Fin n), ∀ s, Independent id π s → (s.card : ℝ) ≤ b := by
  obtain ⟨e,he⟩ := rank x hx
  obtain ⟨g,hg⟩ := rank y hy
  refine ⟨e.symm.trans g, ?_⟩
  intro s hs
  rw [← card_map (f := e.symm.toEmbedding)]
  apply h
  intro p hp q hq hc
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hp
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hq
  have he' : ∀ a b, a < b ↔ x (e.symm a) < x (e.symm b) := fun a b => by
    simpa using he (e.symm a) (e.symm b)
  refine hs i hi j hj ⟨(he' i j).mpr hc.1, (hg _ _).mpr hc.2.1, ?_⟩
  rintro ⟨k, a, b, c, d⟩
  exact hc.2.2 ⟨e.symm k, (he' _ _).mp a, (he' _ _).mp b, (hg _ _).mp c, (hg _ _).mp d⟩

/-- Each block has the order of the original set along both axes. -/
theorem pad {V D : Type} [Fintype V] [LinearOrder D] (x y : V → D)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hp : 0 < Fintype.card V) (hle : Fintype.card V ≤ n) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ s, Independent x y s → (s.card : ℝ) ≤ Fintype.card V * a) :
    ∃ π : Equiv.Perm (Fin n), ∀ s, Independent id π s → (s.card : ℝ) ≤ 2 * n * a := by
  classical
  let t := n / Fintype.card V + 1
  have ht : n ≤ t * Fintype.card V := by
    have := Nat.mod_lt n hp
    have := Nat.mod_add_div n (Fintype.card V)
    unfold t
    rw [add_mul, one_mul, mul_comm (n / _)]
    omega
  have ht' : t * Fintype.card V ≤ 2 * n := by
    unfold t
    rw [add_mul, one_mul]
    have := Nat.div_mul_le_self n (Fintype.card V)
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Fin t × V) by simpa using ht)
  let f (i : Fin n) := (e i).1
  let g (i : Fin n) := (e i).2
  let lift (u : V → D) (i : Fin n) := toLex (f i, u (g i))
  have inj (u : V → D) (hu : Function.Injective u) : Function.Injective (lift u) := by
    intro i j hij
    have hh := toLex.injective hij
    exact e.injective (Prod.ext (Prod.mk.inj hh).1 (hu (Prod.mk.inj hh).2))
  refine ranked (lift x) (lift y) (inj x hx) (inj y hy) ?_
  intro s hs
  have hh (i : Fin t) : (↑(s.filter fun p => f p = i).card : ℝ) ≤ Fintype.card V * a := by
    let u := s.filter fun p => f p = i
    have hi : Set.InjOn g u := by
      intro p hp q hq eq
      exact e.injective (Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq)
    rw [← card_image_of_injOn hi]
    apply h
    intro p h₁ q h₂ hc
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h₁
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h₂
    obtain ⟨hp,hpi⟩ := mem_filter.mp hp
    obtain ⟨hq,hqi⟩ := mem_filter.mp hq
    apply hs p hp q hq
    simp only [Cover, lift, Prod.Lex.toLex_lt_toLex, hpi, hqi, lt_self_iff_false,
      false_or, true_and]
    refine ⟨hc.1, hc.2.1, ?_⟩
    rintro ⟨r, l, m, o, z⟩
    apply hc.2.2
    refine ⟨g r, ?_⟩
    grind
  refine (fiber_bound s f hh).trans ?_
  rw [Fintype.card_fin, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht') ha

end Lax191628Proofs
