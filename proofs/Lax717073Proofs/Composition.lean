import Lax717073Proofs.Model

open Finset
noncomputable section
namespace Lax717073Proofs

variable {D E X Z : Type} {m q : ℕ}

abbrev Block (D : Type) (m : ℕ) := D ×ₗ Fin m
/-- The signed offset is the zero-based index minus q. -/
abbrev Offset (q : ℕ) := Fin (2*q + 1)
abbrev Data (D X : Type) (q : ℕ) := X × (D → Offset q)

/-- Equation (3.1) in zero-based coordinates. No output exists outside the block. -/
def hit (i : Fin m) (s : Offset q) (j : Fin m) : Prop :=
  i.val + j.val + 1 + q = m + s.val

instance (i : Fin m) (s : Offset q) (j : Fin m) : Decidable (hit i s j) :=
  inferInstanceAs (Decidable (i.val + j.val + 1 + q = m + s.val))

/-- Evaluate an array at the shifted index, extending by zero outside the block. -/
def readShift (i : Fin m) (s : Offset q) (f : Fin m → ℝ) :=
  ∑ j, if hit i s j then f j else 0

def grow (p : Model D D X Z) (m q : ℕ) :
    Model (Block D m) (Block D m) (Data D X q) Z :=
  fun x z a b => if hit a.2 (x.2 b.1) b.2 then p x.1 z a.1 b.1 else 0

/-- Intersect the expanded row and column copies. Both sides use the same
orientation of the child matrix, interchanging the two axes on one side. -/
def cross (p : Model D E X Z) :
    Model (D ×ₗ E) (D ×ₗ E) ((D → X) × (D → X)) ((D → Z) × (D → Z)) :=
  fun x z a b => p (x.1 a.1) (z.map fun h => h.1 a.1) b.1 a.2 *
                 p (x.2 b.1) (z.map fun h => h.2 b.1) a.1 b.2

variable [LinearOrder D] [LinearOrder E]

omit [LinearOrder D] in
lemma grow_mem {p : Model D D X Z} {x : Data D X q} {z : Option Z}
    {a : Block D m} {b : Block D m} :
    grow p m q x z a b ≠ 0 ↔ hit a.2 (x.2 b.1) b.2 ∧ p x.1 z a.1 b.1 ≠ 0 := by
  simp [grow]

lemma grow_valid {p : Model D D X Z} (h : Valid p) : Valid (grow p m q) := by
  have bit (x : Data D X q) (z) (a b) :
      grow p m q x z a b = 0 ∨ grow p m q x z a b = 1 := by
    unfold grow
    split
    · exact h.bit _ _ _ _
    · exact Or.inl rfl
  refine ⟨fun x => ⟨bit x none, ?_, ?_⟩, bit, ?_, ?_⟩
  · intro a b c hb hc
    obtain ⟨r,s⟩ := grow_mem.mp hb
    obtain ⟨t,u⟩ := grow_mem.mp hc
    have e := (h.geom x.1).2.1 _ _ _ s u
    rw [e] at r
    unfold hit at r t
    have eq : b.2 = c.2 := Fin.ext (by omega)
    exact ofLex.injective (Prod.ext e eq)
  · intro a b c ha hb
    obtain ⟨r,s⟩ := grow_mem.mp ha
    obtain ⟨t,u⟩ := grow_mem.mp hb
    apply ofLex.injective
    refine Prod.ext ((h.geom x.1).2.2 _ _ _ s u) (Fin.ext ?_)
    unfold hit at r t
    change a.2.val = b.2.val
    omega
  · intro x z a b
    unfold grow
    split
    · exact h.sub _ _ _ _
    · exact le_rfl
  · intro x s hs free
    let r (a b : D) := ∃ i j, s (toLex (a,i)) (toLex (b,j))
    have mem : ∀ a b, r a b → p x.1 none a b ≠ 0 := by
      rintro a b ⟨i,j,hij⟩
      exact (grow_mem.mp (hs _ _ hij)).2
    have fr : Free (p x.1 none) r := by
      rintro a b c d ⟨i,j,l⟩ ⟨k,w,n⟩ ac bd
      obtain ⟨⟨u,v⟩,⟨y,z⟩,e,f,g,o,t⟩ := free _ _ _ _ l n
        (Prod.Lex.toLex_lt_toLex.mpr (.inl ac)) (Prod.Lex.toLex_lt_toLex.mpr (.inl bd))
      obtain ⟨e,eu⟩ := grow_mem.mp e
      obtain ⟨el,hl⟩ := grow_mem.mp (hs _ _ l)
      obtain ⟨en,hn⟩ := grow_mem.mp (hs _ _ n)
      change p x.1 none u y ≠ 0 at eu
      change p x.1 none a b ≠ 0 at hl
      change p x.1 none c d ≠ 0 at hn
      replace f := Prod.Lex.lt_iff.mp f
      replace g := Prod.Lex.lt_iff.mp g
      replace o := Prod.Lex.lt_iff.mp o
      replace t := Prod.Lex.lt_iff.mp t
      change a < u ∨ a = u ∧ i < v at f
      change u < c ∨ u = c ∧ v < k at g
      change b < y ∨ b = y ∧ j < z at o
      change y < d ∨ y = d ∧ z < w at t
      have l1 := (h.geom x.1).2.1
      have l2 := (h.geom x.1).2.2
      have ne : a ≠ u := by
        rintro rfl
        have eq := l1 _ _ _ hl eu
        subst y
        change hit v (x.2 b) z at e
        change hit i (x.2 b) j at el
        simp only [lt_self_iff_false, false_or, true_and] at f o
        unfold hit at el e
        omega
      have ne' : u ≠ c := by
        rintro rfl
        have eq := l1 _ _ _ eu hn
        subst d
        change hit v (x.2 y) z at e
        change hit k (x.2 y) w at en
        simp only [lt_self_iff_false, false_or, true_and] at g t
        unfold hit at en e
        omega
      refine ⟨u,y,eu,f.resolve_right (fun he => ne he.1),
        g.resolve_right (fun he => ne' he.1), ?_, ?_⟩
      · exact o.resolve_right fun he => ne (l2 _ _ _ (he.1 ▸ hl) eu)
      · exact t.resolve_right fun he => ne' (l2 _ _ _ (he.1 ▸ eu) hn)
    obtain ⟨z,hz⟩ := h.code x.1 r mem fr
    refine ⟨z, fun a b hab => ?_⟩
    rw [grow, if_pos (grow_mem.mp (hs _ _ hab)).1]
    exact hz _ _ ⟨a.2,b.2,hab⟩

omit [LinearOrder D] [LinearOrder E] in
lemma cross_swap (p : Model D E X Z) (x y : D → X) (a b : D ×ₗ E) :
    cross p (x,y) none a b = cross p (y,x) none b a := mul_comm _ _

lemma cross_code {p : Model D E X Z} (h : Valid p) (x y : D → X)
    (s : D ×ₗ E → D ×ₗ E → Prop)
    (hs : ∀ a b, s a b → cross p (x,y) none a b ≠ 0)
    (fr : Free (cross p (x,y) none) s) :
    ∃ z : D → Z, ∀ a b, s a b → p (x a.1) (some (z a.1)) b.1 a.2 = 1 := by
  have step (i : D) : ∃ z, ∀ j k l, s (toLex (i,j)) (toLex (k,l)) → p (x i) (some z) k j = 1 := by
    let r (k : D) (j : E) := ∃ l, s (toLex (i,j)) (toLex (k,l))
    have sub : ∀ k j, r k j → p (x i) none k j ≠ 0 := by
      rintro k j ⟨l,hk⟩
      exact left_ne_zero_of_mul (hs _ _ hk)
    have free : Free (p (x i) none) r := by
      rintro k j a b ⟨l,u⟩ ⟨c,v⟩ ka jb
      obtain ⟨⟨d,e⟩,⟨f,g⟩,m,l₁,l₂,r₁,r₂⟩ := fr _ _ _ _ u v
        (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,jb⟩)) (Prod.Lex.toLex_lt_toLex.mpr (.inl ka))
      replace l₁ := Prod.Lex.lt_iff.mp l₁
      replace l₂ := Prod.Lex.lt_iff.mp l₂
      replace r₁ := Prod.Lex.lt_iff.mp r₁
      replace r₂ := Prod.Lex.lt_iff.mp r₂
      change i < d ∨ i = d ∧ j < e at l₁
      change d < i ∨ d = i ∧ e < b at l₂
      change k < f ∨ k = f ∧ l < g at r₁
      change f < a ∨ f = a ∧ g < c at r₂
      have eq : d = i := by grind
      subst d
      have hm : p (x i) none f e ≠ 0 := left_ne_zero_of_mul m
      have je : j < e := by grind
      have eb : e < b := by grind
      refine ⟨f,e,hm,?_,?_,je,eb⟩
      · apply r₁.resolve_right
        rintro ⟨rfl,_⟩
        exact je.ne ((h.geom _).2.1 _ _ _ (sub _ _ ⟨l,u⟩) hm)
      · apply r₂.resolve_right
        rintro ⟨rfl,_⟩
        exact eb.ne ((h.geom _).2.1 _ _ _ hm (sub _ _ ⟨c,v⟩))
    obtain ⟨z,hz⟩ := h.code _ r sub free
    exact ⟨z, fun j k l h' => hz _ _ ⟨l,h'⟩⟩
  exact ⟨fun i => (step i).choose, fun a b => (step a.1).choose_spec a.2 b.1 b.2⟩

lemma cross_valid [Fintype D] [Fintype E] [Fintype X] {p : Model D E X Z} (h : Valid p) : Valid (cross p) := by
  have bit (x) (z) (a b) : cross p x z a b = 0 ∨ cross p x z a b = 1 := by
    unfold cross
    have aux {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
        a*b = 0 ∨ a*b = 1 := by rcases ha with rfl|rfl <;> simp [hb]
    exact aux (h.bit _ _ _ _) (h.bit _ _ _ _)
  have uniq (x y : D → X) (a b c : D ×ₗ E)
      (u : cross p (x,y) none a b ≠ 0) (v : cross p (x,y) none a c ≠ 0) : b = c := by
    have eq : b.1 = c.1 := (h.geom (x a.1)).2.2 _ _ _ (left_ne_zero_of_mul u) (left_ne_zero_of_mul v)
    have w : p (y b.1) none a.1 b.2 ≠ 0 := right_ne_zero_of_mul u
    rw [eq] at w
    exact ofLex.injective (Prod.ext eq ((h.geom _).2.1 _ _ _ w (right_ne_zero_of_mul v)))
  refine ⟨fun x => ⟨bit _ _, uniq _ _, ?_⟩, bit, ?_, ?_⟩
  · intro a b c u v
    rw [cross_swap] at u v
    exact uniq _ _ _ _ _ u v
  · intro x z a b
    exact mul_le_mul (h.sub _ _ _ _) (h.sub _ _ _ _) (h.pos _ _ _ _) (h.pos _ _ _ _)
  · rintro ⟨x,y⟩ s hs fr
    obtain ⟨z,hz⟩ := cross_code h x y s hs fr
    have hs' (a b) (hab : s b a) : cross p (y,x) none a b ≠ 0 := by rw [cross_swap]; exact hs _ _ hab
    have fr' : Free (cross p (y,x) none) (fun a b => s b a) := by
      intro a b c d u v l r
      obtain ⟨i,j,e,o,t,f,g⟩ := fr _ _ _ _ u v r l
      exact ⟨j,i,by rw [cross_swap]; exact e,f,g,o,t⟩
    obtain ⟨w,hw⟩ := cross_code h y x _ hs' fr'
    refine ⟨(z,w), fun a b hab => ?_⟩
    change p (x a.1) (some (z a.1)) b.1 a.2 * p (y b.1) (some (w b.1)) a.1 b.2 = 1
    rw [hz _ _ hab, hw _ _ hab, one_mul]

end Lax717073Proofs
