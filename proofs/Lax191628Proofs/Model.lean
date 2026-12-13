import Lax191628Proofs.Adaptivity
import Lax191628.Geometry
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort

open Finset Real
open scoped BigOperators
noncomputable section
namespace Lax191628Proofs

abbrev Mat (D E : Type) := D → E → ℝ
/-- The entry at `none` is the full incidence matrix. The entry at `some z` is the
submatrix selected by code `z`. All random choices are uniform on the finite type `X`. -/
abbrev Model (D E X Z : Type) := X → Option Z → Mat D E

variable {D E X Z : Type}

def Partial (p : Mat D E) : Prop :=
  (∀ a b, p a b = 0 ∨ p a b = 1) ∧
  (∀ a b c, p a b ≠ 0 → p a c ≠ 0 → b = c) ∧
  (∀ a b c, p a c ≠ 0 → p b c ≠ 0 → a = b)

def Free [LinearOrder D] [LinearOrder E] (p : Mat D E) (s : D → E → Prop) : Prop :=
  ∀ a b c d, s a b → s c d → a < c → b < d →
    ∃ i j, p i j ≠ 0 ∧ a < i ∧ i < c ∧ b < j ∧ j < d

structure Valid [LinearOrder D] [LinearOrder E] (p : Model D E X Z) : Prop where
  geom : ∀ x, Partial (p x none)
  bit : ∀ x z a b, p x z a b = 0 ∨ p x z a b = 1
  sub : ∀ x z a b, p x z a b ≤ p x none a b
  code : ∀ x s, (∀ a b, s a b → p x none a b ≠ 0) → Free (p x none) s →
    ∃ z, ∀ a b, s a b → p x (some z) a b = 1

variable [Fintype D] [Fintype E] [Fintype X]

def dot (p f : Mat D E) := ∑ a, ∑ b, p a b * f a b
def energy (u : D → ℝ) := ∑ a, (u a)^2
def mass (p : Model D E X Z) := 𝔼 x, dot (p x none) (fun _ _ => 1)
/-- Weighted independent-set estimate in homogeneous quadratic form. A policy
may use the entire outcome when choosing its code. -/
def Op (p : Model D E X Z) (l : ℝ) : Prop :=
  ∀ (z : X → Z) (u : D → ℝ) (v : E → ℝ), (∀ a, 0 ≤ u a) → (∀ b, 0 ≤ v b) →
    2 * (𝔼 x, dot (p x (some (z x))) fun a b => u a * v b) ≤ l * (energy u + energy v)

def Flat (p : Model D E X Z) (g : ℝ) : Prop :=
  ∀ a b, (𝔼 x, p x none a b) ≤ g

/-- Directed loss under a change of random data, tested against bounded costs. -/
def Change (p : Model D E X Z) (x y : X) (c : ℝ) : Prop :=
  ∀ z (f : Mat D E) (b : ℝ), 0 ≤ b → (∀ i j, 0 ≤ f i j ∧ f i j ≤ b) →
    dot (p x z) f - dot (p y z) f ≤ c * b

def Concentrated (p : Model D E X Z) (v : ℝ) : Prop :=
  ∀ (f : X → ℝ) (b t : ℝ), 0 ≤ b → 0 ≤ t →
    (∀ x y c, 0 ≤ c → Change p x y c → f x - f y ≤ c*b) → SG f t (v*b^2)

def size (D : Type) [Fintype D] : ℝ := Fintype.card D

lemma size_pos (D : Type) [Fintype D] [Nonempty D] : 0 < size D :=
  Nat.cast_pos.mpr Fintype.card_pos

lemma sum_lex (f : D ×ₗ E → ℝ) :
    ∑ a, f a = ∑ i, ∑ j, f (toLex (i,j)) := by
  rw [← Fintype.sum_prod_type' (fun i j => f (toLex (i,j)))]
  exact (Fintype.sum_equiv toLex _ _ (fun _ => rfl)).symm

omit [Fintype D] in
lemma row_est {p : Mat D E} {a : D} (h : ∀ b, p a b = 0 ∨ p a b = 1)
    (hu : ∀ b c, p a b ≠ 0 → p a c ≠ 0 → b = c)
    {f : E → ℝ} {t : ℝ} (ht : 0 ≤ t) (hf : ∀ b, f b ≤ t) :
    ∑ b, p a b * f b ≤ t := by
  by_cases hh : ∃ b, p a b ≠ 0
  · obtain ⟨b,hb⟩ := hh
    rw [sum_eq_single b, (h b).resolve_left hb, one_mul]
    · exact hf b
    · intro c _ hc
      rw [show p a c = 0 from by_contra fun h' => hc (hu c b h' hb), zero_mul]
    · simp
  · push Not at hh
    simpa [hh] using ht

section
variable [LinearOrder D] [LinearOrder E] {p : Model D E X Z}

omit [Fintype D] [Fintype E] [Fintype X] in
lemma Valid.pos (h : Valid p) (x : X) (z : Option Z) (i : D) (j : E) : 0 ≤ p x z i j := by
  rcases h.bit x z i j with e|e <;> simp [e]

omit [Fintype D] [Fintype E] [Fintype X] in
lemma Valid.support (h : Valid p) {x : X} {z : Option Z} {i : D} {j : E}
    (hne : p x z i j ≠ 0) : p x none i j ≠ 0 := by
  have := h.sub x z i j
  rw [(h.bit x z i j).resolve_left hne] at this
  linarith

omit [Fintype D] [Fintype X] in
lemma Valid.row (h : Valid p) (x : X) (z : Option Z) (i : D)
    {f : E → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf : ∀ j, f j ≤ b) :
    ∑ j, p x z i j * f j ≤ b :=
  row_est (h.bit x z i) (fun j k a b => (h.geom x).2.1 i j k (h.support a) (h.support b)) hb hf

omit [Fintype E] [Fintype X] in
lemma Valid.col (h : Valid p) (x : X) (z : Option Z) (j : E)
    {f : D → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf : ∀ i, f i ≤ b) :
    ∑ i, p x z i j * f i ≤ b :=
  row_est (p := fun j i => p x z i j) (a := j) (fun i => h.bit x z i j)
    (fun i k a b => (h.geom x).2.2 i k j (h.support a) (h.support b)) hb hf

omit [Fintype X] in
lemma Valid.total (h : Valid p) (x : X) (z : Option Z) :
    ∑ i, ∑ j, p x z i j ≤ size D := by
  have he (i : D) : ∑ j, p x z i j ≤ 1 := by
    simpa using h.row x z i (f := fun _ => 1) zero_le_one fun _ => le_rfl
  exact (sum_le_sum fun i _ => he i).trans_eq (by simp [size])

end
end Lax191628Proofs
