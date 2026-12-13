import Lax717073Proofs.Iteration

open Finset Real
open scoped BigOperators
noncomputable section
namespace Lax717073Proofs
set_option linter.unusedSectionVars false

variable {D X Z : Type}

/-- Transposition is realised by bijections on the uniform outcomes and
on codes, including the case of the entire point set. -/
def SymLaw (p : Model D D X Z) : Prop :=
  ∃ (e : X ≃ X) (t : Z ≃ Z), ∀ x z a b, p (e x) (z.map t) a b = p x z b a

def reindex (p : Model D D X Z) (e : X ≃ X) (t : Z ≃ Z) : Model D D X Z :=
  fun x z => p (e x) (z.map t)

lemma SymLaw.relabel {p : Model D D X Z} (h : SymLaw p) (e : X ≃ X) (t : Z ≃ Z) :
    SymLaw (reindex p e t) := by
  obtain ⟨f,u,s⟩ := h
  refine ⟨(e.trans f).trans e.symm, (t.trans u).trans t.symm, ?_⟩
  intro x z a b
  have eq := s (e x) (z.map t) a b
  cases z <;> simpa [reindex] using eq

lemma cross_sym (p : Model D D X Z) : SymLaw (cross p) := by
  refine ⟨Equiv.prodComm _ _, Equiv.prodComm _ _, ?_⟩
  intro x z a b
  cases z <;> exact mul_comm _ _

variable [Fintype D] [LinearOrder D] [Nonempty D]
  [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z]

lemma avg_re (e : X ≃ X) (f : X → ℝ) : (𝔼 x, f (e x)) = 𝔼 x, f x :=
  Fintype.expect_equiv e _ _ fun _ => rfl

lemma Stage.relabel {p : Model D D X Z} {k : ℕ} {V L g : ℝ} (h : Stage k p V L g)
    (e : X ≃ X) (t : Z ≃ Z) : Stage k (reindex p e t) V L g := by
  refine ⟨?_,?_,?_,?_,?_,h.bits,h.counts,h.thin,h.vp,h.lp,h.gp⟩
  · refine ⟨fun x => h.valid.geom (e x), fun x z => h.valid.bit (e x) (z.map t),
      fun x z => h.valid.sub (e x) (z.map t), ?_⟩
    intro x s hs fr
    obtain ⟨z,hz⟩ := h.valid.code (e x) s hs fr
    refine ⟨t.symm z, ?_⟩
    simpa [reindex] using hz
  · intro a b
    exact (avg_re e (fun x => p x none a b)).trans_le (h.spread a b)
  · intro f b u hb hu hf
    have H := h.tail (fun x => f (e.symm x)) b u hb hu (by
      intro x y c hc hy
      apply hf _ _ _ hc
      intro z w B hB hw
      simpa [reindex] using hy (z.map t) w B hB hw)
    unfold SG at H ⊢
    rw [avg_re e.symm f] at H
    exact (avg_re e.symm (fun x => exp (u * (f x - 𝔼 a, f a)))).symm.trans_le H
  · intro z u v hu hv
    have H := h.spectral (fun x => t (z (e.symm x))) u v hu hv
    rw [← avg_re e] at H
    simpa [reindex] using H
  · exact h.dense.trans_eq (avg_re e (fun x => dot (p x none) (fun _ _ => 1))).symm

/-- The paper's rule (3.1). For coordinates x=(a,i,b,j), y=(b',j',a',i'),
the first factor tests the column copy at (b,b') with shift indexed by b.
The second tests the row copy at (a,a') with shift indexed by a'. -/
def paperStep (p : Model D D X Z) (m q : ℕ) :
    Model (Axis D m) (Axis D m) (Joint D X m q) (JointCodes D Z m) :=
  fun ω z x y =>
    (if hit y.1.2 ((ω.1 x.1).2 x.2.1) x.2.2 then
      p (ω.1 x.1).1 (z.map fun h => h.1 x.1) x.2.1 y.1.1 else 0) *
    grow p m q (ω.2 y.1) (z.map fun h => h.2 y.1) x.1 y.2

lemma paper_step {p : Model D D X Z} {k m q : ℕ} [NeZero m] [NeZero q]
    {V L g : ℝ} (hk : 1 ≤ k) (h : Stage k p V L g) (hs : SymLaw p)
    (hm : (m : ℝ) = 100*q) (hq : (q : ℝ) = scale k ^ 512) :
    Stage (k+k) (paperStep p m q) (2*size (Block D m)*((V+size D)*m^2))
      (2*size (Block D m)*L) ((g/(2*q+1))^2) ∧ SymLaw (paperStep p m q) := by
  obtain ⟨e,t,he⟩ := hs
  let E : Joint D X m q ≃ Joint D X m q := Equiv.prodCongr
    (Equiv.arrowCongr (Equiv.refl _) (Equiv.prodCongr e (Equiv.refl _))) (Equiv.refl _)
  let T : JointCodes D Z m ≃ JointCodes D Z m := Equiv.prodCongr
    (Equiv.arrowCongr (Equiv.refl _) t) (Equiv.refl _)
  have heq : paperStep p m q = reindex (cross (grow p m q)) E T := by
    funext ω z x y
    have eq := he (ω.1 x.1).1 (z.map fun h => h.1 x.1) y.1.1 x.2.1
    unfold paperStep reindex cross grow
    rw [← eq]
    cases z <;> rfl
  rw [heq]
  exact ⟨(step hk h hm hq).relabel _ _, (cross_sym _).relabel _ _⟩

end Lax717073Proofs
