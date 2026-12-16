import Audit.A5111
import Audit.A5111s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5193

open Audit.A5111

theorem bidual (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ontoBidual E ↔ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  constructor
  · intro h L
    obtain ⟨x,u⟩ := h L
    exact ⟨x,ContinuousLinearMap.ext fun g => (u g).symm⟩
  intro h L
  obtain ⟨x,u⟩ := h L
  exact ⟨x,fun g => (congrArg (fun Z : StrongDual ℝ (StrongDual ℝ E) => Z g) u).symm⟩

theorem epi_iff {A : Type} [TopologicalSpace A] (g : A → ℝ) :
    (∀ b : ℝ, IsClosed {x : A | g x ≤ b}) ↔ IsClosed {p : A × ℝ | g p.1 ≤ p.2} :=
  (lowerSemicontinuous_iff_isClosed_preimage (f := g)).symm.trans
    lowerSemicontinuous_iff_isClosed_epigraph

theorem opt_iff {A : Type} (X : Set A) (n : X.Nonempty) (f : A → A → ℝ) (m : ℝ) :
    (∃ y ∈ X, ∃ v : ℝ, IsLUB ((fun x => f x y) '' X) v ∧ v ≤ m ∧
      ∀ z ∈ X, ∀ b : ℝ, (∀ x ∈ X, f x z ≤ b) → v ≤ b) ↔
    (let V := fun y => ⨆ x : ↥X, (f x y : EReal)
     ∃ y ∈ X, IsLeast (V '' X) (V y) ∧ V y ≤ (m : EReal)) := by
  let V := fun y => ⨆ x : ↥X, (f x y : EReal)
  have ub (z : A) (b : ℝ) : V z ≤ (b : EReal) ↔ ∀ x ∈ X, f x z ≤ b := by
    constructor
    · intro h x hx
      exact EReal.coe_le_coe_iff.mp
        ((le_iSup (fun u : ↥X => (f u z : EReal)) ⟨x,hx⟩).trans h)
    intro h
    exact iSup_le fun x => EReal.coe_le_coe_iff.mpr (h x x.property)
  constructor
  · rintro ⟨y,hy,v,hv,e,k⟩
    have b : V y ≤ (v : EReal) := (ub y v).mpr fun x h => hv.1 ⟨x,h,rfl⟩
    refine ⟨y,hy,⟨⟨y,hy,rfl⟩,?_⟩,b.trans (EReal.coe_le_coe_iff.mpr e)⟩
    rintro _ ⟨z,hz,rfl⟩
    apply b.trans
    by_contra! h
    obtain ⟨r,l,u⟩ := EReal.exists_between_coe_real h
    exact u.not_ge (EReal.coe_le_coe_iff.mpr (k z hz r ((ub z r).mp l.le)))
  rintro ⟨y,hy,hv,e⟩
  obtain ⟨a,ha⟩ := n
  have nt : V y ≠ ⊤ := (lt_of_le_of_lt e (EReal.coe_lt_top m)).ne
  have nb : V y ≠ ⊥ := ((EReal.bot_lt_coe (f a y)).trans_le
    (le_iSup (fun u : ↥X => (f u y : EReal)) ⟨a,ha⟩)).ne'
  let v := (V y).toReal
  have eq : (v : EReal) = V y := EReal.coe_toReal nt nb
  have k : ∀ z ∈ X, ∀ b : ℝ, (∀ x ∈ X, f x z ≤ b) → v ≤ b := by
    intro z hz b h
    exact EReal.coe_le_coe_iff.mp
      (eq.le.trans ((hv.2 ⟨z,hz,rfl⟩).trans ((ub z b).mpr h)))
  refine ⟨y,hy,v,⟨?_,?_⟩,EReal.coe_le_coe_iff.mp (eq.le.trans e),k⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (ub y v).mp eq.ge x hx
  intro b h
  exact k y hy b (fun x hx => h ⟨x,hx,rfl⟩)

theorem solution : Audit.A5111.claim_2 ↔ Audit.A5111s2.claim_1 := by
  constructor
  · intro h E _ _ _ s X f n c q t m u b
    apply (opt_iff X n f m).mp
    apply h E ((bidual E).mpr s) X n c f q _ m u b
    exact fun x hx => (epi_iff (fun y : ↥(toWeakSpace ℝ E '' X) =>
      f x ((toWeakSpace ℝ E).symm y.val))).mpr (t x hx)
  intro h E _ _ _ s X n c f q t m u b
  apply (opt_iff X n f m).mpr
  apply h E ((bidual E).mp s) X f n c q _ m u b
  exact fun x hx => (epi_iff (fun y : ↥(toWeakSpace ℝ E '' X) =>
    f x ((toWeakSpace ℝ E).symm y.val))).mp (t x hx)

end Sub.S5193
