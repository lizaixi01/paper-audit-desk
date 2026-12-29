import Mathlib
import Audit.A2816
import Audit.A2816s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2816s4

open Audit.A2816 Audit.A2816s4 Projectivization

private theorem scalars (n : ℕ) : Audit.A2816.scalarSubgroup n =
    Audit.A2816s4.scalarSubgroup n := by
  ext g
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,Units.ext ?_⟩
    change algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) c.val = g.val
    rw [Algebra.algebraMap_eq_smul_one,hc]
  · rintro ⟨c,rfl⟩
    exact ⟨c,Algebra.algebraMap_eq_smul_one _⟩

private theorem convexity (n : ℕ) (C : Set (PP n)) :
    IsProjConvex n C ↔ isProjectiveConvex n C := by
  constructor
  · rintro ⟨f,ne,p,co⟩
    refine ⟨f.toLinearMap,?_,?_,co⟩
    · intro h
      apply ne
      ext x
      exact DFunLike.congr_fun h x
    · intro x hx
      refine ⟨x.rep,x.rep_nonzero,x.mk_rep,?_⟩
      exact fun e => Set.disjoint_left.mp p hx e
  · rintro ⟨f,ne,p,co⟩
    refine ⟨LinearMap.toContinuousLinearMap f,?_,?_,co⟩
    · intro h
      exact ne (LinearMap.toContinuousLinearMap.injective (h.trans (map_zero _).symm))
    · apply Set.disjoint_left.mpr
      intro x hx hz
      obtain ⟨v,hv,e,nz⟩ := p x hx
      obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff ℝ v x.rep hv x.rep_nonzero).mp
        (e.trans x.mk_rep.symm)
      change f x.rep = 0 at hz
      change c.val • x.rep = v at hc
      apply nz
      rw [← hc,map_smul,hz,smul_zero]

private def compactResult (n : ℕ) (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    [H.Normal] (act : (Matrix.GeneralLinearGroup (Fin n) ℝ ⧸ H) → PP n → PP n) : Prop :=
  ∀ (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ ⧸ H)), DiscreteTopology Γ →
    ∀ C : Set (PP n), IsProjConvex n C →
      (∀ g ∈ Γ, ∀ x ∈ C, act g x ∈ C) →
      (∀ K : Set (PP n), IsCompact K → K ⊆ C →
        Set.Finite {g : Γ | (K ∩ act g.val '' K).Nonempty}) →
      (∃ D : Set (PP n), IsCompact D ∧ D ⊆ C ∧ C = ⋃ g : Γ, act g.val '' D) →
      IsClosed (closure C \ C)

private theorem transfer (n : ℕ) (H L : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    [H.Normal] [L.Normal] (a : (Matrix.GeneralLinearGroup (Fin n) ℝ ⧸ H) → PP n → PP n)
    (b : (Matrix.GeneralLinearGroup (Fin n) ℝ ⧸ L) → PP n → PP n)
    (h : H = L)
    (f : ∀ (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (x : PP n),
      a (QuotientGroup.mk g) x = b (QuotientGroup.mk g) x) :
    compactResult n H a ↔ compactResult n L b := by
  subst L
  have e : a = b := by
    funext g x
    induction g using Quotient.ind with
    | _ t => exact f t x
  subst b
  rfl

private theorem action (n : ℕ) :
    compactResult n (Audit.A2816.scalarSubgroup n) (Audit.A2816.pglAct n) ↔
      compactResult n (Audit.A2816s4.scalarSubgroup n) (Audit.A2816s4.pglAct (n := n)) := by
  refine transfer n _ _ _ _ (scalars n) ?_
  intro g x
  induction x using Projectivization.ind with
  | _ v hv => rfl

theorem solution : Audit.A2816.claim_4 ↔ Audit.A2816s4.claim_1 := by
  constructor
  · intro h n hn G gd C inv co proper compact
    obtain ⟨D,sub,k,eq⟩ := compact
    exact (action n).mp (h n hn) G gd C ((convexity n C).mpr co) inv
      (fun K t a => proper K a t) ⟨D,k,sub,eq⟩
  · intro h n hn
    apply (action n).mpr
    intro G gd C co inv proper compact
    obtain ⟨D,k,sub,eq⟩ := compact
    exact h n hn G gd C inv ((convexity n C).mp co)
      (fun K a t => proper K t a) ⟨D,sub,k,eq⟩

end Sub.S2816s4
