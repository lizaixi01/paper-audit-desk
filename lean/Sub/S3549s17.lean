import Mathlib
import Audit.A3549
import Audit.A3549s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3549s17

theorem solution : Audit.A3549.claim_17 ↔ Audit.A3549s17.claim_1 := by
  have hic_iff : ∀ (A : Type) [CommRing A] (RM : Subring A) (p : A),
      p ∈ (integralClosure RM A).toSubring ↔
        ∃ f : Polynomial A, f.Monic ∧ (∀ n : ℕ, f.coeff n ∈ RM) ∧ f.eval p = 0 := by
    intro A _ RM p
    constructor
    · rintro ⟨g, hg, hev⟩
      refine ⟨g.map RM.subtype, hg.map RM.subtype, fun n => ?_, ?_⟩
      · rw [Polynomial.coeff_map]
        exact (g.coeff n).2
      · rw [Polynomial.eval_map]
        exact hev
    · rintro ⟨f, hf, hcoeff, hev⟩
      let g : Polynomial RM :=
        f.support.sum fun n => Polynomial.monomial n ⟨f.coeff n, hcoeff n⟩
      have hmap : g.map RM.subtype = f := by
        change Polynomial.mapRingHom RM.subtype
          (f.support.sum fun n => Polynomial.monomial n ⟨f.coeff n, hcoeff n⟩) = f
        rw [map_sum]
        have hterm : ∀ n : ℕ,
            Polynomial.mapRingHom RM.subtype (Polynomial.monomial n ⟨f.coeff n, hcoeff n⟩) =
              Polynomial.monomial n (f.coeff n) := fun n => by
          change (Polynomial.monomial n (⟨f.coeff n, hcoeff n⟩ : RM)).map RM.subtype = _
          rw [Polynomial.map_monomial]
          rfl
        rw [Finset.sum_congr rfl fun n _ => hterm n]
        exact (Polynomial.as_sum_support f).symm
      have hmonic : g.Monic := by
        change g.leadingCoeff = 1
        have hlc : (g.map RM.subtype).leadingCoeff = RM.subtype g.leadingCoeff :=
          Polynomial.leadingCoeff_map_of_injective Subtype.val_injective g
        rw [hmap, hf.leadingCoeff] at hlc
        exact Subtype.ext hlc.symm
      have hev' : Polynomial.eval₂ RM.subtype p g = 0 := by
        rw [← Polynomial.eval_map, hmap]
        exact hev
      exact ⟨g, hmonic, hev'⟩
  have hnorm_iff : ∀ (R : Type) [CommRing R],
      (integralClosure R (FractionRing R)).toSubring = (algebraMap R (FractionRing R)).range ↔
        ∀ t : FractionRing R, IsIntegral R t → t ∈ Set.range (algebraMap R (FractionRing R)) := by
    intro R _
    constructor
    · intro h t ht
      have ht' : t ∈ (integralClosure R (FractionRing R)).toSubring := ht
      rw [h] at ht'
      exact ht'
    · intro h
      ext t
      constructor
      · intro ht
        exact h t ht
      · rintro ⟨r, rfl⟩
        exact isIntegral_algebraMap
  have hprod_eq : ∀ (R : Type) [CommRing R],
      ((Audit.A3549.RProdRInTR R : Subring (FractionRing R × FractionRing R)) :
        Set (FractionRing R × FractionRing R)) =
      {p : FractionRing R × FractionRing R |
        ∃ x y : R, p = (algebraMap R (FractionRing R) x, algebraMap R (FractionRing R) y)} := by
    intro R _
    ext ⟨a, b⟩
    constructor
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      exact ⟨x, y, Prod.ext hx.symm hy.symm⟩
    · rintro ⟨x, y, h⟩
      rcases Prod.mk.inj h with ⟨ha, hb⟩
      exact ⟨⟨x, ha.symm⟩, ⟨y, hb.symm⟩⟩
  have hrm_eq : ∀ (R : Type) [CommRing R] (M : Ideal R),
      ((Audit.A3549.RJoinIInTR R M : Subring (FractionRing R × FractionRing R)) :
        Set (FractionRing R × FractionRing R)) =
      {p : FractionRing R × FractionRing R |
        ∃ r : R, ∃ m ∈ M, p = (algebraMap R (FractionRing R) r, algebraMap R (FractionRing R) (r + m))} := by
    intro R _ M
    ext ⟨a, b⟩
    constructor
    · rintro ⟨r, m, hm, ha, hb⟩
      exact ⟨r, m, hm, Prod.ext ha hb⟩
    · rintro ⟨r, m, hm, h⟩
      rcases Prod.mk.inj h with ⟨ha, hb⟩
      exact ⟨r, m, hm, ha, hb⟩
  constructor
  · intro h R _ _ _ _ hnorm
    rcases h R ((hnorm_iff R).mpr hnorm) with ⟨hic, hcond⟩
    refine ⟨Audit.A3549.RJoinIInTR R (IsLocalRing.maximalIdeal R),
      hrm_eq R (IsLocalRing.maximalIdeal R), ?_, ?_⟩
    · ext p
      change (∃ f : Polynomial (FractionRing R × FractionRing R),
        f.Monic ∧
          (∀ n : ℕ, f.coeff n ∈ Audit.A3549.RJoinIInTR R (IsLocalRing.maximalIdeal R)) ∧
          f.eval p = 0) ↔
        ∃ x y : R, p = (algebraMap R (FractionRing R) x, algebraMap R (FractionRing R) y)
      rw [← hic_iff (FractionRing R × FractionRing R)
          (Audit.A3549.RJoinIInTR R (IsLocalRing.maximalIdeal R)) p, hic]
      exact Set.ext_iff.mp (hprod_eq R) p
    · intro b hb hb2 hb3
      exact hcond b
        ((hic_iff (FractionRing R × FractionRing R)
          (Audit.A3549.RJoinIInTR R (IsLocalRing.maximalIdeal R)) b).mpr hb)
        hb2 hb3
  · intro h R _ _ hnorm
    rcases h R ((hnorm_iff R).mp hnorm) with ⟨RM, hRM, hic_eq, hcond⟩
    have hRM' : RM = Audit.A3549.RJoinIInTR R (IsLocalRing.maximalIdeal R) :=
      SetLike.coe_injective (hRM.trans (hrm_eq R (IsLocalRing.maximalIdeal R)).symm)
    subst hRM'
    refine ⟨?_, ?_⟩
    · ext p
      change p ∈ (integralClosure (Audit.A3549.RJoinIInTR R (IsLocalRing.maximalIdeal R))
          (FractionRing R × FractionRing R)).toSubring ↔
        p ∈ Audit.A3549.RProdRInTR R
      rw [hic_iff (FractionRing R × FractionRing R)
          (Audit.A3549.RJoinIInTR R (IsLocalRing.maximalIdeal R)) p]
      exact (Set.ext_iff.mp hic_eq p).trans (Set.ext_iff.mp (hprod_eq R) p).symm
    · intro x hx hx2 hx3
      exact hcond x
        ((hic_iff (FractionRing R × FractionRing R)
          (Audit.A3549.RJoinIInTR R (IsLocalRing.maximalIdeal R)) x).mp hx)
        hx2 hx3

end Sub.S3549s17
