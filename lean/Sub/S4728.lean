import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Audit.A4552

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4728

open Polynomial

variable {K : Type} [Field K] [CharZero K]

noncomputable def polyMap (σ : RingAut K) (a b : K) : K[X] →+* K[X] :=
  Polynomial.eval₂RingHom (Polynomial.C.comp σ.toRingHom) (Polynomial.C a * X + Polynomial.C b)

noncomputable def polyMapInv (σ : RingAut K) (a b : K) (ha : a ≠ 0) : K[X] →+* K[X] :=
  Polynomial.eval₂RingHom (Polynomial.C.comp σ.symm.toRingHom)
    (Polynomial.C (σ.symm a)⁻¹ * X -
      Polynomial.C (σ.symm a)⁻¹ * Polynomial.C (σ.symm b))

lemma polyMap_comp_inv (σ : RingAut K) (a b : K) (ha : a ≠ 0) :
    (polyMapInv σ a b ha).comp (polyMap σ a b) = RingHom.id K[X] := by
  apply RingHom.ext
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [RingHom.id_apply, map_add, hp, hq]
  | monomial n c =>
    simp [polyMap, polyMapInv, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    apply congrArg (fun z : K[X] => Polynomial.C c * z ^ n)
    ring_nf
    have ha'' : σ.symm a ≠ 0 := (RingEquiv.map_ne_zero_iff σ.symm).mpr (by simpa using ha)
    have hc : Polynomial.C (σ.symm a) * Polynomial.C (σ.symm a)⁻¹ = 1 := by
      rw [← Polynomial.C_mul, mul_inv_cancel₀ ha'', Polynomial.C_1]
    rw [hc]
    simp

lemma polyMapInv_comp_polyMap (σ : RingAut K) (a b : K) (ha : a ≠ 0) :
    (polyMap σ a b).comp (polyMapInv σ a b ha) = RingHom.id K[X] := by
  apply RingHom.ext
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [RingHom.id_apply, map_add, hp, hq]
  | monomial n c =>
    simp [polyMap, polyMapInv, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    apply congrArg (fun z : K[X] => Polynomial.C c * z ^ n)
    ring_nf
    rw [← Polynomial.C_mul, inv_mul_cancel₀ ha, Polynomial.C_1]
    simp

noncomputable def polyMapRat (σ : RingAut K) (a b : K) : K[X] →+* RatFunc K :=
  (algebraMap K[X] (RatFunc K)).comp (polyMap σ a b)

noncomputable def polyMapInvRat (σ : RingAut K) (a b : K) (ha : a ≠ 0) : K[X] →+* RatFunc K :=
  (algebraMap K[X] (RatFunc K)).comp (polyMapInv σ a b ha)

lemma polyMapRat_nonzero (σ : RingAut K) (a b : K) (ha : a ≠ 0) :
    nonZeroDivisors K[X] ≤ Submonoid.comap (polyMapRat σ a b) (nonZeroDivisors (RatFunc K)) := by
  intro p hp
  rw [mem_nonZeroDivisors_iff_ne_zero] at hp
  change polyMapRat σ a b p ∈ nonZeroDivisors (RatFunc K)
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro h
  have hzero : polyMap σ a b p = 0 := by
    by_contra hne
    exact (RatFunc.algebraMap_ne_zero hne) (by simpa [polyMapRat] using h)
  have hh := congrArg (polyMapInv σ a b ha) hzero
  rw [← RingHom.comp_apply, polyMap_comp_inv, RingHom.id_apply, map_zero] at hh
  exact hp hh

lemma polyMapInvRat_nonzero (σ : RingAut K) (a b : K) (ha : a ≠ 0) :
    nonZeroDivisors K[X] ≤ Submonoid.comap (polyMapInvRat σ a b ha) (nonZeroDivisors (RatFunc K)) := by
  intro p hp
  rw [mem_nonZeroDivisors_iff_ne_zero] at hp
  change polyMapInvRat σ a b ha p ∈ nonZeroDivisors (RatFunc K)
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro h
  have hzero : polyMapInv σ a b ha p = 0 := by
    by_contra hne
    exact (RatFunc.algebraMap_ne_zero hne) (by simpa [polyMapInvRat] using h)
  have hh := congrArg (polyMap σ a b) hzero
  rw [← RingHom.comp_apply, polyMapInv_comp_polyMap, RingHom.id_apply, map_zero] at hh
  exact hp hh

noncomputable def liftMap (σ : RingAut K) (a b : K) (ha : a ≠ 0) : RatFunc K →+* RatFunc K :=
  RatFunc.liftRingHom (polyMapRat σ a b) (polyMapRat_nonzero σ a b ha)

noncomputable def liftMapInv (σ : RingAut K) (a b : K) (ha : a ≠ 0) : RatFunc K →+* RatFunc K :=
  RatFunc.liftRingHom (polyMapInvRat σ a b ha) (polyMapInvRat_nonzero σ a b ha)

lemma liftMap_C (σ : RingAut K) (a b : K) (ha : a ≠ 0) (c : K) :
    liftMap σ a b ha (RatFunc.C c) = RatFunc.C (σ c) := by
  rw [liftMap, RatFunc.liftRingHom_C]
  simp [polyMapRat, polyMap]

lemma liftMap_X (σ : RingAut K) (a b : K) (ha : a ≠ 0) :
    liftMap σ a b ha RatFunc.X = RatFunc.C a * RatFunc.X + RatFunc.C b := by
  calc
    liftMap σ a b ha RatFunc.X =
        liftMap σ a b ha (algebraMap K[X] (RatFunc K) X) := by rw [RatFunc.algebraMap_X]
    _ = polyMapRat σ a b X := by
      simpa only [liftMap, RingHom.comp_apply] using congrArg
        (fun f : K[X] →+* RatFunc K => f X)
        (RatFunc.liftRingHom_comp_algebraMap
          (polyMapRat σ a b) (polyMapRat_nonzero σ a b ha))
    _ = _ := by simp [polyMapRat, polyMap]

lemma liftMap_left_inv (σ : RingAut K) (a b : K) (ha : a ≠ 0) (z : RatFunc K) :
    liftMap σ a b ha (liftMapInv σ a b ha z) = z := by
  have h : (liftMap σ a b ha).comp (liftMapInv σ a b ha) = RingHom.id (RatFunc K) := by
    apply IsFractionRing.ringHom_ext (A := K[X]) (K := RatFunc K)
    intro p
    change liftMap σ a b ha (liftMapInv σ a b ha (algebraMap K[X] (RatFunc K) p)) =
      algebraMap K[X] (RatFunc K) p
    rw [liftMapInv]
    change liftMap σ a b ha
      (RatFunc.liftRingHom (polyMapInvRat σ a b ha) (polyMapInvRat_nonzero σ a b ha)
        (algebraMap K[X] (RatFunc K) p)) = algebraMap K[X] (RatFunc K) p
    rw [show RatFunc.liftRingHom (polyMapInvRat σ a b ha)
        (polyMapInvRat_nonzero σ a b ha) (algebraMap K[X] (RatFunc K) p) =
        polyMapInvRat σ a b ha p by
      simpa only [RingHom.comp_apply] using congrArg
        (fun f : K[X] →+* RatFunc K => f p)
        (RatFunc.liftRingHom_comp_algebraMap
          (polyMapInvRat σ a b ha) (polyMapInvRat_nonzero σ a b ha))]
    change liftMap σ a b ha (polyMapInvRat σ a b ha p) = _
    rw [liftMap]
    change RatFunc.liftRingHom (polyMapRat σ a b) (polyMapRat_nonzero σ a b ha)
      (algebraMap K[X] (RatFunc K) (polyMapInv σ a b ha p)) = _
    rw [show RatFunc.liftRingHom (polyMapRat σ a b) (polyMapRat_nonzero σ a b ha)
        (algebraMap K[X] (RatFunc K) (polyMapInv σ a b ha p)) =
        polyMapRat σ a b (polyMapInv σ a b ha p) by
      simpa only [RingHom.comp_apply] using congrArg
        (fun f : K[X] →+* RatFunc K => f (polyMapInv σ a b ha p))
        (RatFunc.liftRingHom_comp_algebraMap
          (polyMapRat σ a b) (polyMapRat_nonzero σ a b ha))]
    have hc := congrArg (fun f : K[X] →+* K[X] => f p) (polyMapInv_comp_polyMap σ a b ha)
    simpa only [polyMapRat, RingHom.comp_apply, RingHom.id_apply] using
      congrArg (algebraMap K[X] (RatFunc K)) hc
  exact congrArg (fun f : RatFunc K →+* RatFunc K => f z) h

lemma liftMap_right_inv (σ : RingAut K) (a b : K) (ha : a ≠ 0) (z : RatFunc K) :
    liftMapInv σ a b ha (liftMap σ a b ha z) = z := by
  have h : (liftMapInv σ a b ha).comp (liftMap σ a b ha) = RingHom.id (RatFunc K) := by
    apply IsFractionRing.ringHom_ext (A := K[X]) (K := RatFunc K)
    intro p
    change liftMapInv σ a b ha (liftMap σ a b ha (algebraMap K[X] (RatFunc K) p)) =
      algebraMap K[X] (RatFunc K) p
    rw [liftMap]
    change liftMapInv σ a b ha
      (RatFunc.liftRingHom (polyMapRat σ a b) (polyMapRat_nonzero σ a b ha)
        (algebraMap K[X] (RatFunc K) p)) = algebraMap K[X] (RatFunc K) p
    rw [show RatFunc.liftRingHom (polyMapRat σ a b) (polyMapRat_nonzero σ a b ha)
        (algebraMap K[X] (RatFunc K) p) = polyMapRat σ a b p by
      simpa only [RingHom.comp_apply] using congrArg
        (fun f : K[X] →+* RatFunc K => f p)
        (RatFunc.liftRingHom_comp_algebraMap
          (polyMapRat σ a b) (polyMapRat_nonzero σ a b ha))]
    change liftMapInv σ a b ha (polyMapRat σ a b p) = _
    rw [liftMapInv]
    change RatFunc.liftRingHom (polyMapInvRat σ a b ha) (polyMapInvRat_nonzero σ a b ha)
      (algebraMap K[X] (RatFunc K) (polyMap σ a b p)) = _
    rw [show RatFunc.liftRingHom (polyMapInvRat σ a b ha) (polyMapInvRat_nonzero σ a b ha)
        (algebraMap K[X] (RatFunc K) (polyMap σ a b p)) =
        polyMapInvRat σ a b ha (polyMap σ a b p) by
      simpa only [RingHom.comp_apply] using congrArg
        (fun f : K[X] →+* RatFunc K => f (polyMap σ a b p))
        (RatFunc.liftRingHom_comp_algebraMap
          (polyMapInvRat σ a b ha) (polyMapInvRat_nonzero σ a b ha))]
    have hc := congrArg (fun f : K[X] →+* K[X] => f p) (polyMap_comp_inv σ a b ha)
    simpa only [polyMapInvRat, RingHom.comp_apply, RingHom.id_apply] using
      congrArg (algebraMap K[X] (RatFunc K)) hc
  exact congrArg (fun f : RatFunc K →+* RatFunc K => f z) h

noncomputable def liftAut (σ : RingAut K) (a b : K) (ha : a ≠ 0) : RingAut (RatFunc K) :=
  RingEquiv.ofBijective (liftMap σ a b ha)
    ⟨fun x y h => by
        have := congrArg (liftMapInv σ a b ha) h
        simpa only [liftMap_right_inv] using this,
      fun z => ⟨liftMapInv σ a b ha z, liftMap_left_inv σ a b ha z⟩⟩

lemma liftAut_C (σ : RingAut K) (a b : K) (ha : a ≠ 0) (c : K) :
    liftAut σ a b ha (RatFunc.C c) = RatFunc.C (σ c) := liftMap_C σ a b ha c

lemma liftAut_X (σ : RingAut K) (a b : K) (ha : a ≠ 0) :
    liftAut σ a b ha RatFunc.X = RatFunc.C a * RatFunc.X + RatFunc.C b := liftMap_X σ a b ha

lemma ratFunc_hom_ext (τ υ : RingAut (RatFunc K)) (σ : RingAut K) (a b : K)
    (hτ : (∀ c : K, τ (RatFunc.C c) = RatFunc.C (σ c)) ∧
      τ RatFunc.X = RatFunc.C a * RatFunc.X + RatFunc.C b)
    (hυ : (∀ c : K, υ (RatFunc.C c) = RatFunc.C (σ c)) ∧
      υ RatFunc.X = RatFunc.C a * RatFunc.X + RatFunc.C b) : τ = υ := by
  apply RingEquiv.ext
  intro z
  have h : τ.toRingHom = υ.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := K[X]) (K := RatFunc K)
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      change τ (algebraMap K[X] (RatFunc K) (Polynomial.C c * X ^ n)) =
        υ (algebraMap K[X] (RatFunc K) (Polynomial.C c * X ^ n))
      rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      simp only [map_mul, map_pow]
      change τ (RatFunc.C c) * τ RatFunc.X ^ n =
        υ (RatFunc.C c) * υ RatFunc.X ^ n
      rw [hτ.1, hυ.1, hτ.2, hυ.2]
  exact congrArg (fun f : RatFunc K →+* RatFunc K => f z) h

theorem prove_claim_1 : Audit.A4552.claim_1 := by
  intro K _ _ σ a b ha
  refine ⟨liftAut σ a b ha, ?_, ?_⟩
  · exact ⟨liftAut_C σ a b ha, liftAut_X σ a b ha⟩
  · intro τ hτ
    apply ratFunc_hom_ext (σ := σ) (a := a) (b := b)
    · exact hτ
    · exact ⟨liftAut_C σ a b ha, liftAut_X σ a b ha⟩

end Sub.S4728
