import Mathlib
import Audit.A3004
import Audit.A3004s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3004s8

open MvPolynomial Audit.A3004
universe u
variable {k : ℕ}
private abbrev Sym (k : ℕ) := Equiv.Perm (Fin k)
private abbrev Rats (k : ℕ) := FractionRing (MvPolynomial (Fin k) ℚ)
private noncomputable def mark (k : ℕ) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm Fin.val

private theorem separates (k : ℕ) :
    Function.Injective (fun p : Sym k => Finsupp.mapDomain p (mark k)) := by
  intro p q e
  have he : p.symm = q.symm := by
    ext i
    have h := DFunLike.congr_fun e i
    simp only [Finsupp.mapDomain_equiv_apply] at h
    simpa [mark] using h
  exact congrArg Equiv.symm he

private noncomputable def orbitSum {R : Type*} [CommRing R] (w : Sym k → ℤ)
    (f : MvPolynomial (Fin k) R) :=
  ∑ p : Sym k, (w p : R) • rename p f

private theorem readMark {R : Type*} [CommRing R] (w : Sym k → ℤ) (p : Sym k) :
    (orbitSum w (monomial (mark k) (1 : R))).coeff (Finsupp.mapDomain p (mark k)) =
      (w p : R) := by
  classical
  simp only [orbitSum, coeff_sum, coeff_smul, rename_monomial, coeff_monomial]
  have e (t : Sym k) :
      Finsupp.mapDomain t (mark k) = Finsupp.mapDomain p (mark k) ↔ t = p :=
    (separates k).eq_iff
  simp [e]

private theorem recover (R : Type*) [CommRing R] [CharZero R] (w : Sym k → ℤ)
    (h : ∀ (f : MvPolynomial (Fin k) R) (t : Sym k),
      rename t (orbitSum w f) = (w t : R) • orbitSum w f) :
    ∀ t p, w p = w t * w (t * p) := by
  intro t p
  have e := congrArg (fun f : MvPolynomial (Fin k) R => f.coeff (Finsupp.mapDomain (t * p) (mark k)))
    (h (monomial (mark k) 1) t)
  rw [coeff_smul,readMark,Equiv.Perm.coe_mul,Finsupp.mapDomain_comp,
    coeff_rename_mapDomain _ t.injective,readMark] at e
  apply Int.cast_injective (α := R)
  rw [Int.cast_mul]
  exact e

private theorem transfer {M : Type*} [AddCommGroup M] (w : Sym k → ℤ)
    (law : ∀ t p, w p = w t * w (t * p)) (t : Sym k) (T : M →+ M)
    (f : Sym k → M) (h : ∀ p, T (f p) = f (t*p)) :
    T (∑ p, w p • f p) = w t • ∑ p, w p • f p := by
  rw [map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ ?_
  intro p
  change T (w p • f p) = w t • w (t*p) • f (t*p)
  rw [map_zsmul,h,← mul_smul,← law]

private theorem fromLaw {R : Type*} [CommRing R] (w : Sym k → ℤ)
    (law : ∀ t p, w p = w t * w (t * p))
    (f : MvPolynomial (Fin k) R) (t : Sym k) :
    rename t (orbitSum w f) = (w t : R) • orbitSum w f := by
  simp only [orbitSum,Int.cast_smul_eq_zsmul]
  refine transfer w law t (rename (R:=R) t).toAddMonoidHom (fun p => rename p f) ?_
  intro p
  exact rename_rename p t f

private theorem actMap (p : Sym k) (f : MvPolynomial (Fin k) ℚ) :
    permActRat p (algebraMap _ (Rats k) f) = algebraMap _ (Rats k) (rename p f) := by
  rw [permActRat,IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

private theorem compR (t p : Sym k) (f : Rats k) :
    permActRat t (permActRat p f) = permActRat (t*p) f := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin k) ℚ) f
  simp only [map_div₀,actMap,rename_rename,Equiv.Perm.coe_mul]

private def wt (p : Sym k) : ℤ := Equiv.Perm.sign p

private theorem restrictPoly (h : Audit.A3004.claim_8) (f : MvPolynomial (Fin k) ℚ) (t : Sym k) :
    rename t (orbitSum wt f) = (wt t : ℚ) • orbitSum wt f := by
  have step :
      algebraMap _ (Rats k) (orbitSum wt f) =
        ∑ p : Sym k, ((Equiv.Perm.sign p : ℤ) : Rats k) *
          permActRat p (algebraMap _ (Rats k) f) := by
    simp only [orbitSum,wt,Int.cast_smul_eq_zsmul,zsmul_eq_mul, map_sum,
      map_mul,map_intCast,actMap]
  apply IsFractionRing.injective _ (Rats k)
  rw [← actMap,Int.cast_smul_eq_zsmul,zsmul_eq_mul,map_mul,map_intCast,step]
  exact h k _ t

private theorem toRational (h : Audit.A3004s8.claim_1.{u}) :
    Audit.A3004.claim_8 := by
  intro k f t
  let R := ULift.{u} Unit → ℚ
  have law := recover R (@wt k) (fun g p => h k R g p)
  have e := transfer (@wt k) law t (permActRat t).toAddMonoidHom
    (fun p => permActRat p f) (fun p => compR t p f)
  simp only [zsmul_eq_mul,wt] at e
  exact e

theorem solution : Audit.A3004.claim_8 ↔ Audit.A3004s8.claim_1 := by
  constructor
  · intro h k R inst f
    have law := recover ℚ (@wt k) (restrictPoly h)
    exact fun t => fromLaw _ law f t
  · exact toRational

end Sub.S3004s8
