import Audit.A3048
import Audit.A3048s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3048s1

open Matrix
open scoped ComplexOrder

private theorem fin_three (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i, P i :=
  Fin.cases h0 (Fin.cases h1 (Fin.cases h2 (fun i => nomatch i)))

private theorem star_plus (a b : ℝ) :
    star ((a : ℂ) + (b : ℂ) * Complex.I) = (a : ℂ) - (b : ℂ) * Complex.I := by
  change (starRingEnd ℂ) _ = _
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, sub_eq_add_neg]

private theorem star_minus (a b : ℝ) :
    star ((a : ℂ) - (b : ℂ) * Complex.I) = (a : ℂ) + (b : ℂ) * Complex.I := by
  rw [← star_plus a b, star_star]

private theorem hermitian (p : ℝ × ℝ × ℝ × ℝ × ℝ) :
    (Audit.A3048s1.matOf p).IsHermitian := by
  apply Matrix.IsHermitian.ext
  let P := fun i j : Fin 3 => star (Audit.A3048s1.matOf p j i) = Audit.A3048s1.matOf p i j
  exact fin_three (fun i => ∀ j, P i j)
    (fin_three (P 0) (Complex.conj_ofReal _) (star_plus _ _) (star_plus _ _))
    (fin_three (P 1) (star_minus _ _) (Complex.conj_ofReal _) (star_plus _ _))
    (fin_three (P 2) (star_minus _ _) (star_minus _ _) (Complex.conj_ofReal _))

private theorem cone_agrees : Audit.A3048.toep3PosCone = Audit.A3048s1.coneOplus := by
  ext p
  change (Audit.A3048s1.matOf p).PosSemidef ↔
    ∀ v : Fin 3 → ℂ, 0 ≤ (Audit.A3048s1.quadForm p v).re ∧ (Audit.A3048s1.quadForm p v).im = 0
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h v
    have hv := Complex.nonneg_iff.mp (h.2 v)
    exact ⟨hv.1, hv.2.symm⟩
  · intro h
    exact ⟨hermitian p, fun v => Complex.nonneg_iff.mpr ⟨(h v).1, (h v).2.symm⟩⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3048.claim_1 ↔ Audit.A3048s1.claim_1 := by
  unfold Audit.A3048.claim_1 Audit.A3048s1.claim_1
  have hdet : Audit.A3048.toep3DetZero = Audit.A3048s1.hypersurfaceH := rfl
  rw [cone_agrees, hdet]

end Sub.S3048s1
