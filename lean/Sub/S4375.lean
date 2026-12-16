import Audit.A4292
import Audit.A4292s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4375

open Audit.A4292.Friedman0405020SpectrumReadback Audit.A4292s13 Matrix
open scoped RealInnerProductSpace

variable {n : ℕ} {A : Matrix (Fin (n+2)) (Fin (n+2)) ℝ}

theorem eig_coord {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (h : T.IsSymmetric) {p q : ℕ}
    (hp : Module.finrank ℝ E = p) (hq : Module.finrank ℝ E = q) (i : Fin p) (j : Fin q)
    (e : i.val = j.val) : h.eigenvalues hp i = h.eigenvalues hq j := by
  obtain rfl : p = q := hp.symm.trans hq
  rw [Fin.ext e]

theorem eig_at_one (h : A.IsHermitian) (b : 2 ≤ n+2) :
    orderedEig h 1 = h.eigenvalues₀ (Fin.cast (Fintype.card_fin _).symm ⟨1,b⟩) := by
  apply eig_coord
  simp

theorem as_dot {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪x,y⟫ = dotProduct y.ofLp x.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]

theorem act_dot {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪M.toEuclideanLin x,y⟫ = dotProduct y.ofLp (M.mulVec x.ofLp) := by
  rw [as_dot]
  rfl

theorem as_quotient {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    rayleigh29 M.toEuclideanLin x = quotientR M x.ofLp := by
  rw [rayleigh29,← real_inner_self_eq_norm_sq,as_dot x,act_dot]
  rfl

theorem solution : Audit.A4292.claim_13 ↔ Audit.A4292s13.claim_1 := by
  constructor
  · intro g m b M h u v hu hv a d
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' b
    have k := g n h (u := WithLp.toLp 2 u) (v := WithLp.toLp 2 v)
      (mt (WithLp.toLp_eq_zero 2).mp hu) (mt (WithLp.toLp_eq_zero 2).mp hv)
      (by rw [as_dot];exact a) (by rw [act_dot];exact d)
    rw [as_quotient,as_quotient,eig_at_one h b] at k
    exact k
  · intro g m M h u v hu hv a d
    rw [as_dot] at a
    rw [act_dot] at d
    rw [as_quotient,as_quotient,eig_at_one h (by omega)]
    exact g _ _ M h u.ofLp v.ofLp (mt (WithLp.ofLp_eq_zero 2).mp hu)
      (mt (WithLp.ofLp_eq_zero 2).mp hv) a d

end Sub.S4375
