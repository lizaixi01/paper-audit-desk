import Mathlib
import Audit.A3522
import Audit.A3522s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3522s6

open Audit.A3522 Audit.A3522s6
open scoped Classical

private theorem dot {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]

private theorem unit {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x.ofLp ⬝ᵥ x.ofLp = 1 ↔ ‖x‖ = 1 := by
  rw [← dot,real_inner_self_eq_norm_sq]
  constructor
  · intro h
    nlinarith [norm_nonneg x]
  · intro h
    rw [h,one_pow]


private theorem eqLines (d : ℕ) {α : ℝ} (ha : 0 < α) (n : ℕ) :
    HasEquiangularLines d α n ↔ ∃ v : Fin n → EuclideanSpace ℝ (Fin d), isEquiangularFamily α v := by
  constructor
  · rintro ⟨v,h,p⟩
    let w : Fin n → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (v i)
    refine ⟨w,fun i => (unit (w i)).mp (h i),?_⟩
    intro i j ne
    rw [dot]
    exact (abs_eq ha.le).mp (p i j ne)
  · rintro ⟨v,h,p⟩
    refine ⟨fun i => (v i).ofLp,fun i => (unit _).mpr (h i),?_⟩
    intro i j ne
    rw [← dot]
    exact (abs_eq ha.le).mpr (p i j ne)

private theorem eqMax (d : ℕ) {α : ℝ} (ha : 0 < α) (small : α < 1) :
    Audit.A3522s6.maxEquiangular α d = (Audit.A3522.maxEquiangular d α : ℕ∞) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨n,rfl,h⟩
    exact Nat.cast_le.mpr (le_maxEquiangular ha small ((eqLines d ha n).mpr h))
  · apply le_sSup
    exact ⟨_,rfl,(eqLines d ha _).mp (hasEquiangularLines_maxEquiangular ha small)⟩

private theorem eqRad {n : ℕ} (G : SimpleGraph (Fin n)) :
    Audit.A3522s6.spectralRadius G = graphSpectralRadius G := by
  have adj : adjMatrixOf G = G.adjMatrix ℝ := by
    ext i j
    simp [adjMatrixOf,SimpleGraph.adjMatrix]
  unfold Audit.A3522s6.spectralRadius
  rw [adj,(adjMatrix_isHermitian G).spectrum_real_eq_range_eigenvalues]
  by_cases h : 0 < Fintype.card (Fin n)
  · apply IsGreatest.csSup_eq
    constructor
    · unfold graphSpectralRadius
      rw [dif_pos h]
      let i : Fin (Fintype.card (Fin n)) := ⟨0,h⟩
      let f : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
      refine ⟨f i,?_⟩
      change (adjMatrix_isHermitian G).eigenvalues₀ (f.symm (f i)) = _
      rw [f.symm_apply_apply]
      rfl
    · rintro _ ⟨i,rfl⟩
      exact graph_eig_le_spectralRadius G i
  · haveI : IsEmpty (Fin n) := not_nonempty_iff.mp (mt Fintype.card_pos_iff.mpr h)
    rw [Set.range_eq_empty,Real.sSup_empty,graphSpectralRadius,dif_neg h]

private theorem eqOrder (x : ℝ) :
    Audit.A3522s6.spectralRadiusOrder x = Audit.A3522.spectralRadiusOrder x := by
  simp only [Audit.A3522s6.spectralRadiusOrder,Audit.A3522.spectralRadiusOrder,
    HasGraphWithSpectralRadius,eqRad]

private theorem eqFloor {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) :
    ⌊(k:ℝ) * ((d:ℝ) - 1) / ((k:ℝ)-1)⌋₊ = k * (d - 1) / (k - 1) := by
  have := Nat.floor_div_eq_div (K:=ℝ) (k * (d - 1)) (k - 1)
  rwa [Nat.cast_mul,Nat.cast_sub hd,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one] at this

theorem solution : Audit.A3522.claim_6 ↔ Audit.A3522s6.claim_1 := by
  constructor
  · intro h α ha small d hd
    obtain ⟨l,r⟩ := h α ha small d hd
    rw [eqMax d ha small]
    refine ⟨Nat.cast_le.mpr l,?_⟩
    intro k hk
    rw [eqOrder] at hk
    rw [eqFloor (spectralRadiusOrder_ge_two (by exact div_pos (sub_pos.mpr small) (by positivity)) hk) hd]
    exact Nat.cast_le.mpr (r k hk)
  · intro h α ha small lam d hd
    have hh := h α ha small d hd
    rw [eqMax d ha small] at hh
    refine ⟨Nat.cast_le (α:=ℕ∞) |>.mp hh.1,?_⟩
    intro k hk
    have hi := hh.2 k ((eqOrder _).trans hk)
    rw [eqFloor (spectralRadiusOrder_ge_two (by unfold lam; exact div_pos (sub_pos.mpr small) (by positivity)) hk) hd] at hi
    exact Nat.cast_le (α:=ℕ∞) |>.mp hi

end Sub.S3522s6
