import Mathlib
import Audit.A10236
import Audit.A10236s45

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s45

open scoped BigOperators Matrix

private lemma dsCorr_equiv {n d p : ℕ} (M : Finset (Fin p)) (e : Fin d ≃ M)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (ζ : M → ℝ) (k : Fin d) :
    Audit.A10236.dsCorr (X.submatrix id (fun j => (e j).1)) y (ζ ∘ e) k =
      (Audit.A10236s45.screenedColumns M X).transpose.mulVec
        (Audit.A10236s45.residual M X y ζ) (e k) := by
  have hres :
      (X.submatrix id (fun j => (e j).1)).mulVec (ζ ∘ e) =
        (Audit.A10236s45.screenedColumns M X).mulVec ζ := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      Function.comp_apply, Audit.A10236s45.screenedColumns]
    exact Equiv.sum_comp e (fun j => X i j.1 * ζ j)
  simp only [Audit.A10236.dsCorr, Audit.A10236s45.residual, hres,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Audit.A10236s45.screenedColumns]

theorem solution : Audit.A10236.claim_45 ↔ Audit.A10236s45.claim_1 := by
  constructor
  · intro h n p X y M lam sigma hlam hsig
    let e : Fin M.card ≃ M := M.equivFin.symm
    let X' : Audit.A10236.Design n M.card := X.submatrix id (fun j => (e j).1)
    constructor
    · intro ζ hζ
      have hspec := h n M.card X' y lam sigma hlam hsig (ζ ∘ e) (∑ k, |ζ (e k)|)
      have hfeas : (∀ k, |Audit.A10236.dsCorr X' y (ζ ∘ e) k| ≤ lam * sigma) ∧
          (∑ k, |(ζ ∘ e) k|) ≤ ∑ k, |ζ (e k)| := by
        refine ⟨fun k => ?_, le_rfl⟩
        rw [dsCorr_equiv M e X y ζ k]
        exact hζ (e k)
      rcases hspec.mp hfeas with ⟨_, _, hds, _⟩
      refine ⟨fun j => ⟨by linarith [neg_abs_le (ζ j)], le_abs_self (ζ j)⟩, fun j => ?_⟩
      have hk := hds (e.symm j)
      rw [dsCorr_equiv M e X y ζ (e.symm j), Equiv.apply_symm_apply] at hk
      exact hk
    · intro u ζ ⟨hu, hds⟩
      have hspec := h n M.card X' y lam sigma hlam hsig (ζ ∘ e) (∑ k, u (e k))
      have hex : ∃ u' : Audit.A10236.Col M.card,
          (∀ k, -u' k ≤ (ζ ∘ e) k ∧ (ζ ∘ e) k ≤ u' k) ∧
          (∀ k, -(lam * sigma) ≤ Audit.A10236.dsCorr X' y (ζ ∘ e) k ∧
            Audit.A10236.dsCorr X' y (ζ ∘ e) k ≤ lam * sigma) ∧
          (∑ k, u' k) ≤ ∑ k, u (e k) := by
        refine ⟨u ∘ e, fun k => hu (e k), fun k => ?_, le_rfl⟩
        rw [dsCorr_equiv M e X y ζ k]
        exact hds (e k)
      rcases hspec.mpr hex with ⟨hcorr, hsum⟩
      refine ⟨fun j => ?_, ?_⟩
      · have hk := hcorr (e.symm j)
        rw [dsCorr_equiv M e X y ζ (e.symm j), Equiv.apply_symm_apply] at hk
        exact hk
      · calc
          ∑ j : M, |ζ j| = ∑ k : Fin M.card, |(ζ ∘ e) k| :=
            (Equiv.sum_comp e (fun j => |ζ j|)).symm
          _ ≤ ∑ k : Fin M.card, u (e k) := hsum
          _ = ∑ j : M, u j := Equiv.sum_comp e u
  · intro h n d X y l s hl hs z t
    let M : Finset (Fin d) := Finset.univ
    let e : Fin d ≃ M :=
      { toFun := fun i => ⟨i, Finset.mem_univ i⟩
        invFun := fun j => j.1
        left_inv := fun _ => rfl
        right_inv := fun j => Subtype.ext rfl }
    have hX : X.submatrix id (fun j => (e j).1) = X := by
      ext i j; rfl
    have heq : ∀ (ζ : M → ℝ) (i : Fin d),
        Audit.A10236.dsCorr X y (ζ ∘ e) i =
          (Audit.A10236s45.screenedColumns M X).transpose.mulVec
            (Audit.A10236s45.residual M X y ζ) (e i) := by
      intro ζ i
      have := dsCorr_equiv M e X y ζ i
      simpa [hX] using this
    have hcomp : (z ∘ e.symm) ∘ e = z := rfl
    obtain ⟨hfwd, hbwd⟩ := h n d X y M l s hl hs
    constructor
    · intro ⟨hcorr, hsum⟩
      have hdz : Audit.A10236s45.dantzigFeasible M X y l s (z ∘ e.symm) := by
        intro j
        have := heq (z ∘ e.symm) (e.symm j)
        rw [hcomp, Equiv.apply_symm_apply] at this
        rw [← this]
        exact hcorr (e.symm j)
      obtain ⟨hu, hds⟩ := hfwd (z ∘ e.symm) hdz
      refine ⟨fun i => |z i|, fun i => hu (e i), fun i => ?_, hsum⟩
      have := heq (z ∘ e.symm) i
      rw [hcomp] at this
      rw [this]
      exact hds (e i)
    · intro ⟨u, hu, hds, hsum⟩
      have hlp : Audit.A10236s45.linearProgramFeasible M X y l s (u ∘ e.symm) (z ∘ e.symm) := by
        refine ⟨fun j => hu (e.symm j), fun j => ?_⟩
        have := heq (z ∘ e.symm) (e.symm j)
        rw [hcomp, Equiv.apply_symm_apply] at this
        rw [← this]
        exact hds (e.symm j)
      obtain ⟨hdz, hle⟩ := hbwd (u ∘ e.symm) (z ∘ e.symm) hlp
      refine ⟨fun i => ?_, ?_⟩
      · have := heq (z ∘ e.symm) i
        rw [hcomp] at this
        rw [this]
        exact hdz (e i)
      · calc
          ∑ i : Fin d, |z i| = ∑ j : M, |(z ∘ e.symm) j| :=
            Equiv.sum_comp e (fun j => |(z ∘ e.symm) j|)
          _ ≤ ∑ j : M, (u ∘ e.symm) j := hle
          _ = ∑ i : Fin d, u i := (Equiv.sum_comp e (fun j => (u ∘ e.symm) j)).symm
          _ ≤ t := hsum

end Sub.S10236s45
