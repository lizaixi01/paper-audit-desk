import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11480

open Matrix

-- Theorem 1 (thm:GPR), arXiv:1503.05432v2. Vertex and frequency indices start at zero.
variable {N : ℕ}

-- [REPAIR] The shift enters only through its ordered eigenbasis (L596–621).
-- Allow any invertible complex V subject to the printed real first-column block.
noncomputable def graphFourier (V : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ) : Fin N → ℂ :=
  V⁻¹ *ᵥ x

def bandlimited (V : Matrix (Fin N) (Fin N) ℂ) (K : Fin N) (x : Fin N → ℂ) : Prop :=
  ∀ j : Fin N, K.val ≤ j.val → graphFourier V x j = 0

noncomputable def firstFrequencies (V : Matrix (Fin N) (Fin N) ℂ) (K : Fin N) (x : Fin N → ℂ) :
    Fin K.val → ℂ :=
  fun j => graphFourier V x (Fin.castLE K.isLt.le j)

-- L668–683. The 0/1 matrix is real and acts on complex signals by scalar extension.
-- Sample indices form a sequence, with repetitions allowed.
noncomputable def samplingMatrix {m : ℕ} (s : Fin m → Fin N) : Matrix (Fin m) (Fin N) ℝ :=
  Matrix.of fun i j => if j = s i then 1 else 0

theorem sample_at_vertex {m : ℕ} (s : Fin m → Fin N) (x : Fin N → ℂ) (i : Fin m) :
    ((samplingMatrix s).map Complex.ofRealHom *ᵥ x) i = x (s i) := by
  have entry (j : Fin N) : (samplingMatrix s).map Complex.ofRealHom i j =
      if j = s i then 1 else 0 := by
    by_cases h : j = s i <;> simp [samplingMatrix, h]
  rw [Matrix.mulVec_apply_eq_sum]
  simp_rw [entry]
  simp [ite_mul]

theorem real_left_inverse {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (h : A.rank = k) :
    ∃ U : Matrix (Fin k) (Fin m) ℝ, U * A = 1 := by
  rw [← Matrix.vecMul_surjective_iff_exists_left_inverse,
    Matrix.vecMul_surjective_iff_rank_eq_card, Fintype.card_fin]
  exact h

theorem synthesis_of_bandlimited (V : Matrix (Fin N) (Fin N) ℂ) (K : Fin N)
    (B : Matrix (Fin N) (Fin K.val) ℝ)
    (hV : IsUnit V) (hB : B.map Complex.ofRealHom = V.submatrix id (Fin.castLE K.isLt.le))
    (x : Fin N → ℂ) (hx : bandlimited V K x) :
    B.map Complex.ofRealHom *ᵥ firstFrequencies V K x = x := by
  have hsum : B.map Complex.ofRealHom *ᵥ firstFrequencies V K x = V *ᵥ graphFourier V x := by
    rw [hB]
    funext i
    rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
    refine Fintype.sum_of_injective (Fin.castLE K.isLt.le) (Fin.castLE_injective _) _ _ ?_
      (fun _ => rfl)
    intro j hj
    have hjK : K.val ≤ j.val := Nat.le_of_not_lt fun h =>
      hj ⟨⟨j.val, h⟩, Fin.ext rfl⟩
    rw [hx j hjK, mul_zero]
  rw [hsum, graphFourier, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hV), Matrix.one_mulVec]

-- The algebraic recovery identity also holds for any complex left inverse.
theorem recovery_complex {m k : ℕ} (B : Matrix (Fin N) (Fin k) ℝ) (s : Fin m → Fin N)
    (U : Matrix (Fin k) (Fin m) ℂ)
    (hU : U * ((samplingMatrix s).map Complex.ofRealHom * B.map Complex.ofRealHom) = 1)
    (x : Fin N → ℂ) (c : Fin k → ℂ) (hc : B.map Complex.ofRealHom *ᵥ c = x) :
    x = (B.map Complex.ofRealHom * U) *ᵥ ((samplingMatrix s).map Complex.ofRealHom *ᵥ x) := by
  have recover : U *ᵥ ((samplingMatrix s).map Complex.ofRealHom *ᵥ x) = c := by
    rw [← hc, Matrix.mulVec_mulVec c, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, recover, hc]

-- L742. B is the real N by K block V_(K). Entrywise inclusion into ℂ identifies
-- it with the first K columns of V. No reality assumption is made on the other columns.
-- [REPAIR] L740–749. Full column rank gives a real left inverse before x is chosen.
-- L749 does not specify the field of U. Take every complex left inverse, including
-- the scalar extension of any real choice. Form Φ over the signal field of L683.
-- [REPAIR] L683, L696 and L725 give complex signals and interpolation. Read the
-- conflicting ℝ^N in L698 as ℂ^N, preserving all complex bandlimited signals.
def claim_1 : Prop :=
  ∀ (N : ℕ) (M K : Fin N) (V : Matrix (Fin N) (Fin N) ℂ)
    (B : Matrix (Fin N) (Fin K.val) ℝ) (s : Fin M.val → Fin N),
    IsUnit V → B.map Complex.ofRealHom = V.submatrix id (Fin.castLE K.isLt.le) →
    (samplingMatrix s * B).rank = K.val →
      (∃ U : Matrix (Fin K.val) (Fin M.val) ℝ, U * (samplingMatrix s * B) = 1) ∧
      ∀ U : Matrix (Fin K.val) (Fin M.val) ℂ,
        U * ((samplingMatrix s).map Complex.ofRealHom * B.map Complex.ofRealHom) = 1 →
        ∀ x : Fin N → ℂ, bandlimited V K x →
          let Φ : Matrix (Fin N) (Fin M.val) ℂ := B.map Complex.ofRealHom * U
          x = Φ *ᵥ ((samplingMatrix s).map Complex.ofRealHom *ᵥ x)

theorem prove_claim_1 : claim_1 := by
  intro N M K V B s hV hB hrank
  refine ⟨real_left_inverse _ hrank, ?_⟩
  intro U hU x hx
  exact recovery_complex B s U hU x (firstFrequencies V K x)
    (synthesis_of_bandlimited V K B hV hB x hx)

end Audit.A11480
