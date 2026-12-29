import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10800

open Matrix

-- Theorem 1 (thm:GPR), arXiv:1503.05432v2. The vertex and frequency indices start at zero.
variable {N : ℕ}

-- [REPAIR] Allow every invertible complex V, since the shift and its eigenvalues enter recovery only through its ordered eigenbasis V. This includes each V in the paper's decomposition.
noncomputable def graphFourier (V : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ) : Fin N → ℂ :=
  V⁻¹ *ᵥ x

def bandlimited (V : Matrix (Fin N) (Fin N) ℂ) (K : Fin N) (x : Fin N → ℂ) : Prop :=
  ∀ j : Fin N, K.val ≤ j.val → graphFourier V x j = 0

-- [REPAIR] Use complex first columns as in the graph Fourier definition. This also covers the real columns in Theorem 1 since a real full-rank matrix retains full column rank over ℂ, proved below.
noncomputable def firstColumns (V : Matrix (Fin N) (Fin N) ℂ) (K : Fin N) :
    Matrix (Fin N) (Fin K.val) ℂ :=
  V.submatrix id (Fin.castLE K.isLt.le)

noncomputable def firstFrequencies (V : Matrix (Fin N) (Fin N) ℂ) (K : Fin N) (x : Fin N → ℂ) :
    Fin K.val → ℂ :=
  fun j => graphFourier V x (Fin.castLE K.isLt.le j)

-- The index sequence may repeat vertices. Each sample is a single coefficient.
noncomputable def samplingMatrix {m : ℕ} (s : Fin m → Fin N) : Matrix (Fin m) (Fin N) ℂ :=
  Matrix.of fun i j => if j = s i then 1 else 0


theorem sample_at_vertex {m : ℕ} (s : Fin m → Fin N) (x : Fin N → ℂ) (i : Fin m) :
    (samplingMatrix s *ᵥ x) i = x (s i) := by
  simp [Matrix.mulVec_apply_eq_sum, samplingMatrix, ite_mul]

theorem full_columns_iff_left_inverse {F : Type} [Field F] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) F) :
    A.rank = k ↔ ∃ U : Matrix (Fin k) (Fin m) F, U * A = 1 := by
  rw [← Matrix.vecMul_surjective_iff_exists_left_inverse,
    Matrix.vecMul_surjective_iff_rank_eq_card, Fintype.card_fin]

theorem real_full_columns_complex {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (hA : A.rank = k) : (A.map Complex.ofRealHom).rank = k := by
  obtain ⟨U, hU⟩ := (full_columns_iff_left_inverse A).mp hA
  refine (full_columns_iff_left_inverse _).mpr ⟨U.map Complex.ofRealHom, ?_⟩
  rw [← Matrix.map_mul, hU, Matrix.map_one _ (map_zero _) (map_one _)]

theorem synthesis_of_bandlimited (V : Matrix (Fin N) (Fin N) ℂ) (K : Fin N)
    (hV : IsUnit V) (x : Fin N → ℂ) (hx : bandlimited V K x) :
    firstColumns V K *ᵥ firstFrequencies V K x = x := by
  have hsum : firstColumns V K *ᵥ firstFrequencies V K x = V *ᵥ graphFourier V x := by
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

theorem recover_frequencies (V : Matrix (Fin N) (Fin N) ℂ) (K : Fin N)
    (hV : IsUnit V) {m : ℕ} (s : Fin m → Fin N) (U : Matrix (Fin K.val) (Fin m) ℂ)
    (hU : U * (samplingMatrix s * firstColumns V K) = 1)
    (x : Fin N → ℂ) (hx : bandlimited V K x) :
    U *ᵥ (samplingMatrix s *ᵥ x) = firstFrequencies V K x := by
  calc
    _ = U *ᵥ (samplingMatrix s *ᵥ (firstColumns V K *ᵥ firstFrequencies V K x)) :=
      congrArg (fun y => U *ᵥ (samplingMatrix s *ᵥ y)) (synthesis_of_bandlimited V K hV x hx).symm
    _ = firstFrequencies V K x := by
      rw [Matrix.mulVec_mulVec (firstFrequencies V K x), Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]


-- [REPAIR] Make the choice of U explicit by deriving existence from full column rank and proving recovery for every such U. The matrix can be chosen before the signal.
-- [REPAIR] Recover complex signals in ℂ^N as in the interpolation equation. The stray real codomain in the following sentence cannot hold for arbitrary complex signals.
def claim_1 : Prop :=
  ∀ (N : ℕ) (M K : Fin N) (V : Matrix (Fin N) (Fin N) ℂ) (s : Fin M.val → Fin N),
    IsUnit V → (samplingMatrix s * firstColumns V K).rank = K.val →
      (∃ U : Matrix (Fin K.val) (Fin M.val) ℂ, U * (samplingMatrix s * firstColumns V K) = 1) ∧
      ∀ U : Matrix (Fin K.val) (Fin M.val) ℂ, U * (samplingMatrix s * firstColumns V K) = 1 →
        ∀ x : Fin N → ℂ, bandlimited V K x →
          x = (firstColumns V K * U) *ᵥ (samplingMatrix s *ᵥ x)

theorem prove_claim_1 : claim_1 := by
  intro N M K V s hV hrank
  refine ⟨(full_columns_iff_left_inverse _).mp hrank, ?_⟩
  intro U hU x hx
  rw [← Matrix.mulVec_mulVec, recover_frequencies V K hV s U hU x hx,
    synthesis_of_bandlimited V K hV x hx]

end Audit.A10800
