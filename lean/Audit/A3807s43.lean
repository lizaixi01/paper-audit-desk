import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s43

noncomputable def sigmaX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

noncomputable def sigmaY : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

noncomputable def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

noncomputable def pauliTensor {n : ℕ} (w : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j =>
    ∏ k : Fin n,
      w k ⟨(i.val / 2 ^ k.val) % 2, Nat.mod_lt _ (by norm_num)⟩
          ⟨(j.val / 2 ^ k.val) % 2, Nat.mod_lt _ (by norm_num)⟩

noncomputable def pauliE (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :=
  Subgroup.closure
    {U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ |
      ∃ (c : ℂ) (_ : c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I)
        (w : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
        (_ : ∀ k, w k = 1 ∨ w k = sigmaX ∨ w k = sigmaY ∨ w k = sigmaZ),
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = c • pauliTensor w}

noncomputable def etaVal : ℂ :=
  (1 + Complex.I) / (Real.sqrt 2 : ℂ)

noncomputable def qEtaSubalgebra : Subalgebra ℚ ℂ :=
  Algebra.adjoin ℚ {etaVal}

noncomputable def cliffordL (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :=
  Subgroup.closure
    {U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ |
      U ∈ Subgroup.normalizer (pauliE n) ∧
        ∀ i j, (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j ∈ qEtaSubalgebra}

noncomputable def cliffordSubgroupEtaE (n : ℕ) : Subgroup (cliffordL n) :=
  (Subgroup.closure
    ((pauliE n : Set (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)) ∪
      {U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ |
        (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
          etaVal • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)})).subgroupOf
    (cliffordL n)

def sympForm2 (n : ℕ) (u v : Fin (2 * n) → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n,
    (u ⟨i.val, by omega⟩ * v ⟨n + i.val, by omega⟩ +
      v ⟨i.val, by omega⟩ * u ⟨n + i.val, by omega⟩)

noncomputable def sympGroup2 (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin (2 * n)) (ZMod 2)) :=
  Subgroup.closure
    {M : Matrix.GeneralLinearGroup (Fin (2 * n)) (ZMod 2) |
      ∀ u v : Fin (2 * n) → ZMod 2,
        sympForm2 n
            ((M : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)).mulVec u)
            ((M : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2)).mulVec v) =
          sympForm2 n u v}

def claim_1 : Prop :=
  ∀ n : ℕ,
    (∃ h : (cliffordSubgroupEtaE n).Normal,
      letI := h
      Nonempty ((cliffordL n ⧸ cliffordSubgroupEtaE n) ≃* sympGroup2 n)) ∧
    Nat.card (cliffordL n) = 8 * Nat.card (sympGroup2 n) * 2 ^ (2 * n) ∧
    Nat.card (cliffordL n) =
      2 ^ (n ^ 2 + 2 * n + 3) * ∏ j ∈ Finset.Icc 1 n, (4 ^ j - 1)

end Audit.A3807s43
