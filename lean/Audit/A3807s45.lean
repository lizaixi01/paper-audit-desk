import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s45

noncomputable def pauliId2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, 1]

noncomputable def pauliX2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

noncomputable def pauliY2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.I; -Complex.I, 0]

noncomputable def pauliZ2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

noncomputable def hadamard2 : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / (Real.sqrt 2 : ℂ)) • !![1, 1; 1, -1]

noncomputable def tensorWord (n : ℕ) (w : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun a b => ∏ j : Fin n, w j (a j) (b j)

noncomputable def pauliSet : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {pauliId2, pauliX2, pauliY2, pauliZ2}

noncomputable def realPauliSet : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {pauliId2, pauliX2, pauliZ2, pauliX2 * pauliZ2}

noncomputable def errorGroupE (n : ℕ) : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
  {m | ∃ (c : ℂ) (w : Fin n → Matrix (Fin 2) (Fin 2) ℂ),
    c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ) ∧
    (∀ j, w j ∈ pauliSet) ∧ m = c • tensorWord n w}

noncomputable def errorGroupER (n : ℕ) : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
  {m | ∃ (c : ℂ) (w : Fin n → Matrix (Fin 2) (Fin 2) ℂ),
    c ∈ ({1, -1} : Set ℂ) ∧
    (∀ j, w j ∈ realPauliSet) ∧ m = c • tensorWord n w}

noncomputable def hadamardGenerators (n : ℕ) : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
  {m | ∃ i : Fin n, m = tensorWord n (Function.update (fun _ => pauliId2) i hadamard2)}

noncomputable def IsZ4QuadraticForm (n : ℕ) (φ : (Fin n → Fin 2) → ZMod 4) : Prop :=
  φ 0 = 0 ∧
  ∃ B : (Fin n → Fin 2) → (Fin n → Fin 2) → ZMod 4,
    (∀ u v w, B (u + v) w = B u w + B v w) ∧
    (∀ u v, B u v = B v u) ∧
    (∀ u v, φ (u + v) = φ u + φ v + B u v) ∧
    (∀ u, B u u = 2 * φ u)

noncomputable def IsZ2QuadraticForm (n : ℕ) (φ : (Fin n → Fin 2) → ZMod 2) : Prop :=
  φ 0 = 0 ∧
  ∃ B : (Fin n → Fin 2) → (Fin n → Fin 2) → ZMod 2,
    (∀ u v w, B (u + v) w = B u w + B v w) ∧
    (∀ u v, B u v = B v u) ∧
    (∀ u v, φ (u + v) = φ u + φ v + B u v) ∧
    (∀ u, B u u = 0)

noncomputable def diagZ4Generators (n : ℕ) : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
  {m | ∃ φ : (Fin n → Fin 2) → ZMod 4, IsZ4QuadraticForm n φ ∧
    m = Matrix.diagonal (fun v => Complex.I ^ (φ v).val)}

noncomputable def diagZ2Generators (n : ℕ) : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
  {m | ∃ φ : (Fin n → Fin 2) → ZMod 2, IsZ2QuadraticForm n φ ∧
    m = Matrix.diagonal (fun v => (-1 : ℂ) ^ (φ v).val)}

noncomputable def etaCyclotomic : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)

noncomputable def cliffordL (n : ℕ) : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
  {m | m * m.conjTranspose = 1 ∧
    (∀ e ∈ errorGroupE n, m * e * m⁻¹ ∈ errorGroupE n) ∧
    (∀ a b, m a b ∈ Algebra.adjoin ℚ {etaCyclotomic})}

noncomputable def cliffordLR (n : ℕ) : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
  {m | m ∈ cliffordL n ∧
    (∀ a b, m a b ∈ Algebra.adjoin ℚ {(Real.sqrt 2 : ℂ)})}

noncomputable def groupClosure (n : ℕ)
    (S : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)) :
    Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
  ⋂₀ {T : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) |
    S ⊆ T ∧ (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) ∈ T ∧
    (∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) ∧
    (∀ a ∈ T, a⁻¹ ∈ T)}

noncomputable def claim_1 : Prop :=
  ∀ n : ℕ,
    cliffordL n =
      groupClosure n (errorGroupE n ∪ hadamardGenerators n ∪ diagZ4Generators n) ∧
    cliffordLR n =
      groupClosure n (errorGroupER n ∪ hadamardGenerators n ∪ diagZ2Generators n)

end Audit.A3807s45
