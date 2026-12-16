import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s45

noncomputable def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

noncomputable def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.I; -Complex.I, 0]

noncomputable def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

noncomputable def I2 : Matrix (Fin 2) (Fin 2) ℂ := 1

noncomputable def H2 : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / Real.sqrt 2 : ℂ) • !![1, 1; 1, -1]

noncomputable def eta : ℂ := (1 + Complex.I) / Real.sqrt 2

abbrev QubitBasis (n : ℕ) := Fin n → ZMod 2

abbrev SpaceMatrix (n : ℕ) := Matrix (QubitBasis n) (QubitBasis n) ℂ

noncomputable def tensorWord (n : ℕ) (w : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    SpaceMatrix n := fun v v' => ∏ j : Fin n, w j (v j) (v' j)

def IsPauliWord (n : ℕ) (w : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ j, w j = I2 ∨ w j = pauliX ∨ w j = pauliY ∨ w j = pauliZ

def IsRealPauliWord (n : ℕ) (w : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ j, w j = I2 ∨ w j = pauliX ∨ w j = pauliZ ∨ w j = pauliX * pauliZ

def errorGroup (n : ℕ) : Set (SpaceMatrix n) :=
  {M | ∃ w, IsPauliWord n w ∧
    (M = tensorWord n w ∨ M = -tensorWord n w ∨
      M = Complex.I • tensorWord n w ∨ M = -(Complex.I • tensorWord n w))}

def realErrorGroup (n : ℕ) : Set (SpaceMatrix n) :=
  {M | ∃ w, IsRealPauliWord n w ∧ (M = tensorWord n w ∨ M = -tensorWord n w)}

def IsUnitaryMatrix (n : ℕ) (M : SpaceMatrix n) : Prop :=
  M.conjTranspose * M = 1 ∧ M * M.conjTranspose = 1

def normalizesErrorGroup (n : ℕ) (M : SpaceMatrix n) : Prop :=
  (∀ e ∈ errorGroup n, M * e * M.conjTranspose ∈ errorGroup n) ∧
    ∀ e ∈ errorGroup n, M.conjTranspose * e * M ∈ errorGroup n

def cliffordL (n : ℕ) : Set (SpaceMatrix n) :=
  {M | IsUnitaryMatrix n M ∧ normalizesErrorGroup n M ∧
    ∀ v v', M v v' ∈ (Algebra.adjoin ℚ {eta} : Set ℂ)}

def cliffordLR (n : ℕ) : Set (SpaceMatrix n) :=
  {M | M ∈ cliffordL n ∧ ∀ v v', (M v v').im = 0}

def hadamardGenerators (n : ℕ) : Set (SpaceMatrix n) :=
  {M | ∃ w : Fin n → Matrix (Fin 2) (Fin 2) ℂ,
    (∃ j, w j = H2 ∧ ∀ k, k ≠ j → w k = I2) ∧ M = tensorWord n w}

def IsZ4QuadraticForm (n : ℕ) (φ : QubitBasis n → ZMod 4) : Prop :=
  φ 0 = 0 ∧
    (∀ a b c : QubitBasis n,
      φ (a + b + c) - φ (a + b) - φ (a + c) - φ (b + c) + φ a + φ b + φ c = 0) ∧
    ∀ a : QubitBasis n, φ (a + a) = 2 * φ a

def IsZ2QuadraticForm (n : ℕ) (φ : QubitBasis n → ZMod 2) : Prop :=
  φ 0 = 0 ∧
    (∀ a b c : QubitBasis n,
      φ (a + b + c) - φ (a + b) - φ (a + c) - φ (b + c) + φ a + φ b + φ c = 0) ∧
    ∀ a : QubitBasis n, φ (a + a) = 0

noncomputable def diagZ4 (n : ℕ) (φ : QubitBasis n → ZMod 4) : SpaceMatrix n :=
  Matrix.diagonal fun v => Complex.I ^ (φ v).val

noncomputable def diagZ2 (n : ℕ) (φ : QubitBasis n → ZMod 2) : SpaceMatrix n :=
  Matrix.diagonal fun v => (-1 : ℂ) ^ (φ v).val

def diagZ4Generators (n : ℕ) : Set (SpaceMatrix n) :=
  {M | ∃ φ, IsZ4QuadraticForm n φ ∧ M = diagZ4 n φ}

def diagZ2Generators (n : ℕ) : Set (SpaceMatrix n) :=
  {M | ∃ φ, IsZ2QuadraticForm n φ ∧ M = diagZ2 n φ}

noncomputable def matrixGroupClosure (n : ℕ) (S : Set (SpaceMatrix n)) :
    Set (SpaceMatrix n) :=
  (fun u : (SpaceMatrix n)ˣ => (u : SpaceMatrix n)) ''
    ((Subgroup.closure {u : (SpaceMatrix n)ˣ | (u : SpaceMatrix n) ∈ S} :
      Set (SpaceMatrix n)ˣ))

def claim_1 : Prop :=
  ∀ n : ℕ,
    cliffordL n = matrixGroupClosure n
      (errorGroup n ∪ hadamardGenerators n ∪ diagZ4Generators n) ∧
    cliffordLR n = matrixGroupClosure n
      (realErrorGroup n ∪ hadamardGenerators n ∪ diagZ2Generators n)

end Audit.A3807s45
