import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3818s18

def pauliI : Matrix (Fin 2) (Fin 2) ℂ := 1

def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

def singleQubitPauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![pauliI, pauliX, pauliY, pauliZ]

def pauliTensorProduct (n : ℕ) (s : Fin n → Fin 4) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of (fun a b => ∏ i : Fin n, singleQubitPauli (s i) (a i) (b i))

def pauliOperators (n : ℕ) : Set (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
  {M | ∃ (k : Fin 4) (s : Fin n → Fin 4),
    M = (Complex.I ^ (k : ℕ)) • pauliTensorProduct n s}

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ a ∈ pauliOperators n, ∀ b ∈ pauliOperators n,
    (a * b = b * a ∨ a * b = -(b * a)) ∧ a * a = 1

end Audit.A3818s18
