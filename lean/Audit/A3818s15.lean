import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3818s15

def pauliI : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (fun i j => if i = j then 1 else 0)

def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (fun i j => if i = j then 0 else 1)

def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (fun i j =>
    if i = 0 then (if j = 0 then 0 else -Complex.I)
    else (if j = 0 then Complex.I else 0))

def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (fun i j =>
    if i = 0 then (if j = 0 then 1 else 0)
    else (if j = 0 then 0 else -1))

def kron2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of (fun i j => A i.1 j.1 * B i.2 j.2)

def phaseSet : Set ℂ :=
  {1, -1, Complex.I, -Complex.I}

def singlePauliSet : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {pauliI, pauliX, pauliY, pauliZ}

def pauliGroup2 : Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :=
  {M | ∃ c ∈ phaseSet, ∃ A ∈ singlePauliSet, ∃ B ∈ singlePauliSet, M = c • kron2 A B}

def sameUpToPhase (M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  ∃ c ∈ phaseSet, M = c • N

def pauliPow (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (k : ZMod 2) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  if k = 0 then 1 else M

def code0Combo (c : Fin 4 → ZMod 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pauliPow (kron2 pauliX pauliX) (c 0) *
  pauliPow (kron2 pauliX pauliZ) (c 1) *
  pauliPow (kron2 pauliZ pauliX) (c 2) *
  pauliPow (kron2 pauliZ pauliZ) (c 3)

def claim_1 : Prop :=
  (∀ c : Fin 4 → ZMod 2, sameUpToPhase (code0Combo c) 1 → c = 0) ∧
  (∀ M ∈ pauliGroup2, ∃ c : Fin 4 → ZMod 2, sameUpToPhase M (code0Combo c))

end Audit.A3818s15
