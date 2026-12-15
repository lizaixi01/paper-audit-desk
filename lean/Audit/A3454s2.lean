import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s2

def generatorMatrixOf {K : Type*} [Field K] {n k : ℕ}
    (C : Submodule K (Fin n → K)) (G : Matrix (Fin k) (Fin n) K) : Prop :=
  Submodule.span K (Set.range (fun i : Fin k => G i)) = C ∧ Module.finrank K C = k

def euclideanDualSet {K : Type*} [Field K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : Set (Fin n → K) :=
  {b | ∀ c ∈ C, ∑ i : Fin n, b i * c i = 0}

def euclideanLCD {K : Type*} [Field K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : Prop :=
  (C : Set (Fin n → K)) ∩ euclideanDualSet C = {0}

def hermitianDualSet {K : Type*} [Field K] {n : ℕ} (q : ℕ)
    (C : Submodule K (Fin n → K)) : Set (Fin n → K) :=
  {b | ∀ c ∈ C, ∑ i : Fin n, b i * (c i) ^ q = 0}

def hermitianLCD {K : Type*} [Field K] {n : ℕ} (q : ℕ)
    (C : Submodule K (Fin n → K)) : Prop :=
  (C : Set (Fin n → K)) ∩ hermitianDualSet q C = {0}

def claim_1 : Prop :=
  (∀ (p m : ℕ) (_hp : Nat.Prime p) (_hm : 0 < m) (q : ℕ) (_hq : q = p ^ m)
      (K : Type*) [Field K] [Fintype K] (_hK : Fintype.card K = q)
      (n k : ℕ) (C : Submodule K (Fin n → K)) (G : Matrix (Fin k) (Fin n) K),
      generatorMatrixOf C G →
      (euclideanLCD C ↔ IsUnit (G * G.transpose))) ∧
  (∀ (p m : ℕ) (_hp : Nat.Prime p) (_hm : 0 < m) (q : ℕ) (_hq : q = p ^ m)
      (K : Type*) [Field K] [Fintype K] (_hK : Fintype.card K = q ^ 2)
      (n k : ℕ) (C : Submodule K (Fin n → K)) (G : Matrix (Fin k) (Fin n) K),
      generatorMatrixOf C G →
      (hermitianLCD q C ↔ IsUnit (G * (G.map (fun x => x ^ q)).transpose)))

end Audit.A3454s2
