import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s12

open scoped ComplexOrder

def mapTensorId {A B C : Type*}
    (N : Matrix A A ℂ → Matrix B B ℂ)
    (M : Matrix (A × C) (A × C) ℂ) : Matrix (B × C) (B × C) ℂ :=
  Matrix.of (fun p q => N (Matrix.of (fun a₁ a₂ => M (a₁, p.2) (a₂, q.2))) p.1 q.1)

def swapMat {A C : Type*}
    (M : Matrix (A × C) (A × C) ℂ) : Matrix (C × A) (C × A) ℂ :=
  Matrix.of (fun p q => M (p.2, p.1) (q.2, q.1))

def idTensorMap {A B C : Type*}
    (N : Matrix B B ℂ → Matrix C C ℂ)
    (M : Matrix (A × B) (A × B) ℂ) : Matrix (A × C) (A × C) ℂ :=
  swapMat (mapTensorId N (swapMat M))

def tensorMap {A₁ B₁ A₂ B₂ : Type*}
    (N₁ : Matrix A₁ A₁ ℂ → Matrix B₁ B₁ ℂ)
    (N₂ : Matrix A₂ A₂ ℂ → Matrix B₂ B₂ ℂ)
    (M : Matrix (A₁ × A₂) (A₁ × A₂) ℂ) : Matrix (B₁ × B₂) (B₁ × B₂) ℂ :=
  mapTensorId N₁ (idTensorMap N₂ M)

def splitHeadMat {X : Type*} {m : ℕ}
    (M : Matrix (Fin (m + 1) → X) (Fin (m + 1) → X) ℂ) :
    Matrix (X × (Fin m → X)) (X × (Fin m → X)) ℂ :=
  Matrix.of (fun p q => M (Fin.cons p.1 p.2) (Fin.cons q.1 q.2))

def unsplitHeadMat {X : Type*} {m : ℕ}
    (M : Matrix (X × (Fin m → X)) (X × (Fin m → X)) ℂ) :
    Matrix (Fin (m + 1) → X) (Fin (m + 1) → X) ℂ :=
  Matrix.of (fun f g => M (f 0, fun i => f i.succ) (g 0, fun i => g i.succ))

def tensorPower {A B : Type*}
    (N : Matrix A A ℂ → Matrix B B ℂ) :
    (m : ℕ) → Matrix (Fin m → A) (Fin m → A) ℂ → Matrix (Fin m → B) (Fin m → B) ℂ
  | 0, M => Matrix.of (fun _ _ => M Fin.elim0 Fin.elim0)
  | m + 1, M => unsplitHeadMat (tensorMap N (tensorPower N m) (splitHeadMat M))

def IsQuantumChannel {A B : Type*} [Fintype A] [Fintype B]
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  (∀ X : Matrix A A ℂ, (N X).trace = X.trace) ∧
  (∀ (k : ℕ) (M : Matrix (A × Fin k) (A × Fin k) ℂ),
    M.PosSemidef → (mapTensorId N M).PosSemidef)

def tensorState {A B : Type*}
    (ρ : Matrix A A ℂ) (σ : Matrix B B ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of (fun p q => ρ p.1 q.1 * σ p.2 q.2)

def assocLeftMat {X Y Z : Type*}
    (M : Matrix (X × (Y × Z)) (X × (Y × Z)) ℂ) :
    Matrix ((X × Y) × Z) ((X × Y) × Z) ℂ :=
  Matrix.of (fun p q => M (p.1.1, (p.1.2, p.2)) (q.1.1, (q.1.2, q.2)))

open Classical in
noncomputable def ebitState (k : ℕ) :
    Matrix ((Fin k → Fin 2) × (Fin k → Fin 2))
           ((Fin k → Fin 2) × (Fin k → Fin 2)) ℂ :=
  Matrix.of (fun p q =>
    if p.1 = p.2 ∧ q.1 = q.2 then (1 : ℂ) / ((2 : ℂ) ^ k) else 0)

def pureVecState {ι : Type*} (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of (fun i j => ψ i * star (ψ j))

def IsUnitVec {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : Prop :=
  (∑ i : ι, Complex.normSq (ψ i)) = 1

open Classical in
noncomputable def boolBasisState (m : ℕ) (x : Fin m → Fin 2) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  Matrix.of (fun i j => if i = x ∧ j = x then 1 else 0)

open Classical in
noncomputable def matSqrt {ι : Type*} [Fintype ι]
    (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  if h : ∃ S : Matrix ι ι ℂ, S.PosSemidef ∧ S * S = ρ then Classical.choose h else 0

noncomputable def fidelity {ι : Type*} [Fintype ι]
    (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (((matSqrt ρ * σ * matSqrt ρ).trace).re) ^ 2

noncomputable def eaProtocolOutput {SIn SOut AN BN : Type*}
    (N : Matrix AN AN ℂ → Matrix BN BN ℂ) (n k : ℕ)
    (A : Matrix (SIn × (Fin k → Fin 2)) (SIn × (Fin k → Fin 2)) ℂ →
         Matrix (Fin n → AN) (Fin n → AN) ℂ)
    (B : Matrix ((Fin n → BN) × (Fin k → Fin 2)) ((Fin n → BN) × (Fin k → Fin 2)) ℂ →
         Matrix SOut SOut ℂ)
    (ρIn : Matrix SIn SIn ℂ) : Matrix SOut SOut ℂ :=
  B (mapTensorId (tensorPower N n)
      (mapTensorId A (assocLeftMat (tensorState ρIn (ebitState k)))))

noncomputable def C_E {AN BN : Type*} [Fintype AN] [Fintype BN]
    (N : Matrix AN AN ℂ → Matrix BN BN ℂ) : ENNReal :=
  ⨅ (ε : ℝ) (_ : 0 < ε),
    Filter.limsup (fun (n : ℕ) =>
      if n = 0 then (0 : ENNReal)
      else sSup { r : ENNReal | ∃ (m k : ℕ)
        (A : Matrix ((Fin m → Fin 2) × (Fin k → Fin 2))
                    ((Fin m → Fin 2) × (Fin k → Fin 2)) ℂ →ₗ[ℂ]
             Matrix (Fin n → AN) (Fin n → AN) ℂ)
        (B : Matrix ((Fin n → BN) × (Fin k → Fin 2))
                    ((Fin n → BN) × (Fin k → Fin 2)) ℂ →ₗ[ℂ]
             Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ),
        IsQuantumChannel A ∧ IsQuantumChannel B ∧
        r = (m : ENNReal) / (n : ENNReal) ∧
        ∀ x : Fin m → Fin 2,
          1 - ε < fidelity (boolBasisState m x)
            (eaProtocolOutput N n k A B (boolBasisState m x)) })
      Filter.atTop

noncomputable def C_E_sim {AN BN AM BM : Type*}
    [Fintype AN] [Fintype BN] [Fintype AM] [Fintype BM]
    (N : Matrix AN AN ℂ → Matrix BN BN ℂ)
    (M : Matrix AM AM ℂ → Matrix BM BM ℂ) : ENNReal :=
  ⨅ (ε : ℝ) (_ : 0 < ε),
    Filter.limsup (fun (n : ℕ) =>
      if n = 0 then (0 : ENNReal)
      else sSup { r : ENNReal | ∃ (m k : ℕ)
        (A : Matrix ((Fin m → AM) × (Fin k → Fin 2))
                    ((Fin m → AM) × (Fin k → Fin 2)) ℂ →ₗ[ℂ]
             Matrix (Fin n → AN) (Fin n → AN) ℂ)
        (B : Matrix ((Fin n → BN) × (Fin k → Fin 2))
                    ((Fin n → BN) × (Fin k → Fin 2)) ℂ →ₗ[ℂ]
             Matrix (Fin m → BM) (Fin m → BM) ℂ),
        IsQuantumChannel A ∧ IsQuantumChannel B ∧
        r = (m : ENNReal) / (n : ENNReal) ∧
        ∀ ψ : (Fin m → AM) → ℂ, IsUnitVec ψ →
          1 - ε < fidelity (tensorPower M m (pureVecState ψ))
            (eaProtocolOutput N n k A B (pureVecState ψ)) })
      Filter.atTop

def claim_1 : Prop :=
  ∀ (dNIn dNOut dMIn dMOut : ℕ),
    0 < dNIn → 0 < dNOut → 0 < dMIn → 0 < dMOut →
    ∀ (N : Matrix (Fin dNIn) (Fin dNIn) ℂ →ₗ[ℂ] Matrix (Fin dNOut) (Fin dNOut) ℂ)
      (M : Matrix (Fin dMIn) (Fin dMIn) ℂ →ₗ[ℂ] Matrix (Fin dMOut) (Fin dMOut) ℂ),
      IsQuantumChannel N → IsQuantumChannel M →
      C_E N = C_E M →
      C_E_sim N M = 1 ∧ C_E_sim M N = 1

end Audit.A3828s12
