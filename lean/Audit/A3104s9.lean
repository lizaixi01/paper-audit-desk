import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3104s9

open Polynomial

noncomputable def rsGenPoly (F : Type) [Field F] (α : F) (r : ℕ) : F[X] :=
  ∏ i ∈ Finset.Icc 1 (r - 1), (X - C (α ^ i))

noncomputable def rsShift (F : Type) [Field F] (α : F) (r n : ℕ) (j : ℕ)
    (i : Fin n) : F :=
  if j ≤ (i : ℕ) then (rsGenPoly F α r).coeff ((i : ℕ) - j) else 0

noncomputable def rsCode (F : Type) [Field F] (α : F) (n k : ℕ) :
    Submodule F (Fin n → F) :=
  Submodule.span F (Set.range (fun j : Fin k => rsShift F α (n - k + 1) n (j : ℕ)))

def euclidInner {F : Type} [Field F] {n : ℕ} (v w : Fin n → F) : F :=
  ∑ i : Fin n, v i * w i

def euclidDualSet {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) :
    Set (Fin n → F) :=
  {v | ∀ w ∈ C, euclidInner v w = 0}

def euclidDualEq (F : Type) [Field F] (n : ℕ) (C D : Submodule F (Fin n → F)) : Prop :=
  ∀ v : Fin n → F, v ∈ D ↔ ∀ w ∈ C, euclidInner v w = 0

noncomputable def minWeight {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) : ℕ :=
  sInf {m : ℕ | ∃ v ∈ C, v ≠ 0 ∧ Set.ncard {i : Fin n | v i ≠ 0} = m}

def IsCyclicCode {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) : Prop :=
  ∀ v ∈ C, (fun i : Fin n => v ⟨((i : ℕ) + n - 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => by
    have := i.isLt
    omega))⟩) ∈ C

def isMDSCode (F : Type) [Field F] (n k d : ℕ)
    (C : Submodule F (Fin n → F)) : Prop :=
  Module.finrank F C = k ∧ minWeight C = d ∧ d = n - k + 1

def cyclotomicCoset (q n a : ℕ) : Set ℕ :=
  {b | ∃ j : ℕ, b = a * q ^ j % n}

def definingSet (F : Type) [Field F] (α : F) (n : ℕ)
    (C : Submodule F (Fin n → F)) : Set ℕ :=
  {i | i < n ∧ ∀ v ∈ C, ∑ j : Fin n, v j * α ^ (i * (j : ℕ)) = 0}

def eaqeccFromTwoCodes (F : Type) [Field F] (n k d c : ℕ) : Prop :=
  ∃ (k1 k2 d1 d2 : ℕ) (C1 C2 : Submodule F (Fin n → F))
    (H1 : Matrix (Fin (n - k1)) (Fin n) F) (H2 : Matrix (Fin (n - k2)) (Fin n) F),
    Module.finrank F C1 = k1 ∧ Module.finrank F C2 = k2 ∧
    minWeight C1 = d1 ∧ minWeight C2 = d2 ∧
    (∀ v : Fin n → F, v ∈ C1 ↔ ∀ i, ∑ j : Fin n, H1 i j * v j = 0) ∧
    (∀ v : Fin n → F, v ∈ C2 ↔ ∀ i, ∑ j : Fin n, H2 i j * v j = 0) ∧
    k = k1 + k2 - n + c ∧ d = min d1 d2 ∧ c = (H1 * H2.transpose).rank

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (α : F) (r k l : ℕ),
    IsPrimitiveRoot α (Fintype.card F - 1) →
    let q := Fintype.card F
    let n := q - 1
    k = n - r + 1 →
    IsCyclicCode (rsCode F α n k) ∧
    isMDSCode F n (n - r + 1) r (rsCode F α n k) ∧
    (∀ i : Fin n, (rsGenPoly F α r).eval (α ^ (i : ℕ)) = 0 ↔
      (i : ℕ) ∈ Finset.Icc 1 (r - 1)) ∧
    (∀ a ∈ Finset.range n, cyclotomicCoset q n a = {a}) ∧
    euclidDualEq F n (rsCode F α n k) (rsCode F α n (n - k)) ∧
    (n < 2 * k ↔ (r : ℚ) < ((n : ℚ) + 1) / 2) ∧
    (n < 2 * k → euclidDualSet (rsCode F α n k) ⊆ (rsCode F α n k : Set (Fin n → F))) ∧
    (definingSet F α n (rsCode F α n k) = (Finset.Icc 1 r : Finset ℕ) →
      definingSet F α n (rsCode F α n (n - k)) =
        (Finset.Icc 1 (r - l) : Finset ℕ)) ∧
    (n < 2 * k → ∀ c ≤ l, ∃ d' : ℕ, n - k + 1 ≤ d' ∧
      eaqeccFromTwoCodes F (q + c - 1) (2 * k + 1 - q) d' c)

end Audit.A3104s9
