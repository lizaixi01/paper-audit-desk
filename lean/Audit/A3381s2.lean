import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3381s2

open scoped Classical

def independentSets {n : ℕ} (I : Finset (Fin n) → Prop) : Prop :=
  I ∅ ∧
  (∀ A B : Finset (Fin n), I B → A ⊆ B → I A) ∧
  (∀ A B : Finset (Fin n), I A → I B → A.card < B.card →
    ∃ b ∈ B, b ∉ A ∧ I (insert b A))

def representable {n : ℕ} (I : Finset (Fin n) → Prop) : Prop :=
  ∃ (K : Type) (_ : Field K), ∃ _ : CharZero K, ∃ (d : ℕ) (v : Fin n → Fin d → K),
    ∀ S, I S ↔ LinearIndependent K (fun e : S => v e.1)

def circuit {n : ℕ} (I : Finset (Fin n) → Prop) (S : Finset (Fin n)) : Prop :=
  ¬ I S ∧ ∀ A : Finset (Fin n), A ⊆ S → A ≠ S → I A

def noBrokenCircuit {n : ℕ} (I : Finset (Fin n) → Prop) (order : Fin n → ℕ)
    (A : Finset (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), circuit I S →
    ¬ (S.filter (fun b => ∃ c ∈ S, order c < order b)) ⊆ A

noncomputable def rank {n : ℕ} (I : Finset (Fin n) → Prop) : ℕ :=
  (Finset.univ.powerset.filter I).sup Finset.card

noncomputable def faces {n : ℕ} (P : Finset (Fin n) → Prop) (i : ℕ) : ℕ :=
  ((Finset.univ.powersetCard i).filter P).card

def strictSequence (f : ℕ → ℕ) (r : ℕ) : Prop :=
  (∀ i, 1 ≤ i → i < r → (f (i-1) : ℤ) * (f (i+1) : ℤ) < (f i : ℤ)^2) ∧
  (∀ i j k : ℕ, i ≤ r → j ≤ r → k ≤ r → i < j → j < k →
    (f i : ℤ) ≠ 0 → (f k : ℤ) ≠ 0 → (f j : ℤ) ≠ 0)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n : ℕ) (I : Finset (Fin n) → Prop) (order : Fin n → ℕ),
    Function.Injective order → independentSets I → representable I →
    strictSequence (faces (noBrokenCircuit I order)) (rank I) ∧
    strictSequence (faces I) (rank I)

end Audit.A3381s2
