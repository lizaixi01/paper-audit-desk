import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3075s7

def Qeval {K : Type*} [Field K] (q n : ℕ) (a : Fin n → K) (x : K) : K :=
  ∑ i : Fin n, a i * x ^ (q ^ i.val)

def Qcomp {K : Type*} [Field K] (q n : ℕ) (b a : Fin n → K) : Fin n → K :=
  fun k => ∑ j : Fin n, ∑ i : Fin n, if (i.val + j.val) % n = k.val then b j * (a i) ^ (q ^ j.val) else 0

def Qmono {K : Type*} [Zero K] {n : ℕ} (a : K) : Fin n → K :=
  fun i => if i.val = 0 then a else 0

def USupp {K : Type*} [Field K] {n : ℕ} (C : Set (Fin n → K)) : Set (Fin n) :=
  {i | ∃ f ∈ C, f i ≠ 0}

def IndSupp {K : Type*} [Field K] {n : ℕ} (B : Set (Fin n)) (C : Set (Fin n → K)) : Prop :=
  ∃ h : Fin n → Equiv.Perm K, ∀ a : K, ∃ f ∈ C, (∀ i ∈ B, f i = h i a) ∧ (∀ i, i ∉ B → f i = 0)

def SumSet {n : ℕ} (A B : Set (Fin n)) : Set (Fin n) :=
  {k | ∃! p : Fin n × Fin n, p.1 ∈ A ∧ p.2 ∈ B ∧ (p.1.val + p.2.val) % n = k.val}

def EquivBy {K : Type*} [Field K] (q n : ℕ) (τ : (Fin n → K) → (Fin n → K)) : Prop :=
  ∃ L1 L2 : Fin n → K, ∃ σ : K ≃+* K,
    Function.Bijective (Qeval q n L1) ∧ Function.Bijective (Qeval q n L2) ∧
    ∀ f, τ f = Qcomp q n L1 (Qcomp q n (fun i => σ (f i)) L2)

def claim_1 : Prop :=
  ∀ (q n : ℕ), IsPrimePow q → 0 < n →
    ∀ (K : Type*) [Field K] [Fintype K], Fintype.card K = q ^ n →
      ∀ (C1 C2 : Set (Fin n → K)) (τ : (Fin n → K) → (Fin n → K)),
        EquivBy q n τ → (∀ f, f ∈ C1 ↔ τ f ∈ C2) →
          ∀ B : Set (Fin n), IndSupp B C1 →
            SumSet (USupp ((fun a : K => τ (Qmono a)) '' Set.univ)) B ⊆ USupp C2

end Audit.A3075s7
