import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3748s25

def suppSet {k : ℕ} {F : Type*} [Field F] (x : Fin k → F) : Set (Fin k) :=
  {i | x i ≠ 0}

def matchingProps {k h : ℕ} (E : Fin k → Fin h → Prop) (A : Finset (Fin k))
    (B : Finset (Fin h)) (f : Fin k → Fin h) : Prop :=
  (∀ i ∈ A, f i ∈ B ∧ E i (f i)) ∧
    (∀ i ∈ A, ∀ i' ∈ A, f i = f i' → i = i') ∧
    (∀ j ∈ B, ∃ i ∈ A, f i = j)

def supportsMatchingG {k h : ℕ} {F : Type*} [Field F]
    (E : Fin k → Fin h → Prop) (c : Fin h → Fin k → F) : Prop :=
  ∀ j, suppSet (c j) = {i | E i j}

def genPos {k h : ℕ} {F : Type*} [Field F]
    (E : Fin k → Fin h → Prop) (c : Fin h → Fin k → F) : Prop :=
  ∀ (A : Finset (Fin k)) (B : Finset (Fin h)) (f : Fin k → Fin h),
    matchingProps E A B f →
      Matrix.det (Matrix.of fun (i : ↥A) (j : ↥A) => c (f j.val) i.val) ≠ 0

def eliminatedSet {k h : ℕ} {F : Type*} [Field F]
    (E : Fin k → Fin h → Prop) (c : Fin h → Fin k → F)
    (I : Finset (Fin k)) (J : Finset (Fin h)) : Prop :=
  ∃ μ : Fin h → F, (∀ j ∈ J, μ j ≠ 0) ∧
    (↑I : Set (Fin k)) =
      ({i | ∃ j ∈ J, E i j} \
        suppSet (fun i => ∑ j ∈ J, μ j * c j i))

def claim_1 : Prop :=
  ∀ (k h q : ℕ) (F : Type*) [Field F] [Fintype F],
    (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ q = p ^ e) → Fintype.card F = q →
    ∀ (E : Fin k → Fin h → Prop) (c : Fin h → Fin k → F),
      supportsMatchingG E c → genPos E c →
      ∀ (J : Finset (Fin h)) (I : Finset (Fin k)),
        eliminatedSet E c I J →
        ∀ I' : Finset (Fin k), I' ⊆ I →
          I'.card < Set.ncard {j | j ∈ J ∧ ∃ i ∈ I', E i j}

end Audit.A3748s25
