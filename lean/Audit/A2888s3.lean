import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2888s3

abbrev Buyer (n : ℕ) (s : Fin n) := {i : Fin n // i ≠ s}

abbrev BidAction (n : ℕ) := Option (ℝ × Finset (Fin n))

abbrev BidProfile (n : ℕ) (s : Fin n) := Buyer n s → BidAction n

def AllowedAction {n : ℕ} (r : Fin n → Finset (Fin n)) (i : Fin n)
    (a : BidAction n) : Prop :=
  match a with
  | none => True
  | some p => 0 ≤ p.1 ∧ p.2 ⊆ r i

def AllowedProfile {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (a : BidProfile n s) : Prop :=
  ∀ i : Buyer n s, AllowedAction r i.1 (a i)

def DiffusionStep {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (a : BidProfile n s) (x y : Fin n) : Prop :=
  (x = s ∧ y ∈ r s) ∨
    ∃ h : x ≠ s,
      ∃ p : ℝ × Finset (Fin n), a ⟨x, h⟩ = some p ∧ y ∈ p.2

def Reachable {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (a : BidProfile n s) (y : Fin n) : Prop :=
  Relation.ReflTransGen (DiffusionStep r s a) s y

def ReachableWithout {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (a : BidProfile n s) (x y : Fin n) : Prop :=
  Relation.ReflTransGen (fun u v => v ≠ x ∧ DiffusionStep r s a u v) s y

def FeasibleProfile {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (a : BidProfile n s) : Prop :=
  AllowedProfile r s a ∧
    ∀ i : Buyer n s, ¬ Reachable r s a i.1 → a i = none

def DiffusionCritical {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (a : BidProfile n s) (i j : Buyer n s) : Prop :=
  i ≠ j ∧ a i ≠ none ∧ a j ≠ none ∧
    ¬ ReachableWithout r s a i.1 j.1

def InDiffusionSet {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (a : BidProfile n s) (i j : Buyer n s) : Prop :=
  j = i ∨ DiffusionCritical r s a i j

noncomputable def RestrictOutsideDi {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (a : BidProfile n s) (i : Buyer n s) : BidProfile n s :=
  fun j =>
    letI : Decidable (InDiffusionSet r s a i j) :=
      Classical.propDecidable (InDiffusionSet r s a i j)
    if InDiffusionSet r s a i j then (none : BidAction n) else a j

def ReportedValue {n : ℕ} (a : BidAction n) : ℝ :=
  match a with
  | none => 0
  | some p => p.1

def AllocationWeight {n : ℕ} {s : Fin n} (a : BidProfile n s)
    (q : Buyer n s → Bool) : ℝ :=
  ∑ i : Buyer n s, if q i then ReportedValue (a i) else (0 : ℝ)

def AllocationFeasibleAt {n : ℕ} {s : Fin n} (a : BidProfile n s)
    (q : Buyer n s → Bool) : Prop :=
  (∑ i : Buyer n s, if q i then (1 : ℕ) else 0) ≤ 1 ∧
    ∀ i : Buyer n s, q i = true → a i ≠ none

def EfficientAt {n : ℕ} {s : Fin n} (a : BidProfile n s)
    (q : Buyer n s → Bool) : Prop :=
  AllocationFeasibleAt a q ∧
    ∀ q' : Buyer n s → Bool,
      AllocationFeasibleAt a q' → AllocationWeight a q' ≤ AllocationWeight a q

def EfficientAllocation {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (alloc : BidProfile n s → Buyer n s → Bool) : Prop :=
  ∀ a : BidProfile n s, FeasibleProfile r s a → EfficientAt a (alloc a)

def VCGWelfare {n : ℕ} {s : Fin n}
    (alloc : BidProfile n s → Buyer n s → Bool) (a : BidProfile n s) : ℝ :=
  ∑ i : Buyer n s, if alloc a i then ReportedValue (a i) else (0 : ℝ)

noncomputable def VCGPayment {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (alloc : BidProfile n s → Buyer n s → Bool)
    (a : BidProfile n s) (i : Buyer n s) : ℝ :=
  match a i with
  | none => (0 : ℝ)
  | some _ =>
      let b : BidProfile n s := RestrictOutsideDi r s a i
      VCGWelfare alloc b -
        (VCGWelfare alloc a -
          (if alloc a i then ReportedValue (a i) else (0 : ℝ)))

def SellerRevenue {n : ℕ} {s : Fin n}
    (pay : BidProfile n s → Buyer n s → ℝ) (a : BidProfile n s) : ℝ :=
  ∑ i : Buyer n s, pay a i

def WeaklyBudgetBalanced {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (pay : BidProfile n s → Buyer n s → ℝ) : Prop :=
  ∀ a : BidProfile n s, FeasibleProfile r s a → 0 ≤ SellerRevenue pay a

def VCGMechanism {n : ℕ} (r : Fin n → Finset (Fin n)) (s : Fin n)
    (alloc : BidProfile n s → Buyer n s → Bool)
    (pay : BidProfile n s → Buyer n s → ℝ) : Prop :=
  EfficientAllocation r s alloc ∧
    ∀ a : BidProfile n s, FeasibleProfile r s a →
      ∀ i : Buyer n s, pay a i = VCGPayment r s alloc a i

def ModelConditions {n : ℕ} (s : Fin n) (r : Fin n → Finset (Fin n))
    (v : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, i ∉ r i) ∧
    (∀ i : Fin n, (r i).Nonempty) ∧
    (∀ i : Fin n, 0 ≤ v i) ∧
    v s = 0

def claim_1 : Prop :=
  ∃ (n : ℕ), ∃ (s : Fin n), ∃ (r : Fin n → Finset (Fin n)),
    ∃ (v : Fin n → ℝ),
      ∃ (alloc : BidProfile n s → Buyer n s → Bool),
        ∃ (pay : BidProfile n s → Buyer n s → ℝ),
          ModelConditions s r v ∧
          VCGMechanism r s alloc pay ∧
          ¬ WeaklyBudgetBalanced r s pay

end Audit.A2888s3
