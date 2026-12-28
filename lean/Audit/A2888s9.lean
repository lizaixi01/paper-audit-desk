import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2888s9

abbrev Buyers (n : ℕ) (s : Fin n) := {i : Fin n // i ≠ s}

abbrev AgentAction (n : ℕ) := Option (ℝ × Finset (Fin n))

abbrev AgentProfile (n : ℕ) (s : Fin n) := Buyers n s → AgentAction n

def SetNull {n : ℕ} {s : Fin n} (a : AgentProfile n s) (i : Buyers n s) : AgentProfile n s :=
  fun k => if k = i then none else a k

def Edge {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n)) (a : AgentProfile n s)
    (x y : Fin n) : Prop :=
  (x = s ∧ y ∈ r s) ∨
    (∃ hx : x ≠ s, ∃ p : ℝ × Finset (Fin n), a ⟨x, hx⟩ = some p ∧ y ∈ p.2)

def Receives {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n)) (a : AgentProfile n s)
    (j : Fin n) : Prop :=
  Relation.ReflTransGen (Edge r a) s j

def IsFeasible {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (a : AgentProfile n s) : Prop :=
  (∀ i : Buyers n s,
    match a i with
    | none => True
    | some p => 0 ≤ p.1 ∧ p.2 ⊆ r i.1) ∧
  (∀ i : Buyers n s, ¬ Receives r (SetNull a i) i.1 → a i = none)

def DiffusionCritical {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (a : AgentProfile n s) (i j : Buyers n s) : Prop :=
  i ≠ j ∧ a i ≠ none ∧ a j ≠ none ∧
    Receives r a j.1 ∧ ¬ Receives r (SetNull a i) j.1

def InD {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (a : AgentProfile n s) (i j : Buyers n s) : Prop :=
  j = i ∨ DiffusionCritical r a i j

noncomputable def RestrictOutsideD {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (a : AgentProfile n s) (i : Buyers n s) : AgentProfile n s :=
  fun j =>
    letI : Decidable (InD r a i j) := Classical.propDecidable (InD r a i j)
    if InD r a i j then none else a j

noncomputable def Welfare {n : ℕ} {s : Fin n} (a : AgentProfile n s)
    (π : AgentProfile n s → Buyers n s → Bool) : ℝ :=
  ∑ j : Buyers n s,
    (match a j with
    | none => (0 : ℝ)
    | some p => if π a j then p.1 else (0 : ℝ))

noncomputable def WelfareWithoutD {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (π : AgentProfile n s → Buyers n s → Bool) (a : AgentProfile n s) (i : Buyers n s) : ℝ :=
  Welfare (RestrictOutsideD r a i) π

noncomputable def IsFeasibleAllocation {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (π : AgentProfile n s → Buyers n s → Bool) : Prop :=
  ∀ a : AgentProfile n s, IsFeasible r a →
    (∑ i : Buyers n s, (if π a i then (1 : ℝ) else 0)) ≤ 1 ∧
    (∀ i : Buyers n s, π a i = true → a i ≠ none)

noncomputable def IsEfficientAllocation {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (π : AgentProfile n s → Buyers n s → Bool) : Prop :=
  IsFeasibleAllocation r π ∧
    (∀ a : AgentProfile n s, IsFeasible r a →
      ∀ π' : AgentProfile n s → Buyers n s → Bool,
        IsFeasibleAllocation r π' → Welfare a π' ≤ Welfare a π)

noncomputable def VCGPayment {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (π : AgentProfile n s → Buyers n s → Bool) (a : AgentProfile n s) (i : Buyers n s) : ℝ :=
  match a i with
  | none => (0 : ℝ)
  | some p =>
      WelfareWithoutD r π a i -
        (Welfare a π - (if π a i then (1 : ℝ) else 0) * p.1)

noncomputable def Utility {n : ℕ} {s : Fin n} (trueVal : ℝ)
    (π : AgentProfile n s → Buyers n s → Bool)
    (p : AgentProfile n s → Buyers n s → ℝ)
    (a : AgentProfile n s) (i : Buyers n s) : ℝ :=
  (if π a i then (1 : ℝ) else 0) * trueVal - p a i

noncomputable def IsIndividuallyRational {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (v : Fin n → ℝ)
    (π : AgentProfile n s → Buyers n s → Bool)
    (p : AgentProfile n s → Buyers n s → ℝ) : Prop :=
  ∀ (i : Buyers n s) (R : Finset (Fin n)),
    R ⊆ r i.1 →
      ∀ a : AgentProfile n s,
        IsFeasible r a →
        a i = some (v i.1, R) →
        0 ≤ Utility (v i.1) π p a i

noncomputable def VCGIsIndividuallyRational {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (v : Fin n → ℝ)
    (π : AgentProfile n s → Buyers n s → Bool) : Prop :=
  IsIndividuallyRational r v π (VCGPayment r π)

def claim_1 : Prop :=
  ∀ (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n)) (v : Fin n → ℝ)
    (π : AgentProfile n s → Buyers n s → Bool),
    (∀ i : Fin n, i ∉ r i) →
    (∀ i : Fin n, ∃ j : Fin n, j ∈ r i) →
    (∀ i : Fin n, 0 ≤ v i) →
    v s = 0 →
    IsEfficientAllocation r π →
    VCGIsIndividuallyRational r v π

end Audit.A2888s9
