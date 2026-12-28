import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2888s15

open Classical

def ModelProfile (l : ℕ) := Fin l → Option (ℝ × Finset (Fin (l + 1)))

def ModelAllocation (l : ℕ) := ModelProfile l → Fin l → Bool

def ModelPayment (l : ℕ) := ModelProfile l → Fin l → ℝ

def lineSeller (l : ℕ) : Fin (l + 1) := ⟨0, Nat.succ_pos l⟩

def modelBuyerAgent {l : ℕ} (i : Fin l) : Fin (l + 1) :=
  ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

def lineNeighborSet (l : ℕ) (u : Fin (l + 1)) : Finset (Fin (l + 1)) :=
  Finset.univ.filter (fun v : Fin (l + 1) => v.val + 1 = u.val ∨ u.val + 1 = v.val)

noncomputable def lineValuation (l : ℕ) (i : Fin l) : ℝ :=
  if i.val + 1 = l then 1 else 0

noncomputable def lineProfile (l : ℕ) : ModelProfile l :=
  fun i : Fin l => some (lineValuation l i, lineNeighborSet l (modelBuyerAgent i))

def ModelValidProfile (l : ℕ) (a : ModelProfile l) : Prop :=
  ∀ i : Fin l,
    a i = none ∨
      ∃ v : ℝ, ∃ R : Finset (Fin (l + 1)),
        a i = some (v, R) ∧ 0 ≤ v ∧ R ⊆ lineNeighborSet l (modelBuyerAgent i)

def infoStep (l : ℕ) (a : ModelProfile l) (u v : Fin (l + 1)) : Prop :=
  (u = lineSeller l ∧ v ∈ lineNeighborSet l (lineSeller l)) ∨
    ∃ i : Fin l, ∃ w : ℝ, ∃ R : Finset (Fin (l + 1)),
      a i = some (w, R) ∧ u = modelBuyerAgent i ∧ v ∈ R

def reachable (l : ℕ) (a : ModelProfile l) (u v : Fin (l + 1)) : Prop :=
  Relation.ReflTransGen (infoStep l a) u v

def reachableAvoiding (l : ℕ) (a : ModelProfile l) (i : Fin l)
    (u v : Fin (l + 1)) : Prop :=
  Relation.ReflTransGen
    (fun (x : Fin (l + 1)) (y : Fin (l + 1)) =>
      infoStep l a x y ∧ x ≠ modelBuyerAgent i ∧ y ≠ modelBuyerAgent i)
    u v

def feasibleProfile (l : ℕ) (a : ModelProfile l) : Prop :=
  ModelValidProfile l a ∧
    ∀ i : Fin l, ¬ reachable l a (lineSeller l) (modelBuyerAgent i) → a i = none

def diffusionCriticalNode (l : ℕ) (a : ModelProfile l) (i j : Fin l) : Prop :=
  i ≠ j ∧ a i ≠ none ∧ a j ≠ none ∧
    reachable l a (lineSeller l) (modelBuyerAgent j) ∧
    ¬ reachableAvoiding l a i (lineSeller l) (modelBuyerAgent j)

noncomputable def sSet (l : ℕ) (a : ModelProfile l) (i : Fin l) : Finset (Fin l) :=
  Finset.univ.filter (fun j : Fin l => diffusionCriticalNode l a i j)

noncomputable def dSet (l : ℕ) (a : ModelProfile l) (i : Fin l) : Finset (Fin l) :=
  insert i (sSet l a i)

noncomputable def profileOutsideD (l : ℕ) (a : ModelProfile l) (i : Fin l) : ModelProfile l :=
  fun j : Fin l => if j ∈ dSet l a i then none else a j

noncomputable def reportedValuation (l : ℕ) (a : ModelProfile l) (i : Fin l) : ℝ :=
  match a i with
  | none => 0
  | some p => p.1

noncomputable def allocationValue (l : ℕ) (π : ModelAllocation l)
    (a : ModelProfile l) (i : Fin l) : ℝ :=
  if π a i then 1 else 0

noncomputable def welfare (l : ℕ) (π : ModelAllocation l) (a : ModelProfile l) : ℝ :=
  ∑ i ∈ (Finset.univ : Finset (Fin l)),
    if (a i).isSome then allocationValue l π a i * reportedValuation l a i else 0

def feasibleAllocation (l : ℕ) (π : ModelAllocation l) : Prop :=
  ∀ a : ModelProfile l, feasibleProfile l a →
    (∑ i ∈ (Finset.univ : Finset (Fin l)), allocationValue l π a i) ≤ 1 ∧
      ∀ i : Fin l, π a i = true → a i ≠ none

def efficientAllocation (l : ℕ) (π : ModelAllocation l) : Prop :=
  feasibleAllocation l π ∧
    ∀ a : ModelProfile l, feasibleProfile l a →
      ∀ σ : ModelAllocation l, feasibleAllocation l σ →
        welfare l π a ≥ welfare l σ a

noncomputable def vcgPayment (l : ℕ) (π : ModelAllocation l)
    (a : ModelProfile l) (i : Fin l) : ℝ :=
  welfare l π (profileOutsideD l a i) -
    (welfare l π a - allocationValue l π a i * reportedValuation l a i)

noncomputable def sellerRevenue (l : ℕ) (p : ModelPayment l) (a : ModelProfile l) : ℝ :=
  ∑ i ∈ (Finset.univ : Finset (Fin l)), p a i

def isFarBuyer (l : ℕ) (i : Fin l) : Prop :=
  i.val + 1 = l

def lineVCGRevenueStatement (l : ℕ) (π : ModelAllocation l) : Prop :=
  feasibleProfile l (lineProfile l) ∧
    (∀ i : Fin l, isFarBuyer l i →
      π (lineProfile l) i = true ∧ vcgPayment l π (lineProfile l) i = 0) ∧
    (∀ i : Fin l, ¬ isFarBuyer l i →
      π (lineProfile l) i = false ∧ vcgPayment l π (lineProfile l) i = -1) ∧
    sellerRevenue l (vcgPayment l π) (lineProfile l) = -((l : ℝ) - 1)

def claim_1 : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ π : ModelAllocation l,
    efficientAllocation l π → lineVCGRevenueStatement l π

end Audit.A2888s15
