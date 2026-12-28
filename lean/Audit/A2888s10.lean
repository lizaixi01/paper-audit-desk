import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2888s10

open scoped BigOperators

abbrev Val := {x : ℝ // 0 ≤ x}

abbrev Buyer (n : ℕ) (s : Fin n) := {i : Fin n // i ≠ s}

abbrev Profile (n : ℕ) (s : Fin n) :=
  (i : Buyer n s) → Option (Val × Finset (Fin n))

def Nonnull {n : ℕ} {s : Fin n} (a : Profile n s) (i : Buyer n s) : Prop :=
  ∃ x : Val × Finset (Fin n), a i = some x

def ReportedVal {n : ℕ} {s : Fin n} (a : Profile n s) (i : Buyer n s) : ℝ :=
  match a i with
  | none => 0
  | some x => x.1.1

def ValidActions {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (a : Profile n s) : Prop :=
  ∀ (i : Buyer n s) (w : Val) (R : Finset (Fin n)),
    a i = some (w, R) → R ⊆ r i.1

def Step {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (a : Profile n s) (x y : Fin n) : Prop :=
  (x = s ∧ y ∈ r s) ∨
    ∃ (hx : x ≠ s) (w : Val) (R : Finset (Fin n)),
      a ⟨x, hx⟩ = some (w, R) ∧ y ∈ R

def Reach {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (a : Profile n s) (x y : Fin n) : Prop :=
  Relation.ReflTransGen (Step r a) x y

def ReachWithout {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (a : Profile n s) (k x y : Fin n) : Prop :=
  Relation.ReflTransGen
    (fun (u v : Fin n) => u ≠ k ∧ v ≠ k ∧ Step r a u v) x y

def Feasible {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (a : Profile n s) : Prop :=
  ValidActions r a ∧
    ∀ i : Buyer n s, Nonnull a i → Reach r a s i.1

noncomputable def Transform {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (a : Profile n s) : Profile n s :=
  letI := Classical.propDecidable
  fun i => if Reach r a s i.1 then a i else none

def IsCritical {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (a : Profile n s) (i j : Buyer n s) : Prop :=
  i ≠ j ∧ Nonnull a i ∧ Nonnull a j ∧
    ¬ ReachWithout r a i.1 s j.1

def InD {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (a : Profile n s) (i j : Buyer n s) : Prop :=
  j = i ∨ IsCritical r a i j

noncomputable def RemoveD {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (a : Profile n s) (i : Buyer n s) : Profile n s :=
  letI := Classical.propDecidable
  fun j => if InD r a i j then none else a j

abbrev FeasibleProfile (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n)) :=
  {a : Profile n s // Feasible r a}

abbrev Alloc (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n)) :=
  Buyer n s → FeasibleProfile n s r → Bool

abbrev Payment (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n)) :=
  Buyer n s → FeasibleProfile n s r → ℝ

def Utility {n : ℕ} {s : Fin n} {r : Fin n → Finset (Fin n)}
    (vi : ℝ) (π : Alloc n s r) (p : Payment n s r)
    (a : FeasibleProfile n s r) (i : Buyer n s) : ℝ :=
  (if π i a then vi else 0) - p i a

def AllocFeasible {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (π : Alloc n s r) : Prop :=
  ∀ a : FeasibleProfile n s r,
    (∑ i : Buyer n s, if π i a then (1 : ℕ) else 0) ≤ 1 ∧
      ∀ i : Buyer n s, π i a = true → Nonnull a.1 i

noncomputable def Welfare {n : ℕ} {s : Fin n} {r : Fin n → Finset (Fin n)}
    (π : Alloc n s r) (a : FeasibleProfile n s r) : ℝ :=
  letI := Classical.propDecidable
  ∑ i : Buyer n s,
    if Nonnull a.1 i then (if π i a then ReportedVal a.1 i else 0) else 0

def EfficientAlloc {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (π : Alloc n s r) : Prop :=
  AllocFeasible r π ∧
    ∀ (a : FeasibleProfile n s r) (π' : Alloc n s r),
      AllocFeasible r π' → Welfare π' a ≤ Welfare π a

noncomputable def RemoveDProfile {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n))
    (a : FeasibleProfile n s r) (i : Buyer n s) : FeasibleProfile n s r :=
  letI := Classical.propDecidable
  if h : Feasible r (RemoveD r a.1 i) then
    ⟨RemoveD r a.1 i, h⟩
  else
    a

noncomputable def WOutside {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (π : Alloc n s r)
    (i : Buyer n s) (a : FeasibleProfile n s r) : ℝ :=
  letI := Classical.propDecidable
  let b := RemoveDProfile r a i
  ∑ j : Buyer n s,
    if InD r a.1 i j then 0 else
      if Nonnull b.1 j then (if π j b then ReportedVal b.1 j else 0) else 0

noncomputable def VcgPayment {n : ℕ} {s : Fin n}
    (r : Fin n → Finset (Fin n)) (π : Alloc n s r)
    (i : Buyer n s) (a : FeasibleProfile n s r) : ℝ :=
  letI := Classical.propDecidable
  if Nonnull a.1 i then
    WOutside r π i a -
      (Welfare π a - (if π i a then ReportedVal a.1 i else 0))
  else
    0

def SetReport {n : ℕ} {s : Fin n} (a : Profile n s)
    (i : Buyer n s) (w : Val) (R : Finset (Fin n)) : Profile n s :=
  fun j => if j = i then some (w, R) else a j

def claim_1 : Prop :=
  ∀ (n : ℕ) (s : Fin n) (r : Fin n → Finset (Fin n)),
    (∀ i : Fin n, r i ⊆ Finset.univ.erase i) →
    (∀ i : Fin n, (r i).Nonempty) →
    ∀ (v : Fin n → Val), (v s).1 = 0 →
    ∀ (π : Alloc n s r), EfficientAlloc r π →
      ∀ (i : Buyer n s) (R : Finset (Fin n)) (b : Profile n s),
        R ⊆ r i.1 →
        ∀ (hFeas : Feasible r (SetReport b i (v i.1) R)),
          ∀ (w : Val) (hw : Feasible r (SetReport b i w R)),
            Utility ((v i.1).1) π (VcgPayment r π)
                ⟨SetReport b i w R, hw⟩ i ≤
              Utility ((v i.1).1) π (VcgPayment r π)
                ⟨SetReport b i (v i.1) R, hFeas⟩ i

end Audit.A2888s10
