import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3806s9

def HasSmallDependency {q n k : Type*} [Field q] [Fintype q]
    (c : n → (k → q)) (S : Finset n) : Prop :=
  ∃ a : n → q, (∑ i ∈ S, a i • c i) = 0 ∧ ∀ i ∈ S, a i ≠ 0

def HasNonzeroDependency {q n k : Type*} [Field q] [Fintype q]
    (c : n → (k → q)) (S : Finset n) : Prop :=
  ∃ a : n → q, (∑ i ∈ S, a i • c i) = 0 ∧ ∃ i ∈ S, a i ≠ 0

def PointLocalWithin {q n k : Type*} [Field q] [Fintype q]
    (c : n → (k → q)) (r : ℕ) (i : n) : Prop :=
  ∃ S : Finset n, i ∈ S ∧ S.card ≤ r + 1 ∧ HasSmallDependency c S

def InformationLocality {q n k : Type*} [Field q] [Fintype q]
    [Fintype n] [Fintype k] (c : n → (k → q)) (r : ℕ) : Prop :=
  ∃ I : Finset n, I.card = Fintype.card k ∧
    (∑ i ∈ I, (Submodule.span q {c i})) = ⊤ ∧
    ∀ i ∈ I, PointLocalWithin c r i

def FullLocality {q n k : Type*} [Field q] [Fintype q]
    (c : n → (k → q)) (r : ℕ) : Prop :=
  ∀ i, PointLocalWithin c r i

def IsLinearCode {q n k : Type*} [Field q] [Fintype q]
    [Fintype n] [Fintype k] (c : n → (k → q)) (d : ℕ) : Prop :=
  (∑ i, Submodule.span q {c i}) = ⊤ ∧
  (∀ S : Finset n, S.card < d → ¬ HasNonzeroDependency c S) ∧
  ∃ S : Finset n, S.card = d ∧ HasNonzeroDependency c S

def claim_1 : Prop :=
  ∀ (n k r d : ℕ) (q : Type*) [Field q] [Fintype q] [Fact (IsField q)],
    2 < d → d < r + 3 → r ∣ k →
    n = k + k / r + d - 2 →
    ¬ ∃ c : Fin n → (Fin k → q),
      IsLinearCode c d ∧ InformationLocality c r ∧ FullLocality c r

end Audit.A3806s9
