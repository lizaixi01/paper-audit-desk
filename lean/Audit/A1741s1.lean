import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1741s1

def validGraph {n : ℕ} (A : Fin n → Fin n → Bool) : Prop :=
  (∀ i,A i i=false) ∧ (∀ i j,A i j=A j i)
def degree {n : ℕ} (A : Fin n → Fin n → Bool) (i : Fin n) : ℕ := ((List.finRange n).filter (A i)).length
def mono {n N : ℕ} (A : Fin n → Fin n → Bool) (paint : Fin N → Fin N → Bool) : Prop :=
  ∃ f : Fin n → Fin N, Function.Injective f ∧ ∃ c : Bool, ∀ i j, A i j=true → paint (f i) (f j)=c
def claim_1 : Prop := ∃ c : ℝ, ∀ (n D N : ℕ) (A : Fin n → Fin n → Bool),
  validGraph A → (∀ i, degree A i≤D) → (∃ i, degree A i=D) →
  (2:ℝ)^(c*(D:ℝ)*Real.logb 2 D)*(n:ℝ) ≤ (N:ℝ) →
  ∀ paint : Fin N → Fin N → Bool, (∀ u v, paint u v=paint v u) → mono A paint

end Audit.A1741s1
