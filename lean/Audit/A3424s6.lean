import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s6

open scoped BigOperators Classical
def delta2 (q m : ℕ) : ℕ := (q-1)*q^(m-1)-1-q^((m-1)/2)
noncomputable def weight (F K : Type) [Field F] [Field K] [Fintype K] [Algebra F K]
    (q m : ℕ) (a b : K) : ℕ :=
  (Finset.univ.filter (fun x : K => x≠0 ∧ Algebra.trace F K
    (a*x^(1+q^((m-1)/2+1))+b*x)≠0)).card
noncomputable def quadratic {K : Type} [Field K] (x : K) : ℂ :=
  if x=0 then 0 else if ∃ y : K,y^2=x then 1 else -1
def equation {K : Type} [Field K] (q m : ℕ) (a b x : K) : Prop :=
  a^(q^((m+1)/2))*x^q+a*x+b^(q^((m+1)/2))=0
def claim_1 : Prop :=
  ∀ q m : ℕ,Nat.Prime q → Odd q → 4 ≤ m →
    ∀ (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K],
      Fintype.card F=q → Module.finrank F K=m →
      (Odd m → q%4=1 → ∀ a b : K,weight F K q m a b=delta2 q m+1 ↔
        a*b≠0 ∧ ∃ x0 : K,equation q m a b x0 ∧
          (∀ x : K,equation q m a b x → x=x0) ∧
          quadratic (-a)*quadratic (Algebra.trace F K (a*x0^(1+q^((m+1)/2))))=1) ∧
      (Odd m → q%4=3 → ∀ a b : K,weight F K q m a b=delta2 q m+1 ↔
        a*b≠0 ∧ ∃ x0 : K,equation q m a b x0 ∧
          (∀ x : K,equation q m a b x → x=x0) ∧
          Complex.I^(3*m+1)*quadratic (-a)*
            quadratic (Algebra.trace F K (a*x0^(1+q^((m+1)/2))))=1) ∧
      (Even m → ∀ a b : K,weight F K q m a b=delta2 q m+1 ↔
        a^(q^(m/2))+a≠0 ∧ b≠0 ∧
        Algebra.trace F K (a*b^(1+q^(m/2))/(a^(q^(m/2))+a)^2)≠0)

end Audit.A3424s6
