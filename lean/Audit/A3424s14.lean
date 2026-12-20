import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s14

open scoped BigOperators Classical
def delta2 (q m : ℕ) : ℕ := (q-1)*q^(m-1)-1-q^((m-1)/2)
def delta3 (q m : ℕ) : ℕ := (q-1)*q^(m-1)-1-q^((m+1)/2)
noncomputable def generator (F : Type) [Field F] {K : Type} [Field K] [Algebra F K]
    (a : K) (d : ℕ) : Polynomial F :=
  (Polynomial.X-1)*(Finset.Ico 1 d).lcm (fun i => minpoly F (a^i))
noncomputable def vectorPolynomial {F : Type} [Field F] {n : ℕ} (c : Fin n → F) : Polynomial F :=
  ∑ j,Polynomial.C (c j)*Polynomial.X^j.val
def code {F K : Type} [Field F] [Field K] [Algebra F K] (a : K) (n d : ℕ) : Set (Fin n → F) :=
  {c | generator F a d ∣ vectorPolynomial c}
noncomputable def wt {F : Type} [Field F] {n : ℕ} (c : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => c i≠0)).card
def minDist {F : Type} [Field F] {n : ℕ} (C : Set (Fin n → F)) (d : ℕ) : Prop :=
  (∀ c∈C,c≠0 → d≤wt c) ∧ (∃ c∈C,c≠0 ∧ wt c=d)
def maxWeight {F : Type} [Field F] {n : ℕ} (C : Set (Fin n → F)) (d : ℕ) : Prop :=
  (∀ c∈C,c≠0 → wt c≤d) ∧ (∃ c∈C,c≠0 ∧ wt c=d)
def claim_1 : Prop :=
  ∀ q m : ℕ,5 ≤ m →
    ∀ (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (a : K),
      Fintype.card F=q → Module.finrank F K=m → IsPrimitiveRoot a (q^m-1) →
      (∀ lo hi : ℕ,minDist (code (F:=F) a (q^m-1) (delta2 q m)) lo →
        maxWeight (code (F:=F) a (q^m-1) (delta2 q m)) hi →
        ((q:ℚ)-1)/(q:ℚ)<(lo:ℚ)/(hi:ℚ)) ∧
      (∀ lo hi : ℕ,minDist (code (F:=F) a (q^m-1) (delta3 q m)) lo →
        maxWeight (code (F:=F) a (q^m-1) (delta3 q m)) hi →
        ((q:ℚ)-1)/(q:ℚ)<(lo:ℚ)/(hi:ℚ))

end Audit.A3424s14
