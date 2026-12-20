import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s101

open scoped BigOperators
abbrev V (n : ℕ) := Fin n → ℝ
abbrev T3 (n : ℕ) := Fin n → Fin n → Fin n → ℝ
def symmetric {n : ℕ} (A : Fin n → Fin n → Fin n → ℚ) : Prop :=
  (∀ i j k,A i j k=A j i k) ∧ (∀ i j k,A i j k=A i k j)
def unit {n : ℕ} (u : V n) : Prop := ∑ i,(u i)^2=1
def eigenvalue {n : ℕ} (S : T3 n) (s : ℝ) : Prop :=
  ∃ u : V n,u≠0 ∧ ∀ k,∑ i,∑ j,S i j k*u i*u j=s*u k
def singularValue {n : ℕ} (S : T3 n) (s : ℝ) : Prop :=
  ∃ u v w : V n,u≠0 ∧ v≠0 ∧ w≠0 ∧
    (∀ i,∑ j,∑ k,S i j k*v j*w k=s*u i) ∧
    (∀ j,∑ i,∑ k,S i j k*u i*w k=s*v j) ∧
    (∀ k,∑ i,∑ j,S i j k*u i*v j=s*w k)
noncomputable def spectralNorm {n : ℕ} (S : T3 n) : ℝ :=
  sSup {s : ℝ | ∃ u v w : V n,u≠0 ∧ v≠0 ∧ w≠0 ∧
    s=|∑ i,∑ j,∑ k,S i j k*(u i*v j*w k)|/
      (Real.sqrt (∑ i,(u i)^2)*Real.sqrt (∑ j,(v j)^2)*Real.sqrt (∑ k,(w k)^2))}
noncomputable def error {n : ℕ} (S : T3 n) (s : ℝ) (u : Fin 3 → V n) : ℝ :=
  Real.sqrt (∑ idx : Fin 3 → Fin n,(S (idx 0) (idx 1) (idx 2)-s*(∏ k,u k (idx k)))^2)
def mixedErrors {n : ℕ} (S : T3 n) : Set ℝ :=
  {r | ∃ s : ℝ,0 ≤ s ∧ ∃ u : Fin 3 → V n,(∀ i,unit (u i)) ∧ r=error S s u}
def symErrors {n : ℕ} (S : T3 n) : Set ℝ :=
  {r | ∃ s : ℝ,0 ≤ s ∧ ∃ u : V n,unit u ∧ r=error S s (fun _ => u)}
def claim_1 : Prop :=
  ∀ n : ℕ,0 < n → ∀ A : Fin n → Fin n → Fin n → ℚ,symmetric A →
    let S : T3 n := fun i j k => (A i j k : ℝ)
    ∃ s : ℝ,0 ≤ s ∧
      IsGreatest {t | singularValue S t} s ∧ IsGreatest {t | eigenvalue S t} s ∧ s=spectralNorm S ∧
      ∃ (u : Fin 3 → V n) (v : V n),(∀ i,unit (u i)) ∧ unit v ∧
        IsLeast (mixedErrors S) (error S s u) ∧ IsLeast (symErrors S) (error S s (fun _ => v))

end Audit.A3816s101
