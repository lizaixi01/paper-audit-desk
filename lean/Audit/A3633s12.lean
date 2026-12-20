import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3633s12

open scoped BigOperators

def law {A : Type} [Fintype A] (p : A → ℝ) : Prop := (∀ x,0≤p x) ∧ ∑ x,p x=1
def positive {A : Type} (p : A → ℝ) : Prop := ∀ x, 0<p x
noncomputable def loss {A : Type} (p q : A → ℝ) (x : A) : ℝ := Real.log (p x/q x)
noncomputable def expLoss {A : Type} [Fintype A] (p q : A → ℝ) : ℝ := ∑ x,p x*loss p q x
def divSubG {A : Type} [Fintype A] (p q : A → ℝ) (mu tau : ℝ) : Prop :=
  expLoss p q ≤ mu ∧ ∀ t : ℝ,
  (∑ x,p x*Real.exp (t*(loss p q x-expLoss p q))) ≤ Real.exp (t^2*tau^2/2)
def cdp {U A : Type} [DecidableEq U] [Fintype A] {n : ℕ} (M : (Fin n → U) → A → ℝ) (mu tau : ℝ) : Prop :=
  (∀ d, law (M d) ∧ positive (M d)) ∧ ∀ d d', hammingDist d d' = 1 → divSubG (M d) (M d') mu tau
def history {k : ℕ} {A : Fin k → Type} (i : Fin k) (x : (j : Fin k) → A j) :
    (j : Fin i.val) → A ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩ := fun j => x ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩
noncomputable def joint {k : ℕ} {A : Fin k → Type}
    (P : (i : Fin k) → ((j : Fin i.val) → A ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩) → A i → ℝ) (x : (i : Fin k) → A i) : ℝ :=
  ∏ i, P i (history i x) (x i)
def claim_1 : Prop := ∀ (k : ℕ) (mu tau : Fin k → ℝ), (∀ i,0 ≤ mu i) → (∀ i,0 ≤ tau i) →
  ∀ (U : Type) [DecidableEq U] (n : ℕ) (A : Fin k → Type) [∀ i,Fintype (A i)]
  (M : (i : Fin k) → ((j : Fin i.val) → A ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩) → (Fin n → U) → A i → ℝ)
  (x y : (i : Fin k) → ((j : Fin i.val) → A ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩) → (Fin n → U)),
  (∀ i h, cdp (M i h) (mu i) (tau i)) → (∀ i h, hammingDist (x i h) (y i h)=1) →
  divSubG (joint (fun i h => M i h (x i h))) (joint (fun i h => M i h (y i h))) (∑ i,mu i) (Real.sqrt (∑ i,(tau i)^2))

end Audit.A3633s12
