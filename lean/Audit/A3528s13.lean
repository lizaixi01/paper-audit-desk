import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s13

open Matrix Finset

open scoped Classical in
noncomputable def matAdjC {V : Type} [DecidableEq V] (X : SimpleGraph V) : Matrix V V ℂ :=
  fun a b => if X.Adj a b then 1 else 0

def isAssocScheme {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (A : Fin (d + 1) → Matrix V V ℂ) : Prop :=
  A 0 = 1 ∧
  (∀ i, (A i)ᵀ = A i) ∧
  (∑ i, A i) = (fun _ _ => (1 : ℂ)) ∧
  (∀ i a b, A i a b = 0 ∨ A i a b = 1) ∧
  ∃ p : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℤ,
    ∀ i j, A i * A j = ∑ k, (p i j k : ℂ) • A k

def belongsToScheme {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (X : SimpleGraph V) (A : Fin (d + 1) → Matrix V V ℂ) : Prop :=
  ∃ c : Fin (d + 1) → ℂ, matAdjC X = ∑ i, c i • A i

def spectralDecomp {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (X : SimpleGraph V) (lam : Fin (d + 1) → ℝ)
    (E : Fin (d + 1) → Matrix V V ℂ) : Prop :=
  matAdjC X = ∑ j, (lam j : ℂ) • E j ∧
  (∑ j, E j) = 1 ∧
  (∀ j, E j * E j = E j) ∧
  (∀ j k, j ≠ k → E j * E k = 0) ∧
  (∀ j, (E j)ᵀ = E j) ∧
  (∀ j, E j ≠ 0)

noncomputable def quantumWalk {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (t : ℝ) : Matrix V V ℂ :=
  ∑' k : ℕ, ((Complex.I * (t : ℂ)) ^ k / (Nat.factorial k : ℂ)) • A ^ k

def perfectStateTransfer {V : Type} [Fintype V] [DecidableEq V]
    (X : SimpleGraph V) (t : ℝ) (u v : V) : Prop :=
  ∃ lam : ℂ, quantumWalk (matAdjC X) t *ᵥ Pi.single u (1 : ℂ) =
    lam • Pi.single v (1 : ℂ)

def isPermOrderTwoNoFixed {V : Type} [Fintype V] [DecidableEq V]
    (T : Matrix V V ℂ) : Prop :=
  (∀ a b, T a b = 0 ∨ T a b = 1) ∧
  (∀ a, ∑ b, T a b = 1) ∧
  (∀ b, ∑ a, T a b = 1) ∧
  T * T = 1 ∧
  (∀ a, T a a = 0)

def ordTwo (x : ℤ) : ℕ∞ :=
  if x = 0 then ⊤ else (padicValNat 2 x.natAbs : ℕ∞)

open scoped Classical in
noncomputable def intDiff {d : ℕ} (lam : Fin (d + 1) → ℝ) (k : Fin (d + 1)) : ℤ :=
  if h : ∃ m : ℤ, lam 0 - lam k = (m : ℝ) then Classical.choose h else 0

open scoped Classical in
noncomputable def alphaNat {d : ℕ} (lam : Fin (d + 1) → ℝ) : ℕ :=
  Finset.univ.gcd fun k => (intDiff lam k).natAbs

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (d : ℕ) (X : SimpleGraph V)
    (A : Fin (d + 1) → Matrix V V ℂ)
    (lam : Fin (d + 1) → ℝ)
    (E : Fin (d + 1) → Matrix V V ℂ),
    isAssocScheme A →
    belongsToScheme X A →
    StrictAnti lam →
    spectralDecomp X lam E →
    ∀ (t : ℝ) (u v : V), 0 ≤ t → u ≠ v →
      (perfectStateTransfer X t u v ↔
        (∀ j, ∃ m : ℤ, lam j = (m : ℝ)) ∧
        ∃ i : Fin (d + 1),
          A i u v = 1 ∧
          isPermOrderTwoNoFixed (A i) ∧
          (∀ j, A i * E j = E j →
            ordTwo (alphaNat lam : ℤ) < ordTwo (intDiff lam j)) ∧
          (∀ j, A i * E j ≠ E j →
            ordTwo (intDiff lam j) = ordTwo (alphaNat lam : ℤ)) ∧
          ∃ k : ℤ, Odd k ∧ t = (k : ℝ) * (Real.pi / (alphaNat lam : ℝ)))

end Audit.A3528s13
