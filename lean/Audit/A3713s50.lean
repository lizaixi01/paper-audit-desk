import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3713s50

open scoped BigOperators Classical

noncomputable def weight {K I : Type} [Field K] [Fintype I] (v : I → K) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

def encode {K I : Type} [Field K] {k : ℕ}
    (columns : I → Fin k → K) (message : Fin k → K) : I → K :=
  fun i => ∑ j, columns i j * message j

def distance {K I : Type} [Field K] [Fintype I] {k : ℕ}
    (columns : I → Fin k → K) (d : ℕ) : Prop :=
  (∀ x : Fin k → K, x ≠ 0 → d ≤ weight (encode columns x)) ∧
  ∃ x : Fin k → K, x ≠ 0 ∧ weight (encode columns x) = d

def localRecover {K I : Type} [Field K] [DecidableEq I] {k : ℕ}
    (columns : I → Fin k → K) (i : I) (r : ℕ) : Prop :=
  ∃ J : Finset I, i ∉ J ∧ J.card ≤ r ∧
    ∃ coeff : I → K, columns i = ∑ j ∈ J, coeff j • columns j

def locality {K I : Type} [Field K] [DecidableEq I] {k : ℕ}
    (columns : I → Fin k → K) (r : ℕ) : Prop :=
  ∃ S : Finset I, Submodule.span K (columns '' (S : Set I)) = ⊤ ∧
    ∀ i ∈ S, localRecover columns i r

def code {K I : Type} [Field K] [Fintype I] {k : ℕ}
    (columns : I → Fin k → K) (d : ℕ) : Prop :=
  0 < k ∧ 0 < d ∧ Submodule.span K (columns '' (↑(Finset.univ : Finset I) : Set I)) = ⊤ ∧ distance columns d

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (I : Type) [Fintype I] [DecidableEq I]
    (k : ℕ) (columns : I → Fin k → K) (d r : ℕ),
    code columns d → 0 < r → locality columns r → ¬ r ∣ k →
    ∃ (m : ℕ) (J : Type) (_ : Fintype J) (_ : DecidableEq J) (columns' : J → Fin m → K),
      k < m ∧ (Fintype.card J : ℤ) - (m : ℤ) = (Fintype.card I : ℤ) - (k : ℤ) ∧
      code columns' d ∧ locality columns' r

end Audit.A3713s50
