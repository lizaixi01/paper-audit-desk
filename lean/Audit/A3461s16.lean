import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s16

def paperHypercube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := (Finset.univ.filter fun i : Fin n => x i ≠ y i).card = 1
  symm := ⟨by
    intro x y h
    have h' : (Finset.univ.filter fun i : Fin n => y i ≠ x i) =
        (Finset.univ.filter fun i : Fin n => x i ≠ y i) := by
      apply Finset.filter_congr
      intro i hi
      exact ne_comm
    rw [h']
    exact h⟩
  loopless := ⟨by
    intro x h
    simp at h⟩

def IsPaperDominating {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, v ∈ S ∨ ∃ w ∈ S, G.Adj v w

def IsPaperTotalDominating {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, ∃ w ∈ S, G.Adj v w

noncomputable def paperDominationNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset V, S.card = m ∧ IsPaperDominating G S}

noncomputable def paperTotalDominationNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset V, S.card = m ∧ IsPaperTotalDominating G S}

noncomputable def paperGamma (n : ℕ) : ℕ :=
  paperDominationNumber (paperHypercube n)

noncomputable def paperGammaT (n : ℕ) : ℕ :=
  paperTotalDominationNumber (paperHypercube n)

def claim_1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    paperGammaT (2 ^ k + 1) = 2 ^ (2 ^ k - k + 1) ∧
    paperGammaT (2 ^ k) = 2 ^ (2 ^ k - k)

end Audit.A3461s16
