import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3748s51

open scoped BigOperators

variable {K : Type*} [Field K] [Fintype K]

noncomputable def paperRank {n k : ℕ} (C : Fin n → (Fin k → K)) (S : Finset (Fin n)) : ℕ :=
  Module.finrank K (Submodule.span K (C '' (S : Set (Fin n))))

noncomputable def paperLocalityAux {n k : ℕ} (C : Fin n → (Fin k → K)) (c : Fin k → K) : Set ℕ :=
  {m | ∃ (R : Finset (Fin n)) (μ : Fin n → K),
    R.card = m ∧ c = ∑ i ∈ R, μ i • C i}

noncomputable def paperLocality {n k : ℕ} (C : Fin n → (Fin k → K)) (i : Fin n) : ℕ :=
  sInf (paperLocalityAux C (C i))

def paperHasInformationLocality {n k : ℕ} (C : Fin n → (Fin k → K)) (r : ℕ) : Prop :=
  ∃ I : Finset (Fin n),
    I.card = k ∧ paperRank C I = k ∧ ∀ i ∈ I, paperLocality C i ≤ r

def paperHasDistance {n k : ℕ} (C : Fin n → (Fin k → K)) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), paperRank C S ≤ k - 1 → S.card ≤ n - d

def paperIsSystematic {n k : ℕ} (C : Fin n → (Fin k → K)) : Prop :=
  ∃ e : Fin k ↪ Fin n, ∀ i j, C (e i) j = if j = i then 1 else 0

def paperIsOptimal {n k : ℕ} (C : Fin n → (Fin k → K)) (r d : ℕ) : Prop :=
  paperHasInformationLocality C r ∧ paperHasDistance C d ∧
    n = k + (k + r - 1) / r + d - 2

def claim_1 : Prop :=
  ∀ (n k r d : ℕ) (C : Fin n → (Fin k → K)),
    r < d + 3 → r < k → r ∣ k →
    n = k + k / r + d - 2 →
    paperIsSystematic C →
    paperIsOptimal C r d →
    ∃ I Cp Cpp : Finset (Fin n),
      Disjoint I Cp ∧ Disjoint I Cpp ∧ Disjoint Cp Cpp ∧
      I ∪ Cp ∪ Cpp = Finset.univ ∧
      (∀ i ∈ I, paperLocality C i = r) ∧
      (∀ i ∈ Cp, paperLocality C i = r) ∧
      (∀ i ∈ Cpp, r < paperLocality C i)

end Audit.A3748s51
