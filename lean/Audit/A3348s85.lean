import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s85

open Classical in
noncomputable def wordDist {K : Type*} {n : ℕ} (u v : Fin n → K) : ℕ :=
  (Finset.univ.filter (fun i => u i ≠ v i)).card

noncomputable def interpPoly {K : Type*} [Field K] {n : ℕ} (x u : Fin n → K) :
    Polynomial K :=
  ∑ i : Fin n,
    Polynomial.C (u i * (∏ j ∈ Finset.univ.erase i, (x i - x j))⁻¹) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (x j))

noncomputable def codeDist {K : Type*} [Field K] {n : ℕ} (x u : Fin n → K)
    (k : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ f : Polynomial K, f.natDegree < k ∧
    d = wordDist u (fun i => f.eval (x i))}

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (n k : ℕ) (x u : Fin n → K),
    Function.Injective x →
    0 < n → 1 ≤ k → k ≤ n →
    n ≤ Fintype.card K → Fintype.card K - 1 ≤ n → 5 < Fintype.card K →
    2 < k → k < Fintype.card K - 3 →
    k ≤ (interpPoly x u).natDegree → (interpPoly x u).natDegree ≤ n - 1 →
    (interpPoly x u).natDegree = k + 1 →
    codeDist x u k ≠ n - k

end Audit.A3348s85
