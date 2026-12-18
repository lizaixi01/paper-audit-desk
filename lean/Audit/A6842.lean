import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6842

/-- Norm product in the D matrix. -/
def dNorm {K : Type} [CommRing K] (σ : K → K) (η : K) (s : ℕ) : K :=
  ∏ u ∈ Finset.range s, σ^[u] η

/-- Frobenius power map. -/
def frobPow {K : Type} [CommRing K] (q : ℕ) (x : K) : K := x ^ q

/-- The beta vector in the construction. -/
def constrBeta {F K : Type} [Field F] [Field K] (ι : F →+* K) (hh a δ : ℕ)
    (Γ : Fin hh → K) (αs : Fin a → F) : Fin a → K :=
  fun j => ∑ u : Fin hh, Γ u * (ι (αs j)) ^ (δ - 1 + u.val)

/-- The parity check matrix in the construction, entrywise. -/
noncomputable def constrMat {F K : Type} [Field F] [Finite F] [Field K] (ι : F →+* K)
    (hh δ m a : ℕ) (Γ : Fin hh → K) (αs : Fin a → F) (γ : K) :
    Matrix ((Fin m × Fin (δ - 1)) ⊕ Fin hh) (Fin m × Fin a) K :=
  Matrix.of fun row col =>
    match row with
    | Sum.inl bs => if col.1 = bs.1 then (ι (αs col.2)) ^ (bs.2.val) else 0
    | Sum.inr s => (frobPow (Nat.card F))^[s.val] (constrBeta ι hh a δ Γ αs col.2) *
        dNorm (frobPow (Nat.card F)) (γ ^ (col.1.val)) s.val

/-- Minimum Hamming distance of a submodule code, with value zero for the zero code. -/
noncomputable def codeMinDist {K ι : Type} [Field K] [Fintype ι] [Finite K]
    (C : Submodule K (ι → K)) : ℕ := by
  classical
  haveI : Fintype (ι → K) := Fintype.ofFinite _
  exact ((Finset.univ.filter fun v : ι → K => v ∈ C ∧ v ≠ 0).image
    fun v => (Finset.univ.filter fun i : ι => v i ≠ 0).card).min.getD 0

/-- Theorem 2 distance assertion for the construction code, in the context of the paper:
h = m * r - k with a positive dimension k (so h < m * r) and delta at least two. -/
def claim_2 : Prop :=
  ∀ (F K : Type) [Field F] [Finite F] [Field K] [Finite K] (ι : F →+* K)
    (hh r δ m : ℕ), 0 < hh → 0 < r → 2 ≤ δ → 0 < m →
    hh < m * r →
    Nat.card K = (Nat.card F) ^ hh →
    max (r + δ) (m + 1) ≤ Nat.card F →
    ∀ αs : Fin (r + δ - 1) → F, Function.Injective αs → (∀ j, αs j ≠ 0) →
    ∀ Γ : Fin hh → K,
      (∀ c : Fin hh → F, (∑ u, ι (c u) * Γ u) = 0 → ∀ u, c u = 0) →
      (∀ x : K, ∃ c : Fin hh → F, x = ∑ u, ι (c u) * Γ u) →
    ∀ γ : K, IsPrimitiveRoot γ (Nat.card K - 1) →
      codeMinDist ((constrMat ι hh δ m (r + δ - 1) Γ αs γ).mulVecLin.ker) =
        (hh / r + 1) * (δ - 1) + hh + 1

end Audit.A6842
