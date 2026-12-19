import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7663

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

/-- Hamming weight of a vector. -/
def hammingWeight {K ι : Type} [Zero K] [DecidableEq K] [Fintype ι] (v : ι → K) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

/-- Minimum Hamming distance of a linear code, with value n + 1 for the zero code. -/
noncomputable def minDist {K ι : Type} [Field K] [Fintype ι] [Finite K]
    (C : Submodule K (ι → K)) : ℕ := by
  classical
  haveI : Fintype (ι → K) := Fintype.ofFinite _
  exact ((Finset.univ.filter fun v : ι → K => v ∈ C ∧ v ≠ 0).image
    fun v => hammingWeight v).min.getD (Fintype.card ι + 1)

/-- A code is MDS when its minimum distance meets the Singleton bound. -/
def IsMDS {K ι : Type} [Field K] [Fintype ι] [Finite K]
    (C : Submodule K (ι → K)) : Prop :=
  minDist C = Fintype.card ι + 1 - Module.finrank K C

/-- Puncturing a code on one coordinate set per repair set. -/
def puncture {K : Type} [Field K] {m a : ℕ} (C : Submodule K (Fin m × Fin a → K))
    (R : Fin m → Finset (Fin a)) :
    Submodule K ({p : Fin m × Fin a // p.2 ∈ R p.1} → K) where
  carrier := {y | ∃ c ∈ C, ∀ p, y p = c p.1}
  zero_mem' := ⟨0, C.zero_mem, by intro p; simp⟩
  add_mem' := by
    rintro y z ⟨c, hc, hy⟩ ⟨c', hc', hz⟩
    exact ⟨c + c', C.add_mem hc hc', by intro p; simp [hy p, hz p]⟩
  smul_mem' := by
    rintro x y ⟨c, hc, hy⟩
    exact ⟨x • c, C.smul_mem x hc, by intro p; simp [hy p]⟩

/-- The (n,r,h,delta,q)-MR property for the m x (r+delta-1) array of repair sets:
positive dimension, (r,delta)-locality on every repair set, and MDS after puncturing
any r coordinates in each repair set. -/
def IsMRCode {K : Type} [Field K] [Finite K] (m r δ hh : ℕ)
    (C : Submodule K (Fin m × Fin (r + δ - 1) → K)) : Prop :=
  Module.finrank K C = m * r - hh ∧
  0 < Module.finrank K C ∧
  (∀ i : Fin m,
    δ ≤ minDist (puncture C (fun i' => if i' = i then Finset.univ else ∅))) ∧
  (∀ R : Fin m → Finset (Fin (r + δ - 1)), (∀ i, (R i).card = r) →
    IsMDS (puncture C R))

/-- Theorem 2 for the construction code: it is an MR code and its minimum Hamming
distance is the printed formula. -/
def claim_2 : Prop :=
  ∀ (F K : Type) [Field F] [Finite F] [Field K] [Finite K] (ι : F →+* K)
    (hh r δ m : ℕ), 0 < r → 0 < m →
    Nat.card K = (Nat.card F) ^ hh →
    max (r + δ) (m + 1) ≤ Nat.card F →
    ∀ αs : Fin (r + δ - 1) → F, Function.Injective αs → (∀ j, αs j ≠ 0) →
    ∀ Γ : Fin hh → K,
      (∀ c : Fin hh → F, (∑ u, ι (c u) * Γ u) = 0 → ∀ u, c u = 0) →
      (∀ x : K, ∃ c : Fin hh → F, x = ∑ u, ι (c u) * Γ u) →
    ∀ γ : K, IsPrimitiveRoot γ (Nat.card K - 1) →
      let C := (constrMat ι hh δ m (r + δ - 1) Γ αs γ).mulVecLin.ker
      IsMRCode m r δ hh C ∧ minDist C = (hh / r + 1) * (δ - 1) + hh + 1

end Audit.A7663
