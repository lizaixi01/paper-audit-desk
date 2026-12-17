import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3808s6

open scoped BigOperators

abbrev WeightMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Edge (n : ℕ) := Fin n × Fin n

noncomputable def laplacian {n : ℕ} (W : WeightMatrix n) : WeightMatrix n :=
  Matrix.diagonal (fun u => ∑ v, W u v) - W

def vertexDifference {n : ℕ} (u v : Fin n) : Fin n → ℝ :=
  fun i => (if i = u then 1 else 0) - (if i = v then 1 else 0)

noncomputable def resistance {n : ℕ} (P : WeightMatrix n) (e : Edge n) : ℝ :=
  vertexDifference e.1 e.2 ⬝ᵥ P.mulVec (vertexDifference e.1 e.2)

noncomputable def edges {n : ℕ} (W : WeightMatrix n) : Finset (Edge n) :=
  open Classical in Finset.univ.filter (fun e => e.1 < e.2 ∧ 0 < W e.1 e.2)

noncomputable def samplingLaw {n : ℕ} (W : WeightMatrix n) (Z : Edge n → ℝ) (e : Edge n) : ℝ :=
  (W e.1 e.2 * Z e) / (∑ f ∈ edges W, W f.1 f.2 * Z f)

def approximation {n : ℕ} (W P : WeightMatrix n) (Z : Edge n → ℝ) (α : ℝ) : Prop :=
  (∀ e ∈ edges W, resistance P e / α ≤ Z e) ∧
    (∑ e ∈ edges W, W e.1 e.2 * Z e) ≤ α * (∑ e ∈ edges W, W e.1 e.2 * resistance P e)

noncomputable def sampledWeight {n q : ℕ} {W : WeightMatrix n} (p : Edge n → ℝ)
    (s : Fin q → ↥(edges W)) (e : Edge n) : ℝ :=
  (open Classical in
    ((Finset.univ.filter (fun i => (s i).val = e)).card : ℝ)) * W e.1 e.2 / ((q : ℝ) * p e)

noncomputable def energy {n : ℕ} (W : WeightMatrix n) (w : Edge n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ e ∈ edges W, w e * (x e.1 - x e.2) ^ 2

def printedGuarantee {n q : ℕ} {W : WeightMatrix n} (p : Edge n → ℝ) (s : Fin q → ↥(edges W))
    (δ : ℝ) : Prop :=
  ∀ x : Fin n → ℝ,
    (1 - δ) * energy W (sampledWeight p s) x ≤ energy W (fun e => W e.1 e.2) x ∧
    energy W (fun e => W e.1 e.2) x ≤ (1 + δ) * energy W (sampledWeight p s) x

noncomputable def successMass {n q : ℕ} (W : WeightMatrix n) (Z : Edge n → ℝ) (δ : ℝ) : ℝ :=
  open Classical in
  ∑ s : Fin q → ↥(edges W),
    if printedGuarantee (samplingLaw W Z) s δ then ∏ i, samplingLaw W Z (s i).val else 0

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ n ≥ N, ∀ W : WeightMatrix n,
    0 < n → (∀ u v, W u v = W v u) → (∀ v, W v v = 0) → (∀ u v, 0 ≤ W u v) →
    (∀ u v, Relation.ReflTransGen (fun a b => 0 < W a b) u v) →
    ∀ P : WeightMatrix n,
      let L := laplacian W
      L * P * L = L → P * L * P = P →
      (L * P).transpose = L * P → (P * L).transpose = P * L →
      ∀ (ε α : ℝ), 1 / Real.sqrt (n : ℝ) < ε → ε ≤ 1 → 1 ≤ α →
      ∀ Z : Edge n → ℝ, approximation W P Z α →
      ∀ q : ℕ, 0 < q → (q : ℝ) = 9 * C ^ 2 * n * Real.log n / ε ^ 2 →
        (1 / 2 : ℝ) ≤ successMass (q := q) W Z (ε * α)

end Audit.A3808s6
