import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s23

def TensorOf (k n : ℕ) := (Fin k → Fin n) → ℝ

noncomputable def tensorAction {k n : ℕ} (hk : 0 < k) (T : TensorOf k n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ idx : Fin k → Fin n,
    if idx ⟨0, hk⟩ = i then
      T idx * ∏ j ∈ Finset.univ \ {⟨0, hk⟩}, x (idx j)
    else 0

noncomputable def identityTensor {k n : ℕ} (hk : 0 < k) : TensorOf k n :=
  fun idx => if ∀ j, idx j = idx ⟨0, hk⟩ then 1 else 0

noncomputable def diagTensor {k n : ℕ} (hk : 0 < k) (d : Fin n → ℕ) : TensorOf k n :=
  fun idx => if ∀ j, idx j = idx ⟨0, hk⟩ then (d (idx ⟨0, hk⟩) : ℝ) else 0

structure Hypergraph (n : ℕ) where
  edges : Finset (Finset (Fin n))

def vertexDegree {n : ℕ} (G : Hypergraph n) (i : Fin n) : ℕ :=
  (G.edges.filter (fun e => i ∈ e)).card

noncomputable def adjacencyTensor {k n : ℕ} (G : Hypergraph n) : TensorOf k n :=
  fun idx =>
    if Finset.image idx Finset.univ ∈ G.edges then
      1 / (Nat.factorial (k - 1) : ℝ)
    else 0

noncomputable def laplacianTensor {k n : ℕ} (hk : 0 < k) (G : Hypergraph n) : TensorOf k n :=
  fun idx => diagTensor hk (fun i => vertexDegree G i) idx - adjacencyTensor G idx

def isHEigenvalue {k n : ℕ} (hk : 0 < k) (T : TensorOf k n) (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧
    ∀ i, tensorAction hk (fun idx => lam * identityTensor hk idx - T idx) x i = 0

def cycleEdge {k n : ℕ} (hk : 3 ≤ k) (lbl : Fin 3 → Fin (k - 1) → Fin n) (j : Fin 3) :
    Finset (Fin n) :=
  insert (lbl (j + 1) ⟨0, by omega⟩) (Finset.image (lbl j) Finset.univ)

def isHypercycleSizeThree {k n : ℕ} (hk : 3 ≤ k) (G : Hypergraph n) : Prop :=
  ∃ lbl : Fin 3 → Fin (k - 1) → Fin n,
    Function.Bijective (fun p : Fin 3 × Fin (k - 1) => lbl p.1 p.2) ∧
    G.edges = {cycleEdge hk lbl 0, cycleEdge hk lbl 1, cycleEdge hk lbl 2}

noncomputable def claim_1 : Prop :=
  ∀ (k n : ℕ) (hk : 3 ≤ k) (hkn : k ≤ n) (G : Hypergraph n),
    Odd k →
    (∀ e ∈ G.edges, e.card = k) → G.edges.Nonempty →
    isHypercycleSizeThree (k := k) (n := n) hk G →
    ∀ lam : ℝ, lam ≠ 1 →
      (isHEigenvalue (k := k) (n := n) (show 0 < k by omega)
          (laplacianTensor (k := k) (n := n) (show 0 < k by omega) G) lam ↔
        lam = 2 ∨
        ((lam - 2) ^ 2 * (1 - lam) ^ (k - 2) - 1 = 0 ∧
          0 < lam ∧ lam < 1 ∧
          ∀ mu : ℝ,
            ((mu - 2) ^ 2 * (1 - mu) ^ (k - 2) - 1 = 0 → 0 < mu → mu < 1 → mu = lam)) ∨
        ((lam - 2) ^ 2 * (1 - lam) ^ (k - 2) - 2 * Real.rpow 4 ((k : ℝ)⁻¹) = 0 ∧
          0 < lam ∧ lam < 1 ∧
          ∀ mu : ℝ,
            ((mu - 2) ^ 2 * (1 - mu) ^ (k - 2) - 2 * Real.rpow 4 ((k : ℝ)⁻¹) = 0 →
              0 < mu → mu < 1 → mu = lam)) ∨
        (0 ≤ lam ∧ lam < 1 ∧
          ∃ s : ℝ,
            (s = Real.sqrt (1 - lam) ∨ s = -Real.sqrt (1 - lam)) ∧
            ((lam - 2) + s ^ (k - 2)) * (2 - lam) + 2 = 0))

end Audit.A2916s23
