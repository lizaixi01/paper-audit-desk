import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2916s13

abbrev powerVertices {V : Type} (E : Finset (Finset V)) (k : ℕ) : Type :=
  V ⊕ (E × Fin (k - 2))

def powerEdges {V : Type} [DecidableEq V] (E : Finset (Finset V)) (k : ℕ) :
    Finset (Finset (powerVertices E k)) :=
  E.attach.image (fun e =>
    e.1.image Sum.inl ∪ Finset.univ.image (fun j => Sum.inr (e, j)))

def vertexDegree {W : Type} [DecidableEq W] (E : Finset (Finset W)) (v : W) : ℕ :=
  (E.filter (fun e => v ∈ e)).card

noncomputable def adjTensor {W : Type} [DecidableEq W] (E : Finset (Finset W)) (k : ℕ)
    (idx : Fin k → W) : ℝ :=
  if Finset.univ.image idx ∈ E then 1 / ((Nat.factorial (k - 1) : ℕ) : ℝ) else 0

noncomputable def diagDegTensor {W : Type} [DecidableEq W] (E : Finset (Finset W)) (k : ℕ)
    (idx : Fin k → W) : ℝ :=
  if hk : 0 < k then
    if ∀ j : Fin k, idx j = idx ⟨0, hk⟩ then (vertexDegree E (idx ⟨0, hk⟩) : ℝ) else 0
  else 0

noncomputable def laplacianTensor {W : Type} [DecidableEq W] (E : Finset (Finset W)) (k : ℕ)
    (idx : Fin k → W) : ℝ :=
  diagDegTensor E k idx - adjTensor E k idx

noncomputable def signlessLaplacianTensor {W : Type} [DecidableEq W] (E : Finset (Finset W)) (k : ℕ)
    (idx : Fin k → W) : ℝ :=
  diagDegTensor E k idx + adjTensor E k idx

noncomputable def tensorMul {W : Type} [Fintype W] [DecidableEq W] (k : ℕ)
    (T : (Fin k → W) → ℝ) (x : W → ℝ) (i : W) : ℝ :=
  if hk : 0 < k then
    ∑ j : Fin k → W,
      if j ⟨0, hk⟩ = i then
        T j * ∏ t : Fin (k - 1), x (j ⟨t.val + 1, by omega⟩)
      else 0
  else 0

def isHEigenvalue {W : Type} [Fintype W] [DecidableEq W] (k : ℕ)
    (T : (Fin k → W) → ℝ) (mu : ℝ) : Prop :=
  ∃ x : W → ℝ, (∃ v : W, x v ≠ 0) ∧ ∀ i : W, mu * (x i) ^ (k - 1) = tensorMul k T x i

noncomputable def largestHEigenvalue {W : Type} [Fintype W] [DecidableEq W] (k : ℕ)
    (T : (Fin k → W) → ℝ) : ℝ :=
  sSup {mu : ℝ | isHEigenvalue k T mu}

def starGraphEdges (d : ℕ) : Finset (Finset (Fin (d + 1))) :=
  Finset.univ.image (fun i : Fin d => ({0, i.succ} : Finset (Fin (d + 1))))

def cycleGraphEdges (d : ℕ) (hd : 0 < d) : Finset (Finset (Fin d)) :=
  Finset.univ.image (fun i : Fin d => ({i, ⟨(i.val + 1) % d, Nat.mod_lt _ hd⟩} : Finset (Fin d)))

def conjEvenForGraph {V : Type} [Fintype V] [DecidableEq V] (E : Finset (Finset V)) : Prop :=
  (∀ r : ℕ, 2 ≤ r →
    largestHEigenvalue (2 * r) (laplacianTensor (powerEdges E (2 * r)) (2 * r)) =
    largestHEigenvalue (2 * r) (signlessLaplacianTensor (powerEdges E (2 * r)) (2 * r))) ∧
  (∀ r : ℕ, 2 ≤ r →
    largestHEigenvalue (2 * (r + 1)) (laplacianTensor (powerEdges E (2 * (r + 1))) (2 * (r + 1))) <
    largestHEigenvalue (2 * r) (laplacianTensor (powerEdges E (2 * r)) (2 * r)))

def claim_1 : Prop :=
  (∀ d : ℕ, 1 ≤ d → conjEvenForGraph (starGraphEdges d)) ∧
  (∀ d : ℕ, ∀ (_hd : 3 ≤ d), conjEvenForGraph (cycleGraphEdges d (by omega)))

end Audit.A2916s13
