import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s32

noncomputable def parityBracket (r : ℕ) : ℕ :=
  if Even r then 0 else 1

structure SignedCycle where
  vertices : ℕ
  negativeEdges : ℕ
  vertices_ge_three : 3 ≤ vertices
  negativeEdges_le_vertices : negativeEdges ≤ vertices

structure SignedToroidalGrid where
  left : SignedCycle
  right : SignedCycle

structure SignedLineGraph where
  adjacencyEigenvalue : ℕ → ℕ → ℝ
  laplacianEigenvalue : ℕ → ℕ → ℝ
  additionalAdjacencyMultiplicity : ℕ
  additionalLaplacianMultiplicity : ℕ
  energy : ℝ
  laplacianEnergy : ℝ

noncomputable def cycleAngle (size negativeEdges index : ℕ) : ℝ :=
  (((2 : ℝ) * index - parityBracket negativeEdges) * Real.pi) / size

noncomputable def lineGraph (G : SignedToroidalGrid) : SignedLineGraph where
  adjacencyEigenvalue := fun i j =>
    2 * (Real.cos (cycleAngle G.left.vertices G.left.negativeEdges i) +
      Real.cos (cycleAngle G.right.vertices G.right.negativeEdges j) - 1)
  laplacianEigenvalue := fun i j =>
    8 - 2 * (Real.cos (cycleAngle G.left.vertices G.left.negativeEdges i) +
      Real.cos (cycleAngle G.right.vertices G.right.negativeEdges j))
  additionalAdjacencyMultiplicity := G.left.vertices * G.right.vertices
  additionalLaplacianMultiplicity := G.left.vertices * G.right.vertices
  energy :=
    4 * (G.left.vertices * G.right.vertices) +
      2 * ∑ i ∈ Finset.Icc 1 G.left.vertices,
        ∑ j ∈ Finset.Icc 1 G.right.vertices,
          |Real.cos (cycleAngle G.left.vertices G.left.negativeEdges i) +
            Real.cos (cycleAngle G.right.vertices G.right.negativeEdges j) - 1|
  laplacianEnergy :=
    4 * (G.left.vertices * G.right.vertices) +
      2 * ∑ i ∈ Finset.Icc 1 G.left.vertices,
        ∑ j ∈ Finset.Icc 1 G.right.vertices,
          |Real.cos (cycleAngle G.left.vertices G.left.negativeEdges i) +
            Real.cos (cycleAngle G.right.vertices G.right.negativeEdges j) - 1|

noncomputable def claim_1 : Prop :=
  ∀ (G : SignedToroidalGrid),
    let m := G.left.vertices
    let n := G.right.vertices
    let r₁ := G.left.negativeEdges
    let r₂ := G.right.negativeEdges
    let L := lineGraph G
    (∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 n,
      L.adjacencyEigenvalue i j =
        2 * (Real.cos (cycleAngle m r₁ i) +
          Real.cos (cycleAngle n r₂ j) - 1)) ∧
    (∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 n,
      (i = m ∧ j = n ∧ Even r₁ ∧ Even r₂ ∧
        L.adjacencyEigenvalue i j = 2) ∨
        L.adjacencyEigenvalue i j < 2) ∧
    L.additionalAdjacencyMultiplicity = m * n ∧
    (∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 n,
      L.laplacianEigenvalue i j =
        8 - 2 * (Real.cos (cycleAngle m r₁ i) +
          Real.cos (cycleAngle n r₂ j))) ∧
    (∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 n,
      (i = m ∧ j = n ∧ Even r₁ ∧ Even r₂ ∧
        L.laplacianEigenvalue i j = 4) ∨
        L.laplacianEigenvalue i j > 4) ∧
    L.additionalLaplacianMultiplicity = m * n ∧
    L.energy =
      4 * (m * n) +
        2 * ∑ i ∈ Finset.Icc 1 m,
          ∑ j ∈ Finset.Icc 1 n,
            |Real.cos (cycleAngle m r₁ i) +
              Real.cos (cycleAngle n r₂ j) - 1| ∧
    L.laplacianEnergy =
      4 * (m * n) +
        2 * ∑ i ∈ Finset.Icc 1 m,
          ∑ j ∈ Finset.Icc 1 n,
            |Real.cos (cycleAngle m r₁ i) +
              Real.cos (cycleAngle n r₂ j) - 1|

end Audit.A3636s32
