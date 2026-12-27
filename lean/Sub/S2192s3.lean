import Mathlib
import Audit.A2192
import Audit.A2192s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2192s3

open scoped Classical
open Audit.A2192 Audit.A2192s3

theorem treeMatrixEq (n : ℕ) (G : SimpleGraph (Fin n)) (a : ℝ) :
    Aalpha G a = matAα G a := by
  have hd : degreeMatrix G = matDeg G := by
    unfold degreeMatrix matDeg
    congr 1
    funext i
    change (Nat.card (G.neighborSet i) : ℝ) = _
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  have ha : adjacencyMatrix G = matAdj G := by
    ext i j
    simp [adjacencyMatrix, matAdj, SimpleGraph.adjMatrix_apply]
  rw [Aalpha, matAα, hd, ha]

theorem treeRadius (n : ℕ) (G : SimpleGraph (Fin n)) (a : ℝ) :
    Audit.A2192s3.spectralRadius (Aalpha G a) =
      Audit.A2192.spectralRadius (matAα G a) := by
  rw [treeMatrixEq]
  let M := matAα G a
  have hm : M.IsHermitian := by
    apply Matrix.isHermitian_iff_isSymm.mpr
    exact ((Matrix.isSymm_diagonal (fun i : Fin n => (G.degree i : ℝ))).smul a).add
      ((G.isSymm_adjMatrix (α := ℝ)).smul (1 - a))
  unfold Audit.A2192s3.spectralRadius Audit.A2192.spectralRadius
  apply congrArg sSup
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨x,v,hv,h,rfl⟩
    have hEig : Module.End.HasEigenvalue M.toLin' x := by
      rw [Module.End.hasEigenvalue_iff]
      have hv' : v ∈ Module.End.eigenspace M.toLin' x := Module.End.mem_eigenspace_iff.mpr h
      intro hu
      rw [hu, Submodule.mem_bot] at hv'
      exact hv hv'
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin'] at hEig
    refine ⟨algebraMap ℝ ℂ x, ?_, by simp⟩
    exact hEig.map (algebraMap ℝ ℂ)
  · rintro ⟨z,hz,rfl⟩
    change (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot z at hz
    rw [hm.charpoly_eq, Polynomial.map_prod, Polynomial.isRoot_prod] at hz
    obtain ⟨i, _, hi⟩ := hz
    have he : z = (hm.eigenvalues i : ℂ) := by
      simpa [Polynomial.IsRoot,sub_eq_zero] using hi
    have hroot : M.charpoly.IsRoot (hm.eigenvalues i) := by
      rw [hm.charpoly_eq, Polynomial.isRoot_prod]
      exact ⟨i, Finset.mem_univ _, by simp [Polynomial.IsRoot]⟩
    rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hroot
    obtain ⟨v,hv⟩ := hroot.exists_hasEigenvector
    exact ⟨hm.eigenvalues i,v,hv.2,Module.End.mem_eigenspace_iff.mp hv.1,by simp [he]⟩

theorem treeConn (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    connectedGraph G ↔ G.Connected := by
  constructor
  · intro h
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    exact ⟨fun i j => (SimpleGraph.reachable_iff_reflTransGen _ _).mpr (h i j)⟩
  · exact fun h i j => (SimpleGraph.reachable_iff_reflTransGen _ _).mp (h.preconnected i j)

theorem treeIso (n : ℕ) (G : SimpleGraph (Fin n)) :
    isomorphicToPath G ↔ Nonempty (G ≃g SimpleGraph.pathGraph n) := by
  constructor
  · rintro ⟨e,he⟩
    exact ⟨⟨e, fun {i j} => (he i j).symm⟩⟩
  · rintro ⟨e⟩
    exact ⟨e.toEquiv, fun i j => e.map_rel_iff.symm⟩

theorem solution : Audit.A2192.claim_3 ↔ Audit.A2192s3.claim_1 := by
  constructor
  · intro h n hn G a ha hg
    rw [treeRadius, treeRadius, treeIso]
    exact h n G a hn ((treeConn n G hn).mp hg) ha.1 ha.2
  · intro h n G a hn hg h0 h1
    have e := h n hn G a ⟨h0,h1⟩ ((treeConn n G hn).mpr hg)
    rw [treeRadius, treeRadius, treeIso] at e
    exact e

end Sub.S2192s3
