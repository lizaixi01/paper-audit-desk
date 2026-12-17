import Mathlib
import Audit.A3757
import Audit.A3757s51

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3757s51

open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

private theorem parts_agree (A B : Finset V) :
    (Audit.A3757.bigraph G A B ∧ A ∪ B = univ) ↔ Audit.A3757s51.bipartition G A B := by
  unfold Audit.A3757.bigraph Audit.A3757.stableIn Audit.A3757s51.bipartition
  constructor
  · rintro ⟨⟨hDisj,hA,hB⟩,hCover⟩
    refine ⟨hDisj,hCover,fun u v hadj => ?_⟩
    have cover (x : V) : x ∈ A ∨ x ∈ B :=
      Finset.mem_union.mp (hCover.symm ▸ Finset.mem_univ x)
    rcases cover u with hu | hu <;> rcases cover v with hv | hv
    · exact (hA u hu v hv hadj).elim
    · exact Or.inl ⟨hu,hv⟩
    · exact Or.inr ⟨hu,hv⟩
    · exact (hB u hu v hv hadj).elim
  · rintro ⟨hDisj,hCover,hEdges⟩
    refine ⟨⟨hDisj, ?_, ?_⟩,hCover⟩
    · intro u hu v hv ha
      rcases hEdges u v ha with ⟨_,hB⟩ | ⟨hB,_⟩
      · exact Finset.disjoint_left.mp hDisj hv hB
      · exact Finset.disjoint_left.mp hDisj hu hB
    · intro u hu v hv ha
      rcases hEdges u v ha with ⟨hA,_⟩ | ⟨_,hA⟩
      · exact Finset.disjoint_left.mp hDisj hA hu
      · exact Finset.disjoint_left.mp hDisj hA hv

private theorem degree_agrees (v : V) :
    Audit.A3757.deg G univ v = Audit.A3757s51.vertexDegree G v := by
  classical
  unfold Audit.A3757.deg Audit.A3757.nb Audit.A3757s51.vertexDegree
  apply congrArg Finset.card
  ext x
  rw [Finset.mem_filter] <;> rfl

private theorem edges_agree (w v : V) :
    Audit.A3757.nb G (Audit.A3757.shellG G w 2) v =
      Audit.A3757s51.incomingSecondLayer G w v := by
  classical
  ext u
  unfold Audit.A3757s51.incomingSecondLayer
  rw [Audit.A3757.nb_mem, Audit.A3757.shell_mem, Finset.mem_filter, and_iff_right (Finset.mem_univ u)]
  exact and_congr_right fun _ => G.adj_comm v u

private theorem distributed (w v : V) (hw : 2 ≤ Audit.A3757.deg G univ w)
    (hv : v ∈ Audit.A3757.shellG G w 1) :
    Audit.A3757.edgeShare (Audit.A3757.deg G univ w) (Audit.A3757.deg G univ v)
        (Audit.A3757.nb G (Audit.A3757.shellG G w 2) v) ↔
      1 / ((Audit.A3757.deg G univ w : ℝ) * (Audit.A3757.deg G univ v : ℝ)) =
        ∑ _u ∈ Audit.A3757.nb G (Audit.A3757.shellG G w 2) v,
          1 / ((Audit.A3757.deg G univ w : ℝ) * (Audit.A3757.deg G univ v : ℝ) *
            ((Audit.A3757.deg G univ v : ℝ) - 1)) := by
  unfold Audit.A3757.edgeShare
  constructor
  · rintro ⟨f,hf,hEq⟩
    exact hEq.trans (Finset.sum_congr rfl (fun u hu => (hf u hu).2))
  · intro hEq
    refine ⟨fun _ => _, fun u hu => ⟨?_, rfl⟩, hEq⟩
    obtain ⟨hLayer,hAdj⟩ := (Audit.A3757.nb_mem G).mp hu
    have huv : w ≠ u := by
      intro he
      have hDist := (Audit.A3757.shell_mem G).mp hLayer
      rw [← he, SimpleGraph.dist_self] at hDist
      exact (Nat.succ_ne_zero 1) hDist.symm
    have hwAdj : G.Adj w v := G.dist_eq_one_iff_adj.mp ((Audit.A3757.shell_mem G).mp hv)
    have pairIncluded : ({w,u} : Finset V) ⊆ Audit.A3757.nb G univ v :=
      Finset.insert_subset ((Audit.A3757.nb_mem G).mpr ⟨Finset.mem_univ w,hwAdj.symm⟩)
        (Finset.singleton_subset_iff.mpr ((Audit.A3757.nb_mem G).mpr ⟨Finset.mem_univ u,hAdj⟩))
    have hcard := Finset.card_le_card pairIncluded
    rw [Finset.card_pair huv] at hcard
    have hd : (1 : ℝ) < (Audit.A3757.deg G univ v : ℝ) := by
      have h := Nat.cast_lt (α := ℝ).mpr (show 1 < Audit.A3757.deg G univ v from hcard)
      rw [Nat.cast_one] at h
      exact h
    have hwPos : (0 : ℝ) < (Audit.A3757.deg G univ w : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos 1) hw)
    exact mul_pos (mul_pos hwPos (zero_lt_one.trans hd)) (sub_pos.mpr hd)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3757.claim_51 ↔ Audit.A3757s51.claim_1 := by
  unfold Audit.A3757.claim_51 Audit.A3757s51.claim_1
  constructor
  · intro first V _ _ G A B w hParts hc hw hMax hDeg v hv
    obtain ⟨hBi,hCover⟩ := (parts_agree G A B).mpr hParts
    have hBound : 2 ≤ Audit.A3757.deg G univ w := (degree_agrees G w).symm ▸ hDeg
    have hMaximum : Audit.A3757.maximumAt G univ w := by
      refine ⟨Finset.mem_univ w, fun x _ => ?_⟩
      rw [degree_agrees G x, degree_agrees G w]
      exact hMax x
    have hLayer := (Audit.A3757.shell_mem G).2 hv
    have h := (distributed G w v hBound hLayer).mp (first V G A B w hc hBi hCover hw hMaximum hBound v hLayer)
    rw [degree_agrees G w, degree_agrees G v, edges_agree G w v] at h
    exact h
  · intro second V _ _ G A B w hc hBi hCover hw hMax hDeg v hLayer
    have hMaximum (x : V) : Audit.A3757s51.vertexDegree G x ≤ Audit.A3757s51.vertexDegree G w := by
      rw [← degree_agrees G x, ← degree_agrees G w]
      exact hMax.2 x (Finset.mem_univ x)
    have hv := (Audit.A3757.shell_mem G).mp hLayer
    have h := second V G A B w ((parts_agree G A B).mp ⟨hBi,hCover⟩) hc hw hMaximum
      (degree_agrees G w ▸ hDeg) v hv
    apply (distributed G w v hDeg hLayer).2
    rw [degree_agrees G w, degree_agrees G v, edges_agree G w v]
    exact h

end Sub.S3757s51
