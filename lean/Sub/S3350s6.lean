import Mathlib
import Audit.A3350
import Audit.A3350s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3350s6

open Audit.A3350 Audit.A3350s6

theorem deg_match {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    dg G v = vertexDegree G v := by
  unfold dg vertexDegree
  apply congrArg Finset.card
  ext w
  simp [nb]

theorem randic_match {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    R G = randicIndex G := by
  classical
  unfold R randicIndex
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext v
    simp [nb]
  · intro v _
    rw [deg_match G u, deg_match G v]

theorem family_match {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d D : ℕ) (lo : minDegreeEq G d) (hi : maxDegreeEq G D) :
    InFamily G d D ↔ inFamily G d D := by
  have eq (v : V) (i : ℕ) :
      ((nb G v).filter (fun w => dg G w = i + 1)) =
      Finset.univ.filter (fun w => G.Adj v w ∧ vertexDegree G w = i + 1) := by
    ext w
    simp [nb, deg_match G]
  unfold InFamily inFamily
  simp only [eq]
  simp only [deg_match G, Finset.mem_Icc]
  exact ⟨fun h => ⟨lo, hi, fun i hi' => h i hi'.1 hi'.2⟩,
         fun h i h₁ h₂ => h.2.2 i ⟨h₁, h₂⟩⟩

theorem solution : Audit.A3350.claim_6 ↔ Audit.A3350s6.claim_1 := by
  classical
  constructor
  · intro h V inst G adj n d D hn hd _ hlt lo hi hc he
    subst n
    letI : Nonempty V := ⟨lo.2.choose⟩
    have con : G.Connected :=
      ⟨fun u v => (SimpleGraph.reachable_iff_reflTransGen u v).mpr (hc u v)⟩
    apply (family_match G d D lo hi).mp
    specialize h V G d D hd hlt con
    simp only [deg_match G, randic_match G] at h
    exact h lo.1 hi.1 lo.2 hi.2 he
  · intro h V inst de G d D hd hlt hc h₁ h₂ h₃ h₄ he
    simp only [deg_match G, randic_match G] at h₁ h₂ h₃ h₄ he
    have lo : minDegreeEq G d := ⟨h₁, h₃⟩
    have hi : maxDegreeEq G D := ⟨h₂, h₄⟩
    have con : connectedGraph G :=
      fun u v => (SimpleGraph.reachable_iff_reflTransGen u v).mp (hc u v)
    exact (family_match G d D lo hi).mpr
      (h V G (Fintype.card V) d D rfl hd (hd.trans hlt) hlt lo hi con he)

end Sub.S3350s6
