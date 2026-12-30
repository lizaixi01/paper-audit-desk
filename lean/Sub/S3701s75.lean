import Mathlib
import Audit.A3701
import Audit.A3701s75

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3701s75

open Audit.A3701 Audit.A3701s75 Finset SimpleGraph

private theorem sameColors75 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (q : ℕ) :
    colorN G q = coloringCount V G q := by
  classical
  unfold colorN coloringCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]


private theorem crossColors75 (a b q : ℕ) :
    colorN (completeK a b) q = completeBipartiteColoringCount q a b := by
  rw [sameColors75]
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.refl _)
  intro f
  constructor
  · exact fun h i j => h (.inl i) (.inr j) trivial
  · intro h i j e
    cases i with
    | inl i =>
      cases j with
      | inl k => exact False.elim e
      | inr k => exact h i k
    | inr r =>
      cases j with
      | inl k => exact (h k r).symm
      | inr k => exact False.elim e

private theorem swapCross75 (q a b : ℕ) :
    completeBipartiteColoringCount q a b = completeBipartiteColoringCount q b a := by
  unfold completeBipartiteColoringCount
  apply Nat.card_congr
  apply Equiv.subtypeEquiv ((Equiv.sumComm (Fin a) (Fin b)).arrowCongr (Equiv.refl (Fin q)))
  intro f
  constructor
  · exact fun h j i => (h i j).symm
  · exact fun h i j => (h j i).symm

private theorem neighbor75 {V : Type} [Fintype V] (G : SimpleGraph V) (i j : V) :
    j ∈ nb G univ i ↔ G.Adj i j := by
  classical
  simp only [nb, mem_filter, mem_univ, true_and]

private theorem sameDegree75 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    deg G univ i = vertexDegree V G i := by
  unfold deg vertexDegree
  apply congrArg Finset.card
  ext j
  rw [neighbor75,mem_filter]
  simp

private theorem factor75 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (i j : V) :
    (colorN (completeK (deg G univ i) (deg G univ j)) q : ℝ) ^
      (1 / ((deg G univ i : ℝ) * deg G univ j)) = edgeColorFactor V G q s(i,j) := by
  rw [crossColors75, sameDegree75 G i, sameDegree75 G j]
  let p : V × V := (s(i,j) : Sym2 V).out
  have hp : s(p.1,p.2) = s(i,j) := Quot.out_eq _
  unfold edgeColorFactor
  dsimp only
  rcases Sym2.eq_iff.mp hp with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · dsimp [p] at hi hj
    rw [hi,hj]
    rfl
  · dsimp [p] at hi hj
    rw [hi,hj, swapCross75 q (vertexDegree V G i) (vertexDegree V G j),
      mul_comm (vertexDegree V G i : ℝ) (vertexDegree V G j : ℝ)]
    rfl

private theorem sameEdges75 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    onEdges G univ (fun i j =>
      (colorN (completeK (deg G univ i) (deg G univ j)) q : ℝ) ^
        (1 / ((deg G univ i : ℝ) * deg G univ j))) =
      G.edgeFinset.prod (fun s => edgeColorFactor V G q s) := by
  classical
  unfold onEdges
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun a _ => s(a.1,a.2)) ?_ ?_ ?_ ?_
  · intro a h
    exact mem_edgeFinset.mpr ((G.mem_edgeSet).mpr
      ((neighbor75 G _ _).mp (mem_filter.mp (mem_sigma.mp h).2).1))
  · rintro ⟨i,j⟩ h ⟨k,l⟩ g e
    have hij : earlier i j := (mem_filter.mp (mem_sigma.mp h).2).2
    have hkl : earlier k l := (mem_filter.mp (mem_sigma.mp g).2).2
    change s(i,j) = s(k,l) at e
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact (lt_asymm hij hkl).elim
  · intro b
    induction b using Sym2.inductionOn with
    | _ i j =>
      intro h
      have he := (G.mem_edgeSet).mp (mem_edgeFinset.mp h)
      rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne he.ne) with hij | hji
      · exact ⟨⟨i,j⟩,mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr
          ⟨(neighbor75 G i j).mpr he,hij⟩⟩,rfl⟩
      · exact ⟨⟨j,i⟩,mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr
          ⟨(neighbor75 G j i).mpr he.symm,hji⟩⟩,Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩)⟩
  · exact fun a _ => factor75 G q a.1 a.2

theorem solution : Audit.A3701.claim_75 ↔ Audit.A3701s75.claim_1 := by
  classical
  constructor
  · intro h V _ _ G _ q hq hv
    have hn : noIso G univ := by
      intro i _
      rw [sameDegree75 G i]
      exact hv i
    rw [← sameColors75, ← sameEdges75]
    exact h q hq V G hn
  · intro h q hq V _ _ G hn
    have hv : ∀ v : V, 0 < vertexDegree V G v := by
      intro i
      rw [← sameDegree75]
      exact hn i (mem_univ _)
    rw [sameColors75, sameEdges75]
    exact h V G q hq hv

end Sub.S3701s75
