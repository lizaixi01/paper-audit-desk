import Mathlib
import Audit.A2824
import Audit.A2824s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2824s13

open Audit.A2824 Audit.A2824s13

private theorem sameAffine {X : Type} [MetricSpace X] (f : X → ℝ) :
    AffineSetHA X (EdgeSet X f) = affineH (edgeSet f) := by
  ext g
  constructor
  · intro h p
    induction p using Sym2.inductionOn with
    | _ x y => exact fun a => h (x,y) a
  · intro h p hp
    exact h (show s(p.1,p.2) ∈ edgeSet f from hp)

private theorem sameDir {X : Type} [MetricSpace X] (f : X → ℝ) :
    DirectionSub X (EdgeSet X f) = dirH (edgeSet f) := by
  ext g
  constructor
  · exact fun h x y a => h (x,y) a
  · exact fun h p hp => h p.1 p.2 hp

private theorem rankCondition {X : Type} [MetricSpace X] (f : X → ℝ) (n : ℕ) :
    edgeRank (edgeSet f) = (n : ENat) ↔
    Module.Finite ℝ (DirectionSub X (EdgeSet X f)) ∧ n = RankA X (EdgeSet X f) := by
  unfold edgeRank RankA
  rw [Cardinal.toENat_eq_natCast,sameDir]
  constructor
  · exact fun e => ⟨Module.finite_of_rank_eq_nat e,(Module.finrank_eq_of_rank_eq e).symm⟩
  · rintro ⟨fin,eq⟩
    letI := fin
    rw [eq,Module.finrank_eq_rank]

private theorem extEq {Y : Type} [MetricSpace Y] (d : Y → Y → ℝ) (y : Y)
    (hd : ∀ a b : Y, dist a b = d a b) :
    IsInjectiveMetric Y ↔ IsInjectiveForDist Y d := by
  have e : d = dist := (funext fun a => funext (hd a)).symm
  subst d
  have s : Nonempty Y := ⟨y⟩
  simp only [IsInjectiveForDist, IsInjectiveMetric, s, true_and,
    lipschitzWith_iff_dist_le_mul,NNReal.coe_one,one_mul]

theorem solution : Audit.A2824.claim_13 ↔ Audit.A2824s13.claim_1 := by
  constructor
  · rintro h X _ A n ⟨f,u,rfl⟩ fin eq hn
    obtain ⟨bounded,F,bij,aff,met,inject⟩ :=
      h X (edgeSet f) n ⟨f,u,rfl⟩ hn ((rankCondition f n).mpr ⟨fin,eq⟩)
    rw [sameAffine]
    refine ⟨fun g hg k hk => bounded g k hg hk,⟨F,bij,?_,met⟩,?_⟩
    · intro p q t r e
      have er : r.1 = (fun x => (1 - (1 - t)) * p.1 x + (1 - t) * q.1 x) := by
        rw [sub_sub_cancel,e]
        rfl
      have inside : (fun x => (1 - (1 - t)) * p.1 x + (1 - t) * q.1 x) ∈
          affineH (edgeSet f) := er ▸ r.2
      have rEq : r = ⟨_,inside⟩ := Subtype.ext er
      rw [rEq,aff p q (1-t) inside,sub_sub_cancel]
    · letI : MetricSpace (affineH (edgeSet f)) := MetricSpace.induced F bij.1 inferInstance
      have d : ∀ p q : affineH (edgeSet f), dist p q = SupDist X p.1 q.1 := met
      exact (extEq _ (⟨f,Set.Subset.rfl⟩ : affineH (edgeSet f)) d).mp (inject d)
  · rintro h X _ A n ⟨f,u,rfl⟩ hn rk
    obtain ⟨fin,eq⟩ := (rankCondition f n).mp rk
    have k := h X (EdgeSet X f) n ⟨f,u,rfl⟩ fin eq hn
    rw [sameAffine] at k
    obtain ⟨bound,⟨F,bij,aff,met⟩,inject⟩ := k
    refine ⟨fun g k hg hk => bound g hg k hk, F, bij, ?_,met,?_⟩
    · intro p q t hmem
      have b := aff p q (1-t) ⟨_,hmem⟩ (by rw [sub_sub_cancel];rfl)
      rwa [sub_sub_cancel] at b
    · intro _ d
      exact (extEq (fun p q : affineH (edgeSet f) => SupDist X p.1 q.1)
        ⟨f,Set.Subset.rfl⟩ d).mpr inject

end Sub.S2824s13
