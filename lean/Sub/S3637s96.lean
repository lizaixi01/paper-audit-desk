import Mathlib
import Audit.A3637
import Audit.A3637s96

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3637s96

private theorem closed_balls {X : Type} [MetricSpace X] (x : X) (r : ℝ) :
    {y | dist x y ≤ r} = Metric.closedBall x r := by
  ext y
  change dist x y ≤ r ↔ dist y x ≤ r
  rw [dist_comm x y]

private theorem simplexes_agree {X : Type} [MetricSpace X] (d : ℝ) (U : Set X) :
    Audit.A3637.grRF d U = Audit.A3637s96.ripsSimplexes d U := by
  ext s
  constructor
  · intro ⟨hn,hs,hd⟩
    exact ⟨hn,hs,fun x y => hd x x.property y y.property⟩
  · intro ⟨hn,hs,hd⟩
    exact ⟨hn,hs,fun x hx y hy => hd ⟨x,hx⟩ ⟨y,hy⟩⟩

private theorem family_agrees {X : Type} [MetricSpace X] (d : ℝ) (C : Set (Set X)) :
    Audit.A3637.grFamRF d C = ⋃ U ∈ C, Audit.A3637s96.ripsSimplexes d U := by
  ext s
  rw [Set.mem_iUnion₂]
  constructor
  · intro ⟨U,hU,hs⟩
    exact ⟨U,hU,simplexes_agree d U ▸ hs⟩
  · intro ⟨U,hU,hs⟩
    exact ⟨U,hU,(simplexes_agree d U).symm ▸ hs⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3637.claim_96 ↔ Audit.A3637s96.claim_1 := by
  unfold Audit.A3637.claim_96 Audit.A3637s96.claim_1
  constructor
  · intro first X _ C d hC hd hballs hdisc hsep
    rw [← family_agrees, ← Set.sUnion_eq_biUnion, ← simplexes_agree]
    have hB : ∀ x : X, ∀ r : ℝ, {y | dist x y ≤ r}.Finite :=
      fun x r => (closed_balls x r).symm ▸ hballs x r
    exact first X ⟨hB,hdisc⟩ d hd C hC (fun U hU V hV => hsep U V hU hV)
  · intro second X _ ⟨hballs,hdisc⟩ d hd C hC hsep
    rw [family_agrees, simplexes_agree, Set.sUnion_eq_biUnion]
    exact second X C d hC hd (fun x r => closed_balls x r ▸ hballs x r) hdisc
      (fun U V hU hV => hsep U hU V hV)

end Sub.S3637s96
