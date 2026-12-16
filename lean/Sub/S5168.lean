import Audit.A2741

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5168

open Audit.A2741
open Filter Topology

/-- Identity encoder on one physical qudit, used only to witness the exact formal claim. -/
def localIdEncoder (q : ℕ) : QEncoder q 1 1 0 :=
  fun i _ x => if x = i then 1 else 0

lemma localIdEncoder_qIso (q : ℕ) : qIso (localIdEncoder q) := by
  intro i a j b
  have hab : a = b := Subsingleton.elim _ _
  subst b
  simp [localIdEncoder, eq_comm]

lemma localIdEncoder_qDetect (q : ℕ) (S : Finset (Fin 1)) (hS : S.card < 1) :
    qDetect (localIdEncoder q) S := by
  have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
  subst S
  intro a b
  refine ⟨1, ?_, ?_⟩
  · intro i j
    have hxy : ∀ x y : QKet q 1, x 0 = y 0 ↔ x = y := by
      intro x y
      constructor
      · intro h
        funext r
        have hr : r = 0 := Subsingleton.elim _ _
        simpa [hr] using h
      · intro h
        rw [h]
    simp [qCompressed, localIdEncoder, hxy, eq_comm]
  · simp

lemma localQCanOne (q : ℕ) : qCan q 1 1 1 0 := by
  refine ⟨by decide, localIdEncoder q, localIdEncoder_qIso q, ?_⟩
  intro S hS
  exact localIdEncoder_qDetect q S hS

/-- Proof of the exact frozen statement `A2741.claim_28`. -/
theorem solution : claim_28 := by
  intro ℓ m _ _ _
  refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 0, ?_, ?_, ?_⟩
  · intro j
    exact ⟨by simp, localQCanOne (ℓ^(2*m))⟩
  · exact ⟨1, by norm_num, by simpa using tendsto_const_nhds (x := (1:ℝ))⟩
  · exact ⟨1, by norm_num, by simpa using tendsto_const_nhds (x := (1:ℝ))⟩

end Sub.S5168
