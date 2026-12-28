import Mathlib
import Audit.A3515
import Audit.A3515s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3515s9

open Audit.A3515s9

lemma connectivity :
    ∀ S ∈ k4Edges.powerset, k4Connected S = true ↔
      ∀ a b : Fin 4, (SimpleGraph.fromRel (fun x y => (x, y) ∈ S)).Reachable a b := by
  intro S hs
  let G := SimpleGraph.fromRel (fun x y : Fin 4 => (x, y) ∈ S)
  have forward {x y : Fin 4} (h : k4Adjacent S x y = true) : G.Reachable x y := by
    by_cases he : x = y
    · subst y
      exact SimpleGraph.Reachable.rfl
    apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.fromRel_adj]
    exact ⟨he, of_decide_eq_true h⟩
  have back {x y : Fin 4} (h : G.Adj x y) : k4Adjacent S x y = true := by
    rw [SimpleGraph.fromRel_adj] at h
    exact decide_eq_true h.2
  unfold k4Connected
  rw [decide_eq_true_eq]
  constructor
  · intro H u v
    rcases H u v with e | e | ⟨w,hw,hv⟩ | ⟨a,b,ha,hb,hv⟩
    · subst v
      exact SimpleGraph.Reachable.rfl
    · exact forward e
    · exact (forward hw).trans (forward hv)
    · exact (forward ha).trans ((forward hb).trans (forward hv))
  · intro H u v
    have huv : G.Reachable u v := H u v
    obtain ⟨p,hp⟩ := huv.exists_isPath
    have l : p.length < 4 := by simpa only [Fintype.card_fin] using hp.length_lt
    cases p with
    | nil => exact Or.inl rfl
    | cons e p =>
      cases p with
      | nil => exact Or.inr (Or.inl (back e))
      | cons f p =>
        cases p with
        | nil => exact Or.inr (Or.inr (Or.inl ⟨_,back e,back f⟩))
        | cons g p =>
          cases p with
          | nil => exact Or.inr (Or.inr (Or.inr ⟨_,_,back e,back f,back g⟩))
          | cons _ p => simp only [SimpleGraph.Walk.length_cons] at l; omega

lemma countsAgree (i : ℕ) : Audit.A3515.k4o i = k4StateCount i := by
  let t := k4Edges.powerset.filter fun S => S.card = i ∧ k4Connected S = true
  have hm : ∀ S : Finset (Fin 4 × Fin 4),
      (S ⊆ Audit.A3515.k4Edges ∧ S.card = i ∧ Audit.A3515.k4Oper S) ↔ S ∈ t := by
    intro S
    simp only [t, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hs,hc,hg⟩
      exact ⟨hs,hc,(connectivity S (Finset.mem_powerset.mpr hs)).mpr hg⟩
    · rintro ⟨hs,hc,hg⟩
      exact ⟨hs,hc,(connectivity S (Finset.mem_powerset.mpr hs)).mp hg⟩
  unfold Audit.A3515.k4o
  rw [Nat.card_congr (Equiv.subtypeEquivRight hm), Nat.card_eq_fintype_card]
  exact Fintype.card_coe t

theorem solution : Audit.A3515.claim_9 ↔ Audit.A3515s9.claim_1 := by
  have he : k4Edges.card = 6 := by decide
  unfold Audit.A3515.claim_9 Audit.A3515s9.claim_1
  simp only [countsAgree, k4Reliability, he, one_mul]
  apply forall_congr'
  intro q
  exact ⟨fun h => ⟨h.1, h.1.trans h.2⟩, fun h => ⟨h.1, h.1.symm.trans h.2⟩⟩

end Sub.S3515s9
