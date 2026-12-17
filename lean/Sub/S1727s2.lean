import Mathlib
import Audit.A1727
import Audit.A1727s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1727s2

open Finset

private theorem finiteMaximum {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hne : s.Nonempty) (a : ℕ) :
    s.sup f = a ↔ (∃ x ∈ s, f x = a) ∧ ∀ x ∈ s, f x ≤ a := by
  constructor
  · intro ha
    obtain ⟨x, hx, hmax⟩ := s.exists_max_image f hne
    have hxmax : s.sup f = f x :=
      le_antisymm (Finset.sup_le fun y hy => hmax y hy) (Finset.le_sup hx)
    exact ⟨⟨x, hx, hxmax.symm.trans ha⟩, fun y hy => ha ▸ Finset.le_sup hy⟩
  · rintro ⟨⟨x, hx, hxmax⟩, hmax⟩
    exact le_antisymm (Finset.sup_le fun y hy => hmax y hy) (hxmax ▸ Finset.le_sup hx)

private def graphFromBools {n : ℕ} (a : Fin n → Fin n → Bool)
    (h : Audit.A1727.simpleAdj a) : SimpleGraph (Fin n) where
  Adj u v := a u v = true
  symm := ⟨fun u v huv => (h.2 u v).symm.trans huv⟩
  loopless := ⟨fun u => by simp [h.1 u]⟩

private theorem cliqueAgreement {n : ℕ} {a : Fin n → Fin n → Bool}
    {G : SimpleGraph (Fin n)} (h : ∀ u v, a u v = true ↔ G.Adj u v)
    (s : Finset (Fin n)) :
    Audit.A1727.cliqueVertices a s ↔ Audit.A1727s2.isClique G s := by
  simp only [Audit.A1727.cliqueVertices, Audit.A1727s2.isClique, h]

private theorem cliqueNumberAgreement {n : ℕ} {a : Fin n → Fin n → Bool}
    {G : SimpleGraph (Fin n)} (h : ∀ u v, a u v = true ↔ G.Adj u v) (k : ℕ) :
    Audit.A1727.cliqueOrder a k ↔ Audit.A1727s2.cliqueNum G = k := by
  classical
  unfold Audit.A1727s2.cliqueNum
  rw [finiteMaximum _ _ ⟨∅, by simp [Audit.A1727s2.isClique]⟩]
  simp only [Audit.A1727.cliqueOrder, Finset.mem_filter, Finset.mem_univ, true_and,
    cliqueAgreement h]

private theorem edgeNumberAgreement {n : ℕ} {a : Fin n → Fin n → Bool}
    {G : SimpleGraph (Fin n)} (h : ∀ u v, a u v = true ↔ G.Adj u v)
    (k : Fin n → Fin n → ℕ) :
    Audit.A1727.localCliqueOrder a k ↔
      ∀ u v, G.Adj u v → Audit.A1727s2.edgeCliqueOrder G u v = k u v := by
  classical
  unfold Audit.A1727.localCliqueOrder
  simp only [h, cliqueAgreement h]
  refine forall_congr' fun u => forall_congr' fun v => ?_
  constructor <;> intro H huv
  all_goals
    have hc : Audit.A1727s2.isClique G ({u,v} : Finset (Fin n)) := by
      intro i hi j hj hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (hij rfl).elim
      · exact huv
      · exact huv.symm
      · exact (hij rfl).elim
    have hne : ((Finset.univ : Finset (Finset (Fin n))).filter
        (fun s => Audit.A1727s2.isClique G s ∧ u ∈ s ∧ v ∈ s)).Nonempty :=
      ⟨{u,v}, by simp [hc]⟩
  · unfold Audit.A1727s2.edgeCliqueOrder
    rw [finiteMaximum _ _ hne]
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc, and_imp] using H huv
  · specialize H huv
    unfold Audit.A1727s2.edgeCliqueOrder at H
    rw [finiteMaximum _ _ hne] at H
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc, and_imp] using H

private theorem conclusionAgreement {n : ℕ} {a : Fin n → Fin n → Bool}
    {G : SimpleGraph (Fin n)} (h : ∀ u v, a u v = true ↔ G.Adj u v)
    {k : Fin n → Fin n → ℕ} (hk : Audit.A1727.localCliqueOrder a k) (z : Fin n → ℝ) (w : ℕ) :
    (Audit.A1727.weightedGraphForm a k z ≤ 1 ∧
      (Audit.A1727.weightedGraphForm a k z = 1 ↔ Audit.A1727.completeParts a z w)) ↔
    (Audit.A1727s2.F_G G z ≤ 1 ∧
      (Audit.A1727s2.F_G G z = 1 ↔
        Audit.A1727s2.isCompleteKPartite (G.induce (Audit.A1727s2.supp z)) w)) := by
  classical
  have hw : Audit.A1727.weightedGraphForm a k z = Audit.A1727s2.F_G G z := by
    unfold Audit.A1727.weightedGraphForm Audit.A1727s2.F_G
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    have he := (edgeNumberAgreement h k).mp hk u v
    by_cases huv : G.Adj u v
    · simp [Audit.A1727s2.weightEntry, huv, (h u v).mpr huv, he huv]
    · simp [Audit.A1727s2.weightEntry, huv, mt (h u v).mp huv]
  have hp : Audit.A1727.completeParts a z w ↔
      Audit.A1727s2.isCompleteKPartite (G.induce (Audit.A1727s2.supp z)) w := by
    unfold Audit.A1727.completeParts Audit.A1727s2.isCompleteKPartite
    change (∃ p : {i : Fin n // z i ≠ 0} → Fin w, Function.Surjective p ∧
      ∀ u v, a u.val v.val = true ↔ p u ≠ p v) ↔
      (∃ p : {i : Fin n // z i ≠ 0} → Fin w, Function.Surjective p ∧
      ∀ u v, G.Adj u.val v.val ↔ p u ≠ p v)
    simp only [h]
  rw [hw, hp]

set_option maxHeartbeats 1500000 in
theorem solution : Audit.A1727.claim_2 ↔ Audit.A1727s2.claim_1 := by
  classical
  constructor
  · intro h n G ω hω htwo z hz
    let a : Fin n → Fin n → Bool := fun u v => decide (G.Adj u v)
    have ha : ∀ u v, a u v = true ↔ G.Adj u v := by intro u v; simp [a]
    have hs : Audit.A1727.simpleAdj a := by
      constructor
      · intro u; simp [a]
      · intro u v; simp [a, G.adj_comm u v]
    have hk : Audit.A1727.localCliqueOrder a (Audit.A1727s2.edgeCliqueOrder G) :=
      (edgeNumberAgreement ha _).mpr (fun _ _ _ => rfl)
    exact (conclusionAgreement ha hk z ω).mp
      (h n a ω _ z hs ((cliqueNumberAgreement ha _).mpr hω) htwo hk hz)
  · intro h n a ω k z hs hω htwo hk hz
    let G := graphFromBools a hs
    have ha : ∀ u v, a u v = true ↔ G.Adj u v := fun _ _ => Iff.rfl
    exact (conclusionAgreement ha hk z ω).mpr
      (h n G ω ((cliqueNumberAgreement ha _).mp hω) htwo z hz)

end Sub.S1727s2
