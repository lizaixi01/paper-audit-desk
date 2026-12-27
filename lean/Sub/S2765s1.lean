import Mathlib
import Audit.A2765
import Audit.A2765s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2765s1

open SimpleGraph Audit.A2765s1
open scoped Classical

theorem card_match {n : ℕ} (G : SimpleGraph (Fin n)) :
    claimEdgeCount G = G.edgeFinset.card := by
  unfold claimEdgeCount
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  refine Finset.card_bij (fun p _ => s(p.1,p.2)) ?_ ?_ ?_
  · intro p hp
    exact mem_edgeFinset.mpr (G.mem_edgeSet.mpr (Finset.mem_filter.mp hp).2.2)
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd h
    have h₁ : a < b := (Finset.mem_filter.mp hab).2.1
    have h₂ : c < d := (Finset.mem_filter.mp hcd).2.1
    change s(a,b) = s(c,d) at h
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact False.elim ((not_lt_of_ge h₁.le) h₂)
  · intro q
    induction q using Sym2.inductionOn with
    | _ a b =>
      intro h
      have hab := G.mem_edgeSet.mp (mem_edgeFinset.mp h)
      rcases lt_or_gt_of_ne hab.ne with hl|hl
      · exact ⟨(a,b),Finset.mem_filter.mpr ⟨by simp, hl,hab⟩,rfl⟩
      · exact ⟨(b,a),Finset.mem_filter.mpr ⟨by simp, hl,hab.symm⟩,Sym2.eq_swap⟩

theorem clique_match {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    (¬ claimHasClique G k) ↔ G.CliqueFree k := by
  constructor
  · intro h t ht
    obtain ⟨h₁,h₂⟩ := (G.isNClique_iff).mp ht
    exact h ⟨t,h₂,fun u hu v hv huv => h₁ hu hv huv⟩
  · rintro h ⟨t,ht,hc⟩
    exact h t ((G.isNClique_iff).mpr ⟨fun {u} hu {v} hv huv => hc u hu v hv huv,ht⟩)

theorem choose_step (n : ℕ) : (n+1).choose 2 = n + n.choose 2 := by
  rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]

theorem choose_both (n r : ℕ) :
    (n+r).choose 2 = n.choose 2 + n*r + r.choose 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc,choose_step,choose_step r,ih]
    ring

theorem split_count (n r : ℕ) (hr : 0 < r) :
    n.choose 2 = turanNumber n r +
      (n % r * (n/r + 1).choose 2 + (r - n % r) * (n/r).choose 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n r with hlt|hle
    · rw [turanNumber_eq,Nat.mod_eq_of_lt hlt,Nat.div_eq_of_lt hlt]
      simp
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hle
      have h₁ : m*r = m*(r-1) + m := by
        rw [← Nat.mul_succ, show (r-1).succ = r by omega]
      have h₂ : m%r * (m/r+1) + (r-m%r)*(m/r) = m := by
        calc
          _ = m%r + (r-m%r + m%r)*(m/r) := by ring
          _ = m := by
            rw [Nat.sub_add_cancel (Nat.mod_lt m hr).le, Nat.mod_add_div]
      rw [choose_both,turanNumber_add,Nat.add_mod_right,Nat.add_div_right _ hr,
          ih m (by omega),h₁,choose_step (m/r+1),choose_step (m/r)]
      nlinarith only [h₂]

theorem number_match (n r : ℕ) (hr : 0 < r) :
    claimTuranEdges n r = turanNumber n r := by
  simp only [claimTuranEdges, claimChoose2, ← Nat.choose_two_right]
  rw [split_count n r hr, Nat.add_sub_cancel]

theorem color_match {n r : ℕ} {G : SimpleGraph (Fin n)} (hr : 0 < r)
    (hle : r ≤ n) (i : G ≃g turanGraph n r) : claimIsTuran r G := by
  have hm := isTuranMaximal_of_iso i hr
  let P := hm.finpartition
  have hp : P.parts.card = r := by
    rw [show P = hm.finpartition from rfl,hm.card_parts,Fintype.card_fin,min_eq_right hle]
  let e : ↥P.parts ≃ Fin r :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hp])
  let c : Fin n → Fin r := fun v => e ⟨P.part v,P.part_mem.mpr (Finset.mem_univ _)⟩
  refine ⟨c,?_,?_⟩
  · intro j
    obtain ⟨T,rfl⟩ := e.surjective j
    have he : (Finset.univ.filter fun v => c v = e T) = T.val := by
      ext v
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,c,e.injective.eq_iff,
        Subtype.ext_iff,P.part_eq_iff_mem T.property]
    have ht := hm.isEquipartition.card_parts_eq_average T.property
    unfold claimColorClassCard
    rw [he]
    simpa only [Finset.card_univ, Fintype.card_fin, hm.card_parts, min_eq_right hle] using ht
  · intro u v
    simp only [ne_eq, c, e.injective.eq_iff, Subtype.ext_iff, P,
      ← hm.not_adj_iff_part_eq, not_not]

theorem solution : Audit.A2765.claim_1 ↔ Audit.A2765s1.claim_1 := by
  constructor
  · intro h n r G hr hle hfree
    rw [card_match,number_match n r (by omega)]
    obtain ⟨hb,he⟩ := h n r hr hle G ((clique_match G _).mp hfree)
    exact ⟨hb, fun hEq => (he hEq).elim (color_match (by omega) hle)⟩
  · intro h n r hr hle G hfree
    have bound (H : SimpleGraph (Fin n)) (hc : H.CliqueFree (r+1)) :
        H.edgeFinset.card ≤ turanNumber n r := by
      rw [← card_match, ← number_match n r (by omega)]
      exact (h n r H hr hle ((clique_match H _).mpr hc)).1
    refine ⟨bound G hfree, fun he => ?_⟩
    have hm : G.IsTuranMaximal r := by
      refine ⟨hfree, ?_⟩
      intro H inst hc
      have hi : inst = (fun a b => Classical.propDecidable (H.Adj a b)) := Subsingleton.elim _ _
      subst inst
      exact (bound H hc).trans he.ge
    let f : ℕ → Prop := fun m => Nonempty (G ≃g turanGraph m r)
    exact (congrArg f (Fintype.card_fin n)).mp hm.nonempty_iso_turanGraph

end Sub.S2765s1
