import Mathlib
import Audit.A3835
import Audit.A3835s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3835s25

private lemma maxDegree_eq_maxDeg {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxDegree = Audit.A3835s25.maxDeg G := by
  unfold Audit.A3835s25.maxDeg
  apply le_antisymm
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv]
    exact Finset.le_sup' (fun w => G.degree w) (Finset.mem_univ v)
  · exact Finset.sup'_le _ _ fun v _ => G.degree_le_maxDegree v

private lemma minDegree_eq_minDeg {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minDegree = Audit.A3835s25.minDeg G := by
  unfold Audit.A3835s25.minDeg
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun v _ => G.minDegree_le_degree v
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv]
    exact Finset.inf'_le (fun w => G.degree w) (Finset.mem_univ v)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3835.claim_25 ↔ Audit.A3835s25.claim_1 := by
  unfold Audit.A3835.claim_25 Audit.A3835s25.claim_1
  constructor
  · intro h V _ _ _ G _ hcard hneq hsub
    obtain ⟨hgap, c, v0, hc⟩ := hsub
    rw [← maxDegree_eq_maxDeg G, ← minDegree_eq_minDeg G] at hgap ⊢
    have hminmax : G.minDegree ≤ G.maxDegree := by
      obtain ⟨v, _⟩ := G.exists_minimal_degree_vertex
      exact (G.minDegree_le_degree v).trans (G.degree_le_maxDegree v)
    have hgap1 : Audit.A3835.gapOne G := by
      unfold Audit.A3835.gapOne
      omega
    have hv1 : ∃ v1 : V, v1 ≠ v0 := by
      by_contra hnone
      push_neg at hnone
      have hle : Fintype.card V ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b => (hnone a).trans (hnone b).symm
      omega
    obtain ⟨v1, hv1_ne⟩ := hv1
    have hv1_deg : G.degree v1 = c := hc v1 hv1_ne
    have hv0_ne : G.degree v0 ≠ c := by
      intro heq
      apply hneq
      intro u v
      by_cases hu : u = v0 <;> by_cases hv : v = v0
      · subst hu; subst hv; rfl
      · subst hu; rw [heq, hc v hv]
      · subst hv; rw [hc u hu, heq]
      · rw [hc u hu, hc v hv]
    have hdeg_bounds : ∀ v : V, G.degree v = G.minDegree ∨ G.degree v = G.maxDegree := by
      intro v
      have h1 := G.minDegree_le_degree v
      have h2 := G.degree_le_maxDegree v
      omega
    have hsub25 : Audit.A3835.subregular G := by
      refine ⟨hgap1, ?_⟩
      rcases hdeg_bounds v0 with hv0_min | hv0_max
      · right
        have hc_max : c = G.maxDegree := by
          rcases hdeg_bounds v1 with hv1_min | hv1_max
          · exfalso; apply hv0_ne; rw [hv0_min, ← hv1_deg, hv1_min]
          · rw [← hv1_deg, hv1_max]
        have hhigh : Audit.A3835.high G = Finset.univ.erase v0 := by
          ext x
          simp only [Audit.A3835.high, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, ne_eq]
          constructor
          · intro hx
            refine ⟨?_, trivial⟩
            intro hxv0
            subst hxv0
            omega
          · intro ⟨hxv0, _⟩
            rw [hc x hxv0, hc_max]
        rw [hhigh, Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ]
        omega
      · left
        have hc_min : c = G.minDegree := by
          rcases hdeg_bounds v1 with hv1_min | hv1_max
          · rw [← hv1_deg, hv1_min]
          · exfalso; apply hv0_ne; rw [hv0_max, ← hv1_deg, hv1_max]
        have hhigh : Audit.A3835.high G = {v0} := by
          ext x
          simp only [Audit.A3835.high, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · intro hx
            by_contra hxv0
            have := hc x hxv0
            omega
          · intro hxv0
            subst hxv0
            exact hv0_max
        rw [hhigh, Finset.card_singleton]
    obtain ⟨hmin, hedge⟩ := h V G hcard hsub25
    refine ⟨?_, hmin, ?_⟩
    · rcases hdeg_bounds v0 with hv0_min | hv0_max
      · right
        have hc_max : c = G.maxDegree := by
          rcases hdeg_bounds v1 with hv1_min | hv1_max
          · exfalso; apply hv0_ne; rw [hv0_min, ← hv1_deg, hv1_min]
          · rw [← hv1_deg, hv1_max]
        refine ⟨v0, hv0_min, fun v hv => ?_⟩
        by_contra hvv0
        have := hc v hvv0
        omega
      · left
        have hc_min : c = G.minDegree := by
          rcases hdeg_bounds v1 with hv1_min | hv1_max
          · rw [← hv1_deg, hv1_min]
          · exfalso; apply hv0_ne; rw [hv0_max, ← hv1_deg, hv1_max]
        refine ⟨v0, hv0_max, fun v hv => ?_⟩
        by_contra hvv0
        have := hc v hvv0
        omega
    · simpa [Audit.A3835s25.graphSize] using hedge
  · intro h V _ _ _ G _ hcard hsub
    obtain ⟨hgap, hhigh⟩ := hsub
    unfold Audit.A3835.gapOne at hgap
    have hneq : ¬ ∀ u v : V, G.degree u = G.degree v := by
      intro hall
      obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
      obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      have := hall u v
      omega
    have hisSub : Audit.A3835s25.isSubregular G := by
      refine ⟨?_, ?_⟩
      · rw [← maxDegree_eq_maxDeg G, ← minDegree_eq_minDeg G]
        omega
      · rcases hhigh with h1 | h2
        · obtain ⟨v0, hv0⟩ := Finset.card_eq_one.mp h1
          refine ⟨G.minDegree, v0, fun v hvv0 => ?_⟩
          have hv_not : v ∉ Audit.A3835.high G := by
            rw [hv0, Finset.mem_singleton]
            exact hvv0
          simp only [Audit.A3835.high, Finset.mem_filter, Finset.mem_univ, true_and] at hv_not
          have h1' := G.minDegree_le_degree v
          have h2' := G.degree_le_maxDegree v
          omega
        · have hcompl : (Finset.univ.filter fun i => ¬ G.degree i = G.maxDegree).card = 1 := by
            have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
              (p := fun i => G.degree i = G.maxDegree)
            have hhigh_eq : Audit.A3835.high G = Finset.univ.filter fun i => G.degree i = G.maxDegree := rfl
            rw [← hhigh_eq, Finset.card_univ] at hsum
            omega
          obtain ⟨v0, hv0⟩ := Finset.card_eq_one.mp hcompl
          refine ⟨G.maxDegree, v0, fun v hvv0 => ?_⟩
          have hv_not : v ∉ Finset.univ.filter fun i => ¬ G.degree i = G.maxDegree := by
            rw [hv0, Finset.mem_singleton]
            exact hvv0
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv_not
          exact hv_not
    obtain ⟨_, hmin, hedge⟩ := h V G hcard hneq hisSub
    rw [← minDegree_eq_minDeg G] at hmin
    refine ⟨hmin, ?_⟩
    simpa [Audit.A3835s25.graphSize] using hedge

end Sub.S3835s25
