import Mathlib
import Audit.A7268

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8028

open scoped BigOperators

theorem prove_claim_8 : Audit.A7268.claim_8 := by
  intro V _ G
  constructor
  · rintro ⟨⟨hconn, hchem, hedge⟩, hn1⟩
    classical
    refine ⟨⟨hconn, hchem, hedge⟩, ?_⟩
    have hchem' : ∀ v : V, G.degree v ≤ 4 := by
      intro v
      have h := hchem v
      rwa [show Audit.A7268.somborDeg G v = G.degree v from rfl] at h
    have hvc : ∀ i : ℕ, Audit.A7268.somborVertCount G i = (Finset.univ.filter (fun v : V => G.degree v = i)).card := by
      intro i
      show (Finset.univ.filter (fun v : V => Audit.A7268.somborDeg G v = i)).card = _
      congr 1
    have hdegmem : ∀ v : V, G.degree v ∈ Finset.range 5 := by
      intro v
      simp only [Finset.mem_range]
      have := hchem' v
      omega
    have hsum1 : (∑ i ∈ Finset.range 5, Audit.A7268.somborVertCount G i) = Fintype.card V := by
      calc (∑ i ∈ Finset.range 5, Audit.A7268.somborVertCount G i)
          = ∑ i ∈ Finset.range 5, ∑ v : V, (if G.degree v = i then (1:ℕ) else 0) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [hvc i, Finset.card_eq_sum_ones, Finset.sum_filter]
        _ = ∑ v : V, ∑ i ∈ Finset.range 5, (if G.degree v = i then (1:ℕ) else 0) := Finset.sum_comm
        _ = ∑ v : V, 1 := by
            refine Finset.sum_congr rfl (fun v _ => ?_)
            rw [Finset.sum_ite_eq]
            simp [hdegmem v]
        _ = Fintype.card V := by simp
    have hsum2 : (∑ i ∈ Finset.range 5, i * Audit.A7268.somborVertCount G i) = ∑ v : V, G.degree v := by
      calc (∑ i ∈ Finset.range 5, i * Audit.A7268.somborVertCount G i)
          = ∑ i ∈ Finset.range 5, ∑ v : V, (if G.degree v = i then G.degree v else 0) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [hvc i, Finset.card_eq_sum_ones, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl (fun v _ => ?_)
            by_cases hv : G.degree v = i
            · simp [hv]
            · simp [hv]
        _ = ∑ v : V, ∑ i ∈ Finset.range 5, (if G.degree v = i then G.degree v else 0) := Finset.sum_comm
        _ = ∑ v : V, G.degree v := by
            refine Finset.sum_congr rfl (fun v _ => ?_)
            rw [Finset.sum_ite_eq]
            simp [hdegmem v]
    have hsum5 : Audit.A7268.somborVertCount G 0 + Audit.A7268.somborVertCount G 1 + Audit.A7268.somborVertCount G 2 + Audit.A7268.somborVertCount G 3 + Audit.A7268.somborVertCount G 4 = Fintype.card V := by
      have h := hsum1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
      omega
    have hw : Audit.A7268.somborVertCount G 1 + 2 * Audit.A7268.somborVertCount G 2 + 3 * Audit.A7268.somborVertCount G 3 + 4 * Audit.A7268.somborVertCount G 4 = 2 * Fintype.card V := by
      have h := hsum2
      have hhand : (∑ v : V, G.degree v) = 2 * G.edgeFinset.card := SimpleGraph.sum_degrees_eq_twice_card_edges G
      have he : Audit.A7268.somborEdgeNum G = G.edgeFinset.card := rfl
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
      omega
    have hne1 : Fintype.card V ≠ 1 := by
      intro hc
      haveI : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hbot : G = ⊥ := SimpleGraph.eq_bot_iff_forall_not_adj.mpr (fun a b hab => hab.ne (Subsingleton.elim a b))
      have hz : Audit.A7268.somborEdgeNum G = 0 := by
        simp [Audit.A7268.somborEdgeNum, hbot]
      rw [hz] at hedge
      omega
    have hnt : Nontrivial V := by
      have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
      have h2 : 1 < Fintype.card V := by omega
      obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp h2
      exact ⟨a, b, hab⟩
    haveI := hnt
    have hpos : ∀ v : V, 0 < G.degree v := fun v => hconn.preconnected.degree_pos_of_nontrivial v
    have h0 : Audit.A7268.somborVertCount G 0 = 0 := by
      rw [hvc 0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _
      have := hpos v
      omega
    have hrel : Audit.A7268.somborVertCount G 1 = Audit.A7268.somborVertCount G 3 + 2 * Audit.A7268.somborVertCount G 4 := by omega
    have h3le : Audit.A7268.somborVertCount G 3 ≤ 2 := by omega
    have h4le : Audit.A7268.somborVertCount G 4 ≤ 1 := by omega
    by_cases h4 : Audit.A7268.somborVertCount G 4 = 1
    · right; right; left
      exact ⟨h4, by omega, by omega, by omega⟩
    · have h4' : Audit.A7268.somborVertCount G 4 = 0 := by omega
      by_cases h3 : Audit.A7268.somborVertCount G 3 = 0
      · left
        exact ⟨h4', h3, by omega, by omega⟩
      · by_cases h3' : Audit.A7268.somborVertCount G 3 = 1
        · right; left
          exact ⟨h4', h3', by omega, by omega⟩
        · right; right; right
          exact ⟨h4', by omega, by omega, by omega⟩
  · rintro ⟨hCU, hTable⟩
    refine ⟨hCU, ?_⟩
    unfold Audit.A7268.somborInTable2 at hTable
    rcases hTable with h | h | h | h
    · simp only [Audit.A7268.somborH1] at h
      omega
    · simp only [Audit.A7268.somborH2] at h
      omega
    · simp only [Audit.A7268.somborH3] at h
      omega
    · simp only [Audit.A7268.somborH4] at h
      omega

end Sub.S8028
