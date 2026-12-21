import Mathlib
import Audit.A7603

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9345

open Finset Audit.A7603
open scoped Classical

theorem prove_claim_3 : Audit.A7603.claim_3 := by
  intro n G hn hconn
  haveI : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hdeg : ∀ x : Fin n, 0 < G.degree x :=
    fun x => hconn.preconnected.degree_pos_of_nontrivial x
  have hdist_le : ∀ u v : Fin n, G.dist u v ≤ ecc G u := by
    intro u v
    unfold ecc
    exact le_sup (mem_univ v)
  have hecc_nonuniv : ∀ u : Fin n, ¬ universal G u → 2 ≤ ecc G u := by
    intro u hu
    unfold universal at hu
    push_neg at hu
    obtain ⟨v, hvne, hnonadj⟩ := hu
    have hdist2 : 2 ≤ G.dist u v := by
      rcases Nat.lt_or_ge (G.dist u v) 2 with h | h
      · interval_cases hdist : G.dist u v
        · exact absurd (hconn.dist_eq_zero_iff.mp hdist) (Ne.symm hvne)
        · exact absurd (SimpleGraph.dist_eq_one_iff_adj.mp hdist) hnonadj
      · exact h
    exact le_trans hdist2 (hdist_le u v)
  have hterm_nonuniv : ∀ u : Fin n, ¬ universal G u →
      2 ≤ G.degree u * ecc G u := by
    intro u hu
    have h1 : 1 * 2 ≤ G.degree u * ecc G u :=
      Nat.mul_le_mul (hdeg u) (hecc_nonuniv u hu)
    omega
  have hdeg_univ : ∀ u : Fin n, universal G u → G.degree u = n - 1 := by
    intro u hu
    unfold SimpleGraph.degree
    have hset : G.neighborFinset u = univ.erase u := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, mem_erase, mem_univ,
        and_true]
      constructor
      · intro hadj hvu
        rw [hvu] at hadj
        exact G.irrefl hadj
      · intro hv
        exact hu v hv
    rw [hset, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
  have hecc_univ : ∀ u : Fin n, universal G u → ecc G u = 1 := by
    intro u hu
    apply le_antisymm
    · unfold ecc
      apply Finset.sup_le
      intro v _
      by_cases hv : v = u
      · rw [hv]
        simp
      · rw [SimpleGraph.dist_eq_one_iff_adj.mpr (hu v hv)]
    · obtain ⟨v, hv⟩ := exists_ne u
      have h1 : G.dist u v = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (hu v hv)
      rw [← h1]
      exact hdist_le u v
  have hterm_univ : ∀ u : Fin n, universal G u →
      G.degree u * ecc G u = n - 1 := by
    intro u hu
    rw [hdeg_univ u hu, hecc_univ u hu, mul_one]
  -- degree sum lower bound via a spanning tree
  have hsumdeg : 2 * (n - 1) ≤ ∑ x : Fin n, G.degree x := by
    obtain ⟨T, hTG, hTtree⟩ := hconn.exists_isTree_le
    have hdeg_mono : ∀ x : Fin n, T.degree x ≤ G.degree x := by
      intro x
      unfold SimpleGraph.degree
      apply card_le_card
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv ⊢
      exact hTG hv
    have hTedges : T.edgeFinset.card = n - 1 := by
      have h := hTtree.card_edgeFinset
      rw [Fintype.card_fin] at h
      omega
    have hTsum : ∑ x : Fin n, T.degree x = 2 * (n - 1) := by
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges, hTedges]
    rw [← hTsum]
    exact sum_le_sum fun x _ => hdeg_mono x
  set U : Finset (Fin n) := univ.filter (universal G) with hU
  have hUmem : ∀ u : Fin n, u ∈ U ↔ universal G u := by
    intro u
    simp [hU]
  have hxi_split : xi G = U.card * (n - 1) +
      ∑ u ∈ Uᶜ, G.degree u * ecc G u := by
    unfold xi
    rw [← sum_add_sum_compl U (fun u => G.degree u * ecc G u)]
    congr 1
    rw [sum_congr rfl (g := fun _u : Fin n => n - 1)
      (fun u hu => hterm_univ u ((hUmem u).mp hu))]
    rw [sum_const, smul_eq_mul]
  have hcompl_card : Uᶜ.card = n - U.card := by
    rw [card_compl, Fintype.card_fin]
  have hcompl_ge : 2 * (n - U.card) ≤
      ∑ u ∈ Uᶜ, G.degree u * ecc G u := by
    rw [← hcompl_card, mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro u hu
    apply hterm_nonuniv
    intro huniv
    exact (mem_compl.mp hu) ((hUmem u).mpr huniv)
  have hUle : U.card ≤ n := by
    have h := card_le_card (s := U) (t := univ) (subset_univ U)
    rwa [card_univ, Fintype.card_fin] at h
  have hineq : 3 * (n - 1) ≤ xi G := by
    rcases Nat.eq_zero_or_pos U.card with ha | ha
    · have hxi2 : 2 * ∑ x : Fin n, G.degree x ≤ xi G := by
        unfold xi
        rw [mul_sum]
        apply sum_le_sum
        intro u _
        have hnonuniv : ¬ universal G u := by
          intro huniv
          have huU : u ∈ U := (hUmem u).mpr huniv
          have hempty : U = ∅ := card_eq_zero.mp ha
          rw [hempty] at huU
          exact notMem_empty u huU
        have h := Nat.mul_le_mul_left (G.degree u) (hecc_nonuniv u hnonuniv)
        omega
      omega
    · rcases eq_or_lt_of_le (show 1 ≤ U.card from ha) with ha1 | ha2
      · have hcg := hcompl_ge
        rw [← ha1] at hcg
        have hxs := hxi_split
        rw [← ha1] at hxs
        omega
      · have hprod : 2 * (n - 1) ≤ U.card * (n - 1) :=
          Nat.mul_le_mul_right _ ha2
        rcases eq_or_lt_of_le (show 2 ≤ U.card from ha2) with ha2' | ha3
        · have hcg := hcompl_ge
          rw [← ha2'] at hcg
          have hxs := hxi_split
          rw [← ha2'] at hxs
          omega
        · have hprod3 : 3 * (n - 1) ≤ U.card * (n - 1) :=
            Nat.mul_le_mul_right _ ha3
          omega
  refine ⟨hineq, ?_⟩
  constructor
  · intro heq
    have ha1 : U.card = 1 := by
      rcases Nat.eq_zero_or_pos U.card with ha | ha
      · have hxi2 : 2 * ∑ x : Fin n, G.degree x ≤ xi G := by
          unfold xi
          rw [mul_sum]
          apply sum_le_sum
          intro u _
          have hnonuniv : ¬ universal G u := by
            intro huniv
            have huU : u ∈ U := (hUmem u).mpr huniv
            have : U = ∅ := card_eq_zero.mp ha
            rw [this] at huU
            exact notMem_empty u huU
          have h := Nat.mul_le_mul_left (G.degree u)
            (hecc_nonuniv u hnonuniv)
          omega
        omega
      · rcases eq_or_lt_of_le (show 1 ≤ U.card from ha) with ha1 | ha2
        · exact ha1.symm
        · rcases eq_or_lt_of_le (show 2 ≤ U.card from ha2) with ha2' | ha3
          · rw [hxi_split, ← ha2'] at heq
            omega
          · have hprod3 : 3 * (n - 1) ≤ U.card * (n - 1) :=
              Nat.mul_le_mul_right _ ha3
            rcases Nat.eq_zero_or_pos (n - U.card) with hb | hb
            · have hcardn : U.card = n := by omega
              rw [hxi_split, hcardn] at heq
              have hprod4 : 4 * (n - 1) ≤ n * (n - 1) :=
                Nat.mul_le_mul_right _ hn
              omega
            · omega
    obtain ⟨u, huU⟩ := card_eq_one.mp ha1
    have huniv : universal G u := by
      apply (hUmem u).mp
      rw [huU]
      exact mem_singleton_self u
    refine ⟨u, huniv, ?_⟩
    intro v hvne
    have hvcompl : v ∈ Uᶜ := by
      rw [mem_compl, huU]
      simp [hvne]
    have hsumcompl : ∑ w ∈ Uᶜ, G.degree w * ecc G w = 2 * (n - 1) := by
      rw [hxi_split, ha1] at heq
      omega
    have hterm2 : G.degree v * ecc G v = 2 := by
      have hconst : ∑ _w ∈ Uᶜ, 2 = 2 * (n - 1) := by
        rw [sum_const, hcompl_card, ha1, smul_eq_mul]
        ring
      have hle : ∀ w ∈ Uᶜ, 2 ≤ G.degree w * ecc G w := by
        intro w hw
        apply hterm_nonuniv
        intro hunivw
        exact (mem_compl.mp hw) ((hUmem w).mpr hunivw)
      have h := (Finset.sum_eq_sum_iff_of_le hle).mp (by rw [hconst, hsumcompl])
      exact (h v hvcompl).symm
    have hnonuniv : ¬ universal G v := by
      intro hunivv
      have hvU : v ∈ U := (hUmem v).mpr hunivv
      rw [huU] at hvU
      exact hvne (mem_singleton.mp hvU)
    have hecc2 := hecc_nonuniv v hnonuniv
    have hprod : G.degree v * 2 ≤ G.degree v * ecc G v :=
      Nat.mul_le_mul_left _ hecc2
    have hd := hdeg v
    omega
  · rintro ⟨u, huniv, hleaf⟩
    have hecc_leaf : ∀ v : Fin n, v ≠ u → ecc G v = 2 := by
      intro v hvne
      apply le_antisymm
      · unfold ecc
        apply Finset.sup_le
        intro w _
        by_cases hw : w = u
        · rw [hw, SimpleGraph.dist_eq_one_iff_adj.mpr
            ((huniv v hvne).symm)]
          omega
        · have hwalk : G.dist v w ≤ 2 := le_trans (SimpleGraph.dist_le (SimpleGraph.Walk.cons (huniv v hvne).symm (SimpleGraph.Walk.cons (huniv w hw) SimpleGraph.Walk.nil))) (by simp)
          exact hwalk
      · obtain ⟨w, hw⟩ : ∃ w : Fin n, w ∉ ({u, v} : Finset (Fin n)) := by
          by_contra hcon
          push_neg at hcon
          have hsub : (univ : Finset (Fin n)) ⊆ {u, v} :=
            fun x _ => hcon x
          have hcard := card_le_card hsub
          rw [card_univ, Fintype.card_fin] at hcard
          have h2 : ({u, v} : Finset (Fin n)).card ≤ 2 := by
            calc ({u, v} : Finset (Fin n)).card
                ≤ ({v} : Finset (Fin n)).card + 1 := card_insert_le u {v}
              _ = 2 := by simp
          omega
        simp only [mem_insert, mem_singleton, not_or] at hw
        have hdist2 : 2 ≤ G.dist v w := by
          rcases Nat.lt_or_ge (G.dist v w) 2 with h | h
          · interval_cases hdist : G.dist v w
            · exact absurd (hconn.dist_eq_zero_iff.mp hdist) (fun h => hw.2 h.symm)
            · have hadj : G.Adj v w :=
                SimpleGraph.dist_eq_one_iff_adj.mp hdist
              have hsub : ({u, w} : Finset (Fin n)) ⊆ G.neighborFinset v := by
                intro x hx
                simp only [mem_insert, mem_singleton] at hx
                rw [SimpleGraph.mem_neighborFinset]
                rcases hx with rfl | rfl
                · exact (huniv v hvne).symm
                · exact hadj
              have hcard := card_le_card hsub
              have hdegv : G.degree v = 1 := hleaf v hvne
              unfold SimpleGraph.degree at hdegv
              rw [hdegv] at hcard
              have hcard2 : ({u, w} : Finset (Fin n)).card = 2 :=
                card_pair (fun h => hw.1 h.symm)
              omega
          · exact h
        exact le_trans hdist2 (hdist_le v w)
    unfold xi
    rw [← sum_erase_add _ _ (mem_univ u), hterm_univ u huniv]
    have herase : ∑ v ∈ univ.erase u, G.degree v * ecc G v =
        2 * (n - 1) := by
      rw [sum_congr rfl (g := fun _v : Fin n => 2) (fun v hv => by
        have hvne : v ≠ u := (mem_erase.mp hv).1
        rw [hleaf v hvne, hecc_leaf v hvne])]
      rw [sum_const, card_erase_of_mem (mem_univ u), card_univ,
        Fintype.card_fin, smul_eq_mul]
      ring
    rw [herase]
    ring

end Sub.S9345
