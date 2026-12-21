import Mathlib
import Audit.A7603

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9343

open Finset Audit.A7603
open scoped Classical

theorem prove_claim_7 : Audit.A7603.claim_7 := by
  intro n G hn hconn
  haveI : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hdeg : ∀ x : Fin n, 0 < G.degree x :=
    fun x => hconn.preconnected.degree_pos_of_nontrivial x
  have hdist_le : ∀ u v : Fin n, G.dist u v ≤ ecc G u := by
    intro u v
    unfold ecc
    exact le_sup (mem_univ v)
  have hsum_le : ∀ u : Fin n, ∑ v : Fin n, G.dist u v ≤ (n - 1) * ecc G u := by
    intro u
    have h1 : ∑ v : Fin n, G.dist u v = ∑ v ∈ univ.erase u, G.dist u v := by
      rw [← sum_erase_add _ _ (mem_univ u)]
      simp
    rw [h1]
    calc ∑ v ∈ univ.erase u, G.dist u v
        ≤ ∑ _v ∈ univ.erase u, ecc G u :=
          sum_le_sum fun v _ => hdist_le u v
      _ = (n - 1) * ecc G u := by
          rw [sum_const, card_erase_of_mem (mem_univ u), card_univ,
            Fintype.card_fin, smul_eq_mul]
  have hineq : degreeDist G ≤ (n - 1) * xi G := by
    unfold degreeDist xi
    rw [mul_sum]
    apply sum_le_sum
    intro u _
    calc G.degree u * ∑ v : Fin n, G.dist u v
        ≤ G.degree u * ((n - 1) * ecc G u) :=
          Nat.mul_le_mul_left _ (hsum_le u)
      _ = (n - 1) * (G.degree u * ecc G u) := by ring
  refine ⟨hineq, ?_⟩
  constructor
  · intro heq
    have hsum0 : ∑ u : Fin n,
        G.degree u * ((n - 1) * ecc G u - ∑ v : Fin n, G.dist u v) = 0 := by
      have hterm : ∀ u : Fin n,
          G.degree u * ((n - 1) * ecc G u - ∑ v : Fin n, G.dist u v) =
            (n - 1) * (G.degree u * ecc G u) -
              G.degree u * ∑ v : Fin n, G.dist u v := by
        intro u
        rw [Nat.mul_sub]
        congr 1
        ring
      rw [sum_congr rfl (fun u _ => hterm u)]
      rw [sum_tsub_distrib univ (fun u _ =>
        Nat.mul_le_mul_left _ (hsum_le u) |>.trans_eq (by ring))]
      show (∑ u : Fin n, (n - 1) * (G.degree u * ecc G u)) - degreeDist G = 0
      rw [← mul_sum]
      show (n - 1) * xi G - degreeDist G = 0
      omega
    have hecc1 : ∀ u : Fin n, ecc G u = 1 := by
      intro u
      have hu := (sum_eq_zero_iff_of_nonneg
        (s := univ)
        (f := fun u : Fin n =>
          G.degree u * ((n - 1) * ecc G u - ∑ v : Fin n, G.dist u v))
        (fun u _ => Nat.zero_le _)).mp hsum0 u (mem_univ u)
      have hdiff : (n - 1) * ecc G u - ∑ v : Fin n, G.dist u v = 0 := by
        rcases Nat.mul_eq_zero.mp hu with h | h
        · have := hdeg u; omega
        · exact h
      have hsum_eq : ∑ v : Fin n, G.dist u v = (n - 1) * ecc G u := by
        have := hsum_le u
        omega
      have hsum_erase : ∑ v ∈ univ.erase u, G.dist u v = (n - 1) * ecc G u := by
        have h1 : ∑ v : Fin n, G.dist u v = ∑ v ∈ univ.erase u, G.dist u v := by
          rw [← sum_erase_add _ _ (mem_univ u)]
          simp
        omega
      have hsum0' : ∑ v ∈ univ.erase u, (ecc G u - G.dist u v) = 0 := by
        rw [sum_tsub_distrib (univ.erase u) (fun v _ => hdist_le u v)]
        rw [sum_const, card_erase_of_mem (mem_univ u), card_univ,
          Fintype.card_fin, smul_eq_mul, hsum_erase]
        omega
      obtain ⟨v, hv⟩ : ∃ v : Fin n, G.Adj u v := by
        have hpos : 0 < (G.neighborFinset u).card := hdeg u
        obtain ⟨v, hv⟩ := card_pos.mp hpos
        exact ⟨v, by simpa using hv⟩
      have hvu : v ∈ univ.erase u := by
        rw [mem_erase]
        exact ⟨fun h => by rw [← h] at hv; exact G.irrefl hv, mem_univ v⟩
      have hvterm := (sum_eq_zero_iff_of_nonneg
        (s := univ.erase u) (f := fun v : Fin n => ecc G u - G.dist u v)
        (fun v _ => Nat.zero_le _)).mp hsum0' v hvu
      have hdist1 : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hv
      have := hdist_le u v
      omega
    ext u v
    simp only [SimpleGraph.top_adj]
    constructor
    · intro h
      exact fun he => by rw [he] at h; exact G.irrefl h
    · intro hne
      have hdist : G.dist u v ≤ 1 := by
        have := hdist_le u v
        rw [hecc1 u] at this
        exact this
      have hdist_pos : 0 < G.dist u v := by
        rcases Nat.eq_zero_or_pos (G.dist u v) with h | h
        · exfalso
          apply hne
          exact hconn.dist_eq_zero_iff.mp h
        · exact h
      have : G.dist u v = 1 := by omega
      exact SimpleGraph.dist_eq_one_iff_adj.mp this
  · intro hG
    subst hG
    have hdeg_top : ∀ u : Fin n, (⊤ : SimpleGraph (Fin n)).degree u = n - 1 := by
      intro u
      unfold SimpleGraph.degree
      rw [SimpleGraph.neighborFinset_top, card_compl, card_singleton,
        Fintype.card_fin]
    have hdist_top : ∀ u v : Fin n,
        (⊤ : SimpleGraph (Fin n)).dist u v = if v = u then 0 else 1 := by
      intro u v
      by_cases h : v = u
      · subst h
        simp
      · rw [if_neg h]
        apply SimpleGraph.dist_eq_one_iff_adj.mpr
        simp [Ne.symm h]
    have hecc_top : ∀ u : Fin n, ecc (⊤ : SimpleGraph (Fin n)) u = 1 := by
      intro u
      unfold ecc
      apply le_antisymm
      · apply Finset.sup_le
        intro v _
        rw [hdist_top u v]
        split <;> omega
      · obtain ⟨v, hv⟩ : ∃ v : Fin n, v ≠ u := by
          by_cases hu : u = ⟨0, by omega⟩
          · exact ⟨⟨1, by omega⟩, by rw [hu]; simp⟩
          · exact ⟨⟨0, by omega⟩, fun h => hu h.symm⟩
        calc (1 : ℕ) = (⊤ : SimpleGraph (Fin n)).dist u v := by
              rw [hdist_top u v, if_neg hv]
          _ ≤ univ.sup ((⊤ : SimpleGraph (Fin n)).dist u) := le_sup (mem_univ v)
    have hsum_dist : ∀ u : Fin n,
        ∑ v : Fin n, (⊤ : SimpleGraph (Fin n)).dist u v = n - 1 := by
      intro u
      rw [← sum_erase_add _ _ (mem_univ u)]
      have herase : ∑ v ∈ univ.erase u, (⊤ : SimpleGraph (Fin n)).dist u v =
          n - 1 := by
        rw [sum_congr rfl (g := fun _v : Fin n => (1 : ℕ)) (fun v hv => by
          rw [hdist_top u v, if_neg (mem_erase.mp hv).1])]
        rw [sum_const, card_erase_of_mem (mem_univ u), card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
      rw [herase]
      simp
    have hxi : xi (⊤ : SimpleGraph (Fin n)) = n * (n - 1) := by
      unfold xi
      rw [sum_congr rfl (g := fun _u : Fin n => n - 1) (fun u _ => by
        simp only [hecc_top u, mul_one, SimpleGraph.degree,
          SimpleGraph.neighborFinset_eq_filter, SimpleGraph.top_adj]
        have hcard : (univ.erase u).card = n - 1 := by simp
        convert hcard using 1
        congr 1
        ext x
        simp [eq_comm])]
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hdd : degreeDist (⊤ : SimpleGraph (Fin n)) = n * ((n - 1) * (n - 1)) := by
      unfold degreeDist
      rw [sum_congr rfl (g := fun _u : Fin n => (n - 1) * (n - 1)) (fun u _ => by
        simp only [hsum_dist u, SimpleGraph.degree,
          SimpleGraph.neighborFinset_eq_filter, SimpleGraph.top_adj]
        have hcard : (univ.erase u).card = n - 1 := by simp
        rw [show (n - 1) * (n - 1) = (univ.erase u).card * (n - 1) by rw [hcard]]
        congr 1
        congr 1
        ext x
        simp [eq_comm])]
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hxi, hdd]
    ring

end Sub.S9343
