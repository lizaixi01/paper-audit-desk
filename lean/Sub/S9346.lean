import Mathlib
import Audit.A7603

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9346

open Finset Audit.A7603
open scoped Classical

theorem auxDistLe {n : ℕ} (G : Graph n) (u v : Fin n) :
    G.dist u v ≤ ecc G u :=
  le_sup (mem_univ v)

theorem auxEccTwo {n : ℕ} {G : Graph n} (hconn : G.Connected)
    {u : Fin n} (hu : ¬ universal G u) : 2 ≤ ecc G u := by
  obtain ⟨v, hv⟩ := not_forall.mp hu
  push_neg at hv
  obtain ⟨hvne, hnonadj⟩ := hv
  have hdist2 : 2 ≤ G.dist u v := by
    rcases Nat.lt_or_ge (G.dist u v) 2 with h | h
    · interval_cases hdist : G.dist u v
      · exact absurd (hconn.dist_eq_zero_iff.mp hdist) (Ne.symm hvne)
      · exact absurd (SimpleGraph.dist_eq_one_iff_adj.mp hdist) hnonadj
    · exact h
  exact le_trans hdist2 (auxDistLe G u v)

theorem auxDegreeUniv {n : ℕ} {G : Graph n} {u : Fin n}
    (hu : universal G u) : G.degree u = n - 1 := by
  unfold SimpleGraph.degree
  have hset : G.neighborFinset u = univ.erase u := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, mem_erase, mem_univ, and_true]
    constructor
    · intro hadj hvu
      rw [hvu] at hadj
      exact G.irrefl hadj
    · intro hv
      exact hu v hv
  rw [hset, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]


theorem prove_claim_2 : Audit.A7603.claim_2 := by
  intro n G hn hconn hconnc
  haveI : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hdegpos : ∀ x : Fin n, 0 < G.degree x :=
    fun x => hconn.preconnected.degree_pos_of_nontrivial x
  have hdegposc : ∀ x : Fin n, 0 < Gᶜ.degree x :=
    fun x => hconnc.preconnected.degree_pos_of_nontrivial x
  have hnoUniv : ∀ u : Fin n, ¬ universal G u := by
    intro u hu
    obtain ⟨v, hv⟩ := (SimpleGraph.degree_pos_iff_exists_adj Gᶜ u).mp (hdegposc u)
    have hvu : v ≠ u := fun h => by rw [h] at hv; exact Gᶜ.irrefl hv
    have hadj : G.Adj u v := hu v hvu
    have hcompl := (SimpleGraph.compl_adj G u v).mp hv
    exact hcompl.2 hadj
  have hnoUnivc : ∀ u : Fin n, ¬ universal Gᶜ u := by
    intro u hu
    obtain ⟨v, hv⟩ := (SimpleGraph.degree_pos_iff_exists_adj G u).mp (hdegpos u)
    have hvu : v ≠ u := fun h => by rw [h] at hv; exact G.irrefl hv
    have hadjc : Gᶜ.Adj u v := hu v hvu
    have hcompl := (SimpleGraph.compl_adj G u v).mp hadjc
    exact hcompl.2 hv
  have hecc2 : ∀ x : Fin n, 2 ≤ ecc G x :=
    fun x => auxEccTwo hconn (hnoUniv x)
  have hecc2c : ∀ x : Fin n, 2 ≤ ecc Gᶜ x :=
    fun x => auxEccTwo hconnc (hnoUnivc x)
  have hdeg_le : ∀ x : Fin n, G.degree x ≤ n - 1 := by
    intro x
    by_cases hx : universal G x
    · rw [auxDegreeUniv hx]
    · have hsub : G.neighborFinset x ⊆ univ.erase x := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        rw [mem_erase]
        exact ⟨fun h => by rw [h] at hy; exact G.irrefl hy, mem_univ y⟩
      have hcard := Finset.card_le_card hsub
      rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hcard
      unfold SimpleGraph.degree
      exact hcard
  have hdegsum : ∀ x : Fin n, G.degree x + Gᶜ.degree x = n - 1 := by
    intro x
    rw [SimpleGraph.degree_compl, Fintype.card_fin]
    have h := hdeg_le x
    omega
  have hterm : ∀ x : Fin n, G.degree x * ecc G x + Gᶜ.degree x * ecc Gᶜ x =
      2 * (n - 1) + (G.degree x * (ecc G x - 2) +
        Gᶜ.degree x * (ecc Gᶜ x - 2)) := by
    intro x
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (hecc2 x)
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (hecc2c x)
    have hd := hdegsum x
    rw [ha, hb]
    simp only [Nat.add_sub_cancel_left]
    nlinarith [hd]
  have hsum : xi G + xi Gᶜ = 2 * n * (n - 1) +
      ∑ x : Fin n, (G.degree x * (ecc G x - 2) +
        Gᶜ.degree x * (ecc Gᶜ x - 2)) := by
    have h1 : xi G + xi Gᶜ =
        ∑ x : Fin n, (G.degree x * ecc G x + Gᶜ.degree x * ecc Gᶜ x) := by
      simp only [xi, Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      congr 2
      exact Subsingleton.elim _ _
    rw [h1, Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  refine ⟨by omega, ⟨fun heq => ?_, fun ⟨hcent, hrad, hcentc, hradc⟩ => ?_⟩⟩
  · have hexcess : ∑ x : Fin n, (G.degree x * (ecc G x - 2) +
        Gᶜ.degree x * (ecc Gᶜ x - 2)) = 0 := by omega
    have hall : ∀ x : Fin n, ecc G x = 2 ∧ ecc Gᶜ x = 2 := by
      intro x
      have hx := (Finset.sum_eq_zero_iff_of_nonneg
        (s := univ) (f := fun x : Fin n => G.degree x * (ecc G x - 2) +
          Gᶜ.degree x * (ecc Gᶜ x - 2)) (fun x _ => Nat.zero_le _)).mp
        hexcess x (mem_univ x)
      have h1 : G.degree x * (ecc G x - 2) = 0 := by omega
      have h2 : Gᶜ.degree x * (ecc Gᶜ x - 2) = 0 := by omega
      have e1 : ecc G x - 2 = 0 := by
        rcases Nat.mul_eq_zero.mp h1 with h | h
        · have := hdegpos x; omega
        · exact h
      have e2 : ecc Gᶜ x - 2 = 0 := by
        rcases Nat.mul_eq_zero.mp h2 with h | h
        · have := hdegposc x; omega
        · exact h
      have g1 := hecc2 x
      have g2 := hecc2c x
      omega
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    refine ⟨fun u v => by rw [(hall u).1, (hall v).1], ?_,
      fun u v => by rw [(hall u).2, (hall v).2], ?_⟩
    · unfold rad
      rw [dif_pos hne]
      apply le_antisymm
      · have h := inf'_le (ecc G) (mem_univ (⟨0, by omega⟩ : Fin n))
        rw [(hall ⟨0, by omega⟩).1] at h
        exact h
      · apply le_inf'
        intro x _
        rw [(hall x).1]
    · unfold rad
      rw [dif_pos hne]
      apply le_antisymm
      · have h := inf'_le (ecc Gᶜ) (mem_univ (⟨0, by omega⟩ : Fin n))
        rw [(hall ⟨0, by omega⟩).2] at h
        exact h
      · apply le_inf'
        intro x _
        rw [(hall x).2]
  · have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    have hall : ∀ x : Fin n, ecc G x = 2 := by
      obtain ⟨x₀, -, hx₀⟩ := exists_mem_eq_inf' hne (ecc G)
      have hrad_eq : rad G = ecc G x₀ := by
        unfold rad
        rw [dif_pos hne]
        exact hx₀
      intro x
      have h := hcent x x₀
      omega
    have hallc : ∀ x : Fin n, ecc Gᶜ x = 2 := by
      obtain ⟨x₀, -, hx₀⟩ := exists_mem_eq_inf' hne (ecc Gᶜ)
      have hrad_eq : rad Gᶜ = ecc Gᶜ x₀ := by
        unfold rad
        rw [dif_pos hne]
        exact hx₀
      intro x
      have h := hcentc x x₀
      omega
    have hexcess : ∑ x : Fin n, (G.degree x * (ecc G x - 2) +
        Gᶜ.degree x * (ecc Gᶜ x - 2)) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      rw [hall x, hallc x]
      simp
    omega

end Sub.S9346
