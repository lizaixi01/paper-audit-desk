import Mathlib
import Audit.A7603

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9342

open Finset Audit.A7603
open scoped Classical

theorem prove_claim_1 : Audit.A7603.claim_1 := by
  intro n G hconn
  have hne : (univ : Finset (Fin n)).Nonempty := by
    obtain ⟨v⟩ := hconn.nonempty
    exact ⟨v, mem_univ v⟩
  have hrad : ∀ x : Fin n, rad G ≤ ecc G x := by
    intro x
    unfold rad
    rw [dif_pos hne]
    exact inf'_le _ (mem_univ x)
  have hdiam : ∀ x : Fin n, ecc G x ≤ diamG G := by
    intro x
    unfold diamG
    exact le_sup (mem_univ x)
  have hsumdeg : ∑ x : Fin n, G.degree x = 2 * edges G :=
    SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hxi_rad : ∑ x : Fin n, G.degree x * rad G ≤ xi G :=
    sum_le_sum fun x _ => Nat.mul_le_mul_left _ (hrad x)
  have hxi_diam : xi G ≤ ∑ x : Fin n, G.degree x * diamG G :=
    sum_le_sum fun x _ => Nat.mul_le_mul_left _ (hdiam x)
  have hsum_rad : ∑ x : Fin n, G.degree x * rad G = 2 * edges G * rad G := by
    rw [← sum_mul, hsumdeg]
  have hsum_diam : ∑ x : Fin n, G.degree x * diamG G = 2 * edges G * diamG G := by
    rw [← sum_mul, hsumdeg]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · constructor
    · intro heq
      by_cases hn : n = 1
      · intro u v
        subst hn
        exact congrArg (ecc G) (Subsingleton.elim u v)
      · have hn2 : 2 ≤ n := by
          obtain ⟨v⟩ := hconn.nonempty
          have hv : v.val < n := v.isLt
          omega
        haveI : Nontrivial (Fin n) :=
          ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
        have hdeg : ∀ x : Fin n, 0 < G.degree x :=
          fun x => hconn.preconnected.degree_pos_of_nontrivial x
        have hsum0 : ∑ x : Fin n, G.degree x * (ecc G x - rad G) = 0 := by
          have hterm : ∀ x : Fin n,
              G.degree x * (ecc G x - rad G) =
                G.degree x * ecc G x - G.degree x * rad G :=
            fun x => Nat.mul_sub _ _ _
          rw [sum_congr rfl (fun x _ => hterm x)]
          rw [sum_tsub_distrib univ (fun x _ => Nat.mul_le_mul_left _ (hrad x))]
          show xi G - ∑ x : Fin n, G.degree x * rad G = 0
          omega
        have hall : ∀ x : Fin n, ecc G x = rad G := by
          intro x
          have hx := (sum_eq_zero_iff_of_nonneg
            (s := univ) (f := fun x : Fin n => G.degree x * (ecc G x - rad G))
            (fun x _ => Nat.zero_le _)).mp hsum0 x (mem_univ x)
          have : ecc G x - rad G = 0 := by
            rcases Nat.mul_eq_zero.mp hx with h | h
            · have := hdeg x; omega
            · exact h
          have := hrad x
          omega
        intro u v
        rw [hall u, hall v]
    · intro hcent
      obtain ⟨x₀, -, hx₀⟩ := exists_mem_eq_inf' hne (ecc G)
      have hrad_eq : rad G = ecc G x₀ := by
        unfold rad
        rw [dif_pos hne]
        exact hx₀
      have hall : ∀ x : Fin n, ecc G x = rad G := by
        intro x
        rw [hrad_eq]
        exact hcent x x₀
      have : xi G = ∑ x : Fin n, G.degree x * rad G :=
        sum_congr rfl fun x _ => by rw [hall x]
      omega
  · constructor
    · intro heq
      by_cases hn : n = 1
      · intro u v
        subst hn
        exact congrArg (ecc G) (Subsingleton.elim u v)
      · have hn2 : 2 ≤ n := by
          obtain ⟨v⟩ := hconn.nonempty
          have hv : v.val < n := v.isLt
          omega
        haveI : Nontrivial (Fin n) :=
          ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
        have hdeg : ∀ x : Fin n, 0 < G.degree x :=
          fun x => hconn.preconnected.degree_pos_of_nontrivial x
        have hsum0 : ∑ x : Fin n, G.degree x * (diamG G - ecc G x) = 0 := by
          have hterm : ∀ x : Fin n,
              G.degree x * (diamG G - ecc G x) =
                G.degree x * diamG G - G.degree x * ecc G x :=
            fun x => Nat.mul_sub _ _ _
          rw [sum_congr rfl (fun x _ => hterm x)]
          rw [sum_tsub_distrib univ (fun x _ => Nat.mul_le_mul_left _ (hdiam x))]
          show (∑ x : Fin n, G.degree x * diamG G) - xi G = 0
          omega
        have hall : ∀ x : Fin n, ecc G x = diamG G := by
          intro x
          have hx := (sum_eq_zero_iff_of_nonneg
            (s := univ) (f := fun x : Fin n => G.degree x * (diamG G - ecc G x))
            (fun x _ => Nat.zero_le _)).mp hsum0 x (mem_univ x)
          have : diamG G - ecc G x = 0 := by
            rcases Nat.mul_eq_zero.mp hx with h | h
            · have := hdeg x; omega
            · exact h
          have := hdiam x
          omega
        intro u v
        rw [hall u, hall v]
    · intro hcent
      obtain ⟨x₀, -, hx₀⟩ := exists_mem_eq_sup univ hne (ecc G)
      have hdiam_eq : diamG G = ecc G x₀ := hx₀
      have hall : ∀ x : Fin n, ecc G x = diamG G := by
        intro x
        rw [hdiam_eq]
        exact hcent x x₀
      have : xi G = ∑ x : Fin n, G.degree x * diamG G :=
        sum_congr rfl fun x _ => by rw [hall x]
      omega

end Sub.S9342
