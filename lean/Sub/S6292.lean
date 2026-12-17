import Audit.A4062
import Audit.A4062s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6292

open scoped Classical

private lemma filter_card_eq {α : Type} [Fintype α] (p : α → Prop)
    (d1 d2 : DecidablePred p) :
    (@Finset.filter α p d1 Finset.univ).card = (@Finset.filter α p d2 Finset.univ).card := by
  congr 1
  ext x
  simp

private lemma cOmega_eq {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (c : K) (d i : ℕ) :
    Audit.A4062.cOmega c d i = Audit.A4062s7.cOmega d c i := by
  unfold Audit.A4062.cOmega Audit.A4062s7.cOmega Audit.A4062s7.cDelta
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [filter_card_eq (fun x : K => (x + 1) ^ d - c * x ^ d = b)]

private lemma omega_ge_three_eq_zero {K : Type} [Field K] [Fintype K]
    (d : ℕ) (c : K)
    (hsum : Audit.A4062s7.cOmega d c 0 + Audit.A4062s7.cOmega d c 1 +
        Audit.A4062s7.cOmega d c 2 = Fintype.card K) :
    ∀ i : ℕ, 3 ≤ i → Audit.A4062s7.cOmega d c i = 0 := by
  intro i hi
  let S : ℕ → Finset K := fun k => Finset.univ.filter (fun b : K => Audit.A4062s7.cDelta d c 1 b = k)
  have hdisj : ∀ j k : ℕ, j ≠ k → Disjoint (S j) (S k) := by
    intro j k hjk
    rw [Finset.disjoint_left]
    intro b hbj hbk
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hbj hbk
    exact hjk (hbj.symm.trans hbk)
  have hcard_union :
      (((S 0 ∪ S 1) ∪ S 2) ∪ S i).card =
        (S 0).card + (S 1).card + (S 2).card + (S i).card := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact hdisj 0 1 (by omega)
    · rw [Finset.disjoint_union_left]
      exact ⟨hdisj 0 2 (by omega), hdisj 1 2 (by omega)⟩
    · rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨⟨hdisj 0 i (by omega), hdisj 1 i (by omega)⟩, hdisj 2 i (by omega)⟩
  have hle : (((S 0 ∪ S 1) ∪ S 2) ∪ S i).card ≤ Fintype.card K :=
    Finset.card_le_univ _
  have hS : ∀ k, (S k).card = Audit.A4062s7.cOmega d c k := fun _ => rfl
  rw [hcard_union, hS, hS, hS, hS] at hle
  omega

theorem solution : Audit.A4062.claim_7 ↔ Audit.A4062s7.claim_1 := by
  constructor
  · intro h p n hp hn heven hp8 K _ _ hcard c hc
    let _ : DecidableEq K := Classical.decEq K
    have hp4 : p % 4 = 1 ∨ (p % 4 = 3 ∧ Even n) := Or.inr ⟨by omega, heven⟩
    obtain ⟨h0, h1, h2⟩ := h p n K hp (by omega) hcard hp4 c hc heven hp8
    rw [cOmega_eq] at h0 h1 h2
    have h0' : (Audit.A4062s7.cOmega ((p ^ n + 1) / 2) c 0 : ℚ) =
        ((p : ℚ) ^ n + 2 * (-(p : ℚ)) ^ (n / 2) + 5) / 8 := by linarith
    have h1' : (Audit.A4062s7.cOmega ((p ^ n + 1) / 2) c 1 : ℚ) =
        (3 * (p : ℚ) ^ n - 2 * (-(p : ℚ)) ^ (n / 2) - 5) / 4 := by linarith
    have h2' : (Audit.A4062s7.cOmega ((p ^ n + 1) / 2) c 2 : ℚ) =
        ((p : ℚ) ^ n + 2 * (-(p : ℚ)) ^ (n / 2) + 5) / 8 := by linarith
    have hsumQ : (Audit.A4062s7.cOmega ((p ^ n + 1) / 2) c 0 : ℚ) +
        (Audit.A4062s7.cOmega ((p ^ n + 1) / 2) c 1 : ℚ) +
        (Audit.A4062s7.cOmega ((p ^ n + 1) / 2) c 2 : ℚ) = (p : ℚ) ^ n := by
      linarith
    have hsumN : Audit.A4062s7.cOmega ((p ^ n + 1) / 2) c 0 +
        Audit.A4062s7.cOmega ((p ^ n + 1) / 2) c 1 +
        Audit.A4062s7.cOmega ((p ^ n + 1) / 2) c 2 = Fintype.card K := by
      rw [hcard]
      exact_mod_cast hsumQ
    exact ⟨h0', h1', h2', omega_ge_three_eq_zero ((p ^ n + 1) / 2) c hsumN⟩
  · intro h p n K _ _ _ hp hn hcard _ c hc heven hp8
    obtain ⟨h0, h1, h2, _⟩ := h p n hp (by omega) heven hp8 K hcard c hc
    rw [cOmega_eq, cOmega_eq, cOmega_eq]
    refine ⟨by linarith, by linarith, by linarith⟩

end Sub.S6292
