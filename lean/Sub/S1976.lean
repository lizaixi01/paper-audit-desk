import Mathlib
import Audit.A1636

set_option autoImplicit false

namespace Sub.S1976

theorem solution : Audit.A1636.claim_5 := by
  have hlen : ∀ n : ℕ, 1 ≤ n → Audit.A1636.decLen n = Nat.log 10 n + 1 := by
    intro n hn
    unfold Audit.A1636.decLen
    exact Nat.length_digits 10 n (by norm_num) (by omega)
  have hbound : ∀ n : ℕ, 1 ≤ n →
      10 ^ (Audit.A1636.decLen n - 1) ≤ n ∧ n < 10 ^ (Audit.A1636.decLen n) := by
    intro n hn
    rw [hlen n hn]
    constructor
    · have h := Nat.pow_log_le_self 10 (show n ≠ 0 by omega)
      simpa using h
    · have h := Nat.lt_pow_succ_log_self (show (1 : ℕ) < 10 by norm_num) n
      rw [Nat.succ_eq_add_one] at h
      exact h
  have hdecpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ Audit.A1636.decLen n := by
    intro n hn
    rw [hlen n hn]
    omega
  have hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      Audit.A1636.decLen m + Audit.A1636.decLen n - 1 ≤ Audit.A1636.decLen (m * n) := by
    intro m n hm hn
    obtain ⟨hm1, _hm2⟩ := hbound m hm
    obtain ⟨hn1, _hn2⟩ := hbound n hn
    obtain ⟨_hL1, hL2⟩ := hbound (m * n) (Nat.mul_pos hm hn)
    have ha := hdecpos m hm
    have hb := hdecpos n hn
    have hprod_low : 10 ^ (Audit.A1636.decLen m + Audit.A1636.decLen n - 2) ≤ m * n := by
      have h := Nat.mul_le_mul hm1 hn1
      rw [← pow_add] at h
      have hexp : (Audit.A1636.decLen m - 1) + (Audit.A1636.decLen n - 1) =
          Audit.A1636.decLen m + Audit.A1636.decLen n - 2 := by omega
      rwa [hexp] at h
    by_contra hlt
    have hle : Audit.A1636.decLen (m * n) ≤
        Audit.A1636.decLen m + Audit.A1636.decLen n - 2 := by omega
    have hpowle : (10 : ℕ) ^ Audit.A1636.decLen (m * n) ≤
        10 ^ (Audit.A1636.decLen m + Audit.A1636.decLen n - 2) :=
      pow_le_pow_right₀ (by norm_num) hle
    have hlt2 : m * n < 10 ^ (Audit.A1636.decLen m + Audit.A1636.decLen n - 2) :=
      lt_of_lt_of_le hL2 hpowle
    omega
  intro ι s n _hs hn
  have haux : ∀ t : Finset ι, (∀ i ∈ t, 1 ≤ n i) →
      (∑ i ∈ t, Audit.A1636.decLen (n i)) - (t.card - 1) ≤
        Audit.A1636.decLen (∏ i ∈ t, n i) := by
    intro t
    classical
    induction t using Finset.induction with
    | empty =>
        intro _
        simp
    | insert a t ha ih =>
        intro ht
        have ht' : ∀ i ∈ t, 1 ≤ n i := fun i hi => ht i (Finset.mem_insert_of_mem hi)
        have ha1 : 1 ≤ n a := ht a (Finset.mem_insert_self a t)
        have ih' := ih ht'
        have hprod1 : 1 ≤ ∏ i ∈ t, n i := Finset.prod_pos (f := n) (s := t) (fun i hi => ht' i hi)
        have hlow := hmul (n a) (∏ i ∈ t, n i) ha1 hprod1
        rcases Finset.eq_empty_or_nonempty t with rfl | hne
        · simp
        · have hC : 1 ≤ t.card := Finset.card_pos.mpr hne
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
          omega
  exact haux s hn

end Sub.S1976
