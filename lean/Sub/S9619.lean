import Mathlib
import Audit.A8968

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9619

theorem prove_claim_1 : Audit.A8968.claim_1 := by
  intro m n k G hk hkpos hmk hrow hpair htriple _hcol
  by_contra hcon
  push_neg at hcon
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hi0lt : 0 < m := by omega
  set i0 : Fin m := ⟨0, hi0lt⟩ with hi0
  have hsum0 : (∑ j : Fin n, G i0 j) = 1 := by
    have h := hrow i0
    simp only [hi0] at h
    rw [if_pos hkpos] at h
    exact h
  have hn : 0 < n := by
    by_contra hn
    push_neg at hn
    interval_cases n
    simp at hsum0
  have hcase : m - k = 0 ∨ m - k = 1 ∨ m - k = 2 := by omega
  rcases hcase with hcase | hcase | hcase
  · obtain ⟨j⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨i, hi, _⟩ := hcon j
    have := i.isLt
    omega
  · have hak : k < m := by omega
    set a : Fin m := ⟨k, hak⟩ with ha
    have hGa : ∀ j : Fin n, G a j = 1 := by
      intro j
      obtain ⟨i, hi, hne⟩ := hcon j
      have hival : i.val = k := by
        have := i.isLt
        omega
      have hia : i = a := Fin.ext hival
      rw [hia] at hne
      rcases h01 (G a j) with h0 | h1
      · exact absurd h0 hne
      · exact h1
    have hne : i0 ≠ a := by
      intro h
      have := congrArg Fin.val h
      simp only [hi0, ha] at this
      omega
    have hp := hpair i0 a hne
    simp only [hGa, mul_one] at hp
    rw [hsum0] at hp
    exact one_ne_zero hp
  · have hak : k < m := by omega
    have hbk : k + 1 < m := by omega
    set a : Fin m := ⟨k, hak⟩ with ha
    set b : Fin m := ⟨k + 1, hbk⟩ with hb
    have hGab : ∀ j : Fin n, G a j = 1 ∨ G b j = 1 := by
      intro j
      obtain ⟨i, hi, hne⟩ := hcon j
      have hival : i.val = k ∨ i.val = k + 1 := by
        have := i.isLt
        omega
      rcases hival with hv | hv
      · left
        have hia : i = a := Fin.ext hv
        rw [hia] at hne
        rcases h01 (G a j) with h0 | h1
        · exact absurd h0 hne
        · exact h1
      · right
        have hib : i = b := Fin.ext hv
        rw [hib] at hne
        rcases h01 (G b j) with h0 | h1
        · exact absurd h0 hne
        · exact h1
    have hne0a : i0 ≠ a := by
      intro h
      have := congrArg Fin.val h
      simp only [hi0, ha] at this
      omega
    have hne0b : i0 ≠ b := by
      intro h
      have := congrArg Fin.val h
      simp only [hi0, hb] at this
      omega
    have hneab : a ≠ b := by
      intro h
      have := congrArg Fin.val h
      simp only [ha, hb] at this
      omega
    have hpoint : ∀ j : Fin n, G i0 j =
        G i0 j * G a j + G i0 j * G b j + G i0 j * G a j * G b j := by
      intro j
      have key : ∀ u v w : ZMod 2, v = 1 ∨ w = 1 → u = u * v + u * w + u * v * w := by
        decide
      exact key _ _ _ (hGab j)
    have hsum : (∑ j : Fin n, G i0 j) =
        (∑ j : Fin n, G i0 j * G a j) + (∑ j : Fin n, G i0 j * G b j) +
          (∑ j : Fin n, G i0 j * G a j * G b j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hpoint j
    rw [hpair i0 a hne0a, hpair i0 b hne0b, htriple i0 a b hne0a hne0b hneab,
      hsum0] at hsum
    simp at hsum

end Sub.S9619
