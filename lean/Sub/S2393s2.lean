import Mathlib
import Audit.A2393
import Audit.A2393s2

set_option autoImplicit false

namespace Sub.S2393s2

open scoped BigOperators
open Classical

theorem solution : Audit.A2393.claim_2 ↔ Audit.A2393s2.claim_1 := by
  have card_eq : ∀ (n : ℕ) (P : Fin n → Prop) (Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q],
      (∀ i : Fin n, P i ↔ Q i.val) →
      (Finset.univ.filter P).card = ((Finset.range n).filter Q).card := by
    intro n P Q _ _ h
    rw [Finset.card_filter, Finset.card_filter]
    have hsum : (∑ i : Fin n, if P i then 1 else 0) = ∑ i : Fin n, if Q i.val then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hp : P i
      · have hq : Q i.val := (h i).mp hp
        simp [hp, hq]
      · have hq : ¬ Q i.val := fun hq => hp ((h i).mpr hq)
        simp [hp, hq]
    rw [hsum, Fin.sum_univ_eq_sum_range (fun k => if Q k then 1 else 0) n]
  have key : ∀ (n : ℕ), 2 ≤ n → ∀ (xN : ℕ → ℝ) (xF : Fin n → Fin 2) (zN : ℕ → ℕ) (zF : Fin n → Fin 3),
      (∀ i : Fin n, xN i.val = ((xF i).val : ℝ)) → (∀ i : Fin n, (zF i).val = zN i.val) →
      ∀ i : Fin n, (Audit.A2393.pathGradient xF i = (zF i).val ↔
        Audit.A2393s2.gradIsing n xN i.val = (zN i.val : ℝ)) := by
    intro n hn xN xF zN zF hx hz i
    have hi_lt : i.val < n := i.isLt
    unfold Audit.A2393.pathGradient
    unfold Audit.A2393s2.gradIsing
    by_cases h0 : i.val = 0
    · have h1n : i.val + 1 < n := by omega
      have he : (1 : ℕ) = i.val + 1 := by omega
      have hx1 : xN 1 = ((xF ⟨i.val + 1, h1n⟩).val : ℝ) :=
        (congrArg xN he).trans (hx ⟨i.val + 1, h1n⟩)
      rw [dif_neg (show ¬ 0 < i.val by omega), dif_pos h1n, if_pos h0, zero_add, hz i, hx1]
      constructor <;> intro h <;> exact_mod_cast h
    · by_cases hlast : i.val = n - 1
      · have hne0 : ¬ i.val = 0 := h0
        have hnot : ¬ i.val + 1 < n := by omega
        have hprev : i.val - 1 < n := by omega
        have hpos : 0 < i.val := by omega
        have he : n - 2 = i.val - 1 := by omega
        have hx1 : xN (n - 2) = ((xF ⟨i.val - 1, hprev⟩).val : ℝ) :=
          (congrArg xN he).trans (hx ⟨i.val - 1, hprev⟩)
        rw [dif_pos hpos, dif_neg hnot, if_neg hne0, if_pos hlast, add_zero, hz i, hx1]
        constructor <;> intro h <;> exact_mod_cast h
      · have hne0 : ¬ i.val = 0 := h0
        have hprev : i.val - 1 < n := by omega
        have hnext : i.val + 1 < n := by omega
        have hpos : 0 < i.val := by omega
        have hx1 : xN (i.val - 1) = ((xF ⟨i.val - 1, hprev⟩).val : ℝ) := hx ⟨i.val - 1, hprev⟩
        have hx2 : xN (i.val + 1) = ((xF ⟨i.val + 1, hnext⟩).val : ℝ) := hx ⟨i.val + 1, hnext⟩
        rw [dif_pos hpos, dif_pos hnext, if_neg hne0, if_neg hlast, hz i, hx1, hx2]
        constructor <;> intro h <;> exact_mod_cast h
  unfold Audit.A2393.claim_2
  unfold Audit.A2393s2.claim_1
  constructor
  · intro H2 n hn z hz
    have hz_exists : ∀ i : Fin n, ∃ a : Fin 3, a.val = z i.val := by
      intro i
      rcases hz i.val i.isLt with h | h | h
      · exact ⟨⟨0, by norm_num⟩, by simp [h]⟩
      · exact ⟨⟨1, by norm_num⟩, by simp [h]⟩
      · exact ⟨⟨2, by norm_num⟩, by simp [h]⟩
    choose zF hzF using hz_exists
    obtain ⟨xF, hxF⟩ := H2 n hn zF
    have hx_exists : ∀ i : ℕ, ∃ r : ℝ, ∀ h : i < n, r = ((xF ⟨i, h⟩).val : ℝ) := by
      intro i
      by_cases hi : i < n
      · exact ⟨((xF ⟨i, hi⟩).val : ℝ), fun h => rfl⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose xN hxN using hx_exists
    refine ⟨xN, ?_, ?_⟩
    · intro i hi
      rw [hxN i hi]
      have hlt := (xF ⟨i, hi⟩).isLt
      have h01 : (xF ⟨i, hi⟩).val = 0 ∨ (xF ⟨i, hi⟩).val = 1 := by omega
      rcases h01 with h | h
      · left
        simp [h]
      · right
        simp [h]
    · have hxrel : ∀ i : Fin n, xN i.val = ((xF i).val : ℝ) := by
        intro i
        exact hxN i.val i.isLt
      have hiff : ∀ i : Fin n, Audit.A2393.pathGradient xF i = (zF i).val ↔
          Audit.A2393s2.gradIsing n xN i.val = (z i.val : ℝ) :=
        key n hn xN xF z zF hxrel hzF
      have hcard : (Finset.univ.filter (fun i => Audit.A2393.pathGradient xF i = (zF i).val)).card =
          ((Finset.range n).filter (fun i => Audit.A2393s2.gradIsing n xN i = (z i : ℝ))).card :=
        card_eq n (fun i => Audit.A2393.pathGradient xF i = (zF i).val)
          (fun i => Audit.A2393s2.gradIsing n xN i = (z i : ℝ)) hiff
      have hcast : (n : ℝ) ≤ 3 * (((Finset.univ.filter
          (fun i => Audit.A2393.pathGradient xF i = (zF i).val)).card : ℝ)) := by
        exact_mod_cast hxF
      rw [hcard] at hcast
      linarith [hcast]
  · intro H1 n hn zF
    have hz_exists : ∀ i : ℕ, ∃ k : ℕ, ∀ h : i < n, k = (zF ⟨i, h⟩).val := by
      intro i
      by_cases hi : i < n
      · exact ⟨(zF ⟨i, hi⟩).val, fun h => rfl⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose zN hzNspec using hz_exists
    have hzN : ∀ i : ℕ, i < n → zN i = 0 ∨ zN i = 1 ∨ zN i = 2 := by
      intro i hi
      rw [hzNspec i hi]
      have hlt := (zF ⟨i, hi⟩).isLt
      omega
    obtain ⟨xN, hxbin, hxcard⟩ := H1 n hn zN hzN
    have hx_exists : ∀ i : Fin n, ∃ a : Fin 2, (a.val : ℝ) = xN i.val := by
      intro i
      rcases hxbin i.val i.isLt with h | h
      · exact ⟨⟨0, by norm_num⟩, by simp [h]⟩
      · exact ⟨⟨1, by norm_num⟩, by simp [h]⟩
    choose xF hxF using hx_exists
    refine ⟨xF, ?_⟩
    have hxrel : ∀ i : Fin n, xN i.val = ((xF i).val : ℝ) := by
      intro i
      exact (hxF i).symm
    have hzrel : ∀ i : Fin n, (zF i).val = zN i.val := by
      intro i
      exact (hzNspec i.val i.isLt).symm
    have hiff : ∀ i : Fin n, Audit.A2393.pathGradient xF i = (zF i).val ↔
        Audit.A2393s2.gradIsing n xN i.val = (zN i.val : ℝ) :=
      key n hn xN xF zN zF hxrel hzrel
    have hcard : (Finset.univ.filter (fun i => Audit.A2393.pathGradient xF i = (zF i).val)).card =
        ((Finset.range n).filter (fun i => Audit.A2393s2.gradIsing n xN i = (zN i : ℝ))).card :=
      card_eq n (fun i => Audit.A2393.pathGradient xF i = (zF i).val)
        (fun i => Audit.A2393s2.gradIsing n xN i = (zN i : ℝ)) hiff
    have hcast : (n : ℝ) ≤ 3 * (((Finset.univ.filter
        (fun i => Audit.A2393.pathGradient xF i = (zF i).val)).card : ℝ)) := by
      rw [hcard]
      linarith [hxcard]
    exact_mod_cast hcast

end Sub.S2393s2
