import Mathlib
import Audit.A9004

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9655

theorem prove_claim_2 : Audit.A9004.claim_2 := by
  intro H hH hHuniv htype
  obtain ⟨h0H, hclosed, hfin⟩ := hH
  have hgaps_fin : (Audit.A9004.Gaps H).Finite := by
    have : Audit.A9004.Gaps H = Set.univ \ H := by
      ext x
      simp [Audit.A9004.Gaps]
    rw [this]
    exact hfin
  have hgaps_ne : (Audit.A9004.Gaps H).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    apply hHuniv
    ext x
    constructor
    · intro _
      trivial
    · intro _
      by_contra hx
      have : x ∈ Audit.A9004.Gaps H := hx
      rw [hcon] at this
      exact this
  set F : ℕ := Audit.A9004.Frobenius H with hFdef
  have hFgap : F ∈ Audit.A9004.Gaps H :=
    Set.Nonempty.csSup_mem hgaps_ne hgaps_fin
  have hFnotH : F ∉ H := hFgap
  have hgap_le : ∀ x : ℕ, x ∉ H → x ≤ F := by
    intro x hx
    exact le_csSup hgaps_fin.bddAbove hx
  have hgt_mem : ∀ x : ℕ, F < x → x ∈ H := by
    intro x hx
    by_contra hcon
    exact absurd (hgap_le x hcon) (by omega)
  have hInH_nat : ∀ x : ℕ, Audit.A9004.InH H (x : ℤ) ↔ x ∈ H := by
    intro x
    constructor
    · rintro ⟨h, hhH, hh⟩
      have : h = x := by exact_mod_cast hh
      rwa [this] at hhH
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hPF_bounds : ∀ x : ℤ, x ∈ Audit.A9004.PF H → 1 ≤ x ∧ x ≤ F := by
    intro x hx
    obtain ⟨hxnot, hxpf⟩ := hx
    constructor
    · by_contra hlt
      push_neg at hlt
      rcases eq_or_lt_of_le (show x ≤ 0 by omega) with hx0 | hx0
      · apply hxnot
        rw [hx0]
        exact ⟨0, h0H, by simp⟩
      · set h : ℕ := (F - x).toNat with hhdef
        have hhgt : F < h := by
          rw [hhdef]
          omega
        have hhH : h ∈ H := hgt_mem h hhgt
        have hhne : h ≠ 0 := by omega
        have hsum : x + (h : ℤ) = F := by
          rw [hhdef, Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ F - x)]
          omega
        have := hxpf h hhH hhne
        rw [hsum] at this
        exact hFnotH ((hInH_nat F).mp this)
    · by_contra hlt
      push_neg at hlt
      have hxnonneg : (0 : ℤ) ≤ x := by omega
      have hmem : x.toNat ∈ H := by
        apply hgt_mem
        omega
      apply hxnot
      exact ⟨x.toNat, hmem, by rw [Int.toNat_of_nonneg hxnonneg]⟩
  have hFPF : (F : ℤ) ∈ Audit.A9004.PF H := by
    constructor
    · intro hIn
      exact hFnotH ((hInH_nat F).mp hIn)
    · intro h hhH hhne
      exact ⟨F + h, hgt_mem (F + h) (by omega), by push_cast; ring⟩
  have hPF_fin : (Audit.A9004.PF H).Finite := by
    apply Set.Finite.subset (Set.finite_Icc (1 : ℤ) F)
    intro x hx
    obtain ⟨h1, h2⟩ := hPF_bounds x hx
    exact ⟨h1, h2⟩
  have hPFdiff_ne : (Audit.A9004.PF H \ {(F : ℤ)}).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    have hsub : Audit.A9004.PF H ⊆ {(F : ℤ)} := by
      intro x hx
      by_contra hxF
      have : x ∈ Audit.A9004.PF H \ {(F : ℤ)} := ⟨hx, hxF⟩
      rw [hcon] at this
      exact this
    have hcard : hPF_fin.toFinset.card ≤ 1 := by
      have h1 : hPF_fin.toFinset ⊆ {(F : ℤ)} := by
        intro x hx
        rw [Set.Finite.mem_toFinset] at hx
        have := hsub hx
        simpa using this
      calc hPF_fin.toFinset.card
          ≤ ({(F : ℤ)} : Finset ℤ).card := Finset.card_le_card h1
        _ = 1 := Finset.card_singleton F
    have htype_eq : Audit.A9004.TypeH H =
        hPF_fin.toFinset.card := by
      unfold Audit.A9004.TypeH
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hPF_fin]
    omega
  set m : ℤ := sInf (Audit.A9004.PF H) with hmdef
  set M : ℤ := sSup (Audit.A9004.PF H \ {(F : ℤ)}) with hMdef
  have hmPF : m ∈ Audit.A9004.PF H :=
    Set.Nonempty.csInf_mem ⟨F, hFPF⟩ hPF_fin
  have hm_le : ∀ x : ℤ, x ∈ Audit.A9004.PF H → m ≤ x := by
    intro x hx
    exact csInf_le hPF_fin.bddBelow hx
  have hMPFdiff : M ∈ Audit.A9004.PF H \ {(F : ℤ)} :=
    Set.Nonempty.csSup_mem hPFdiff_ne (hPF_fin.subset Set.diff_subset)
  have hMPF : M ∈ Audit.A9004.PF H := hMPFdiff.1
  have hMneF : M ≠ F := by
    intro hcontra
    apply hMPFdiff.2
    simp [hcontra]
  have hle_M : ∀ x : ℤ, x ∈ Audit.A9004.PF H → x ≠ F → x ≤ M := by
    intro x hx hxF
    exact le_csSup (hPF_fin.subset Set.diff_subset).bddAbove ⟨hx, by simp [hxF]⟩
  obtain ⟨hm1, -⟩ := hPF_bounds m hmPF
  obtain ⟨hM1, hMF⟩ := hPF_bounds M hMPF
  have hMltF : M < F := lt_of_le_of_ne hMF hMneF
  have hmleM : m ≤ M := hm_le M hMPF
  have hmltF : m < F := lt_of_le_of_lt hmleM hMltF
  by_contra hgoal
  push_neg at hgoal
  -- g = F - m is a gap strictly above M
  set g : ℕ := F - m.toNat with hgdef
  have hmg : (m : ℤ) + g = F := by
    rw [hgdef]
    have hmtoNat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
    have : ((F - m.toNat : ℕ) : ℤ) = F - m := by
      rw [Nat.cast_sub (by omega : m.toNat ≤ F), hmtoNat]
    rw [this]
    omega
  have hgnotH : g ∉ H := by
    intro hgH
    have hgne : g ≠ 0 := by
      intro hg0
      rw [hg0] at hmg
      simp at hmg
      omega
    have := hmPF.2 g hgH hgne
    rw [hmg] at this
    exact hFnotH ((hInH_nat F).mp this)
  have hgM : M < g := by
    have : ((g : ℕ) : ℤ) = F - m := by omega
    omega
  -- extend g to a maximal gap p = g + h0 with h0 in H
  set S : Set ℕ := {p | p ∉ H ∧ g ≤ p ∧ ∃ h ∈ H, p = g + h} with hSdef
  have hS_fin : S.Finite := by
    apply Set.Finite.subset hgaps_fin
    intro p hp
    exact hp.1
  have hgS : g ∈ S := ⟨hgnotH, le_rfl, 0, h0H, by simp⟩
  set p : ℕ := sSup S with hpdef
  have hpS : p ∈ S := Set.Nonempty.csSup_mem ⟨g, hgS⟩ hS_fin
  obtain ⟨hpnotH, hpg, h0, h0H', hpeq⟩ := hpS
  have hpPF : (p : ℤ) ∈ Audit.A9004.PF H := by
    constructor
    · intro hIn
      exact hpnotH ((hInH_nat p).mp hIn)
    · intro h hhH hhne
      by_cases hph : p + h ∈ H
      · exact ⟨p + h, hph, by push_cast; ring⟩
      · exfalso
        have hmemS : p + h ∈ S :=
          ⟨hph, by omega, h0 + h, hclosed h0 h0H' h hhH, by omega⟩
        have hle : p + h ≤ p := le_csSup hS_fin.bddAbove hmemS
        omega
  have hpneF : (p : ℤ) ≠ F := by
    intro hpF
    have hpeqF : p = F := by exact_mod_cast hpF
    apply hmPF.1
    refine ⟨h0, h0H', ?_⟩
    have h1 : ((g + h0 : ℕ) : ℤ) = F := by rw [← hpeq, hpeqF]
    have h2 : (m : ℤ) + g = F := hmg
    push_cast at h1
    omega
  have hp_le_M : (p : ℤ) ≤ M := hle_M p hpPF hpneF
  have : M < p := lt_of_lt_of_le hgM (by exact_mod_cast hpg)
  omega

end Sub.S9655
