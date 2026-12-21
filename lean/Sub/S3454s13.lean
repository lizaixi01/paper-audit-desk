import Mathlib
import Audit.A3454
import Audit.A3454s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3454s13

theorem solution : Audit.A3454.claim_13 ↔ Audit.A3454s13.claim_1 := by
  have hcard_prime_pow : ∀ (F : Type) [Field F] [Fintype F],
      ∃ p t : ℕ, Nat.Prime p ∧ 0 < t ∧ Fintype.card F = p ^ t := by
    intro F _ _
    let p := ringChar F
    haveI : CharP F p := ringChar.charP F
    obtain ⟨t, hp, ht⟩ := FiniteField.card F p
    exact ⟨p, t.1, hp, t.2, by simpa only [Nat.card_eq_fintype_card] using! ht⟩
  have hlcd_iff : ∀ {F : Type} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)),
      Audit.A3454.IsEuclideanLCD C ↔ Audit.A3454s13.isEuclideanLCD C := by
    intro F _ n C
    unfold Audit.A3454.IsEuclideanLCD Audit.A3454s13.isEuclideanLCD
    rw [Submodule.eq_bot_iff]
    constructor
    · intro h x hx hy
      exact h x (Submodule.mem_inf.mpr ⟨hx, hy⟩)
    · intro h x hx
      exact h x (Submodule.mem_inf.mp hx).1 (Submodule.mem_inf.mp hx).2
  have hmds_iff : ∀ {F : Type} [Field F] [DecidableEq F] {n : ℕ}
      (C : Submodule F (Fin n → F)),
      C ≠ ⊥ →
      Module.finrank F C ≤ n →
      (Audit.A3454.IsMDS C ↔ Audit.A3454s13.isMDS C) := by
    intro F _ _ n C hCne hrle
    have hd_eq : n + 1 - Module.finrank F C = n - Module.finrank F C + 1 := by omega
    have hex : ∃ c ∈ C, c ≠ 0 := (Submodule.ne_bot_iff C).mp hCne
    have hS_ne : { w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ Audit.A3454.wt c = w }.Nonempty := by
      obtain ⟨c, hc, hne⟩ := hex
      exact ⟨Audit.A3454.wt c, c, hc, hne, rfl⟩
    have hmd_eq : Audit.A3454.minDist C =
        sInf { w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ Audit.A3454.wt c = w } := by
      unfold Audit.A3454.minDist
      exact if_pos hex
    unfold Audit.A3454.IsMDS Audit.A3454s13.isMDS
    rw [hmd_eq, hd_eq]
    constructor
    · intro hmd
      constructor
      · intro c hc hne
        refine ⟨Finset.univ.filter (fun i => c i ≠ 0), ?_, ?_⟩
        · have hmem : Audit.A3454.wt c ∈
              { w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ Audit.A3454.wt c = w } := ⟨c, hc, hne, rfl⟩
          have hle : n - Module.finrank F C + 1 ≤ Audit.A3454.wt c := by
            rw [← hmd]
            exact Nat.sInf_le hmem
          have hceq : Audit.A3454.wt c = (Finset.univ.filter (fun i => c i ≠ 0)).card := by
            unfold Audit.A3454.wt
            exact congrArg Finset.card (Finset.ext fun i => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          rw [← hceq]
          exact hle
        · intro i hi
          exact (Finset.mem_filter.mp hi).2
      · intro _
        have hmem : n - Module.finrank F C + 1 ∈
            { w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ Audit.A3454.wt c = w } := by
          rw [← hmd]
          exact Nat.sInf_mem hS_ne
        obtain ⟨c, hc, hne, hwt⟩ := hmem
        refine ⟨c, hc, hne, Finset.univ.filter (fun i => c i ≠ 0), ?_, ?_⟩
        · have hceq : (Finset.univ.filter (fun i => c i ≠ 0)).card = Audit.A3454.wt c := by
            unfold Audit.A3454.wt
            exact congrArg Finset.card (Finset.ext fun i => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          rw [hceq, hwt]
        · intro i
          exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩,
            fun h => (Finset.mem_filter.mp h).2⟩
    · intro ⟨hge, hex_eq⟩
      apply le_antisymm
      · obtain ⟨c, hc, hne, S, hScard, hSiff⟩ := hex_eq hCne
        have hwt : Audit.A3454.wt c = n - Module.finrank F C + 1 := by
          unfold Audit.A3454.wt
          have hfeq : Finset.univ.filter (fun i => c i ≠ 0) = S :=
            Finset.ext fun i => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hSiff i]
          rw [hfeq, hScard]
        exact Nat.sInf_le ⟨c, hc, hne, hwt⟩
      · obtain ⟨c, hc, hne, hwt⟩ := Nat.sInf_mem hS_ne
        obtain ⟨S, hSle, hSsub⟩ := hge c hc hne
        have hsub : S ⊆ Finset.univ.filter (fun i => c i ≠ 0) := fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hSsub i hi⟩
        have hcard_le : S.card ≤ Audit.A3454.wt c := by
          unfold Audit.A3454.wt
          exact Finset.card_le_card hsub
        rw [← hwt]
        exact le_trans hSle hcard_le
  constructor
  · intro h13 F _ _ k hk_pos hdvd hlt
    obtain ⟨p, m, hp, hm, hcard⟩ := hcard_prime_pow F
    rw [hcard] at hdvd hlt
    letI : DecidableEq F := Classical.decEq F
    obtain ⟨C, hrank, hlcd, hmds⟩ := h13 p m hp hm F hcard k hk_pos hdvd hlt
    have hCne : C ≠ ⊥ := by
      intro hbot
      have h0 : Module.finrank F C = 0 := by rw [hbot]; simp
      omega
    have hrle : Module.finrank F C ≤ 2 * k + 2 := by omega
    exact ⟨C, hrank, (hlcd_iff C).mp hlcd, (hmds_iff C hCne hrle).mp hmds⟩
  · intro h1 p m _ _ F _ _ _ hcard k hk_pos hdvd hlt
    rw [← hcard] at hdvd hlt
    obtain ⟨C, hrank, hlcd, hmds⟩ := h1 F k hk_pos hdvd hlt
    have hCne : C ≠ ⊥ := by
      intro hbot
      have h0 : Module.finrank F C = 0 := by rw [hbot]; simp
      omega
    have hrle : Module.finrank F C ≤ 2 * k + 2 := by omega
    exact ⟨C, hrank, (hlcd_iff C).mpr hlcd, (hmds_iff C hCne hrle).mpr hmds⟩

end Sub.S3454s13
