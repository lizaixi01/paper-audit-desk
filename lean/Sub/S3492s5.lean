import Mathlib
import Audit.A3492
import Audit.A3492s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3492s5

theorem solution : Audit.A3492.claim_5 ↔ Audit.A3492s5.claim_1 := by
  have key : ∀ (ℓ : ℝ → ℝ → ℝ)
      (E : (T : ℕ) → (Fin T → ℤ) → (Fin T → ℝ) → ℝ),
      (∀ (T : ℕ) (a : Fin T → ℤ) (b : Fin T → ℝ),
        Audit.A3492.seqLoss ℓ a b = E T a b) →
      ∀ m : ℕ, 1 ≤ m →
        ((Audit.A3492.spread ℓ (m : ℝ) : ℕ) : ℝ) =
          sInf {T : ℝ | 0 < T ∧
            ∀ (A : Fin (Nat.floor T) → ℤ) (B : Fin (Nat.floor T) → ℝ),
              Audit.A3492s5.IncreasingSeq (Nat.floor T) A →
              Audit.A3492s5.NonIncreasingSeq (Nat.floor T) B →
              (m : ℝ) ≤ E (Nat.floor T) A B} := by
    intro ℓ E hEq m hm
    unfold Audit.A3492.spread
    set SN : Set ℕ := {T : ℕ | ∀ (a : Fin T → ℤ) (b : Fin T → ℝ),
      Audit.A3492.IsStrictIncInt a → Audit.A3492.IsNonIncReal b →
      (m : ℝ) ≤ Audit.A3492.seqLoss ℓ a b} with hSNdef
    set SR : Set ℝ := {T : ℝ | 0 < T ∧
      ∀ (A : Fin (Nat.floor T) → ℤ) (B : Fin (Nat.floor T) → ℝ),
        Audit.A3492s5.IncreasingSeq (Nat.floor T) A →
        Audit.A3492s5.NonIncreasingSeq (Nat.floor T) B →
        (m : ℝ) ≤ E (Nat.floor T) A B} with hSRdef
    have hmemSN : ∀ T : ℕ, T ∈ SN ↔
        ∀ (a : Fin T → ℤ) (b : Fin T → ℝ),
          Audit.A3492.IsStrictIncInt a → Audit.A3492.IsNonIncReal b →
          (m : ℝ) ≤ Audit.A3492.seqLoss ℓ a b := by
      intro T
      rw [hSNdef]
      rfl
    have hmemSR : ∀ T : ℝ, T ∈ SR ↔ 0 < T ∧
        ∀ (A : Fin (Nat.floor T) → ℤ) (B : Fin (Nat.floor T) → ℝ),
          Audit.A3492s5.IncreasingSeq (Nat.floor T) A →
          Audit.A3492s5.NonIncreasingSeq (Nat.floor T) B →
          (m : ℝ) ≤ E (Nat.floor T) A B := by
      intro T
      rw [hSRdef]
      rfl
    have hzero : (0 : ℕ) ∉ SN := by
      intro h0
      have hle := (hmemSN 0).mp h0 (fun _ => 0) (fun _ => (0 : ℝ))
        (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      simp [Audit.A3492.seqLoss] at hle
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hfloor_mem : ∀ T ∈ SR, Nat.floor T ∈ SN := by
      intro T hT
      have hT2 := ((hmemSR T).mp hT).2
      rw [hmemSN]
      intro a b ha hb
      have h := hT2 a b
        (by intro i j hij; exact ha i j hij)
        (by intro i j hij; exact hb i j hij)
      rw [hEq]
      exact h
    have hcast_mem : ∀ n ∈ SN, n ≠ 0 → (n : ℝ) ∈ SR := by
      intro n hn hn0
      rw [hmemSR]
      constructor
      · exact_mod_cast Nat.pos_of_ne_zero hn0
      · rw [Nat.floor_natCast]
        intro A B hA hB
        have h := (hmemSN n).mp hn A B
          (by intro i j hij; exact hA hij)
          (by intro i j hij; exact hB hij)
        rw [hEq] at h
        exact h
    by_cases hne : SN.Nonempty
    · have hSRne : SR.Nonempty := by
        obtain ⟨n, hn⟩ := hne
        have hn0 : n ≠ 0 := by
          rintro rfl
          exact hzero hn
        exact ⟨(n : ℝ), hcast_mem n hn hn0⟩
      have hbdd : BddBelow SR := by
        refine ⟨0, ?_⟩
        intro T hT
        exact le_of_lt ((hmemSR T).mp hT).1
      have hn0mem : sInf SN ∈ SN := Nat.sInf_mem hne
      have hn0ne : sInf SN ≠ 0 := by
        rintro h
        exact hzero (h ▸ hn0mem)
      apply le_antisymm
      · apply le_csInf hSRne
        intro T hT
        have hleNat : sInf SN ≤ Nat.floor T := Nat.sInf_le (hfloor_mem T hT)
        have hleNatR : ((sInf SN : ℕ) : ℝ) ≤ (Nat.floor T : ℝ) := by
          exact_mod_cast hleNat
        have hfloorle : (Nat.floor T : ℝ) ≤ T :=
          Nat.floor_le (le_of_lt ((hmemSR T).mp hT).1)
        linarith
      · have hmem : ((sInf SN : ℕ) : ℝ) ∈ SR :=
          hcast_mem _ hn0mem hn0ne
        exact csInf_le hbdd hmem
    · have hSNempty : SN = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hSRempty : SR = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro T hT
        exact hne ⟨Nat.floor T, hfloor_mem T hT⟩
      rw [hSNempty, hSRempty]
      simp
  constructor
  · intro h
    intro m hm
    have hm' : 1 ≤ m := by omega
    constructor
    · intro S hS
      have hEq : ∀ (T : ℕ) (a : Fin T → ℤ) (b : Fin T → ℝ),
          Audit.A3492.seqLoss Audit.A3492.absLoss a b =
            Audit.A3492s5.ell_1 T a b := by
        intro T a b
        simp only [Audit.A3492.seqLoss, Audit.A3492.absLoss, Audit.A3492s5.ell_1]
      have heq := key Audit.A3492.absLoss Audit.A3492s5.ell_1 hEq m hm'
      rw [hS, ← heq]
      exact h.1 m hm'
    · intro S hS
      have hEq : ∀ (T : ℕ) (a : Fin T → ℤ) (b : Fin T → ℝ),
          Audit.A3492.seqLoss Audit.A3492.sqLoss a b =
            Audit.A3492s5.ell_2 T a b := by
        intro T a b
        simp only [Audit.A3492.seqLoss, Audit.A3492.sqLoss, Audit.A3492s5.ell_2]
      have heq := key Audit.A3492.sqLoss Audit.A3492s5.ell_2 hEq m hm'
      rw [hS, ← heq]
      exact h.2 m hm'
  · intro h
    constructor
    · intro m hm
      have hEq : ∀ (T : ℕ) (a : Fin T → ℤ) (b : Fin T → ℝ),
          Audit.A3492.seqLoss Audit.A3492.absLoss a b =
            Audit.A3492s5.ell_1 T a b := by
        intro T a b
        simp only [Audit.A3492.seqLoss, Audit.A3492.absLoss, Audit.A3492s5.ell_1]
      have heq := key Audit.A3492.absLoss Audit.A3492s5.ell_1 hEq m hm
      exact (h m (by omega)).1 _ heq
    · intro m hm
      have hEq : ∀ (T : ℕ) (a : Fin T → ℤ) (b : Fin T → ℝ),
          Audit.A3492.seqLoss Audit.A3492.sqLoss a b =
            Audit.A3492s5.ell_2 T a b := by
        intro T a b
        simp only [Audit.A3492.seqLoss, Audit.A3492.sqLoss, Audit.A3492s5.ell_2]
      have heq := key Audit.A3492.sqLoss Audit.A3492s5.ell_2 hEq m hm
      exact (h m (by omega)).2 _ heq

end Sub.S3492s5
