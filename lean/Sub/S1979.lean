import Mathlib
import Audit.A1633
import Audit.A1962

set_option autoImplicit false

namespace Sub.S1979

universe u v

theorem chi_transfer {L : Type u} {K : Type v} [Field L] [Field K] (e : L ≃+* K) (x : L) :
    Audit.A1962.nhChi x = Audit.A1962.nhChi (e x) := by
  by_cases hx : x = 0
  · subst x
    simp [Audit.A1962.nhChi]
  · have he : e x ≠ 0 := by simpa using hx
    simp only [Audit.A1962.nhChi, if_neg hx, if_neg he]
    congr 1
    simp only [IsSquare]
    apply propext
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨e r, by simp⟩
    · rintro ⟨r, hr⟩
      exact ⟨e.symm r, by simpa using congrArg e.symm hr⟩
theorem u1_mem_transfer {L : Type u} {K : Type v} [Field L] [Field K] (e : L ≃+* K) (x : L) :
    x ∈ Audit.A1962.nhU1 (K := L) ↔ e x ∈ Audit.A1962.nhU1 (K := K) := by
  simp only [Audit.A1962.nhU1, Set.mem_ofPred_eq]
  rw [chi_transfer e (x + 1), chi_transfer e (x - 1)]
  simp
theorem u10_mem_transfer {L : Type u} {K : Type v} [Field L] [Field K] (e : L ≃+* K) (x : L) :
    x ∈ Audit.A1962.nhU10 (K := L) ↔ e x ∈ Audit.A1962.nhU10 (K := K) := by
  simp only [Audit.A1962.nhU10, Set.mem_ofPred_eq]
  rw [chi_transfer e (x + 1), chi_transfer e (x - 1), chi_transfer e (5 * x + 3)]
  simp only [map_add, map_sub, map_mul, map_ofNat]
  simp

theorem u11_mem_transfer {L : Type u} {K : Type v} [Field L] [Field K] (e : L ≃+* K) (x : L) :
    x ∈ Audit.A1962.nhU11 (K := L) ↔ e x ∈ Audit.A1962.nhU11 (K := K) := by
  simp only [Audit.A1962.nhU11, Set.mem_ofPred_eq]
  rw [chi_transfer e (x + 1), chi_transfer e (x - 1), chi_transfer e (5 * x - 3)]
  simp only [map_add, map_sub, map_mul, map_ofNat]
  simp

theorem u12_mem_transfer {L : Type u} {K : Type v} [Field L] [Field K] (e : L ≃+* K) (x : L) :
    x ∈ Audit.A1962.nhU12 (K := L) ↔ e x ∈ Audit.A1962.nhU12 (K := K) := by
  simp only [Audit.A1962.nhU12, Set.mem_ofPred_eq]
  rw [chi_transfer e (x + 1), chi_transfer e (x - 1), chi_transfer e (5 * x + 3),
    chi_transfer e (5 * x - 3)]
  simp only [map_add, map_sub, map_mul, map_ofNat]
  simp

theorem card_u1_transfer {L : Type u} {K : Type v} [Field L] [Field K] [Fintype L] [Fintype K]
    (e : L ≃+* K) :
    Nat.card (Audit.A1962.nhU1 (K := L)) = Nat.card (Audit.A1962.nhU1 (K := K)) := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e
  intro x
  exact u1_mem_transfer e x
theorem card_union_transfer {L : Type u} {K : Type v} [Field L] [Field K] [Fintype L] [Fintype K]
    (e : L ≃+* K) :
    Nat.card {u : L // u ∈ Audit.A1962.nhU10 (K := L) ∨
      u ∈ Audit.A1962.nhU11 (K := L)} =
    Nat.card {u : K // u ∈ Audit.A1962.nhU10 (K := K) ∨
      u ∈ Audit.A1962.nhU11 (K := K)} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e
  intro x
  exact or_congr (u10_mem_transfer e x) (u11_mem_transfer e x)
theorem nonempty_transfer {L : Type u} {K : Type v} [Field L] [Field K]
    (e : L ≃+* K) :
    (Audit.A1962.nhU12 (K := L)).Nonempty ↔
      (Audit.A1962.nhU12 (K := K)).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨e x, (u12_mem_transfer e x).mp hx⟩
  · rintro ⟨x, hx⟩
    have hx' : e.symm x ∈ Audit.A1962.nhU12 (K := L) := by
      apply (u12_mem_transfer (L := K) (K := L) e.symm x).mp
      simpa using hx
    exact ⟨e.symm x, hx'⟩

theorem chi_cases (K : Type u) [Field K] [Fintype K] (p n : ℕ)
    (hp : p.Prime) (hn : 0 < n) (hcard : Fintype.card K = p ^ n)
    (hmod : p ^ n % 4 = 3) :
    Audit.A1962.nhChi (K := K) 5 = 1 ∨ Audit.A1962.nhChi (K := K) 5 = -1 := by
  have h5ne : (5 : K) ≠ 0 := by
    intro h5
    obtain ⟨r, hr⟩ := CharP.exists K
    letI := hr
    obtain ⟨m, hrprime, hcardr⟩ := FiniteField.card K r
    have hr5 : r = 5 := by
      rcases (Nat.dvd_prime (show Nat.Prime 5 by decide)).mp ((CharP.cast_eq_zero_iff (R := K) (p := r) 5).mp h5) with h | h
      · exact (hrprime.ne_one h).elim
      · exact h
    have hpdvd : p ∣ r ^ (m : ℕ) := by
      rw [← hcardr, hcard]
      exact dvd_pow_self p (Nat.ne_of_gt hn)
    have hpr : p = r := by
      have hd : p ∣ r := hp.dvd_of_dvd_pow hpdvd
      rcases (Nat.dvd_prime hrprime).mp hd with h | h
      · exact (hp.ne_one h).elim
      · exact h
    rw [hpr, hr5] at hmod
    norm_num [Nat.pow_mod] at hmod
  unfold Audit.A1962.nhChi
  split_ifs with h0 hs
  · exact (h5ne h0).elim
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem solution : Audit.A1633.claim_7 ↔ Audit.A1962.claim_1 := by
  classical
  have chi_eq (K : Type) [Field K] (x : K) :
      Audit.A1962.nhChi x = Audit.A1633.quadChar x := rfl
  have u1_eq (K : Type) [Field K] [Fintype K] :
      Audit.A1962.nhU1 (K := K) = (Audit.A1633.setU1 K : Set K) := by
    ext u
    simp [Audit.A1962.nhU1, Audit.A1633.setU1, chi_eq]
  have u10_eq (K : Type) [Field K] [Fintype K] :
      Audit.A1962.nhU10 (K := K) = (Audit.A1633.setU10 K : Set K) := by
    ext u
    simp [Audit.A1962.nhU10, Audit.A1633.setU10, chi_eq]
    intro h
    rw [h]
  have u11_eq (K : Type) [Field K] [Fintype K] :
      Audit.A1962.nhU11 (K := K) = (Audit.A1633.setU11 K : Set K) := by
    ext u
    simp [Audit.A1962.nhU11, Audit.A1633.setU11, chi_eq]
    intro h
    rw [h]
  have u12_eq (K : Type) [Field K] [Fintype K] :
      Audit.A1962.nhU12 (K := K) = (Audit.A1633.setU12 K : Set K) := by
    ext u
    simp [Audit.A1962.nhU12, Audit.A1633.setU12, chi_eq]
    intro h
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h.trans h1, h.trans (h1.trans h2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h.symm.trans h1, h1.symm.trans h2⟩
  have card_u1 (K : Type) [Field K] [Fintype K] :
      (Nat.card (Audit.A1962.nhU1 (K := K)) : ℚ) =
        ((Audit.A1633.setU1 K).card : ℚ) := by
    rw [u1_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    norm_cast
    congr 1
    ext u
    simp [Audit.A1633.setU1]
  have card_union (K : Type) [Field K] [Fintype K] :
      (Nat.card {u : K // u ∈ Audit.A1962.nhU10 (K := K) ∨
        u ∈ Audit.A1962.nhU11 (K := K)} : ℚ) =
        ((Audit.A1633.setU10 K ∪ Audit.A1633.setU11 K).card : ℚ) := by
    change (Nat.card ((Audit.A1962.nhU10 (K := K) ∪
      Audit.A1962.nhU11 (K := K) : Set K) : Set K) : ℚ) = _
    rw [u10_eq, u11_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    norm_cast
    congr 1
    ext u
    simp
  have small_case (K : Type) [Field K] [Fintype K] (p n : ℕ)
      (hp : p.Prime) (hn : 0 < n) (hcard : Fintype.card K = p ^ n) (hq : p ^ n = 3) :
      (Nat.card (Audit.A1962.nhU1 (K := K)) : ℤ) = ((p : ℤ) ^ n - 3) / 2 ∧
      (Nat.card {u : K // u ∈ Audit.A1962.nhU10 (K := K) ∨
        u ∈ Audit.A1962.nhU11 (K := K)} : ℤ) =
        ((p : ℤ) ^ n - 1 + 2 * Audit.A1962.nhChi (K := K) 5) / 4 ∧
      (p ^ n > 19 → (Audit.A1962.nhU12 (K := K)).Nonempty) ∧
      Audit.A1962.nhChi (K := K) 5 = -1 := by
    let e : K ≃+* ZMod 3 := FiniteField.ringEquivOfCardEq (by simp [hcard, hq])
    have h0 : IsSquare (0 : ZMod 3) := ⟨0, by simp⟩
    have h1 : IsSquare (1 : ZMod 3) := ⟨1, by decide⟩
    have h2 : ¬ IsSquare (2 : ZMod 3) := by
      rw [isSquare_iff_exists_sq]
      push Not
      intro r
      fin_cases r <;> decide
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have hc0 : Audit.A1962.nhChi (0 : ZMod 3) = 0 := by
      simp [Audit.A1962.nhChi]
    have hc1 : Audit.A1962.nhChi (1 : ZMod 3) = 1 := by
      simp [Audit.A1962.nhChi, h1]
    have hc2 : Audit.A1962.nhChi (2 : ZMod 3) = -1 := by
      simp [Audit.A1962.nhChi, h2, h20]
    have h01 : (0 : ZMod 3) + 1 = 1 := by decide
    have h02 : (0 : ZMod 3) - 1 = 2 := by decide
    have h11 : (1 : ZMod 3) + 1 = 2 := by decide
    have h12 : (1 : ZMod 3) - 1 = 0 := by decide
    have h21 : (2 : ZMod 3) + 1 = 0 := by decide
    have h22 : (2 : ZMod 3) - 1 = 1 := by decide
    have hz : Audit.A1962.nhU1 (K := ZMod 3) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      simp only [Audit.A1962.nhU1, Set.mem_ofPred_eq, Set.mem_empty_iff_false] at hu ⊢
      fin_cases u
      · change Audit.A1962.nhChi ((0 : ZMod 3) + 1) =
          Audit.A1962.nhChi ((0 : ZMod 3) - 1) at hu
        rw [h01, h02, hc1, hc2] at hu
        norm_num at hu
      · change Audit.A1962.nhChi ((1 : ZMod 3) + 1) =
          Audit.A1962.nhChi ((1 : ZMod 3) - 1) at hu
        rw [h11, h12, hc2, hc0] at hu
        norm_num at hu
      · change Audit.A1962.nhChi ((2 : ZMod 3) + 1) =
          Audit.A1962.nhChi ((2 : ZMod 3) - 1) at hu
        rw [h21, h22, hc0, hc1] at hu
        norm_num at hu
    have he : Audit.A1962.nhU1 (K := K) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hu' : e u ∈ Audit.A1962.nhU1 (K := ZMod 3) :=
        (u1_mem_transfer e u).mp hu
      rw [hz] at hu'
      exact hu'
    have hu10 : Audit.A1962.nhU10 (K := K) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hu1 : u ∈ Audit.A1962.nhU1 (K := K) := hu.1
      rw [he] at hu1
      exact hu1
    have hu11 : Audit.A1962.nhU11 (K := K) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hu1 : u ∈ Audit.A1962.nhU1 (K := K) := hu.1
      rw [he] at hu1
      exact hu1
    have hp3 : p = 3 := by
      have hd : p ∣ p ^ n := dvd_pow_self p (Nat.ne_of_gt hn)
      rw [hq] at hd
      rcases (Nat.dvd_prime (by decide)).mp hd with h | h
      · exact (hp.ne_one h).elim
      · exact h
    subst p
    have h5 : (5 : K) = 2 := by
      apply e.injective
      change e ((5 : ℕ) : K) = e ((2 : ℕ) : K)
      rw [map_natCast, map_natCast]
      decide
    have hn1 : n = 1 := Nat.pow_right_injective (by decide : 1 < 3) (by simpa using hq)
    subst n
    have he2 : e (2 : K) = (2 : ZMod 3) := by
      change e ((2 : ℕ) : K) = ((2 : ℕ) : ZMod 3)
      rw [map_natCast]
    have hchi2 : Audit.A1962.nhChi (K := K) 2 = -1 := by
      calc
        Audit.A1962.nhChi (K := K) 2 = Audit.A1962.nhChi (e 2) := chi_transfer e 2
        _ = Audit.A1962.nhChi (2 : ZMod 3) := by rw [he2]
        _ = -1 := hc2
    rw [he, h5, hchi2]
    simp [hu10, hu11]

  have nonempty_u12 (K : Type) [Field K] [Fintype K] :
      (Audit.A1962.nhU12 (K := K)).Nonempty ↔
        0 < (Audit.A1633.setU12 K).card := by
    rw [u12_eq]
    simp only [Finset.card_pos, Finset.Nonempty]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, by simpa using hu⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, by simpa using hu⟩
  have cast_counts (a b q : ℕ) (chi : ℤ) (hmod : q % 4 = 3)
      (hchi : chi = 1 ∨ chi = -1) :
      (((a : ℚ) = ((q : ℚ) - 3) / 2 ∧
        (b : ℚ) = ((q : ℚ) - 1 + 2 * (chi : ℚ)) / 4) ↔
       ((a : ℤ) = ((q : ℤ) - 3) / 2 ∧
        (b : ℤ) = ((q : ℤ) - 1 + 2 * chi) / 4)) := by
    have hd1 : 2 ∣ (q : ℤ) - 3 := by omega
    have hd2 : 4 ∣ (q : ℤ) - 1 + 2 * chi := by
      rcases hchi with h | h <;> rw [h] <;> omega
    have c1 : (((q : ℤ) - 3) / 2 : ℤ) =
        (((q : ℤ) - 3) / 2 : ℤ) := rfl
    have toQ : ((a : ℤ) = ((q : ℤ) - 3) / 2 ∧
        (b : ℤ) = ((q : ℤ) - 1 + 2 * chi) / 4) →
        ((a : ℚ) = ((q : ℚ) - 3) / 2 ∧
        (b : ℚ) = ((q : ℚ) - 1 + 2 * (chi : ℚ)) / 4) := by
      rintro ⟨h1, h2⟩
      have h1' : (a : ℚ) = ((((q : ℤ) - 3) / 2 : ℤ) : ℚ) := by exact_mod_cast h1
      have h2' : (b : ℚ) = ((((q : ℤ) - 1 + 2 * chi) / 4 : ℤ) : ℚ) := by exact_mod_cast h2
      rw [Int.cast_div (α := ℚ) hd1 (by norm_num : (2 : ℚ) ≠ 0)] at h1'
      rw [Int.cast_div (α := ℚ) hd2 (by norm_num : (4 : ℚ) ≠ 0)] at h2'
      push_cast at h1' h2'
      exact ⟨h1', h2'⟩
    have ofQ : ((a : ℚ) = ((q : ℚ) - 3) / 2 ∧
        (b : ℚ) = ((q : ℚ) - 1 + 2 * (chi : ℚ)) / 4) →
        ((a : ℤ) = ((q : ℤ) - 3) / 2 ∧
        (b : ℤ) = ((q : ℤ) - 1 + 2 * chi) / 4) := by
      rintro ⟨h1, h2⟩
      apply And.intro
      · apply Int.cast_injective (α := ℚ)
        rw [Int.cast_div (α := ℚ) hd1 (by norm_num : (2 : ℚ) ≠ 0)]
        push_cast
        exact h1
      · apply Int.cast_injective (α := ℚ)
        rw [Int.cast_div (α := ℚ) hd2 (by norm_num : (4 : ℚ) ≠ 0)]
        push_cast
        exact h2
    exact ⟨ofQ, toQ⟩
  constructor
  · intro h K _ _ p n hp hodd hn hcard hmod
    letI : Fact p.Prime := ⟨hp⟩
    let G := GaloisField p n
    letI : Fintype G := Fintype.ofFinite G
    have hcardG : Fintype.card G = p ^ n := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p n (Nat.ne_of_gt hn)]
    let e : G ≃+* K := FiniteField.ringEquivOfCardEq (by rw [hcardG, hcard])
    by_cases hq : p ^ n = 3
    · have hc := small_case G p n hp hn hcardG hq
      rw [card_u1_transfer e, card_union_transfer e, nonempty_transfer e] at hc
      rw [hq] at hc
      have hchi5 : Audit.A1962.nhChi (K := K) 5 = Audit.A1962.nhChi (K := G) 5 := by
        calc
          Audit.A1962.nhChi (K := K) 5 = Audit.A1962.nhChi (e (5 : G)) := by rw [map_ofNat]
          _ = Audit.A1962.nhChi (K := G) 5 := (chi_transfer e 5).symm
      rw [hchi5, hq]
      exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
    · have hsize : 7 ≤ p ^ n := by
        have hthree : 3 ≤ p ^ n := by
          have := Nat.one_lt_pow (Nat.ne_of_gt hn) hp.one_lt
          omega
        omega
      have hc := h G p n hp hn hcardG hmod hsize
      rw [← chi_eq] at hc
      rw [← card_u1, ← card_union, ← nonempty_u12] at hc
      rw [card_u1_transfer e, card_union_transfer e, nonempty_transfer e] at hc
      simp only [← Nat.cast_pow] at hc
      have hchi5 : Audit.A1962.nhChi (K := K) 5 = Audit.A1962.nhChi (K := G) 5 := by
        calc
          Audit.A1962.nhChi (K := K) 5 = Audit.A1962.nhChi (e (5 : G)) := by rw [map_ofNat]
          _ = Audit.A1962.nhChi (K := G) 5 := (chi_transfer e 5).symm
      rw [← hchi5] at hc
      have hchi := chi_cases K p n hp hn hcard hmod
      have hcZ := (cast_counts (Nat.card (Audit.A1962.nhU1 (K := K))) (Nat.card {u : K // u ∈ Audit.A1962.nhU10 (K := K) ∨ u ∈ Audit.A1962.nhU11 (K := K)}) (p ^ n) (Audit.A1962.nhChi (K := K) 5) hmod hchi).mp ⟨hc.1, hc.2.1⟩
      simpa only [Nat.cast_pow] using And.intro hcZ.1 (And.intro hcZ.2 hc.2.2)
  · intro h K _ _ p n hp hn hcard hmod hsize
    by_cases hq : p ^ n = 3
    · have hc := small_case K p n hp hn hcard hq
      rw [← card_u1, ← card_union, ← nonempty_u12]
      have hchiQ : Audit.A1633.quadChar (K := K) 5 = -1 :=
        (chi_eq K 5).symm.trans hc.2.2.2
      rw [hchiQ]
      simp only [← Nat.cast_pow] at hc
      have hchiK : Audit.A1962.nhChi (K := K) 5 = -1 := hc.2.2.2
      rw [hchiK] at hc
      have hcQ := (cast_counts (Nat.card (Audit.A1962.nhU1 (K := K))) (Nat.card {u : K // u ∈ Audit.A1962.nhU10 (K := K) ∨ u ∈ Audit.A1962.nhU11 (K := K)}) (p ^ n) (-1) hmod (Or.inr rfl)).mpr ⟨hc.1, hc.2.1⟩
      have hcQ' : (Nat.card (Audit.A1962.nhU1 (K := K)) : ℚ) = ((p ^ n : ℚ) - 3) / 2 ∧
          (Nat.card {u : K // u ∈ Audit.A1962.nhU10 (K := K) ∨ u ∈ Audit.A1962.nhU11 (K := K)} : ℚ) =
            ((p ^ n : ℚ) - 1 + 2 * ((-1 : ℤ) : ℚ)) / 4 := by
        simpa only [Nat.cast_pow] using hcQ
      exact ⟨hcQ'.1, hcQ'.2, by simpa only [nonempty_u12] using hc.2.2.1⟩
    · have hsize' : 7 ≤ p ^ n := by
        have hthree : 3 ≤ p ^ n := by
          have := Nat.one_lt_pow (Nat.ne_of_gt hn) hp.one_lt
          omega
        omega
      have hodd : Odd p := by
        rcases hp.eq_two_or_odd with h2 | hodd
        · subst p
          have hz : 2 ^ n % 4 = 0 := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
            cases m with
            | zero => norm_num at hmod
            | succ m =>
              apply Nat.mod_eq_zero_of_dvd
              refine ⟨2 ^ m, ?_⟩
              simp only [pow_succ]
              ring
          omega
        · exact Nat.odd_iff.mpr hodd
      let L := ULift.{u_1} K
      letI : Field L := ULift.field
      letI : Fintype L := ULift.fintype K
      let e : L ≃+* K := ULift.ringEquiv
      have hcardL : Fintype.card L = p ^ n := by simpa [L] using hcard
      have hc := h (K := L) p n hp hodd hn hcardL hmod
      rw [card_u1_transfer e, card_union_transfer e, nonempty_transfer e] at hc
      have hchi5 : Audit.A1962.nhChi (K := K) 5 = Audit.A1962.nhChi (K := L) 5 := by
        calc
          Audit.A1962.nhChi (K := K) 5 = Audit.A1962.nhChi (e (5 : L)) := by rw [map_ofNat]
          _ = Audit.A1962.nhChi (K := L) 5 := (chi_transfer e 5).symm
      rw [← hchi5] at hc
      simp only [← Nat.cast_pow] at hc
      have hchi := chi_cases K p n hp hn hcard hmod
      rw [← card_u1, ← card_union, ← nonempty_u12]
      have hcQ := (cast_counts (Nat.card (Audit.A1962.nhU1 (K := K))) (Nat.card {u : K // u ∈ Audit.A1962.nhU10 (K := K) ∨ u ∈ Audit.A1962.nhU11 (K := K)}) (p ^ n) (Audit.A1962.nhChi (K := K) 5) hmod hchi).mpr ⟨hc.1, hc.2.1⟩
      have hchiK : Audit.A1962.nhChi (K := K) 5 = Audit.A1633.quadChar (K := K) 5 := chi_eq K 5
      rw [hchiK] at hcQ
      have hcQ' : (Nat.card (Audit.A1962.nhU1 (K := K)) : ℚ) = ((p ^ n : ℚ) - 3) / 2 ∧
          (Nat.card {u : K // u ∈ Audit.A1962.nhU10 (K := K) ∨ u ∈ Audit.A1962.nhU11 (K := K)} : ℚ) =
            ((p ^ n : ℚ) - 1 + 2 * (Audit.A1633.quadChar (K := K) 5 : ℚ)) / 4 := by
        simpa only [Nat.cast_pow] using hcQ
      exact ⟨hcQ'.1, hcQ'.2, by simpa only [nonempty_u12] using hc.2.2⟩

end Sub.S1979
