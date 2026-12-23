import Mathlib
import Audit.A3775

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9468

open Audit.A3775
open scoped BigOperators

theorem seqAt_lt {L : ℕ} (A : Fin L → ℂ) {n : ℕ} (h : n < L) :
    seqAt A n = A ⟨n, h⟩ := dif_pos h

theorem accf_nonneg {L : ℕ} (A B : Fin L → ℂ) {u : ℤ} (h0 : 0 ≤ u) (hL : u < (L : ℤ)) :
    accf L A B u = ∑ i ∈ Finset.range (L - u.toNat),
      seqAt A (i + u.toNat) * starRingEnd ℂ (seqAt B i) := by
  unfold accf
  rw [if_pos ⟨h0, hL⟩]

theorem accf_neg {L : ℕ} (A B : Fin L → ℂ) {u : ℤ} (hL : -(L : ℤ) < u) (h0 : u < 0) :
    accf L A B u = ∑ i ∈ Finset.range (L - (-u).toNat),
      seqAt A i * starRingEnd ℂ (seqAt B (i + (-u).toNat)) := by
  unfold accf
  rw [if_neg (by omega), if_pos ⟨hL, h0⟩]

theorem accf_out {L : ℕ} (A B : Fin L → ℂ) {u : ℤ} (h : (L : ℤ) ≤ |u|) :
    accf L A B u = 0 := by
  unfold accf
  have h1 : ¬ (0 ≤ u ∧ u < (L : ℤ)) := by
    rintro ⟨h0, h2⟩
    have : |u| = u := abs_of_nonneg h0
    omega
  have h2 : ¬ (-(L : ℤ) < u ∧ u < 0) := by
    rintro ⟨h3, h0⟩
    have : |u| = -u := abs_of_neg h0
    omega
  rw [if_neg h1, if_neg h2]

theorem accf_neg_conj {L : ℕ} (A B : Fin L → ℂ) (u : ℤ) :
    accf L A B (-u) = starRingEnd ℂ (accf L B A u) := by
  by_cases hL : (L : ℤ) ≤ |u|
  · rw [accf_out A B (by simpa using hL), accf_out B A hL]
    simp
  push_neg at hL
  by_cases hu : 0 ≤ u
  · have huL : u < (L : ℤ) := (abs_lt.mp hL).2
    rw [accf_nonneg B A hu huL]
    by_cases hz : u = 0
    · subst hz
      simp only [neg_zero, Int.toNat_zero, Nat.sub_zero, add_zero]
      rw [accf_nonneg A B le_rfl (abs_lt.mp hL).2]
      simp only [Int.toNat_zero, Nat.sub_zero, add_zero]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]
    · have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hz)
      rw [accf_neg A B (by have := (abs_lt.mp hL).1; omega) (by omega)]
      simp only [neg_neg]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]
  · push_neg at hu
    have hv : 0 ≤ -u := by omega
    have hvL : -u < (L : ℤ) := by have := (abs_lt.mp hL).1; omega
    rw [accf_nonneg A B hv hvL, accf_neg B A (abs_lt.mp hL).1 hu]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_comm]

theorem seqAt_revConj {L : ℕ} (D : Fin L → ℂ) {n : ℕ} (hn : n < L) :
    seqAt (fun i => starRingEnd ℂ (D (Fin.rev i))) n =
      starRingEnd ℂ (seqAt D (L - 1 - n)) := by
  rw [seqAt_lt _ hn, seqAt_lt _ (by omega)]
  congr 2
  apply Fin.ext
  simp only [Fin.rev, Fin.val_mk]
  omega

theorem cross_pos {L : ℕ} (C D : Fin L → ℂ) {k : ℕ} (hk : k < L) :
    accf L C (fun i => starRingEnd ℂ (D (Fin.rev i))) (k : ℤ) =
      accf L D (fun i => starRingEnd ℂ (C (Fin.rev i))) (k : ℤ) ∧
    accf L (fun i => starRingEnd ℂ (D (Fin.rev i))) C (k : ℤ) =
      accf L (fun i => starRingEnd ℂ (C (Fin.rev i))) D (k : ℤ) := by
  have hkL : (k : ℤ) < (L : ℤ) := by exact_mod_cast hk
  rw [accf_nonneg _ _ (by positivity) hkL, accf_nonneg _ _ (by positivity) hkL,
    accf_nonneg _ _ (by positivity) hkL, accf_nonneg _ _ (by positivity) hkL]
  simp only [Int.toNat_natCast]
  constructor
  · rw [← Finset.sum_range_reflect
      (fun i => seqAt D (i + k) *
        starRingEnd ℂ (seqAt (fun j => starRingEnd ℂ (C (Fin.rev j))) i)) (L - k)]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < L - k := Finset.mem_range.mp hi
    rw [seqAt_revConj D (n := i) (by omega),
      seqAt_revConj C (n := L - k - 1 - i) (by omega)]
    simp only [RingHomCompTriple.comp_apply, Complex.conj_conj, RingHom.id_apply]
    have e1 : L - k - 1 - i + k = L - 1 - i := by omega
    have e2 : L - 1 - (L - k - 1 - i) = i + k := by omega
    rw [e1, e2, mul_comm]
  · rw [← Finset.sum_range_reflect
      (fun i => seqAt (fun j => starRingEnd ℂ (C (Fin.rev j))) (i + k) *
        starRingEnd ℂ (seqAt D i)) (L - k)]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < L - k := Finset.mem_range.mp hi
    rw [seqAt_revConj D (n := i + k) (by omega),
      seqAt_revConj C (n := L - k - 1 - i + k) (by omega)]
    have e1 : L - 1 - (L - k - 1 - i + k) = i := by omega
    have e2 : L - k - 1 - i = L - 1 - (i + k) := by omega
    rw [e1, e2, mul_comm]

theorem cross_eq {L : ℕ} (C D : Fin L → ℂ) (u : ℤ) :
    accf L C (fun i => starRingEnd ℂ (D (Fin.rev i))) u =
      accf L D (fun i => starRingEnd ℂ (C (Fin.rev i))) u ∧
    accf L (fun i => starRingEnd ℂ (D (Fin.rev i))) C u =
      accf L (fun i => starRingEnd ℂ (C (Fin.rev i))) D u := by
  by_cases hL : (L : ℤ) ≤ |u|
  · rw [accf_out _ _ hL, accf_out _ _ hL, accf_out _ _ hL, accf_out _ _ hL]
    exact ⟨rfl, rfl⟩
  push_neg at hL
  by_cases hu : 0 ≤ u
  · have hk : u.toNat < L := by
      have := (abs_lt.mp hL).2
      omega
    have h := cross_pos C D hk
    rwa [Int.toNat_of_nonneg hu] at h
  · push_neg at hu
    have hk : (-u).toNat < L := by
      have := (abs_lt.mp hL).1
      omega
    have h := cross_pos C D hk
    rw [Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ -u)] at h
    constructor
    · have e1 := accf_neg_conj C (fun i => starRingEnd ℂ (D (Fin.rev i))) (-u)
      have e2 := accf_neg_conj D (fun i => starRingEnd ℂ (C (Fin.rev i))) (-u)
      simp only [neg_neg] at e1 e2
      rw [e1, e2, h.2]
    · have e1 := accf_neg_conj (fun i => starRingEnd ℂ (D (Fin.rev i))) C (-u)
      have e2 := accf_neg_conj (fun i => starRingEnd ℂ (C (Fin.rev i))) D (-u)
      simp only [neg_neg] at e1 e2
      rw [e1, e2, h.1]

theorem rev_pos {L : ℕ} (D : Fin L → ℂ) {k : ℕ} (hk : k < L) :
    accf L (fun i => starRingEnd ℂ (D (Fin.rev i)))
        (fun i => starRingEnd ℂ (D (Fin.rev i))) (k : ℤ) =
      starRingEnd ℂ (accf L D D (-(k : ℤ))) := by
  have hkL : (k : ℤ) < (L : ℤ) := by exact_mod_cast hk
  have hRHS : starRingEnd ℂ (accf L D D (-(k : ℤ))) =
      ∑ i ∈ Finset.range (L - k),
        starRingEnd ℂ (seqAt D i) * seqAt D (i + k) := by
    by_cases hz : k = 0
    · subst hz
      simp only [Nat.cast_zero, neg_zero]
      rw [accf_nonneg D D le_rfl (by exact_mod_cast hk), map_sum]
      simp only [Int.toNat_zero, Nat.sub_zero, add_zero]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hz
      rw [accf_neg D D (by omega) (by omega), map_sum]
      simp only [neg_neg, Int.toNat_natCast]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]
  rw [hRHS, accf_nonneg _ _ (by positivity) hkL]
  simp only [Int.toNat_natCast]
  rw [← Finset.sum_range_reflect
    (fun i => starRingEnd ℂ (seqAt D i) * seqAt D (i + k)) (L - k)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < L - k := Finset.mem_range.mp hi
  rw [seqAt_revConj D (n := i + k) (by omega),
    seqAt_revConj D (n := i) (by omega)]
  simp only [RingHomCompTriple.comp_apply, Complex.conj_conj, RingHom.id_apply]
  have e1 : L - k - 1 - i = L - 1 - (i + k) := by omega
  have e2 : L - 1 - (i + k) + k = L - 1 - i := by omega
  rw [e1, e2]

theorem rev_eq {L : ℕ} (D : Fin L → ℂ) (u : ℤ) :
    accf L (fun i => starRingEnd ℂ (D (Fin.rev i)))
        (fun i => starRingEnd ℂ (D (Fin.rev i))) u =
      starRingEnd ℂ (accf L D D (-u)) := by
  by_cases hL : (L : ℤ) ≤ |u|
  · rw [accf_out _ _ hL, accf_out _ _ (by simpa using hL)]
    simp
  push_neg at hL
  by_cases hu : 0 ≤ u
  · have hk : u.toNat < L := by
      have := (abs_lt.mp hL).2
      omega
    have h := rev_pos D hk
    rwa [Int.toNat_of_nonneg hu] at h
  · push_neg at hu
    have hk : (-u).toNat < L := by
      have := (abs_lt.mp hL).1
      omega
    have h := rev_pos D hk
    rw [Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ -u)] at h
    have e1 := accf_neg_conj (fun i => starRingEnd ℂ (D (Fin.rev i)))
      (fun i => starRingEnd ℂ (D (Fin.rev i))) (-u)
    simp only [neg_neg] at e1
    rw [e1, h]
    simp only [neg_neg, RingHomCompTriple.comp_apply, Complex.conj_conj, RingHom.id_apply]
    have e2 := accf_neg_conj D D (-u)
    simp only [neg_neg] at e2
    rw [e2]

theorem expand_sum {n m : ℕ} (a' a b' b : ℕ → ℂ)
    (c' c d' d e' e f' f : ℕ → ℂ)
    (ha : ∀ i, starRingEnd ℂ (a i) = a i)
    (hb : ∀ i, starRingEnd ℂ (b i) = b i)
    (cross1 : (∑ g ∈ Finset.range m, c' g * starRingEnd ℂ (e g)) =
      ∑ g ∈ Finset.range m, d' g * starRingEnd ℂ (f g))
    (cross2 : (∑ g ∈ Finset.range m, e' g * starRingEnd ℂ (c g)) =
      ∑ g ∈ Finset.range m, f' g * starRingEnd ℂ (d g)) :
    (∑ i ∈ Finset.range n, ∑ g ∈ Finset.range m,
      ((a' i * c' g + b' i * e' g) * starRingEnd ℂ (a i * c g + b i * e g) +
       (a' i * d' g - b' i * f' g) * starRingEnd ℂ (a i * d g - b i * f g))) =
    (∑ i ∈ Finset.range n, a' i * a i) *
      (∑ g ∈ Finset.range m, (c' g * starRingEnd ℂ (c g) + d' g * starRingEnd ℂ (d g))) +
    (∑ i ∈ Finset.range n, b' i * b i) *
      (∑ g ∈ Finset.range m, (e' g * starRingEnd ℂ (e g) + f' g * starRingEnd ℂ (f g))) := by
  have term : ∀ i g : ℕ,
      ((a' i * c' g + b' i * e' g) * starRingEnd ℂ (a i * c g + b i * e g) +
       (a' i * d' g - b' i * f' g) * starRingEnd ℂ (a i * d g - b i * f g)) =
      (a' i * a i) * (c' g * starRingEnd ℂ (c g) + d' g * starRingEnd ℂ (d g)) +
      (b' i * b i) * (e' g * starRingEnd ℂ (e g) + f' g * starRingEnd ℂ (f g)) +
      (a' i * b i) * (c' g * starRingEnd ℂ (e g) - d' g * starRingEnd ℂ (f g)) +
      (b' i * a i) * (e' g * starRingEnd ℂ (c g) - f' g * starRingEnd ℂ (d g)) := by
    intro i g
    simp only [map_add, map_sub, map_mul, ha i, hb i]
    ring
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun g _ => term i g))]
  simp only [Finset.sum_add_distrib]
  have factor : ∀ (p : ℕ → ℂ) (q : ℕ → ℂ),
      (∑ i ∈ Finset.range n, ∑ g ∈ Finset.range m, p i * q g) =
        (∑ i ∈ Finset.range n, p i) * (∑ g ∈ Finset.range m, q g) := by
    intro p q
    exact (Finset.sum_mul_sum (Finset.range n) (Finset.range m) p q).symm
  rw [factor, factor, factor, factor]
  have hc1 : (∑ g ∈ Finset.range m,
      (c' g * starRingEnd ℂ (e g) - d' g * starRingEnd ℂ (f g))) = 0 := by
    rw [Finset.sum_sub_distrib, cross1, sub_self]
  have hc2 : (∑ g ∈ Finset.range m,
      (e' g * starRingEnd ℂ (c g) - f' g * starRingEnd ℂ (d g))) = 0 := by
    rw [Finset.sum_sub_distrib, cross2, sub_self]
  rw [hc1, hc2, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

def ppart (u : ℤ) : ℕ := if 0 ≤ u then u.toNat else 0

def npart (u : ℤ) : ℕ := if u < 0 then (-u).toNat else 0

theorem accf_eq_sum {L : ℕ} (A B : Fin L → ℂ) {u : ℤ} (hu : |u| < (L : ℤ)) :
    accf L A B u = ∑ i ∈ Finset.range (L - |u|.toNat),
      seqAt A (i + ppart u) * starRingEnd ℂ (seqAt B (i + npart u)) := by
  by_cases h0 : 0 ≤ u
  · rw [accf_nonneg A B h0 (abs_lt.mp hu).2]
    simp [ppart, npart, h0, abs_of_nonneg h0, not_lt.mpr h0]
  · push_neg at h0
    rw [accf_neg A B (abs_lt.mp hu).1 h0]
    simp [ppart, npart, h0, abs_of_neg h0, not_le.mpr h0, not_lt.mpr (le_of_lt h0)]

theorem aacf2_eq_sum {L₁ L₂ : ℕ} (S : Fin L₁ → Fin L₂ → ℂ) {u₁ u₂ : ℤ}
    (hu₁ : |u₁| < (L₁ : ℤ)) (hu₂ : |u₂| < (L₂ : ℤ)) :
    aacf2 L₁ L₂ S u₁ u₂ =
      ∑ i ∈ Finset.range (L₁ - |u₁|.toNat), ∑ g ∈ Finset.range (L₂ - |u₂|.toNat),
        arrAt S (i + ppart u₁) (g + ppart u₂) *
          starRingEnd ℂ (arrAt S (i + npart u₁) (g + npart u₂)) := by
  have h₁ := abs_lt.mp hu₁
  have h₂ := abs_lt.mp hu₂
  unfold aacf2
  by_cases h10 : 0 ≤ u₁ <;> by_cases h20 : 0 ≤ u₂
  · rw [if_pos ⟨h10, h₁.2, h20, h₂.2⟩]
    simp [ppart, npart, h10, h20, abs_of_nonneg h10, abs_of_nonneg h20, not_lt.mpr h10, not_lt.mpr h20]
  · push_neg at h20
    rw [if_neg (by omega), if_pos ⟨h10, h₁.2, h₂.1, h20⟩]
    simp [ppart, npart, h10, h20, abs_of_nonneg h10, abs_of_neg h20, not_le.mpr h20, not_lt.mpr h10]
  · push_neg at h10
    rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h₁.1, h10, h20, h₂.2⟩]
    simp [ppart, npart, h10, h20, abs_of_neg h10, abs_of_nonneg h20, not_le.mpr h10, not_lt.mpr h20]
  · push_neg at h10 h20
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos ⟨h₁.1, h10, h₂.1, h20⟩]
    simp [ppart, npart, h10, h20, abs_of_neg h10, abs_of_neg h20,
      not_le.mpr h10, not_le.mpr h20]

theorem arrAt_eq {L₁ L₂ : ℕ} (S : Fin L₁ → Fin L₂ → ℂ) {n m : ℕ}
    (hn : n < L₁) (hm : m < L₂) :
    arrAt S n m = S ⟨n, hn⟩ ⟨m, hm⟩ := by
  unfold arrAt
  rw [dif_pos hn, dif_pos hm]

theorem conj_seqAt {L : ℕ} {A : Fin L → ℂ}
    (hA : ∀ i, starRingEnd ℂ (A i) = A i) (n : ℕ) :
    starRingEnd ℂ (seqAt A n) = seqAt A n := by
  by_cases hn : n < L
  · rw [seqAt_lt A hn, hA]
  · have : seqAt A n = 0 := by
      unfold seqAt
      rw [dif_neg hn]
    rw [this]
    simp

theorem aacf2_expand {L₁ L₂ : ℕ} (α β : Fin L₁ → ℂ) (C D : Fin L₂ → ℂ)
    (hα : ∀ i, starRingEnd ℂ (α i) = α i)
    (hβ : ∀ i, starRingEnd ℂ (β i) = β i)
    (S T : Fin L₁ → Fin L₂ → ℂ)
    (hS : ∀ i g, S i g = α i * C g + β i *
      starRingEnd ℂ (D (Fin.rev g)))
    (hT : ∀ i g, T i g = α i * D g - β i *
      starRingEnd ℂ (C (Fin.rev g)))
    {u₁ u₂ : ℤ} (hu₁ : |u₁| < (L₁ : ℤ)) (hu₂ : |u₂| < (L₂ : ℤ)) :
    aacf2 L₁ L₂ S u₁ u₂ + aacf2 L₁ L₂ T u₁ u₂ =
      accf L₁ α α u₁ * (accf L₂ C C u₂ + accf L₂ D D u₂) +
      accf L₁ β β u₁ *
        (accf L₂ (fun i => starRingEnd ℂ (D (Fin.rev i)))
            (fun i => starRingEnd ℂ (D (Fin.rev i))) u₂ +
         accf L₂ (fun i => starRingEnd ℂ (C (Fin.rev i)))
            (fun i => starRingEnd ℂ (C (Fin.rev i))) u₂) := by
  rw [aacf2_eq_sum S hu₁ hu₂, aacf2_eq_sum T hu₁ hu₂]
  have hmerge : ∀ F G : ℕ → ℕ → ℂ,
      (∑ i ∈ Finset.range (L₁ - |u₁|.toNat),
          ∑ g ∈ Finset.range (L₂ - |u₂|.toNat), F i g) +
        (∑ i ∈ Finset.range (L₁ - |u₁|.toNat),
          ∑ g ∈ Finset.range (L₂ - |u₂|.toNat), G i g) =
      ∑ i ∈ Finset.range (L₁ - |u₁|.toNat),
        ∑ g ∈ Finset.range (L₂ - |u₂|.toNat), (F i g + G i g) := by
    intro F G
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
  rw [hmerge]
  have hp₁ : ppart u₁ ≤ |u₁|.toNat := by
    unfold ppart
    split_ifs with h
    · simp [abs_of_nonneg h]
    · exact Nat.zero_le _
  have hn₁ : npart u₁ ≤ |u₁|.toNat := by
    unfold npart
    split_ifs with h
    · simp [abs_of_neg h]
    · exact Nat.zero_le _
  have hp₂ : ppart u₂ ≤ |u₂|.toNat := by
    unfold ppart
    split_ifs with h
    · simp [abs_of_nonneg h]
    · exact Nat.zero_le _
  have hn₂ : npart u₂ ≤ |u₂|.toNat := by
    unfold npart
    split_ifs with h
    · simp [abs_of_neg h]
    · exact Nat.zero_le _
  have hL₁ : |u₁|.toNat < L₁ := (Int.toNat_lt (abs_nonneg u₁)).mpr hu₁
  have hL₂ : |u₂|.toNat < L₂ := (Int.toNat_lt (abs_nonneg u₂)).mpr hu₂
  have termS : ∀ i ∈ Finset.range (L₁ - |u₁|.toNat),
      ∀ g ∈ Finset.range (L₂ - |u₂|.toNat),
      arrAt S (i + ppart u₁) (g + ppart u₂) =
        seqAt α (i + ppart u₁) * seqAt C (g + ppart u₂) +
        seqAt β (i + ppart u₁) *
          seqAt (fun j => starRingEnd ℂ (D (Fin.rev j))) (g + ppart u₂) ∧
      arrAt S (i + npart u₁) (g + npart u₂) =
        seqAt α (i + npart u₁) * seqAt C (g + npart u₂) +
        seqAt β (i + npart u₁) *
          seqAt (fun j => starRingEnd ℂ (D (Fin.rev j))) (g + npart u₂) ∧
      arrAt T (i + ppart u₁) (g + ppart u₂) =
        seqAt α (i + ppart u₁) * seqAt D (g + ppart u₂) -
        seqAt β (i + ppart u₁) *
          seqAt (fun j => starRingEnd ℂ (C (Fin.rev j))) (g + ppart u₂) ∧
      arrAt T (i + npart u₁) (g + npart u₂) =
        seqAt α (i + npart u₁) * seqAt D (g + npart u₂) -
        seqAt β (i + npart u₁) *
          seqAt (fun j => starRingEnd ℂ (C (Fin.rev j))) (g + npart u₂) := by
    intro i hi g hg
    have hi' : i < L₁ - |u₁|.toNat := Finset.mem_range.mp hi
    have hg' : g < L₂ - |u₂|.toNat := Finset.mem_range.mp hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [arrAt_eq _ (by omega) (by omega), hS,
        seqAt_lt _ (by omega), seqAt_lt _ (by omega),
        seqAt_lt _ (by omega), seqAt_lt _ (by omega)]
    · rw [arrAt_eq _ (by omega) (by omega), hS,
        seqAt_lt _ (by omega), seqAt_lt _ (by omega),
        seqAt_lt _ (by omega), seqAt_lt _ (by omega)]
    · rw [arrAt_eq _ (by omega) (by omega), hT,
        seqAt_lt _ (by omega), seqAt_lt _ (by omega),
        seqAt_lt _ (by omega), seqAt_lt _ (by omega)]
    · rw [arrAt_eq _ (by omega) (by omega), hT,
        seqAt_lt _ (by omega), seqAt_lt _ (by omega),
        seqAt_lt _ (by omega), seqAt_lt _ (by omega)]
  trans (∑ i ∈ Finset.range (L₁ - |u₁|.toNat),
      ∑ g ∈ Finset.range (L₂ - |u₂|.toNat),
      ((seqAt α (i + ppart u₁) * seqAt C (g + ppart u₂) +
          seqAt β (i + ppart u₁) *
            seqAt (fun j => starRingEnd ℂ (D (Fin.rev j))) (g + ppart u₂)) *
        starRingEnd ℂ (seqAt α (i + npart u₁) * seqAt C (g + npart u₂) +
          seqAt β (i + npart u₁) *
            seqAt (fun j => starRingEnd ℂ (D (Fin.rev j))) (g + npart u₂)) +
       (seqAt α (i + ppart u₁) * seqAt D (g + ppart u₂) -
          seqAt β (i + ppart u₁) *
            seqAt (fun j => starRingEnd ℂ (C (Fin.rev j))) (g + ppart u₂)) *
        starRingEnd ℂ (seqAt α (i + npart u₁) * seqAt D (g + npart u₂) -
          seqAt β (i + npart u₁) *
            seqAt (fun j => starRingEnd ℂ (C (Fin.rev j))) (g + npart u₂))))
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro g hg
    rw [(termS i hi g hg).1, (termS i hi g hg).2.1,
      (termS i hi g hg).2.2.1, (termS i hi g hg).2.2.2]
  rw [expand_sum
    (fun i => seqAt α (i + ppart u₁)) (fun i => seqAt α (i + npart u₁))
    (fun i => seqAt β (i + ppart u₁)) (fun i => seqAt β (i + npart u₁))
    (fun g => seqAt C (g + ppart u₂)) (fun g => seqAt C (g + npart u₂))
    (fun g => seqAt D (g + ppart u₂)) (fun g => seqAt D (g + npart u₂))
    (fun g => seqAt (fun j => starRingEnd ℂ (D (Fin.rev j))) (g + ppart u₂))
    (fun g => seqAt (fun j => starRingEnd ℂ (D (Fin.rev j))) (g + npart u₂))
    (fun g => seqAt (fun j => starRingEnd ℂ (C (Fin.rev j))) (g + ppart u₂))
    (fun g => seqAt (fun j => starRingEnd ℂ (C (Fin.rev j))) (g + npart u₂))
    (fun i => conj_seqAt hα _) (fun i => conj_seqAt hβ _)
    (by rw [← accf_eq_sum C _ hu₂, ← accf_eq_sum D _ hu₂]
        exact (cross_eq C D u₂).1)
    (by rw [← accf_eq_sum _ C hu₂, ← accf_eq_sum _ D hu₂]
        exact (cross_eq C D u₂).2)]
  have eα : (∑ i ∈ Finset.range (L₁ - |u₁|.toNat),
      seqAt α (i + ppart u₁) * seqAt α (i + npart u₁)) = accf L₁ α α u₁ := by
    rw [accf_eq_sum α α hu₁]
    apply Finset.sum_congr rfl
    intro i _
    rw [conj_seqAt hα]
  have eβ : (∑ i ∈ Finset.range (L₁ - |u₁|.toNat),
      seqAt β (i + ppart u₁) * seqAt β (i + npart u₁)) = accf L₁ β β u₁ := by
    rw [accf_eq_sum β β hu₁]
    apply Finset.sum_congr rfl
    intro i _
    rw [conj_seqAt hβ]
  rw [eα, eβ, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← accf_eq_sum C C hu₂, ← accf_eq_sum D D hu₂,
    ← accf_eq_sum _ _ hu₂, ← accf_eq_sum _ _ hu₂]

theorem conj_xi2 (x : ZMod 2) :
    starRingEnd ℂ (xi 2 x) = xi 2 x := by
  have hx : x = 0 ∨ x = 1 := by revert x; decide
  rcases hx with rfl | rfl
  · rw [xi2_zero]
    simp
  · rw [xi2_one]
    simp

theorem accf_alpha_beta {L : ℕ} (A B : Fin L → ℂ)
    (hA : ∀ i, starRingEnd ℂ (A i) = A i)
    (hB : ∀ i, starRingEnd ℂ (B i) = B i) (u : ℤ) :
    accf L (fun i => (A i + B i) / 2) (fun i => (A i + B i) / 2) u +
      accf L (fun i => (A i - B i) / 2) (fun i => (A i - B i) / 2) u =
    (accf L A A u + accf L B B u) / 2 := by
  by_cases hL : (L : ℤ) ≤ |u|
  · rw [accf_out _ _ hL, accf_out _ _ hL, accf_out _ _ hL, accf_out _ _ hL]
    norm_num
  push_neg at hL
  rw [accf_eq_sum _ _ hL, accf_eq_sum _ _ hL, accf_eq_sum A A hL,
    accf_eq_sum B B hL, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < L - |u|.toNat := Finset.mem_range.mp hi
  have hp : ppart u ≤ |u|.toNat := by
    unfold ppart
    split_ifs with h
    · simp [abs_of_nonneg h]
    · exact Nat.zero_le _
  have hn : npart u ≤ |u|.toNat := by
    unfold npart
    split_ifs with h
    · simp [abs_of_neg h]
    · exact Nat.zero_le _
  have hLu : |u|.toNat < L := (Int.toNat_lt (abs_nonneg u)).mpr hL
  have seqα : ∀ n : ℕ, n < L →
      seqAt (fun i => (A i + B i) / 2) n = (seqAt A n + seqAt B n) / 2 := by
    intro n hn
    rw [seqAt_lt _ hn, seqAt_lt _ hn, seqAt_lt _ hn]
  have seqβ : ∀ n : ℕ, n < L →
      seqAt (fun i => (A i - B i) / 2) n = (seqAt A n - seqAt B n) / 2 := by
    intro n hn
    rw [seqAt_lt _ hn, seqAt_lt _ hn, seqAt_lt _ hn]
  rw [seqα _ (by omega), seqα _ (by omega), seqβ _ (by omega), seqβ _ (by omega)]
  simp only [map_div₀, map_add, map_sub, conj_seqAt hA, conj_seqAt hB,
    Complex.conj_ofNat]
  ring

theorem prove_claim_5 : claim_5 := by
  intro q L₁ Z₁ L₂ Z₂ _hq a b c d h1 h2 S T hS hT
  set A : Fin L₁ → ℂ := fun i => xi 2 (a i) with hAdef
  set B : Fin L₁ → ℂ := fun i => xi 2 (b i) with hBdef
  set C : Fin L₂ → ℂ := fun g => xi q (c g) with hCdef
  set D : Fin L₂ → ℂ := fun g => xi q (d g) with hDdef
  set α : Fin L₁ → ℂ := fun i => (A i + B i) / 2 with hαdef
  set β : Fin L₁ → ℂ := fun i => (A i - B i) / 2 with hβdef
  have hA : ∀ i, starRingEnd ℂ (A i) = A i := fun i => conj_xi2 (a i)
  have hB : ∀ i, starRingEnd ℂ (B i) = B i := fun i => conj_xi2 (b i)
  have hα : ∀ i, starRingEnd ℂ (α i) = α i := by
    intro i
    simp only [hαdef, map_div₀, map_add, hA i, hB i, Complex.conj_ofNat]
  have hβ : ∀ i, starRingEnd ℂ (β i) = β i := by
    intro i
    simp only [hβdef, map_div₀, map_sub, hA i, hB i, Complex.conj_ofNat]
  have hS' : ∀ i g, S i g = α i * C g + β i *
      starRingEnd ℂ (D (Fin.rev g)) := by
    intro i g
    rw [hS i g]
  have hT' : ∀ i g, T i g = α i * D g - β i *
      starRingEnd ℂ (C (Fin.rev g)) := by
    intro i g
    rw [hT i g]
  have key : ∀ Z₁' Z₂' : ℕ, Z₁' ≤ Z₁ → Z₂' ≤ Z₂ →
      IsZCAP L₁ L₂ Z₁' Z₂' S T := by
    intro Z₁' Z₂' hZ₁' hZ₂'
    have hM : ∀ u₂ : ℤ, u₂ = 0 ∨ |u₂| < (Z₂ : ℤ) →
        accf L₂ C C u₂ + accf L₂ D D u₂ =
          if u₂ = 0 then 2 * (L₂ : ℂ) else 0 := by
      intro u₂ hu₂
      by_cases hz : u₂ = 0
      · subst hz
        rw [if_pos rfl]
        exact h2.2.1
      · rw [if_neg hz]
        have hlt : |u₂| < (Z₂ : ℤ) := hu₂.resolve_left hz
        exact h2.2.2 u₂ (abs_lt.mp hlt).1 (abs_lt.mp hlt).2 hz
    have hM' : ∀ u₂ : ℤ, u₂ = 0 ∨ |u₂| < (Z₂ : ℤ) →
        accf L₂ (fun i => starRingEnd ℂ (D (Fin.rev i)))
            (fun i => starRingEnd ℂ (D (Fin.rev i))) u₂ +
          accf L₂ (fun i => starRingEnd ℂ (C (Fin.rev i)))
            (fun i => starRingEnd ℂ (C (Fin.rev i))) u₂ =
          if u₂ = 0 then 2 * (L₂ : ℂ) else 0 := by
      intro u₂ hu₂
      rw [rev_eq D u₂, rev_eq C u₂, ← map_add]
      by_cases hz : u₂ = 0
      · subst hz
        simp only [neg_zero]
        rw [add_comm (accf L₂ D D 0) (accf L₂ C C 0),
          hM 0 (Or.inl rfl), if_pos rfl]
        simp only [map_mul, Complex.conj_ofNat, Complex.conj_natCast, if_true]
      · have hlt : |u₂| < (Z₂ : ℤ) := hu₂.resolve_left hz
        have hneg : accf L₂ C C (-u₂) + accf L₂ D D (-u₂) = 0 := by
          have := hM (-u₂) (Or.inr (by simpa using hlt))
          rwa [if_neg (by simpa using hz)] at this
        rw [add_comm] at hneg
        rw [hneg, if_neg hz]
        simp
    have total : ∀ u₁ u₂ : ℤ, |u₁| < (L₁ : ℤ) → |u₂| < (L₂ : ℤ) →
        (u₂ = 0 ∨ |u₂| < (Z₂ : ℤ)) →
        aacf2 L₁ L₂ S u₁ u₂ + aacf2 L₁ L₂ T u₁ u₂ =
          (accf L₁ α α u₁ + accf L₁ β β u₁) *
            (if u₂ = 0 then 2 * (L₂ : ℂ) else 0) := by
      intro u₁ u₂ hu₁ hu₂ hu₂'
      rw [aacf2_expand α β C D hα hβ S T hS' hT' hu₁ hu₂,
        hM u₂ hu₂', hM' u₂ hu₂']
      ring
    constructor
    · by_cases hL₁ : L₁ = 0
      · subst hL₁
        simp [aacf2]
      by_cases hL₂ : L₂ = 0
      · subst hL₂
        simp [aacf2]
      have hpos₁ : 0 < L₁ := Nat.pos_of_ne_zero hL₁
      have hpos₂ : 0 < L₂ := Nat.pos_of_ne_zero hL₂
      rw [total 0 0 (by simp; exact_mod_cast hpos₁)
        (by simp; exact_mod_cast hpos₂) (Or.inl rfl)]
      rw [if_pos rfl]
      have hab := accf_alpha_beta A B hA hB 0
      rw [h1.2.1] at hab
      have : accf L₁ α α 0 + accf L₁ β β 0 = (L₁ : ℂ) := by
        rw [hαdef, hβdef, hab]
        ring
      rw [this]
      ring
    · intro u₁ u₂ hu₁ hu₂ hne
      have hu₁L : |u₁| < (L₁ : ℤ) :=
        lt_of_lt_of_le hu₁ (by exact_mod_cast le_trans hZ₁' h1.1)
      have hu₂L : |u₂| < (L₂ : ℤ) :=
        lt_of_lt_of_le hu₂ (by exact_mod_cast le_trans hZ₂' h2.1)
      have hu₂Z : u₂ = 0 ∨ |u₂| < (Z₂ : ℤ) := by
        by_cases hz : u₂ = 0
        · exact Or.inl hz
        · exact Or.inr (lt_of_lt_of_le hu₂ (by exact_mod_cast hZ₂'))
      rw [total u₁ u₂ hu₁L hu₂L hu₂Z]
      by_cases hz : u₂ = 0
      · subst hz
        have hu₁ne : u₁ ≠ 0 := by
          intro h
          apply hne
          rw [h]
        simp only [if_pos rfl]
        have hab := accf_alpha_beta A B hA hB u₁
        have hu₁Z : |u₁| < (Z₁ : ℤ) :=
          lt_of_lt_of_le hu₁ (by exact_mod_cast hZ₁')
        rw [h1.2.2 u₁ (abs_lt.mp hu₁Z).1 (abs_lt.mp hu₁Z).2 hu₁ne] at hab
        have : accf L₁ α α u₁ + accf L₁ β β u₁ = 0 := by
          rw [hαdef, hβdef, hab]
          norm_num
        rw [this, zero_mul]
      · rw [if_neg hz, mul_zero]
  refine ⟨key Z₁ Z₂ le_rfl le_rfl, fun hL₁ hL₂ => ?_⟩
  exact key L₁ L₂ (le_of_eq hL₁) (le_of_eq hL₂)

end Sub.S9468
