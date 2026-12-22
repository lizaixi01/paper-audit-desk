import Mathlib
import Audit.A3775

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9469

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


theorem seqAt_neg {L : ℕ} (A : Fin L → ℂ) (n : ℕ) :
    seqAt (fun i => -A i) n = -seqAt A n := by
  by_cases hn : n < L
  · rw [seqAt_lt _ hn, seqAt_lt _ hn]
  · have h1 : seqAt (fun i => -A i) n = 0 := by
      unfold seqAt
      rw [dif_neg hn]
    have h2 : seqAt A n = 0 := by
      unfold seqAt
      rw [dif_neg hn]
    rw [h1, h2, neg_zero]

theorem accf_neg_left {L : ℕ} (A B : Fin L → ℂ) (u : ℤ) :
    accf L (fun i => -A i) B u = -accf L A B u := by
  by_cases hL : (L : ℤ) ≤ |u|
  · rw [accf_out _ _ hL, accf_out _ _ hL, neg_zero]
  push_neg at hL
  rw [accf_eq_sum _ _ hL, accf_eq_sum _ _ hL, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [seqAt_neg]
  ring

theorem accf_neg_right {L : ℕ} (A B : Fin L → ℂ) (u : ℤ) :
    accf L A (fun i => -B i) u = -accf L A B u := by
  by_cases hL : (L : ℤ) ≤ |u|
  · rw [accf_out _ _ hL, accf_out _ _ hL, neg_zero]
  push_neg at hL
  rw [accf_eq_sum _ _ hL, accf_eq_sum _ _ hL, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [seqAt_neg]
  simp only [map_neg]
  ring

theorem xi_unit {q : ℕ} (hq : 0 < q) (x : ZMod q) :
    xi q x * starRingEnd ℂ (xi q x) = 1 := by
  unfold xi
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (q : ℂ) =
      ((2 * Real.pi * x.val / q : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp
  rw [harg, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I]
  norm_num

theorem block_sum (F : ℕ → ℂ) {L r : ℕ} (hr : r ≤ L) (s : ℕ) :
    (∑ i ∈ Finset.range ((s + 1) * L - r), F i) =
      (∑ q ∈ Finset.range (s + 1), ∑ t ∈ Finset.range (L - r), F (q * L + t)) +
      ∑ q ∈ Finset.range s, ∑ t ∈ Finset.range r, F (q * L + (L - r + t)) := by
  induction s with
  | zero =>
    simp
  | succ s ih =>
    have hr2 : r ≤ (s + 1) * L :=
      le_trans hr (Nat.le_mul_of_pos_left L (by omega))
    have e : (s + 1 + 1) * L - r = ((s + 1) * L - r) + L := by
      have h : (s + 1 + 1) * L = (s + 1) * L + L := by ring
      omega
    rw [e, Finset.sum_range_add, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    have split : (∑ i ∈ Finset.range L, F ((s + 1) * L - r + i)) =
        (∑ t ∈ Finset.range r, F (s * L + (L - r + t))) +
        ∑ t ∈ Finset.range (L - r), F ((s + 1) * L + t) := by
      trans (∑ i ∈ Finset.range (r + (L - r)), F ((s + 1) * L - r + i))
      · rw [show r + (L - r) = L by omega]
      rw [Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl
        intro t ht
        have ht' : t < r := Finset.mem_range.mp ht
        congr 1
        have h : (s + 1) * L = s * L + L := by ring
        omega
      · apply Finset.sum_congr rfl
        intro t ht
        congr 1
        omega
    rw [split, Finset.sum_range_succ, Finset.sum_range_succ]
    abel

def sgn (q : ℕ) : ℂ := yuSign.getD q 0

def typ (q : ℕ) : Bool := yuIsA.getD q false

theorem sgn_conj {q : ℕ} (hq : q < 14) :
    starRingEnd ℂ (sgn q) = sgn q := by
  interval_cases q <;> simp [sgn, yuSign]

theorem sgn_unit {q : ℕ} (hq : q < 14) :
    sgn q * starRingEnd ℂ (sgn q) = 1 := by
  interval_cases q <;> simp [sgn, yuSign]

theorem yu_sum {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 11) :
    (∑ q ∈ Finset.range (14 - s),
      sgn (q + s) * sgn q * (if typ (q + s) = typ q then 1 else 0)) = 0 := by
  interval_cases s <;>
    norm_num [sgn, typ, yuSign, yuIsA, Finset.sum_range_succ]

theorem prove_claim_4 : claim_4 := by
  intro q L hq a b hZCP A B C D hA hB hC hD S T hS hT
  by_cases hL0 : L = 0
  · subst hL0
    refine ⟨by norm_num, by simp [accf], ?_⟩
    intro u hu1 hu2 _
    simp at hu1 hu2
    omega
  have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
  have hAeq : A = fun i => xi q (a i) := funext hA
  have hBeq : B = fun i => xi q (b i) := funext hB
  have hCeq : C = fun i => starRingEnd ℂ (B (Fin.rev i)) := funext hC
  have hDeq : D = fun i => -starRingEnd ℂ (A (Fin.rev i)) := funext hD
  set X : ℕ → Fin L → ℂ := fun k => if typ k then A else C with hXdef
  set Y : ℕ → Fin L → ℂ := fun k => if typ k then B else D with hYdef
  have unitA : ∀ i, A i * starRingEnd ℂ (A i) = 1 := by
    intro i
    rw [hA i]
    exact xi_unit hq (a i)
  have unitB : ∀ i, B i * starRingEnd ℂ (B i) = 1 := by
    intro i
    rw [hB i]
    exact xi_unit hq (b i)
  have unitC : ∀ i, C i * starRingEnd ℂ (C i) = 1 := by
    intro i
    rw [hC i]
    simp only [RingHomCompTriple.comp_apply, Complex.conj_conj, RingHom.id_apply]
    rw [mul_comm]
    exact unitB (Fin.rev i)
  have unitD : ∀ i, D i * starRingEnd ℂ (D i) = 1 := by
    intro i
    rw [hD i]
    simp only [map_neg, RingHomCompTriple.comp_apply, Complex.conj_conj]
    have h := unitA (Fin.rev i)
    calc (-starRingEnd ℂ (A (Fin.rev i))) * (-A (Fin.rev i))
        = A (Fin.rev i) * starRingEnd ℂ (A (Fin.rev i)) := by ring
      _ = 1 := h
  have unitX : ∀ k i, X k i * starRingEnd ℂ (X k i) = 1 := by
    intro k i
    by_cases hk : typ k = true
    · have hXk : X k = A := by rw [hXdef]; simp only [hk, if_true]
      rw [hXk]; exact unitA i
    · have hf : typ k = false := by
        cases h : typ k with
        | false => rfl
        | true => exact absurd h hk
      have hXk : X k = C := by
        rw [hXdef]; simp only [hf, Bool.false_eq_true, if_false]
      rw [hXk]; exact unitC i
  have unitY : ∀ k i, Y k i * starRingEnd ℂ (Y k i) = 1 := by
    intro k i
    by_cases hk : typ k = true
    · have hYk : Y k = B := by rw [hYdef]; simp only [hk, if_true]
      rw [hYk]; exact unitB i
    · have hf : typ k = false := by
        cases h : typ k with
        | false => rfl
        | true => exact absurd h hk
      have hYk : Y k = D := by
        rw [hYdef]; simp only [hf, Bool.false_eq_true, if_false]
      rw [hYk]; exact unitD i
  have pair : ∀ k k' : ℕ, ∀ u : ℤ, |u| < (L : ℤ) →
      accf L (X k') (X k) u + accf L (Y k') (Y k) u =
        if u = 0 then (if typ k' = typ k then 2 * (L : ℂ) else 0) else 0 := by
    intro k k' u hu
    cases ht' : typ k' <;> cases ht : typ k <;>
      simp only [hXdef, hYdef, ht', ht, Bool.false_eq_true, if_false, if_true]
    · rw [hCeq, hDeq, rev_eq B u, accf_neg_left, accf_neg_right, neg_neg,
        rev_eq A u, ← map_add, add_comm (accf L B B (-u))]
      by_cases hz : u = 0
      · subst hz
        simp only [neg_zero, if_pos rfl]
        rw [hAeq, hBeq, hZCP.2.1]
        simp only [map_mul, Complex.conj_ofNat, Complex.conj_natCast, if_true]
      · rw [if_neg hz]
        have hlt : |-u| < (L : ℤ) := by simpa using hu
        have hsum : accf L A A (-u) + accf L B B (-u) = 0 := by
          rw [hAeq, hBeq]
          exact hZCP.2.2 (-u) (abs_lt.mp hlt).1 (abs_lt.mp hlt).2
            (by simpa using hz)
        rw [hsum]
        simp
    · rw [hCeq, hDeq, accf_neg_left]
      have hcross := (cross_eq A B u).2
      rw [hcross]
      by_cases hz : u = 0 <;> simp [hz]
    · rw [hCeq, hDeq, accf_neg_right]
      have hcross := (cross_eq A B u).1
      rw [hcross]
      by_cases hz : u = 0 <;> simp [hz]
    · by_cases hz : u = 0
      · subst hz
        simp only [if_pos rfl]
        rw [hAeq, hBeq]
        exact hZCP.2.1
      · rw [if_neg hz, hAeq, hBeq]
        exact hZCP.2.2 u (abs_lt.mp hu).1 (abs_lt.mp hu).2 hz
  have seqS : ∀ j : ℕ, j < 14 * L →
      seqAt S j = sgn (j / L) * seqAt (X (j / L)) (j % L) := by
    intro j hj
    rw [seqAt_lt S hj, hS ⟨j, hj⟩]
    by_cases htyp : typ (j / L) = true
    · have h1 : yuIsA.getD (j / L) false = true := htyp
      have h2 : X (j / L) = A := by rw [hXdef]; simp only [htyp, if_true]
      rw [h1, h2]
      simp only [if_true]
      rfl
    · have hf : typ (j / L) = false := by
        cases h : typ (j / L) with
        | false => rfl
        | true => exact absurd h htyp
      have h1 : yuIsA.getD (j / L) false = false := hf
      have h2 : X (j / L) = C := by
        rw [hXdef]; simp only [hf, Bool.false_eq_true, if_false]
      rw [h1, h2]
      simp only [Bool.false_eq_true, if_false]
      rfl
  have seqT : ∀ j : ℕ, j < 14 * L →
      seqAt T j = sgn (j / L) * seqAt (Y (j / L)) (j % L) := by
    intro j hj
    rw [seqAt_lt T hj, hT ⟨j, hj⟩]
    by_cases htyp : typ (j / L) = true
    · have h1 : yuIsA.getD (j / L) false = true := htyp
      have h2 : Y (j / L) = B := by rw [hYdef]; simp only [htyp, if_true]
      rw [h1, h2]
      simp only [if_true]
      rfl
    · have hf : typ (j / L) = false := by
        cases h : typ (j / L) with
        | false => rfl
        | true => exact absurd h htyp
      have h1 : yuIsA.getD (j / L) false = false := hf
      have h2 : Y (j / L) = D := by
        rw [hYdef]; simp only [hf, Bool.false_eq_true, if_false]
      rw [h1, h2]
      simp only [Bool.false_eq_true, if_false]
      rfl
  have div_block : ∀ k t : ℕ, t < L → (k * L + t) / L = k := by
    intro k t ht
    rw [Nat.mul_comm k L, Nat.add_comm, Nat.add_mul_div_left _ _ hLpos,
      Nat.div_eq_of_lt ht, zero_add]
  have mod_block : ∀ k t : ℕ, t < L → (k * L + t) % L = t := by
    intro k t ht
    rw [Nat.mul_comm k L, Nat.add_comm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ht]
  have seqS_block : ∀ k t : ℕ, k < 14 → t < L →
      seqAt S (k * L + t) = sgn k * seqAt (X k) t := by
    intro k t hk ht
    have hj : k * L + t < 14 * L := by
      have h1 : k * L ≤ 13 * L := Nat.mul_le_mul_right L (by omega)
      omega
    rw [seqS _ hj, div_block k t ht, mod_block k t ht]
  have seqT_block : ∀ k t : ℕ, k < 14 → t < L →
      seqAt T (k * L + t) = sgn k * seqAt (Y k) t := by
    intro k t hk ht
    have hj : k * L + t < 14 * L := by
      have h1 : k * L ≤ 13 * L := Nat.mul_le_mul_right L (by omega)
      omega
    rw [seqT _ hj, div_block k t ht, mod_block k t ht]
  have zeroS : accf (14 * L) S S 0 = 14 * (L : ℂ) := by
    rw [accf_nonneg S S le_rfl (by positivity)]
    simp only [Int.toNat_zero, Nat.sub_zero, add_zero]
    trans (∑ _i ∈ Finset.range (14 * L), (1 : ℂ))
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < 14 * L := Finset.mem_range.mp hi
      have hk : i / L < 14 := by
        rw [Nat.div_lt_iff_lt_mul hLpos]
        omega
      have ht : i % L < L := Nat.mod_lt i hLpos
      rw [seqS i hi', map_mul, sgn_conj hk, seqAt_lt _ ht]
      have hunit := unitX (i / L) ⟨i % L, ht⟩
      have hsgn : sgn (i / L) * sgn (i / L) = 1 := by
        have h := sgn_unit hk
        rwa [sgn_conj hk] at h
      calc sgn (i / L) * X (i / L) ⟨i % L, ht⟩ *
            (sgn (i / L) * starRingEnd ℂ (X (i / L) ⟨i % L, ht⟩))
          = (sgn (i / L) * sgn (i / L)) *
            (X (i / L) ⟨i % L, ht⟩ *
              starRingEnd ℂ (X (i / L) ⟨i % L, ht⟩)) := by ring
        _ = 1 := by rw [hsgn, hunit, mul_one]
    · simp
  have zeroT : accf (14 * L) T T 0 = 14 * (L : ℂ) := by
    rw [accf_nonneg T T le_rfl (by positivity)]
    simp only [Int.toNat_zero, Nat.sub_zero, add_zero]
    trans (∑ _i ∈ Finset.range (14 * L), (1 : ℂ))
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < 14 * L := Finset.mem_range.mp hi
      have hk : i / L < 14 := by
        rw [Nat.div_lt_iff_lt_mul hLpos]
        omega
      have ht : i % L < L := Nat.mod_lt i hLpos
      rw [seqT i hi', map_mul, sgn_conj hk, seqAt_lt _ ht]
      have hunit := unitY (i / L) ⟨i % L, ht⟩
      have hsgn : sgn (i / L) * sgn (i / L) = 1 := by
        have h := sgn_unit hk
        rwa [sgn_conj hk] at h
      calc sgn (i / L) * Y (i / L) ⟨i % L, ht⟩ *
            (sgn (i / L) * starRingEnd ℂ (Y (i / L) ⟨i % L, ht⟩))
          = (sgn (i / L) * sgn (i / L)) *
            (Y (i / L) ⟨i % L, ht⟩ *
              starRingEnd ℂ (Y (i / L) ⟨i % L, ht⟩)) := by ring
        _ = 1 := by rw [hsgn, hunit, mul_one]
    · simp
  have shift_pos : ∀ U : ℕ, 0 < U → U < 12 * L →
      accf (14 * L) S S (U : ℤ) + accf (14 * L) T T (U : ℤ) = 0 := by
    intro U hUpos hUlt
    set s : ℕ := U / L with hsdef
    set r : ℕ := U % L with hrdef
    have hr : r < L := Nat.mod_lt U hLpos
    have hUeq : U = s * L + r := by
      rw [hsdef, hrdef, Nat.mul_comm]
      exact (Nat.div_add_mod U L).symm
    have hs : s ≤ 11 := by
      have h : s < 12 := by
        rw [hsdef, Nat.div_lt_iff_lt_mul hLpos]
        omega
      omega
    have decomp : ∀ (W : Fin (14 * L) → ℂ) (Z : ℕ → Fin L → ℂ),
        (∀ k t : ℕ, k < 14 → t < L →
          seqAt W (k * L + t) = sgn k * seqAt (Z k) t) →
        accf (14 * L) W W (U : ℤ) =
          (∑ k ∈ Finset.range (14 - s),
            sgn (k + s) * sgn k * accf L (Z (k + s)) (Z k) (r : ℤ)) +
          ∑ k ∈ Finset.range (13 - s),
            sgn (k + s + 1) * sgn k *
              accf L (Z (k + s + 1)) (Z k) ((r : ℤ) - L) := by
      intro W Z hW
      rw [accf_nonneg W W (by positivity) (by exact_mod_cast (by omega : U < 14 * L))]
      simp only [Int.toNat_natCast]
      have hrange : 14 * L - U = (13 - s + 1) * L - r := by
        have h1 : (13 - s + 1) * L = 14 * L - s * L := by
          rw [show 13 - s + 1 = 14 - s by omega, Nat.sub_mul]
        omega
      rw [hrange, block_sum _ hr.le (13 - s)]
      have h13 : 13 - s + 1 = 14 - s := by omega
      rw [h13]
      congr 1
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' : k < 14 - s := Finset.mem_range.mp hk
        rw [accf_nonneg _ _ (by positivity) (by exact_mod_cast hr)]
        simp only [Int.toNat_natCast]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have ht' : t < L - r := Finset.mem_range.mp ht
        have hidx : k * L + t + U = (k + s) * L + (t + r) := by
          rw [hUeq]
          ring
        have hk14 : k < 14 := lt_of_lt_of_le hk' (Nat.sub_le 14 s)
        have htL : t < L := by omega
        rw [hidx, hW (k + s) (t + r) (by omega) (by omega),
          hW k t hk14 htL,
          map_mul, sgn_conj (q := k) hk14]
        ring
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' : k < 13 - s := Finset.mem_range.mp hk
        by_cases hr0 : r = 0
        · rw [hr0]
          simp [accf_out]
        · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
          rw [accf_neg _ _ (by omega) (by omega)]
          have htoNat : (-((r : ℤ) - L)).toNat = L - r := by
            rw [show -((r : ℤ) - L) = ((L - r : ℕ) : ℤ) by
              rw [Nat.cast_sub hr.le]
              push_cast
              ring]
            exact Int.toNat_natCast _
          rw [htoNat, show L - (L - r) = r by omega, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t ht
          have ht' : t < r := Finset.mem_range.mp ht
          have hidx : k * L + (L - r + t) + U = (k + s + 1) * L + t := by
            rw [hUeq]
            have h1 : (k + s + 1) * L = k * L + s * L + L := by ring
            omega
          have hk14 : k < 14 := lt_of_lt_of_le hk' (le_trans (Nat.sub_le 13 s) (by norm_num))
          have htL : L - r + t < L := by omega
          rw [hidx, hW (k + s + 1) t (by omega) (by omega),
            hW k (L - r + t) hk14 htL,
            map_mul, sgn_conj (q := k) hk14]
          have hidx2 : t + (L - r) = L - r + t := by omega
          rw [hidx2]
          ring
    rw [decomp S X seqS_block, decomp T Y seqT_block, add_add_add_comm,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    by_cases hr0 : r = 0
    · rw [hr0]
      have hspos : 1 ≤ s := by
        by_contra h
        push_neg at h
        have hs0 : s = 0 := Nat.lt_one_iff.mp h
        rw [hs0] at hUeq
        simp at hUeq
        omega
      have first : (∑ k ∈ Finset.range (14 - s),
          (sgn (k + s) * sgn k * accf L (X (k + s)) (X k) ((0 : ℕ) : ℤ) +
           sgn (k + s) * sgn k * accf L (Y (k + s)) (Y k) ((0 : ℕ) : ℤ))) = 0 := by
        have hsum : (∑ k ∈ Finset.range (14 - s),
            (sgn (k + s) * sgn k * accf L (X (k + s)) (X k) ((0 : ℕ) : ℤ) +
             sgn (k + s) * sgn k * accf L (Y (k + s)) (Y k) ((0 : ℕ) : ℤ))) =
            2 * (L : ℂ) * ∑ k ∈ Finset.range (14 - s),
              sgn (k + s) * sgn k *
                (if typ (k + s) = typ k then 1 else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          have hp := pair k (k + s) 0 (by simp; exact_mod_cast hLpos)
          simp only [if_pos rfl] at hp
          have hcast : (((0 : ℕ) : ℤ)) = (0 : ℤ) := by norm_num
          rw [hcast]
          calc sgn (k + s) * sgn k * accf L (X (k + s)) (X k) 0 +
                sgn (k + s) * sgn k * accf L (Y (k + s)) (Y k) 0
              = sgn (k + s) * sgn k *
                  (accf L (X (k + s)) (X k) 0 + accf L (Y (k + s)) (Y k) 0) := by ring
            _ = 2 * (L : ℂ) * (sgn (k + s) * sgn k *
                  (if typ (k + s) = typ k then 1 else 0)) := by
                rw [hp]
                by_cases htyp : typ (k + s) = typ k <;> simp [htyp] <;> ring
        rw [hsum, yu_sum hspos hs, mul_zero]
      have second : (∑ k ∈ Finset.range (13 - s),
          (sgn (k + s + 1) * sgn k *
              accf L (X (k + s + 1)) (X k) (((0 : ℕ) : ℤ) - L) +
           sgn (k + s + 1) * sgn k *
              accf L (Y (k + s + 1)) (Y k) (((0 : ℕ) : ℤ) - L))) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have hout : ∀ Z : ℕ → Fin L → ℂ,
            accf L (Z (k + s + 1)) (Z k) (((0 : ℕ) : ℤ) - L) = 0 := by
          intro Z
          apply accf_out
          simp
        rw [hout X, hout Y]
        ring
      rw [first, second, add_zero]
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      have first : (∑ k ∈ Finset.range (14 - s),
          (sgn (k + s) * sgn k * accf L (X (k + s)) (X k) (r : ℤ) +
           sgn (k + s) * sgn k * accf L (Y (k + s)) (Y k) (r : ℤ))) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have hp := pair k (k + s) (r : ℤ) (by
          rw [abs_of_nonneg (by positivity)]
          exact_mod_cast hr)
        rw [if_neg (by exact_mod_cast hr0)] at hp
        calc sgn (k + s) * sgn k * accf L (X (k + s)) (X k) (r : ℤ) +
              sgn (k + s) * sgn k * accf L (Y (k + s)) (Y k) (r : ℤ)
            = sgn (k + s) * sgn k *
                (accf L (X (k + s)) (X k) (r : ℤ) +
                 accf L (Y (k + s)) (Y k) (r : ℤ)) := by ring
          _ = 0 := by rw [hp, mul_zero]
      have second : (∑ k ∈ Finset.range (13 - s),
          (sgn (k + s + 1) * sgn k *
              accf L (X (k + s + 1)) (X k) ((r : ℤ) - L) +
           sgn (k + s + 1) * sgn k *
              accf L (Y (k + s + 1)) (Y k) ((r : ℤ) - L))) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have hp := pair k (k + s + 1) ((r : ℤ) - L) (by
          rw [abs_of_neg (by omega)]
          omega)
        rw [if_neg (by omega)] at hp
        calc sgn (k + s + 1) * sgn k *
                accf L (X (k + s + 1)) (X k) ((r : ℤ) - L) +
              sgn (k + s + 1) * sgn k *
                accf L (Y (k + s + 1)) (Y k) ((r : ℤ) - L)
            = sgn (k + s + 1) * sgn k *
                (accf L (X (k + s + 1)) (X k) ((r : ℤ) - L) +
                 accf L (Y (k + s + 1)) (Y k) ((r : ℤ) - L)) := by ring
          _ = 0 := by rw [hp, mul_zero]
      rw [first, second, add_zero]
  refine ⟨by omega, ?_, ?_⟩
  · rw [zeroS, zeroT]
    push_cast
    ring
  · intro u hu1 hu2 hune
    by_cases hupos : 0 < u
    · have hU : u.toNat < 12 * L := by
        have h : u < 12 * (L : ℤ) := hu2
        omega
      have h := shift_pos u.toNat (by omega) hU
      rwa [Int.toNat_of_nonneg hupos.le] at h
    · have huneg : u < 0 := lt_of_le_of_ne (by omega) hune
      have hU : (-u).toNat < 12 * L := by
        have h : -(12 * (L : ℤ)) < u := hu1
        omega
      have h := shift_pos (-u).toNat (by omega) hU
      rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -u)] at h
      have e1 := accf_neg_conj S S (-u)
      have e2 := accf_neg_conj T T (-u)
      simp only [neg_neg] at e1 e2
      rw [e1, e2, ← map_add, h]
      simp

end Sub.S9469
