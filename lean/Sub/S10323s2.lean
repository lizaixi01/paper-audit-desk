import Mathlib
import Audit.A10323
import Audit.A10323s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10323s2

open Audit.A10323 Audit.A10323s2
open Finset
open scoped Classical

def residues (A : Gaps) : Set ℤ :=
  {z | ∃ n : ℕ, n ∉ A ∧ (n : ℤ) = z}

def missingInts (S : Set ℤ) : Set ℤ := {z | 0 ≤ z ∧ z ∉ S}

theorem residNat (A : Gaps) (n : ℕ) : (n : ℤ) ∈ residues A ↔ n ∉ A := by
  constructor
  · rintro ⟨i, hi, ei⟩
    have : i = n := by omega
    exact this ▸ hi
  · exact fun hn => ⟨n, hn, rfl⟩

theorem missingResid (A : Gaps) :
    missingInts (residues A) = (fun n : ℕ => (n : ℤ)) '' (↑A : Set ℕ) := by
  ext z
  constructor
  · rintro ⟨hz, hn⟩
    have e : (z.toNat : ℤ) = z := by omega
    refine ⟨z.toNat, ?_, e⟩
    change z.toNat ∈ A
    by_contra h
    exact hn ⟨z.toNat, h, e⟩
  · rintro ⟨n, hn, rfl⟩
    change 0 ≤ (n : ℤ) ∧ (n : ℤ) ∉ residues A
    exact ⟨by omega, fun h => (residNat A n).mp h hn⟩

theorem residValid (A : Gaps) : valid A ↔ IsNumericalSemigroup (residues A) := by
  constructor
  · intro ha
    refine ⟨?_, ⟨0, ha.1, rfl⟩, ?_, ?_⟩
    · rintro z ⟨i, hi, rfl⟩
      omega
    · rintro x y ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
      exact ⟨i+j, ha.2 i j hi hj, by omega⟩
    · change (missingInts (residues A)).Finite
      rw [missingResid]
      exact A.finite_toSet.image _
  · intro hs
    refine ⟨(residNat A 0).mp hs.2.1, ?_⟩
    intro i j hi hj
    apply (residNat A (i+j)).mp
    rw [Nat.cast_add]
    exact hs.2.2.1 _ _ ((residNat A i).mpr hi) ((residNat A j).mpr hj)

theorem residExists (S : Set ℤ) (hs : IsNumericalSemigroup S) :
    ∃ A : Gaps, residues A = S := by
  let t := hs.2.2.2.toFinset
  let A := t.image Int.toNat
  have ht (z : ℤ) : z ∈ t ↔ 0 ≤ z ∧ z ∉ S := hs.2.2.2.mem_toFinset
  have ha (n : ℕ) : n ∈ A ↔ (n : ℤ) ∉ S := by
    constructor
    · intro hn
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hn
      obtain ⟨hz0, hnz⟩ := (ht z).mp hz
      rwa [show (z.toNat : ℤ) = z by omega]
    · intro hn
      exact mem_image.mpr ⟨(n : ℤ), (ht _).mpr ⟨by omega, hn⟩, by omega⟩
  refine ⟨A, ?_⟩
  ext z
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact not_not.mp (fun h => hn ((ha n).mpr h))
  · intro hz
    have hz0 := hs.1 z hz
    have e : (z.toNat : ℤ) = z := by omega
    exact ⟨z.toNat, fun h => (ha _).mp h (e.symm ▸ hz), e⟩

theorem residShift (A B : Gaps) (d : ℤ) :
    shifted A d B ↔ residues B = tau (residues A) d := by
  have step (z : ℤ) : z ∈ tau (residues A) d ↔
      z = 0 ∨ ∃ n : ℕ, 0 < n ∧ n ∉ A ∧ (n : ℤ) + d = z := by
    constructor
    · rintro (h | ⟨y, ⟨n, hn, rfl⟩, hy, e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨n, by omega, hn, e.symm⟩
    · rintro (h | ⟨n, hp, hn, e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(n : ℤ), ⟨n, hn, rfl⟩, by omega, e.symm⟩
  constructor
  · intro h
    ext z
    exact (h z).trans (step z).symm
  · intro h z
    change z ∈ residues B ↔ _
    rw [h]
    exact step z

theorem topGap {A : Gaps} (ha : A.Nonempty) : F A ∈ A := by
  have e : F A = A.max' ha := by
    apply le_antisymm
    · exact Finset.sup_le (s := A) (f := id) fun i hi => Finset.le_max' A i hi
    · exact boundedGaps (A.max'_mem ha)
  rw [e]
  exact A.max'_mem ha

theorem firstFacts (A : Gaps) : 0 < m A ∧ m A ∉ A ∧ m A ≤ F A + 1 := by
  have h : m A ∈ Icc 1 (F A + 1) \ A := Finset.min'_mem _ (candidates A)
  obtain ⟨hi, hn⟩ := mem_sdiff.mp h
  exact ⟨(mem_Icc.mp hi).1, hn, (mem_Icc.mp hi).2⟩

theorem firstLe {A : Gaps} {n : ℕ} (hp : 0 < n) (hn : n ∉ A) : m A ≤ n := by
  by_cases h : n ≤ F A + 1
  · exact Finset.min'_le _ _ (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hp, h⟩, hn⟩)
  · exact le_trans (firstFacts A).2.2 (le_of_not_ge h)

theorem residF (A : Gaps) : frobenius (residues A) = (F A : ℤ) := by
  change sSup (missingInts (residues A)) = _
  rw [missingResid]
  by_cases ha : A.Nonempty
  · apply IsGreatest.csSup_eq
    refine ⟨⟨F A, topGap ha, rfl⟩, ?_⟩
    rintro z ⟨n, hn, rfl⟩
    change (n : ℤ) ≤ (F A : ℤ)
    have h := boundedGaps (A := A) (x := n) hn
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp ha]
    simp [F]

theorem residM (A : Gaps) : Audit.A10323s2.multiplicity (residues A) = (m A : ℤ) := by
  apply IsLeast.csInf_eq
  have hm := firstFacts A
  refine ⟨⟨(residNat A _).mpr hm.2.1, by omega⟩, ?_⟩
  rintro z ⟨⟨n, hn, rfl⟩, hp⟩
  have h := firstLe (n := n) (by omega) hn
  omega

theorem castCard (A : Gaps) :
    ((fun n : ℕ => (n : ℤ)) '' (↑A : Set ℕ)).ncard = A.card := by
  have hi : Function.Injective (fun n : ℕ => (n : ℤ)) := by
    intro i j h
    change (i : ℤ) = (j : ℤ) at h
    omega
  rw [Set.ncard_image_of_injective _ hi, Set.ncard_coe_finset]

theorem residGenus (A : Gaps) : genus (residues A) = A.card := by
  change (missingInts (residues A)).ncard = _
  rw [missingResid, castCard]

theorem residBound (A : Gaps) :
    frobenius (residues A) < 2 * Audit.A10323s2.multiplicity (residues A) ↔
      F A < 2 * m A := by
  rw [residF, residM]
  omega

theorem residPrime (A : Gaps) (n : ℕ) :
    IsMinimalGenerator (residues A) (n : ℤ) ↔ primeGen A n := by
  constructor
  · rintro ⟨hn, hp, hd⟩
    refine ⟨by omega, (residNat A n).mp hn, ?_⟩
    intro a b pa pb ha hb e
    exact hd ⟨a, b, (residNat A a).mpr ha, (residNat A b).mpr hb,
      by omega, by omega, by omega⟩
  · rintro ⟨hp, hn, hd⟩
    refine ⟨(residNat A n).mpr hn, by omega, ?_⟩
    rintro ⟨a, b, ⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, pa, pb, e⟩
    exact hd i j (by omega) (by omega) hi hj (by omega)

theorem primeUpper {A : Gaps} {n : ℕ} (hn : primeGen A n) :
    n ≤ F A + m A := by
  obtain ⟨hp, hm, _⟩ := firstFacts A
  apply le_of_not_gt
  intro h
  have ht : n - m A ∉ A := by
    intro ht
    have := boundedGaps ht
    omega
  exact hn.2.2 (m A) (n - m A) hp (by omega) hm ht (by omega)

theorem residEff (A : Gaps) (n : ℕ) :
    IsEffectiveGenerator (residues A) (n : ℤ) ↔ n ∈ eff A := by
  unfold IsEffectiveGenerator
  rw [residPrime, residF, eff, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨hp, hf⟩
    exact ⟨⟨by omega, primeUpper hp⟩, hp⟩
  · rintro ⟨⟨hf, _⟩, hp⟩
    exact ⟨hp, by omega⟩

theorem residH (A : Gaps) : efficacy (residues A) = (h A : ℤ) := by
  have he : {z : ℤ | IsEffectiveGenerator (residues A) z} =
      (fun n : ℕ => (n : ℤ)) '' (↑(eff A) : Set ℕ) := by
    ext z
    constructor
    · intro hz
      change IsEffectiveGenerator (residues A) z at hz
      obtain ⟨i, hi, rfl⟩ := hz.1.1
      exact ⟨i, (residEff A i).mp hz, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact (residEff A i).mpr hi
  unfold efficacy h
  rw [he, castCard]

theorem residInj : Function.Injective residues := by
  intro A B he
  ext n
  have ht := residNat A n
  rw [he, residNat] at ht
  exact not_iff_not.mp ht.symm

theorem residInsert (C : Gaps) (n : ℕ) :
    residues (insert n C) = residues C \ {(n : ℤ)} := by
  ext z
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [mem_insert] at hi
    refine ⟨⟨i, fun h => hi (Or.inr h), rfl⟩, ?_⟩
    intro he
    change (i : ℤ) = (n : ℤ) at he
    exact hi (Or.inl (by omega))
  · rintro ⟨⟨i, hi, rfl⟩, he⟩
    change (i : ℤ) ≠ (n : ℤ) at he
    refine ⟨i, ?_, rfl⟩
    rw [mem_insert]
    exact fun hw => he (by have := hw.resolve_right hi; omega)

theorem parentUnique {A C : Gaps} (hd : Descends (residues A) (residues C)) :
    A.Nonempty ∧ C = A.erase (F A) := by
  obtain ⟨_, _, z, hz, e⟩ := hd
  obtain ⟨n, hn, rfl⟩ := hz.1.1
  have ea : A = insert n C := residInj (e.trans (residInsert C n).symm)
  have hf := hz.2
  rw [residF] at hf
  have et : F (insert n C) = n := by
    unfold F
    rw [Finset.sup_insert]
    change max n (F C) = n
    exact max_eq_left (by omega)
  rw [ea, et, Finset.erase_insert hn]
  exact ⟨⟨n, mem_insert_self n C⟩, rfl⟩

theorem positiveF {A : Gaps} (ha : valid A) (hn : A.Nonempty) : 0 < F A := by
  have hf := topGap hn
  exact Nat.pos_of_ne_zero (fun e => ha.1 (e ▸ hf))

theorem parentLess {A : Gaps} (ha : valid A) (hn : A.Nonempty) :
    F (A.erase (F A)) < F A := by
  by_cases he : (A.erase (F A)).Nonempty
  · obtain ⟨hlt, hm⟩ := mem_erase.mp (topGap he)
    exact lt_of_le_of_ne (boundedGaps hm) hlt
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, show F ∅ = 0 by simp [F]]
    exact positiveF ha hn

theorem parentValid {A : Gaps} (ha : valid A) : valid (A.erase (F A)) := by
  refine ⟨fun h => ha.1 (mem_erase.mp h).2, ?_⟩
  intro i j hi hj h
  rw [mem_erase] at hi hj
  obtain ⟨hne, hm⟩ := mem_erase.mp h
  have hl := boundedGaps hm
  exact ha.2 i j (fun hh => hi ⟨by omega, hh⟩) (fun hh => hj ⟨by omega, hh⟩) hm

theorem parentDesc {A : Gaps} (ha : valid A) (hn : A.Nonempty) :
    Descends (residues A) (residues (A.erase (F A))) := by
  refine ⟨(residValid A).mp ha, (residValid _).mp (parentValid ha), F A, ?_, ?_⟩
  · refine ⟨(residPrime _ _).mpr ?_, ?_⟩
    · refine ⟨positiveF ha hn, fun h => (mem_erase.mp h).1 rfl, ?_⟩
      intro a b pa pb h1 h2 e
      rw [mem_erase] at h1 h2
      have ha' : a ∉ A := fun hh => h1 ⟨by omega, hh⟩
      have hb' : b ∉ A := fun hh => h2 ⟨by omega, hh⟩
      exact ha.2 a b ha' hb' (by rw [← e]; exact topGap hn)
    · rw [residF]
      have := parentLess ha hn
      omega
  · rw [← residInsert, Finset.insert_erase (topGap hn)]

theorem residNew {A C : Gaps} (hl : F C < F A) :
    (¬ ∀ z : ℤ, IsEffectiveGenerator (residues A) z →
      IsEffectiveGenerator (residues C) z) ↔
      ∃ n ∈ eff A, ¬primeGen C n := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := not_forall.mp h
    obtain ⟨hg, hn⟩ := not_imp.mp hz
    obtain ⟨n, _, rfl⟩ := hg.1.1
    refine ⟨n, (residEff A n).mp hg, fun hp => hn ⟨(residPrime C n).mpr hp, ?_⟩⟩
    have hf := hg.2
    rw [residF] at hf ⊢
    omega
  · rintro ⟨n, hn, hp⟩ hall
    exact hp ((residPrime C n).mp (hall n ((residEff A n).mpr hn)).1)

theorem residStrong {A : Gaps} (ha : valid A) :
    StronglyDescended (residues A) ↔ strong A := by
  constructor
  · rintro ⟨_, hg | ⟨P, hd, hw⟩⟩
    · rw [residGenus, Finset.card_eq_zero] at hg
      exact Or.inl hg
    · obtain ⟨C, rfl⟩ := residExists P hd.2.1
      obtain ⟨hn, e⟩ := parentUnique hd
      subst C
      exact Or.inr ((residNew (parentLess ha hn)).mp hw)
  · intro hs
    refine ⟨(residValid A).mp ha, ?_⟩
    by_cases hn : A.Nonempty
    · have he : A ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hn
      unfold strong at hs
      exact Or.inr ⟨_, parentDesc ha hn, (residNew (parentLess ha hn)).mpr (hs.resolve_left he)⟩
    · left
      rw [residGenus, Finset.card_eq_zero]
      exact Finset.not_nonempty_iff_eq_empty.mp hn

def gapResult (A B : Gaps) : Prop :=
  (strong A ↔ strong B) ∧ m A + h B = m B + h A

theorem residResult {A B : Gaps} (ha : valid A) (hb : valid B) :
    ((StronglyDescended (residues A) ↔ StronglyDescended (residues B)) ∧
      Audit.A10323s2.multiplicity (residues A) - efficacy (residues A) =
      Audit.A10323s2.multiplicity (residues B) - efficacy (residues B)) ↔
    gapResult A B := by
  unfold gapResult
  rw [residStrong ha, residStrong hb, residM, residM, residH, residH]
  exact and_congr Iff.rfl (by omega)

theorem gapOfLe {A : Gaps} (hle : m A ≤ F A) : F A ∈ A := by
  apply topGap
  by_contra he
  have hf : F A = 0 := by
    rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp [F]
  have := (firstFacts A).1
  omega

theorem afterEmpty {B : Gaps} {d : ℤ} (hs : shifted ∅ d B) : F B < m B := by
  apply lt_of_not_ge
  intro hle
  obtain ⟨hp, hn, _⟩ := firstFacts B
  obtain ⟨j, hj, _, ej⟩ := ((hs (m B)).mp ⟨m B, hn, rfl⟩).resolve_left (by omega)
  obtain ⟨i, hi, ei⟩ := (hs (F B)).mpr
    (Or.inr ⟨j + (F B - m B), by omega, notMem_empty _, by omega⟩)
  have e : i = F B := by omega
  exact hi (e.symm ▸ gapOfLe hle)

theorem beforeEmpty {A : Gaps} {d : ℤ} (hs : shifted A d ∅) : F A < m A := by
  apply lt_of_not_ge
  intro hle
  obtain ⟨hp, hn, _⟩ := firstFacts A
  have hf := gapOfLe hle
  have hne : F A ≠ m A := fun e => hn (e ▸ hf)
  obtain ⟨i, _, ei⟩ := (hs ((m A : ℤ)+d)).mpr (Or.inr ⟨m A, hp, hn, rfl⟩)
  have hz : 0 < (F A : ℤ) + d := by omega
  obtain ⟨j, _, hj, ej⟩ := ((hs ((F A : ℤ)+d)).mp
    ⟨((F A : ℤ)+d).toNat, notMem_empty _, by omega⟩).resolve_left (by omega)
  have e : j = F A := by omega
  exact hj (e.symm ▸ hf)

theorem ordinaryEff {A : Gaps} (hl : F A < m A) :
    eff A = Ioc (F A) (F A + m A) := by
  ext n
  simp only [eff, mem_filter, mem_Ioc]
  constructor
  · exact And.left
  · intro hn
    refine ⟨hn, by omega, ?_, ?_⟩
    · intro hi
      have := boundedGaps hi
      omega
    · intro a b pa pb ha hb
      have h1 := firstLe pa ha
      have h2 := firstLe pb hb
      omega

theorem ordinaryStrong {A : Gaps} (ha : valid A) (hl : F A < m A) : strong A := by
  by_cases hn : A.Nonempty
  · obtain ⟨hp, hm, _⟩ := firstFacts A
    refine Or.inr ⟨F A + m A, ?_, ?_⟩
    · rw [ordinaryEff hl, mem_Ioc]
      omega
    · intro hg
      exact hg.2.2 (F A) (m A) (positiveF ha hn) hp
        (fun h => (mem_erase.mp h).1 rfl) (fun h => hm (mem_erase.mp h).2) rfl
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hn)

theorem ordinaryResult {A B : Gaps} (ha : valid A) (hb : valid B)
    (fa : F A < m A) (fb : F B < m B) : gapResult A B := by
  refine ⟨⟨fun _ => ordinaryStrong hb fb, fun _ => ordinaryStrong ha fa⟩, ?_⟩
  unfold h
  rw [ordinaryEff fa, ordinaryEff fb, Nat.card_Ioc, Nat.card_Ioc]
  omega

theorem gapTransfer (hc : Audit.A10323.claim_2) {A B : Gaps} {d : ℤ}
    (ha : valid A) (hs : shifted A d B) (hb : valid B)
    (fa : F A < 2*m A) (fb : F B < 2*m B) : gapResult A B := by
  have he : F ∅ < m ∅ := by
    rw [show F ∅ = 0 by simp [F]]
    exact (firstFacts ∅).1
  by_cases hn : A.Nonempty
  · by_cases hn' : B.Nonempty
    · exact hc A d B ha hs hb hn hn' fa fb
    · have e := Finset.not_nonempty_iff_eq_empty.mp hn'
      subst B
      exact ordinaryResult ha hb (beforeEmpty hs) he
  · have e := Finset.not_nonempty_iff_eq_empty.mp hn
    subst A
    exact ordinaryResult ha hb he (afterEmpty hs)

theorem solution : Audit.A10323.claim_2 ↔ Audit.A10323s2.claim_1 := by
  constructor
  · intro hc S d hs ht fs ft
    obtain ⟨A, ea⟩ := residExists S hs
    obtain ⟨B, eb⟩ := residExists (tau S d) ht
    have ha := (residValid A).mpr (ea.symm ▸ hs)
    have hb := (residValid B).mpr (eb.symm ▸ ht)
    have hab := (residShift A B d).mpr (by rw [ea, eb])
    have fa := (residBound A).mp (by rw [ea]; exact fs)
    have fb := (residBound B).mp (by rw [eb]; exact ft)
    have e := (residResult ha hb).mpr (gapTransfer hc ha hab hb fa fb)
    rwa [ea, eb] at e
  · intro hc A d B ha hs hb _ _ fa fb
    have e := (residShift A B d).mp hs
    have ht : IsNumericalSemigroup (tau (residues A) d) := by
      rw [← e]
      exact (residValid B).mp hb
    have ft := (residBound B).mpr fb
    rw [e] at ft
    apply (residResult ha hb).mp
    rw [e]
    exact hc (residues A) d ((residValid A).mp ha) ht ((residBound A).mpr fa) ft

end Sub.S10323s2
