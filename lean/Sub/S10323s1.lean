import Mathlib
import Audit.A10323
import Audit.A10323s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10323s1

open Audit.A10323 Audit.A10323s1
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

theorem residValid (A : Gaps) : valid A ↔ NumericalSemigroup (residues A) := by
  constructor
  · intro ha
    refine ⟨?_, ⟨0, ha.1, rfl⟩, ?_, ?_⟩
    · rintro z ⟨i, hi, rfl⟩
      omega
    · rintro x ⟨i, hi, rfl⟩ y ⟨j, hj, rfl⟩
      exact ⟨i+j, ha.2 i j hi hj, by omega⟩
    · change (missingInts (residues A)).Finite
      rw [missingResid]
      exact A.finite_toSet.image _
  · intro hs
    refine ⟨(residNat A 0).mp hs.2.1, ?_⟩
    intro i j hi hj
    apply (residNat A (i+j)).mp
    rw [Nat.cast_add]
    exact hs.2.2.1 _ ((residNat A i).mpr hi) _ ((residNat A j).mpr hj)

theorem residExists (S : Set ℤ) (hs : NumericalSemigroup S) :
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

theorem residF (A : Gaps) : frobeniusNumber (residues A) = (F A : ℤ) := by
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

theorem residM (A : Gaps) : Audit.A10323s1.multiplicity (residues A) = (m A : ℤ) := by
  apply IsLeast.csInf_eq
  have hm := firstFacts A
  refine ⟨⟨(residNat A _).mpr hm.2.1, by omega⟩, ?_⟩
  rintro z ⟨⟨n, hn, rfl⟩, hp⟩
  have h := firstLe (n := n) (by omega) hn
  omega

theorem residG (A : Gaps) : genus (residues A) = (A.card : ℤ) := by
  let f : ↥A → ↥(missingInts (residues A)) := fun n =>
    ⟨(n.val : ℤ), by rw [missingResid]; exact ⟨n.val, n.property, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b e
      have h : (a.val : ℤ) = (b.val : ℤ) := congrArg Subtype.val e
      apply Subtype.ext
      omega
    · intro z
      have hz := (Set.ext_iff.mp (missingResid A) z.val).mp z.property
      obtain ⟨n, hn, en⟩ := hz
      exact ⟨⟨n, hn⟩, Subtype.ext en⟩
  change (Nat.card ↥(missingInts (residues A)) : ℤ) = _
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe]

def gapLaws (A : Gaps) (d : ℤ) (B : Gaps) : Prop :=
  (F B : ℤ) = F A + d ∧ (m B : ℤ) = m A + d ∧ (B.card : ℤ) = A.card + d

theorem residLaws (A B : Gaps) (d : ℤ) :
    gapLaws A d B ↔
      frobeniusNumber (residues B) = frobeniusNumber (residues A) + d ∧
      Audit.A10323s1.multiplicity (residues B) = Audit.A10323s1.multiplicity (residues A) + d ∧
      genus (residues B) = genus (residues A) + d := by
  unfold gapLaws
  rw [residF, residF, residM, residM, residG, residG]

def positiveResid (A : Gaps) (z : ℤ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n ∉ A ∧ (n : ℤ) = z

theorem gapFrontier (A : Gaps) : IsGreatest {z : ℤ | ¬positiveResid A z} (F A : ℤ) := by
  constructor
  · rintro ⟨i, hi, hn, he⟩
    have e : i = F A := by omega
    have ha : A.Nonempty := by
      by_contra h
      have hf : F A = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp h]
        simp [F]
      omega
    exact hn (e.symm ▸ topGap ha)
  · intro z hz
    change ¬positiveResid A z at hz
    apply le_of_not_gt
    intro h
    have hn : z.toNat ∉ A := by
      intro he
      have := boundedGaps he
      omega
    exact hz ⟨z.toNat, by omega, hn, by omega⟩

theorem gapFrontierShift {A B : Gaps} {d : ℤ} (hs : shifted A d B)
    (hm : (m B : ℤ) = m A + d) : (F B : ℤ) = F A + d := by
  have hp (z : ℤ) : positiveResid A z ↔ positiveResid B (z+d) := by
    constructor
    · rintro ⟨i, hi, hn, rfl⟩
      have hi' := firstLe hi hn
      have hb := (firstFacts B).1
      obtain ⟨j, hj, ej⟩ := (hs ((i : ℤ)+d)).mpr (Or.inr ⟨i, hi, hn, rfl⟩)
      exact ⟨j, by omega, hj, ej⟩
    · rintro ⟨j, hj, hnj, ej⟩
      have hn : z + d ≠ 0 := by omega
      obtain ⟨i, hi, hni, ei⟩ := ((hs (z+d)).mp ⟨j, hnj, ej⟩).resolve_left hn
      exact ⟨i, hi, hni, by omega⟩
  have lo : (F A : ℤ) + d ≤ F B :=
    (gapFrontier B).2 (fun h => (gapFrontier A).1 ((hp _).mpr h))
  have hi : (F B : ℤ) - d ≤ F A := by
    apply (gapFrontier A).2
    intro h
    have hh := (hp _).mp h
    rw [sub_add_cancel] at hh
    exact (gapFrontier B).1 hh
  omega

def evenEncoding (A : Gaps) (k : ℕ) : Gaps :=
  A.image (fun n => 2*n) ∪ (range k).image (fun n => 2*n+1)

theorem evenMember (A : Gaps) (k n : ℕ) : 2*n ∈ evenEncoding A k ↔ n ∈ A := by
  simp only [evenEncoding, mem_union, mem_image, mem_range]
  constructor
  · rintro (⟨i, hi, e⟩ | ⟨i, hi, e⟩)
    · have : i = n := by omega
      exact this ▸ hi
    · omega
  · exact fun h => Or.inl ⟨n, h, rfl⟩

theorem oddMember (A : Gaps) (k n : ℕ) : 2*n+1 ∈ evenEncoding A k ↔ n < k := by
  simp only [evenEncoding, mem_union, mem_image, mem_range]
  constructor
  · rintro (⟨i, hi, e⟩ | ⟨i, hi, e⟩) <;> omega
  · exact fun h => Or.inr ⟨n, h, rfl⟩

theorem parityForm (n : ℕ) : (∃ i, n = 2*i) ∨ ∃ i, n = 2*i+1 := by
  by_cases h : n % 2 = 0
  · exact Or.inl ⟨n/2, by omega⟩
  · exact Or.inr ⟨n/2, by omega⟩

theorem encValid {A : Gaps} {k : ℕ} (ha : valid A) (hk : F A < k) :
    valid (evenEncoding A k) := by
  refine ⟨(evenMember A k 0).not.mpr ha.1, ?_⟩
  intro x y hx hy
  rcases parityForm x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases parityForm y with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show 2*i+2*j = 2*(i+j) by omega, evenMember]
    exact ha.2 i j ((evenMember A k i).not.mp hx) ((evenMember A k j).not.mp hy)
  · rw [oddMember] at hy
    rw [show 2*i+(2*j+1) = 2*(i+j)+1 by omega, oddMember]
    omega
  · rw [oddMember] at hx
    rw [show 2*i+1+2*j = 2*(i+j)+1 by omega, oddMember]
    omega
  · rw [oddMember] at hx hy
    rw [show 2*i+1+(2*j+1) = 2*(i+j+1) by omega, evenMember]
    intro h
    have := boundedGaps h
    omega

theorem encHasGap {A : Gaps} {k : ℕ} (hk : F A < k) :
    (evenEncoding A k).Nonempty :=
  ⟨2*0+1, (oddMember A k 0).mpr (by omega)⟩

theorem encM {A : Gaps} {k : ℕ} (hk : F A < k) :
    m (evenEncoding A k) = 2*m A := by
  obtain ⟨hp, hn, hl⟩ := firstFacts A
  apply le_antisymm
  · exact firstLe (by omega) ((evenMember A k (m A)).not.mpr hn)
  · have hmin (x : ℕ) (hx : 0 < x) (h : x ∉ evenEncoding A k) : 2*m A ≤ x := by
      rcases parityForm x with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [evenMember] at h
        have := firstLe (n := i) (by omega) h
        omega
      · rw [oddMember] at h
        omega
    exact hmin _ (firstFacts _).1 (firstFacts _).2.1

theorem encCard (A : Gaps) (k : ℕ) : (evenEncoding A k).card = A.card + k := by
  have hd : Disjoint (A.image (fun n => 2*n)) ((range k).image (fun n => 2*n+1)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi, ei⟩ := mem_image.mp hx
    obtain ⟨j, hj, ej⟩ := mem_image.mp hy
    change 2*i = x at ei
    change 2*j+1 = x at ej
    omega
  have he : Function.Injective (fun n : ℕ => 2*n) := by
    intro i j h
    change 2*i = 2*j at h
    omega
  have ho : Function.Injective (fun n : ℕ => 2*n+1) := by
    intro i j h
    change 2*i+1 = 2*j+1 at h
    omega
  rw [evenEncoding, card_union_of_disjoint hd, card_image_of_injective _ he,
    card_image_of_injective _ ho, card_range]

set_option maxHeartbeats 1000000 in
theorem encShift {A B : Gaps} {d : ℤ} {k l : ℕ} (hs : shifted A d B)
    (hb : valid B) (hl : (l : ℤ) = k + d) :
    shifted (evenEncoding A k) (2*d) (evenEncoding B l) := by
  intro z
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases parityForm x with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [evenMember] at hx
      rcases (hs i).mp ⟨i, hx, rfl⟩ with h | ⟨j, hj, hn, e⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨2*j, by omega, (evenMember A k j).not.mpr hn, by omega⟩
    · rw [oddMember] at hx
      refine Or.inr ⟨2*(i-l+k)+1, by omega, ?_, by omega⟩
      rw [oddMember]
      omega
  · rintro (rfl | ⟨x, hp, hx, rfl⟩)
    · exact ⟨0, (evenMember B l 0).not.mpr hb.1, rfl⟩
    · rcases parityForm x with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [evenMember] at hx
        obtain ⟨j, hn, ej⟩ := (hs ((i : ℤ)+d)).mpr (Or.inr ⟨i, by omega, hx, rfl⟩)
        exact ⟨2*j, (evenMember B l j).not.mpr hn, by omega⟩
      · rw [oddMember] at hx
        refine ⟨2*(i-k+l)+1, ?_, by omega⟩
        rw [oddMember]
        omega

theorem encLaws {A B : Gaps} {d : ℤ} {k l : ℕ} (hs : shifted A d B)
    (hb : valid B) (hk : F A < k) (hl : F B < l) (he : (l : ℤ) = k + d) :
    gapLaws A d B ↔ gapLaws (evenEncoding A k) (2*d) (evenEncoding B l) := by
  have hs' := encShift hs hb he
  have hmA := encM hk
  have hmB := encM hl
  have hcA := encCard A k
  have hcB := encCard B l
  constructor
  · rintro ⟨_, hm, hc⟩
    have hm' : (m (evenEncoding B l) : ℤ) = m (evenEncoding A k) + 2*d := by omega
    exact ⟨gapFrontierShift hs' hm', hm', by omega⟩
  · rintro ⟨_, hm, hc⟩
    have hm' : (m B : ℤ) = m A + d := by omega
    exact ⟨gapFrontierShift hs hm', hm', by omega⟩

theorem allGapLaws (h : Audit.A10323.claim_1) {A B : Gaps} {d : ℤ}
    (ha : valid A) (hs : shifted A d B) (hb : valid B) : gapLaws A d B := by
  by_cases hn : A.Nonempty ∧ B.Nonempty
  · exact h A d B ha hs hb hn.1 hn.2
  · let k := F A + F B + d.natAbs + 1
    let l := ((k : ℤ) + d).toNat
    have hk : F A < k := by unfold k; omega
    have hl : F B < l := by unfold l k; omega
    have he : (l : ℤ) = k + d := by unfold l k; omega
    exact (encLaws hs hb hk hl he).mpr
      (h _ _ _ (encValid ha hk) (encShift hs hb he) (encValid hb hl)
        (encHasGap hk) (encHasGap hl))

theorem solution : Audit.A10323.claim_1 ↔ Audit.A10323s1.claim_1 := by
  constructor
  · intro h S d hs ht
    obtain ⟨A, ea⟩ := residExists S hs
    obtain ⟨B, eb⟩ := residExists (tau S d) ht
    have ha := (residValid A).mpr (ea.symm ▸ hs)
    have hb := (residValid B).mpr (eb.symm ▸ ht)
    have hab := (residShift A B d).mpr (by rw [ea, eb])
    have e := (residLaws A B d).mp (allGapLaws h ha hab hb)
    rwa [ea, eb] at e
  · intro h A d B ha hs hb _ _
    have e := (residShift A B d).mp hs
    have ht : NumericalSemigroup (tau (residues A) d) := by
      rw [← e]
      exact (residValid B).mp hb
    apply (residLaws A B d).mpr
    rw [e]
    exact h (residues A) d ((residValid A).mp ha) ht

end Sub.S10323s1
