import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9843

open Finset
open scoped BigOperators

open scoped Classical

def wordP (n : ℕ) (w : ℕ → ℕ) : Prop :=
  (∀ i, w i ≤ n) ∧ (∀ i, w i ≠ 0 ↔ 1 ≤ i ∧ i ≤ n) ∧
    ∀ i k, w i = w k → w i ≠ 0 → i = k

def insP (n j : ℕ) (w : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < j then w i else if i = j then n + 1 else w (i - 1)

def delP (j : ℕ) (w : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < j then w i else w (i + 1)

noncomputable def permsP : ℕ → Finset (ℕ → ℕ)
  | 0 => {0}
  | n+1 => ((Icc 1 (n+1)) ×ˢ permsP n).image (fun p => insP n p.1 p.2)

lemma del_insP (n j : ℕ) (w : ℕ → ℕ) : delP j (insP n j w) = w := by
  funext i
  unfold delP insP
  split_ifs <;> first | rfl | omega

lemma ins_delP {n j : ℕ} {w : ℕ → ℕ} (h : w j = n+1) :
    insP n j (delP j w) = w := by
  funext i
  unfold insP delP
  split_ifs <;> first | rfl | omega | (subst i; exact h.symm) | (congr 1; omega)

lemma ins_atP (n j : ℕ) (w : ℕ → ℕ) : insP n j w j = n+1 := by simp [insP]

lemma ins_wordP {n j : ℕ} {w : ℕ → ℕ} (hw : wordP n w)
    (hj : 1 ≤ j) (hjn : j ≤ n+1) : wordP (n+1) (insP n j w) := by
  obtain ⟨b,r,e⟩ := hw
  refine ⟨fun i => ?_, fun i => ?_, fun i k h hi => ?_⟩
  · have bi := b i
    have bj := b (i-1)
    unfold insP
    split_ifs <;> omega
  · have := r i
    have := r (i-1)
    unfold insP
    split_ifs <;> omega
  · have bi := b i
    have bk := b k
    have bi' := b (i-1)
    have bk' := b (k-1)
    unfold insP at h hi
    split_ifs at h hi <;> first | omega | (have := e _ _ h hi; omega)

lemma del_wordP {n j : ℕ} {w : ℕ → ℕ} (hw : wordP (n+1) w) (hj : w j = n+1) :
    wordP n (delP j w) := by
  obtain ⟨b,r,e⟩ := hw
  have jv := (r j).mp (by omega)
  refine ⟨fun i => ?_, fun i => ?_, fun i k h hi => ?_⟩
  · have b' (x : ℕ) (hx : x ≠ j) : w x ≤ n := by
      have := b x
      by_contra! h
      exact hx (e x j (by omega) (by omega))
    unfold delP
    split <;> apply b' <;> omega
  · have ri := r i
    have ri' := r (i+1)
    unfold delP
    split <;> omega
  · unfold delP at h hi
    split_ifs at h hi <;> have := e _ _ h hi <;> omega

lemma range_wordP {n : ℕ} {w : ℕ → ℕ} (hw : wordP n w) :
    (Icc 1 n).image w = Icc 1 n := by
  have inj : Set.InjOn w (↑(Icc 1 n) : Set ℕ) := by
    intro i hi k _ h
    exact hw.2.2 _ _ h ((hw.2.1 i).mpr (mem_Icc.mp hi))
  apply eq_of_subset_of_card_le _ (by rw [card_image_of_injOn inj])
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr ((hw.2.1 i).mpr (mem_Icc.mp hi)), hw.1 i⟩

lemma mem_permsP {n : ℕ} {w : ℕ → ℕ} : w ∈ permsP n ↔ wordP n w := by
  induction n generalizing w with
  | zero =>
    rw [permsP,mem_singleton]
    constructor
    · rintro rfl
      simp [wordP]; omega
    · intro hw
      exact funext (fun i => Nat.eq_zero_of_le_zero (hw.1 i))
  | succ n ih =>
    rw [permsP]
    constructor
    · intro hw
      obtain ⟨⟨j,a⟩,h,rfl⟩ := mem_image.mp hw
      have hj := mem_Icc.mp (mem_product.mp h).1
      exact ins_wordP (ih.mp (mem_product.mp h).2) hj.1 hj.2
    · intro hw
      have hr : n+1 ∈ (Icc 1 (n+1)).image w := by rw [range_wordP hw]; simp
      obtain ⟨j,hj,e⟩ := mem_image.mp hr
      exact mem_image.mpr ⟨(j,delP j w),mem_product.mpr ⟨hj,ih.mpr (del_wordP hw e)⟩,ins_delP e⟩

lemma ins_uniqueP {n j k : ℕ} {w v : ℕ → ℕ} (hw : wordP n w) (hj : 1 ≤ j)
    (hjn : j ≤ n+1) (e : insP n j w = insP n k v) : j = k ∧ w = v := by
  have he : j = k := (ins_wordP hw hj hjn).2.2 _ _
    (by rw [ins_atP,e,ins_atP]) (by rw [ins_atP]; omega)
  subst k
  exact ⟨rfl,by simpa only [del_insP] using congrArg (delP j) e⟩

def peakP (n : ℕ) (w : ℕ → ℕ) (i : ℕ) : Prop :=
  2 ≤ i ∧ i < n ∧ w (i-1) < w i ∧ w (i+1) < w i

def peaksP (n : ℕ) (w : ℕ → ℕ) : Finset ℕ :=
  (Icc 2 n).filter (fun i => decide (2 ≤ i ∧ i < n ∧ w (i-1) < w i ∧ w (i+1) < w i))

lemma mem_peaksP {n : ℕ} {w : ℕ → ℕ} {i : ℕ} :
    i ∈ peaksP n w ↔ peakP n w i := by simp [peaksP,peakP]; omega

noncomputable def familyP (n : ℕ) (S : Finset ℕ) : Finset (ℕ → ℕ) :=
  (permsP n).filter (fun w => peaksP n w = S)

noncomputable def numP (n : ℕ) (S : Finset ℕ) := (familyP n S).card

def admP (n : ℕ) (S : Finset ℕ) : Prop := (familyP n S).Nonempty

lemma mem_familyP {n : ℕ} {w : ℕ → ℕ} {S : Finset ℕ} :
    w ∈ familyP n S ↔ wordP n w ∧ peaksP n w = S := by simp [familyP,mem_permsP]

def goodP (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, 2 ≤ i) ∧ ∀ i ∈ S, i+1 ∉ S

def topP (S : Finset ℕ) : ℕ := S.sup id

lemma le_topP {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) : i ≤ topP S := le_sup (f := id) hi

lemma top_memP {S : Finset ℕ} (hs : S.Nonempty) : topP S ∈ S := by
  obtain ⟨i,hi,e⟩ := exists_mem_eq_sup S hs id
  unfold topP
  rw [e]
  exact hi

lemma peaks_goodP (n : ℕ) (w : ℕ → ℕ) : goodP (peaksP n w) := by
  refine ⟨fun i hi => (mem_peaksP.mp hi).1, fun i hi h => ?_⟩
  have hl := (mem_peaksP.mp h).2.2.1
  have hr := (mem_peaksP.mp hi).2.2.2
  simp only [Nat.add_sub_cancel] at hl
  omega

lemma adm_goodP {n : ℕ} {S : Finset ℕ} (h : admP n S) :
    goodP S ∧ ∀ i ∈ S, i < n := by
  obtain ⟨w,hw⟩ := h
  rw [← (mem_familyP.mp hw).2]
  exact ⟨peaks_goodP n w,fun i hi => (mem_peaksP.mp hi).2.1⟩

def lowerP (t i : ℕ) := if t ≤ i then i - 1 else i

def shiftP (S : Finset ℕ) (t : ℕ) := S.image (lowerP t)

def hatP (S : Finset ℕ) (t : ℕ) := shiftP (S.erase t) t

lemma mem_hatP {S : Finset ℕ} {t i : ℕ} :
    i ∈ hatP S t ↔ (i < t ∧ i ∈ S) ∨ (t ≤ i ∧ i+1 ∈ S) := by
  unfold hatP shiftP
  rw [mem_image]
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    unfold lowerP at e
    split at e
    · exact Or.inr ⟨by omega, by rwa [show i+1 = x by omega]⟩
    · exact Or.inl ⟨by omega, by rwa [← e]⟩
  · rintro (⟨h,hi⟩ | ⟨h,hi⟩)
    · exact ⟨i,mem_erase.mpr ⟨by omega,hi⟩,by simp [lowerP,not_le.mpr h]⟩
    · refine ⟨i+1,mem_erase.mpr ⟨by omega,hi⟩,?_⟩
      simp [lowerP,show t ≤ i+1 by omega]

lemma gap_eqP {S : Finset ℕ} {u v : ℕ} (h : ∀ i ∈ S, u ≤ i ↔ v ≤ i) :
    shiftP S u = shiftP S v := by
  apply image_congr
  intro i hi
  simp only [lowerP,h i hi]

lemma shift_eqP {S : Finset ℕ} {v : ℕ} (h : ∀ i ∈ S, i < v) :
    shiftP S v = S := by
  conv => rhs; rw [← image_id (s := S)]
  apply image_congr
  intro i hi
  simp [lowerP,not_le.mpr (h i hi)]

lemma shifts_hatP {S : Finset ℕ} {t : ℕ} (ht : t ∈ S) :
    shiftP S t = insert (t-1) (hatP S t) ∧
    shiftP S (t+1) = insert t (hatP S t) := by
  have e (k : ℕ) : shiftP S k = insert (lowerP k t) (shiftP (S.erase t) k) := by
    unfold shiftP
    rw [← image_insert,insert_erase ht]
  have hev : shiftP (S.erase t) (t+1) = hatP S t := by
    apply gap_eqP
    intro i hi
    have := (mem_erase.mp hi).1
    omega
  refine ⟨?_,?_⟩
  · rw [e t]; simp [hatP,lowerP]
  · rw [e (t+1),hev]; simp [lowerP]

lemma hat_gapP {S : Finset ℕ} {t : ℕ} (g : goodP S) (ht : t ∈ S) :
    t-1 ∉ hatP S t ∧ t ∉ hatP S t := by
  have ht2 := g.1 _ ht
  simp only [mem_hatP,show t-1 < t by omega,show ¬ t ≤ t-1 by omega,true_and,false_and,
    or_false,lt_self_iff_false,le_refl,false_or]
  exact ⟨fun h => g.2 _ h (by rwa [show t-1+1 = t by omega]), g.2 t ht⟩

lemma shift_injP {S : Finset ℕ} (g : goodP S) (t : ℕ) :
    Set.InjOn (lowerP t) (↑S : Set ℕ) := by
  intro i hi k hk e
  have ai := g.1 _ hi
  have ak := g.1 _ hk
  have hi' : i+1 ≠ k := fun h => g.2 i hi (h.symm ▸ hk)
  have hk' : k+1 ≠ i := fun h => g.2 k hk (h.symm ▸ hi)
  unfold lowerP at e
  split_ifs at e <;> omega

lemma card_shP {S : Finset ℕ} {t : ℕ} (g : goodP S) (ht : t ∈ S) :
    (shiftP S t).card = S.card ∧ (hatP S t).card = S.card-1 := by
  have he : goodP (S.erase t) :=
    ⟨fun _ h => g.1 _ (mem_of_mem_erase h), fun _ h h' =>
      g.2 _ (mem_of_mem_erase h) (mem_of_mem_erase h')⟩
  exact ⟨card_image_of_injOn (shift_injP g t),
    (card_image_of_injOn (shift_injP he t)).trans (card_erase_of_mem ht)⟩

lemma good_hatP {S : Finset ℕ} {t : ℕ} (g : goodP S) (ht : t ∈ S) :
    goodP (hatP S t) := by
  have ht2 := g.1 _ ht
  constructor
  · intro i h
    rcases mem_hatP.mp h with ⟨_,hi⟩|⟨h,_⟩
    · exact g.1 _ hi
    · omega
  · intro i hi hi'
    rcases mem_hatP.mp hi with ⟨h,hi⟩|⟨h,hi⟩ <;>
      rcases mem_hatP.mp hi' with ⟨k,hi'⟩|⟨k,hi'⟩
    · exact g.2 _ hi hi'
    · exact g.2 _ hi (by rwa [show i+1 = t by omega])
    · omega
    · exact g.2 _ hi hi'

lemma top_shP {S : Finset ℕ} {t : ℕ} (g : goodP S) (ht : t ∈ S) :
    topP (shiftP S t) = topP S - 1 := by
  have hm := top_memP ⟨t,ht⟩
  have ht2 := g.1 _ ht
  have htm := le_topP ht
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have := le_topP hx
    simp only [id_eq,lowerP]
    split <;> omega
  · apply le_topP
    exact mem_image.mpr ⟨topP S,hm,by simp [lowerP,htm]⟩

lemma top_hatP {S : Finset ℕ} {t : ℕ} (g : goodP S) (ht : t ∈ S) :
    topP (hatP S t) < topP S := by
  have h := g.1 _ ht
  have tm := le_topP ht
  have hs := top_shP g ht
  rw [(shifts_hatP ht).1] at hs
  simp only [topP,sup_insert,id_eq] at hs
  change max (t-1) (topP (hatP S t)) = topP S-1 at hs
  omega

lemma top_cardP {S : Finset ℕ} (g : goodP S) (h : S.Nonempty) : S.card < topP S := by
  have h2 := g.1 _ (top_memP h)
  have hsub : S ⊆ Icc 2 (topP S) := fun i hi => mem_Icc.mpr ⟨g.1 _ hi,le_topP hi⟩
  have hh := card_le_card hsub
  rw [Nat.card_Icc] at hh
  omega

lemma peak_leftP {n j i : ℕ} {w : ℕ → ℕ} (hjn : j ≤ n+1) (hi : i+1 < j) :
    i ∈ peaksP (n+1) (insP n j w) ↔ i ∈ peaksP n w := by
  simp only [mem_peaksP,peakP,insP,ite_eq_left (show i < j by omega),ite_eq_left hi,
    ite_eq_left (show i-1 < j by omega)]
  omega

lemma peak_rightP {n j i : ℕ} {w : ℕ → ℕ} (hj : 1 ≤ j) (hi : j < i) :
    i+1 ∈ peaksP (n+1) (insP n j w) ↔ i ∈ peaksP n w := by
  have e (k : ℕ) (h : j < k) : insP n j w k = w (k-1) := by
    simp [insP,not_lt.mpr h.le,h.ne']
  simp only [mem_peaksP,peakP,Nat.add_sub_cancel,e i hi,e (i+1) (by omega),
    e (i+1+1) (by omega)]
  omega

lemma peak_middleP {n j : ℕ} {w : ℕ → ℕ} (hw : wordP n w) :
    j ∈ peaksP (n+1) (insP n j w) ↔ 2 ≤ j ∧ j ≤ n := by
  have l : insP n j w (j-1) ≤ n ∨ j = 0 := by
    have := hw.1 (j-1)
    by_cases he : j = 0
    · exact .inr he
    · simp [insP,show j-1 < j by omega,this]
  have r : insP n j w (j+1) ≤ n := by simpa [insP] using hw.1 j
  rw [mem_peaksP,peakP,ins_atP]
  omega

lemma tailP {n : ℕ} {w : ℕ → ℕ} (hw : wordP n w) :
    peaksP (n+1) (insP n (n+1) w) = peaksP n w := by
  ext i
  by_cases hi : i+1 < n+1
  · exact peak_leftP le_rfl hi
  have := hw.1 n
  have hb : insP n (n+1) w n = w n := by simp [insP]
  simp only [mem_peaksP,peakP]
  constructor
  · intro h
    have he : i = n := by omega
    subst i
    rw [ins_atP,hb] at h
    omega
  · omega

lemma headP {n : ℕ} {w : ℕ → ℕ} (hw : wordP n w) {S : Finset ℕ} (g : goodP S) :
    peaksP (n+1) (insP n 1 w) = S ↔ peaksP n w = shiftP S 1 := by
  have hsh : shiftP S 1 = hatP S 1 := by
    have hn : 1 ∉ S := fun h => by have := g.1 _ h; omega
    rw [hatP,erase_eq_of_notMem hn]
  rw [hsh]
  have e1 : 1 ∉ peaksP (n+1) (insP n 1 w) := by simp [mem_peaksP,peakP]
  have e2 : 2 ∉ peaksP (n+1) (insP n 1 w) := by
    have := hw.1 1
    simp [mem_peaksP,peakP,insP]
    omega
  constructor
  · intro e
    ext i
    rw [mem_hatP,← e]
    by_cases hi : 1 < i
    · rw [peak_rightP le_rfl hi]; simp [hi.le,not_lt.mpr hi.le]
    interval_cases i <;> simp [mem_peaksP,peakP] at *
    omega
  · intro e
    ext i
    by_cases hi : 2 ≤ i
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hk : 1 ≤ k := by omega
      have hh := Finset.ext_iff.mp e k
      rw [mem_hatP] at hh
      simp only [hk,not_lt.mpr hk,false_and,false_or,true_and] at hh
      by_cases hg : 1 < k
      · exact (peak_rightP le_rfl hg).trans hh
      have : k = 1 := by omega
      subst k
      simpa [e2] using (hh.symm.trans (by simp [mem_peaksP,peakP] : (1 ∈ peaksP n w) ↔ False)).symm
    · exact iff_of_false (fun h => hi (mem_peaksP.mp h).1) (fun h => hi (g.1 _ h))

def farP (T S : Finset ℕ) (j : ℕ) : Prop :=
  (∀ i, i+1 < j → (i ∈ T ↔ i ∈ S)) ∧
  (∀ i, j < i → (i ∈ T ↔ i+1 ∈ S))

lemma ins_peakP {n j : ℕ} {w : ℕ → ℕ} (hw : wordP n w)
    {S : Finset ℕ} (g : goodP S) (hj : 2 ≤ j) (hjn : j ≤ n) :
    peaksP (n+1) (insP n j w) = S ↔ j ∈ S ∧ farP (peaksP n w) S j := by
  have hm := (peak_middleP hw (j := j)).mpr ⟨hj,hjn⟩
  constructor
  · intro e
    rw [← e]
    exact ⟨hm,fun _ hi => (peak_leftP (by omega) hi).symm,
      fun _ hi => (peak_rightP (by omega) hi).symm⟩
  · rintro ⟨hs,l,r⟩
    have gh := peaks_goodP (n+1) (insP n j w)
    ext i
    by_cases hi : i+1 < j
    · exact (peak_leftP (by omega) hi).trans (l i hi)
    by_cases hi' : i = j
    · subst i; exact iff_of_true hm hs
    by_cases he : i+1 = j
    · subst j
      exact iff_of_false (fun h => gh.2 i h hm) (fun h => g.2 i h hs)
    by_cases hf : i = j+1
    · subst i
      exact iff_of_false (gh.2 _ hm) (g.2 _ hs)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact (peak_rightP (by omega) (show j < k by omega)).trans (r _ (by omega))

lemma far_casesP {S T : Finset ℕ} {j : ℕ} (g : goodP S) (gt : goodP T) (hj : j ∈ S) :
    farP T S j ↔ T = shiftP S j ∨ T = shiftP S (j+1) ∨ T = hatP S j := by
  obtain ⟨a,b⟩ := shifts_hatP hj
  rw [a,b]
  have hj2 := g.1 j hj
  have he : j-1+1 = j := by omega
  have eh : farP (hatP S j) S j := by
    refine ⟨fun i hi => ?_,fun i hi => ?_⟩
    · rw [mem_hatP]; simp [show i < j by omega,show ¬ j ≤ i by omega]
    · rw [mem_hatP]; simp [hi.le,not_lt.mpr hi.le]
  constructor
  · intro f
    have eq : T = (if j-1 ∈ T then insert (j-1) (hatP S j) else
        if j ∈ T then insert j (hatP S j) else hatP S j) := by
      obtain ⟨l,r⟩ := hat_gapP g hj
      ext i
      by_cases hi : i = j-1
      · subst i
        have ne : j-1 ≠ j := by omega
        split_ifs <;> simp_all only [mem_insert,or_false,or_self,eq_self]
      by_cases hi' : i = j
      · subst i
        have c : j-1 ∈ T → j ∉ T := fun h h' => gt.2 _ h (he.symm ▸ h')
        have ne : j ≠ j-1 := by omega
        split_ifs <;> simp_all only [mem_insert,or_false,or_self,eq_self]
      have eq : i ∈ T ↔ i ∈ hatP S j := by
        rcases (by omega : i+1 < j ∨ j < i) with h|h
        · exact (f.1 i h).trans (eh.1 i h).symm
        · exact (f.2 i h).trans (eh.2 i h).symm
      split_ifs <;> simp [hi,hi',eq]
    split_ifs at eq <;> tauto
  · have h (k : ℕ) (hk : k = j-1 ∨ k = j) : farP (insert k (hatP S j)) S j := by
      refine ⟨fun i hi => ?_,fun i hi => ?_⟩
      · simp [show i ≠ k by omega,eh.1 i hi]
      · simp [show i ≠ k by omega,eh.2 i hi]
    rintro (rfl|rfl|rfl)
    · exact h _ (.inl rfl)
    · exact h _ (.inr rfl)
    · exact eh

lemma differP {S : Finset ℕ} {j : ℕ} (g : goodP S) (hj : j ∈ S) :
    shiftP S j ≠ shiftP S (j+1) ∧ shiftP S j ≠ hatP S j ∧ shiftP S (j+1) ≠ hatP S j := by
  obtain ⟨l,r⟩ := hat_gapP g hj
  have h2 := g.1 j hj
  rw [(shifts_hatP hj).1,(shifts_hatP hj).2]
  refine ⟨fun h => ?_,fun h => l (h ▸ mem_insert_self _ _),fun h => r (h ▸ mem_insert_self _ _)⟩
  have hh : j ∈ insert (j-1) (hatP S j) := by rw [h]; simp
  simp [r,show j ≠ j-1 by omega] at hh

lemma ins_iffP {n j : ℕ} {w : ℕ → ℕ} {S : Finset ℕ}
    (hw : wordP n w) (g : goodP S) (hj : j ∈ S) (hjn : j ≤ n) :
    peaksP (n+1) (insP n j w) = S ↔
    peaksP n w = shiftP S j ∨ peaksP n w = shiftP S (j+1) ∨ peaksP n w = hatP S j := by
  rw [ins_peakP hw g (g.1 j hj) hjn,far_casesP g (peaks_goodP n w) hj,and_iff_right hj]

lemma adm_emptyP (n : ℕ) : admP n ∅ := by
  induction n with
  | zero =>
    exact ⟨0,by simp [familyP,permsP,peaksP]⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨b,e⟩ := mem_familyP.mp hw
    exact ⟨_,mem_familyP.mpr ⟨ins_wordP b (Nat.succ_pos _) le_rfl,(tailP b).trans e⟩⟩

lemma admissibilityP {n : ℕ} {S : Finset ℕ} :
    admP n S ↔ goodP S ∧ ∀ i ∈ S, i < n := by
  refine ⟨adm_goodP, ?_⟩
  induction n generalizing S with
  | zero =>
    rintro ⟨_,b⟩
    have e : S = ∅ := eq_empty_of_forall_notMem (fun i hi => Nat.not_lt_zero _ (b i hi))
    rw [e]
    exact adm_emptyP 0
  | succ n ih =>
    rintro ⟨g,b⟩
    rcases S.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · exact adm_emptyP _
    have hjn := b j hj
    have bd : ∀ i ∈ hatP S j, i < n := by
      intro i hi
      have hi' := le_topP hi
      have lt := top_hatP g hj
      have := b _ (top_memP ⟨j,hj⟩)
      omega
    obtain ⟨w,hw⟩ := ih ⟨good_hatP g hj,bd⟩
    obtain ⟨bw,e⟩ := mem_familyP.mp hw
    exact ⟨_,mem_familyP.mpr ⟨ins_wordP bw (by have := g.1 _ hj; omega) hjn.le,
      (ins_iffP bw g hj (by omega)).mpr (.inr (.inr e))⟩⟩

lemma adm_topP {n : ℕ} {S : Finset ℕ} (h : S.Nonempty) :
    admP n S ↔ goodP S ∧ topP S < n := by
  rw [admissibilityP]
  exact and_congr_right (fun _ => ⟨fun b => b _ (top_memP h),
    fun b _ hi => (le_topP hi).trans_lt b⟩)

noncomputable def partP (q : ℕ) (S : Finset ℕ) (j : ℕ) :=
  ∑ w ∈ permsP q, if peaksP (q+1) (insP q j w) = S then 1 else 0

lemma partsP (q : ℕ) (S : Finset ℕ) :
    numP (q+1) S = ∑ j ∈ Icc 1 (q+1), partP q S j := by
  unfold numP familyP partP
  rw [permsP,filter_image,card_image_of_injOn,card_filter,sum_product]
  rintro ⟨j,w⟩ ha ⟨k,v⟩ _ h
  obtain ⟨hj,hw⟩ := mem_product.mp (mem_filter.mp ha).1
  obtain ⟨l,r⟩ := mem_Icc.mp hj
  exact Prod.ext (ins_uniqueP (mem_permsP.mp hw) l r h).1 (ins_uniqueP (mem_permsP.mp hw) l r h).2

lemma part_zeroP {q j : ℕ} {S : Finset ℕ} (h : j ∉ S) (l : 2 ≤ j) (r : j ≤ q) :
    partP q S j = 0 := by
  apply sum_eq_zero
  intro w hw
  have hm := (peak_middleP (mem_permsP.mp hw) (j := j)).mpr ⟨l,r⟩
  have hne : peaksP (q+1) (insP q j w) ≠ S := fun e => h (e ▸ hm)
  simp [hne]

lemma part_edgesP (q : ℕ) {S : Finset ℕ} (g : goodP S) :
    partP q S 1 = numP q (shiftP S 1) ∧ partP q S (q+1) = numP q S := by
  unfold partP numP familyP
  rw [card_filter,card_filter]
  constructor
  · apply sum_congr rfl
    intro w hw
    simp only [headP (mem_permsP.mp hw) g]
  · apply sum_congr rfl
    intro w hw
    rw [tailP (mem_permsP.mp hw)]

lemma part_insideP {q j : ℕ} {S : Finset ℕ} (g : goodP S) (h : j ∈ S) (r : j ≤ q) :
    partP q S j = numP q (shiftP S j) + numP q (shiftP S (j+1)) + numP q (hatP S j) := by
  unfold partP numP familyP
  rw [card_filter,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro w hw
  simp only [ins_iffP (mem_permsP.mp hw) g h r]
  obtain ⟨x,y,z⟩ := differP g h
  by_cases a : peaksP q w = shiftP S j
  · simp [a,x,y]
  by_cases b : peaksP q w = shiftP S (j+1)
  · simp [b,x.symm,z]
  simp [a,b]

lemma teleP (q : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Ico 1 (q+1), f (i+1)) + f 1 = f (q+1) + ∑ i ∈ Ico 1 (q+1), f i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_Ico_succ_top (a := 1) (b := q+1) (by omega),sum_Ico_succ_top (a := 1) (b := q+1) (by omega)]
    omega

lemma reindexP {q : ℕ} {S : Finset ℕ} (g : goodP S) (b : topP S ≤ q) :
    (∑ j ∈ S, numP q (shiftP S (j+1))) + numP q (shiftP S 1) =
      numP q S + ∑ j ∈ S, numP q (shiftP S j) := by
  let f := fun j => numP q (shiftP S j)
  have hs : S ⊆ Ico 1 (q+1) := by
    intro i hi
    have := le_topP hi
    have := g.1 _ hi
    rw [mem_Ico]
    omega
  have he : (∑ j ∈ Ico 1 (q+1) \ S, f (j+1)) = ∑ j ∈ Ico 1 (q+1) \ S, f j := by
    apply sum_congr rfl
    intro j hj
    have hn := (mem_sdiff.mp hj).2
    apply congrArg (numP q)
    apply gap_eqP
    intro i hi
    have : i ≠ j := by rintro rfl; exact hn hi
    omega
  have hh := teleP q f
  rw [← sum_sdiff hs,← sum_sdiff hs (f := f),he] at hh
  have hend : f (q+1) = numP q S := congrArg (numP q)
    (shift_eqP (fun i hi => Nat.lt_succ_of_le ((le_topP hi).trans b)))
  rw [hend] at hh
  change (∑ j ∈ S, f (j+1)) + f 1 = numP q S + ∑ j ∈ S, f j
  omega

lemma recurrenceP {q : ℕ} {S : Finset ℕ} (g : goodP S) (b : topP S ≤ q) (hq : 1 ≤ q) :
    numP (q+1) S = 2 * numP q S + 2 * (∑ i ∈ S, numP q (shiftP S i)) +
       ∑ i ∈ S, numP q (hatP S i) := by
  have hs : insert 1 (insert (q+1) S) ⊆ Icc 1 (q+1) := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · simp
    rcases mem_insert.mp hj with rfl|hj
    · simp
    have := g.1 _ hj
    have := le_topP hj
    rw [mem_Icc]
    omega
  have he : (∑ j ∈ insert 1 (insert (q+1) S), partP q S j) =
      ∑ j ∈ Icc 1 (q+1), partP q S j := by
    apply sum_subset hs
    intro j hj hn
    rw [mem_Icc] at hj
    simp only [mem_insert,not_or] at hn
    exact part_zeroP hn.2.2 (by omega) (by omega)
  have e : (∑ i ∈ S, partP q S i) =
      (∑ i ∈ S, numP q (shiftP S i)) + (∑ i ∈ S, numP q (shiftP S (i+1))) +
      ∑ i ∈ S, numP q (hatP S i) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl (fun i hi => part_insideP g hi ((le_topP hi).trans b))
  have h1 : 1 ∉ S := fun h => by have := g.1 _ h; omega
  have h2 : q+1 ∉ S := fun h => by have := le_topP h; omega
  have h3 : 1 ∉ insert (q+1) S := by simp [h1,show q ≠ 0 by omega]
  rw [partsP,← he,sum_insert h3,sum_insert h2,(part_edgesP q g).1,(part_edgesP q g).2,e]
  have := reindexP g b
  omega

lemma count_emptyP {q : ℕ} (hq : 1 ≤ q) : numP q ∅ = 2 ^ (q-1) := by
  induction q, hq using Nat.le_induction with
  | base =>
    have e : permsP 1 = {insP 0 1 0} := by
      simp [permsP]
    have a : peaksP 1 (insP 0 1 0) = ∅ := by decide +kernel
    rw [numP,familyP,e,card_filter,sum_singleton]; simp [a]
  | succ q hq ih =>
    have b : topP ∅ ≤ q := by simp [topP]
    rw [recurrenceP (by simp [goodP]) b hq,ih]
    simp only [sum_empty, mul_zero, add_zero, Nat.add_sub_cancel]
    conv => rhs; rw [show q = q-1+1 by omega,pow_succ]
    exact mul_comm _ _

lemma count_zeroP {q : ℕ} {S : Finset ℕ} (h : ¬ admP q S) : numP q S = 0 := by
  exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)

lemma zero_at_topP {S : Finset ℕ} (h : S.Nonempty) : numP (topP S) S = 0 :=
  count_zeroP (by simp [adm_topP h])

open Polynomial

noncomputable def deltaP (f : ℚ[X]) : ℚ[X] := f.comp (X+1) - f

noncomputable def diffP (j : ℕ) (f : ℚ[X]) : ℚ[X] := deltaP^[j] f

lemma delta_evalP (f : ℚ[X]) (x : ℚ) :
    (deltaP f).eval x = f.eval (x+1) - f.eval x := by simp [deltaP,eval_comp]

lemma diff_nextP (j : ℕ) (f : ℚ[X]) : diffP (j+1) f = diffP j (deltaP f) :=
  Function.iterate_succ_apply _ _ _

lemma diff_upP (j : ℕ) (f : ℚ[X]) : diffP (j+1) f = deltaP (diffP j f) :=
  Function.iterate_succ_apply' _ _ _

lemma diff_zeroP (j : ℕ) : diffP j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [diff_upP,ih]; simp [deltaP]

lemma diff_evalP (f : ℚ[X]) (j : ℕ) :
    (fun x => (diffP j f).eval x) = (fwdDiff 1)^[j] (fun x => f.eval x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [diff_upP,Function.iterate_succ_apply',← ih]
    funext x
    exact delta_evalP _ _

lemma diff_vanishP {f : ℚ[X]} {j : ℕ} (h : f.natDegree < j) : diffP j f = 0 := by
  apply Polynomial.funext
  intro x
  simpa only [eval_zero,Pi.zero_apply] using congrFun
    ((diff_evalP f j).trans (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt h)) x

lemma delta_sumP {α : Type} (A : Finset α) (f : α → ℚ[X]) :
    deltaP (∑ i ∈ A, f i) = ∑ i ∈ A, deltaP (f i) := by
  apply Polynomial.funext
  intro x
  simp only [delta_evalP,eval_finsetSum,sum_sub_distrib]

lemma diff_sumP {α : Type} (A : Finset α) (f : α → ℚ[X]) (j : ℕ) :
    diffP j (∑ i ∈ A, f i) = ∑ i ∈ A, diffP j (f i) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [diff_upP,ih,delta_sumP]

lemma diff_addP (j : ℕ) (f g : ℚ[X]) :
    diffP j (f+g) = diffP j f + diffP j g := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [diff_upP,ih,diff_upP,diff_upP]
    apply Polynomial.funext
    intro x
    simp only [delta_evalP,eval_add]
    ring

noncomputable def binP (c : ℚ) (j : ℕ) : ℚ[X] :=
  (descPochhammer ℚ j).comp (X-C c) * C (j.factorial : ℚ)⁻¹

lemma ext_tailP {f g : ℚ[X]} (c : ℚ) (m : ℕ)
    (h : ∀ t : ℕ, m ≤ t → f.eval (c+t) = g.eval (c+t)) : f = g := by
  have hi : Function.Injective (fun t : ℕ => c + (↑(m+t) : ℚ)) := by
    intro u v e
    exact Nat.add_left_cancel (Nat.cast_injective (add_left_cancel e) : m+u = m+v)
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨t,rfl⟩
  exact h _ (by omega)

lemma bin_evalP (c : ℚ) (j n : ℕ) : (binP c j).eval (c+n) = ↑(n.choose j) := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [binP,eval_comp,div_eq_mul_inv]

lemma bin_stepP (c : ℚ) (j : ℕ) : deltaP (binP c (j+1)) = binP c j := by
  apply ext_tailP c 0
  intro n _
  rw [delta_evalP,add_assoc,← Nat.cast_succ,bin_evalP,bin_evalP,bin_evalP,Nat.choose_succ_succ']
  push_cast
  ring

lemma newtonP (f : ℚ[X]) (c : ℚ) (d : ℕ) (h : f.natDegree ≤ d) :
    f = ∑ j ∈ range (d+1), C ((diffP j f).eval c) * binP c j := by
  apply ext_tailP c d
  intro n hn
  have e := shift_eq_sum_fwdDiff_iter (1 : ℚ) (fun x => f.eval x) n c
  simp only [nsmul_eq_mul,mul_one] at e
  rw [e,eval_finsetSum]
  symm
  calc
    _ = ∑ j ∈ range (d+1), ↑(n.choose j) * (fwdDiff 1)^[j] (fun x => f.eval x) c := by
      refine sum_congr rfl (fun j _ => ?_)
      rw [eval_mul,eval_C,bin_evalP,← diff_evalP,mul_comm]
    _ = _ := by
      apply sum_subset (range_mono (Nat.succ_le_succ hn))
      intro j _ hj
      simp only [mem_range] at hj
      simp only [← diff_evalP,diff_vanishP (by omega : f.natDegree < j),eval_zero,mul_zero]

lemma delta_C_mulP (a : ℚ) (f : ℚ[X]) : deltaP (C a * f) = C a * deltaP f := by
  simp only [deltaP,mul_comp,C_comp,mul_sub]

lemma primitiveP (f : ℚ[X]) (c : ℚ) : ∃ g : ℚ[X], deltaP g = f ∧ g.eval c = 0 := by
  refine ⟨∑ j ∈ range (f.natDegree+1), C ((diffP j f).eval c) * binP c (j+1),?_,?_⟩
  · rw [delta_sumP]
    simp only [delta_C_mulP,bin_stepP]
    exact (newtonP f c _ le_rfl).symm
  · rw [eval_finsetSum]
    apply sum_eq_zero
    intro j _
    have hz := bin_evalP c (j+1) 0
    simp only [Nat.cast_zero,add_zero,Nat.choose_zero_succ] at hz
    rw [eval_mul,hz,mul_zero]

def fitsP (S : Finset ℕ) (f : ℚ[X]) : Prop :=
  ∀ n : ℕ, 1 ≤ n → topP S ≤ n → (numP n S : ℚ) = 2^(n-S.card-1) * f.eval ↑n

lemma onlyP {S : Finset ℕ} {f g : ℚ[X]} (hf : fitsP S f) (hg : fitsP S g) : f = g := by
  apply ext_tailP 0 (topP S+1)
  intro n hn
  rw [zero_add]
  exact mul_left_cancel₀ (by positivity : (2:ℚ)^(n-S.card-1) ≠ 0)
    ((hf n (by omega) (by omega)).symm.trans (hg n (by omega) (by omega)))

lemma fits_emptyP : fitsP ∅ 1 := by
  intro n hn _
  simp [count_emptyP hn]

lemma fits_badP {S : Finset ℕ} (h : ¬ goodP S) : fitsP S 0 := by
  intro n _ _
  rw [count_zeroP (fun a => h (adm_goodP a).1)]
  simp

noncomputable def rhsP (F : Finset ℕ → ℚ[X]) (S : Finset ℕ) : ℚ[X] :=
  (∑ i ∈ S, F (shiftP S i)) + ∑ i ∈ S, F (hatP S i)

lemma scaledP {S : Finset ℕ} (g : goodP S) (h : S.Nonempty)
    (F : Finset ℕ → ℚ[X]) (fit : ∀ T, topP T < topP S → fitsP T (F T))
    (q : ℕ) (b : topP S ≤ q) :
    (numP (q+1) S : ℚ) = 2 * (numP q S : ℚ) + 2^(q-S.card) * (rhsP F S).eval (q : ℚ) := by
  have hc := top_cardP g h
  have hn := g.1 _ (top_memP h)
  have hq : 1 ≤ q := by omega
  have f1 : 2 * (∑ i ∈ S, (numP q (shiftP S i) : ℚ)) =
      2^(q-S.card) * (∑ i ∈ S, (F (shiftP S i)).eval (q : ℚ)) := by
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro i hi
    have hu : topP (shiftP S i) < topP S := by rw [top_shP g hi]; omega
    rw [fit _ hu q hq (by omega),(card_shP g hi).1,← mul_assoc]
    congr 1
    conv => rhs; rw [show q-S.card = q-S.card-1+1 by omega,pow_succ]
    exact mul_comm _ _
  have f2 : (∑ i ∈ S, (numP q (hatP S i) : ℚ)) =
      2^(q-S.card) * (∑ i ∈ S, (F (hatP S i)).eval (q : ℚ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have hu := top_hatP g hi
    have hp := card_pos.mpr h
    rw [fit _ hu q hq (by omega),(card_shP g hi).2,
      show q-(S.card-1)-1 = q-S.card by omega]
  rw [recurrenceP g b hq,rhsP,eval_add,eval_finsetSum,eval_finsetSum]
  push_cast
  rw [f1,f2,mul_add,add_assoc]

lemma next_factorP {q s : ℕ} (h : s < q) :
    (2 : ℚ) ^ (q+1-s-1) = 2^(q-s) ∧ 2 * (2 : ℚ)^(q-s-1) = 2^(q-s) := by
  constructor
  · rw [show q+1-s-1 = q-s by omega]
  · conv => rhs; rw [show q-s = q-s-1+1 by omega,pow_succ]
    exact mul_comm _ _

lemma from_deltaP {S : Finset ℕ} (g : goodP S) (h : S.Nonempty)
    (F : Finset ℕ → ℚ[X]) (fit : ∀ T, topP T < topP S → fitsP T (F T))
    (f : ℚ[X]) (e : deltaP f = rhsP F S) (z : f.eval (topP S : ℚ) = 0) : fitsP S f := by
  intro q _ b
  clear ‹1 ≤ q›
  induction q, b using Nat.le_induction with
  | base => rw [zero_at_topP h,z,Nat.cast_zero,mul_zero]
  | succ q b ih =>
    obtain ⟨e1,e2⟩ := next_factorP ((top_cardP g h).trans_le b)
    rw [scaledP g h F fit q b,ih,← e,delta_evalP,Nat.cast_succ,e1,← mul_assoc,e2]
    ring

lemma exists_fitP (S : Finset ℕ) : ∃ f, fitsP S f := by
  induction S using (measure topP).wf.induction with
  | h S ih =>
    by_cases g : goodP S
    · rcases S.eq_empty_or_nonempty with rfl|h
      · exact ⟨1,fits_emptyP⟩
      have hS : ∀ T, ∃ f, topP T < topP S → fitsP T f := by
        intro T
        by_cases ht : topP T < topP S
        · obtain ⟨f,hf⟩ := ih T ht; exact ⟨f,fun _ => hf⟩
        · exact ⟨0,fun h' => (ht h').elim⟩
      choose F fit using hS
      obtain ⟨f,hf,hz⟩ := primitiveP (rhsP F S) (topP S)
      exact ⟨f,from_deltaP g h F fit f hf hz⟩
    · exact ⟨0,fits_badP g⟩

noncomputable def polyP (S : Finset ℕ) : ℚ[X] := (exists_fitP S).choose

lemma formulaP (S : Finset ℕ) : fitsP S (polyP S) := (exists_fitP S).choose_spec

lemma empty_polyP : polyP ∅ = 1 := onlyP (formulaP ∅) fits_emptyP

lemma bad_polyP {S : Finset ℕ} (h : ¬ goodP S) : polyP S = 0 :=
  onlyP (formulaP S) (fits_badP h)

lemma poly_atP {S : Finset ℕ} (h : S.Nonempty) : (polyP S).eval (topP S : ℚ) = 0 := by
  by_cases g : goodP S
  · have hn := g.1 _ (top_memP h)
    have e := formulaP S _ (by omega : 1 ≤ topP S) le_rfl
    rw [zero_at_topP h,Nat.cast_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (by positivity)
  · simp [bad_polyP g]

lemma delta_onP {S : Finset ℕ} (g : goodP S) (h : S.Nonempty)
    {q : ℕ} (b : topP S ≤ q) :
    2^(q-S.card : ℕ) * (polyP S).eval (↑q+1 : ℚ) - 2^(q-S.card : ℕ) * (polyP S).eval (q : ℚ) =
      2^(q-S.card : ℕ) * (rhsP polyP S).eval (q : ℚ) := by
  have hq := (g.1 _ (top_memP h)).trans b
  have e := scaledP g h polyP (fun T _ => formulaP T) q b
  obtain ⟨e1,e2⟩ := next_factorP ((top_cardP g h).trans_le b)
  rw [formulaP S (q+1) (by omega) (by omega),formulaP S q (by omega) b,Nat.cast_succ,e1,
    ← mul_assoc,e2] at e
  exact sub_eq_iff_eq_add.mpr (e.trans (add_comm _ _))

lemma delta_polyP {S : Finset ℕ} (g : goodP S) : deltaP (polyP S) = rhsP polyP S := by
  rcases S.eq_empty_or_nonempty with rfl|h
  · simp [empty_polyP,deltaP,rhsP]
  apply ext_tailP 0 (topP S)
  intro q b
  rw [zero_add,delta_evalP]
  apply mul_left_cancel₀ (by positivity : (2 : ℚ)^(q-S.card) ≠ 0)
  rw [mul_sub]
  exact delta_onP g h b

lemma jumpP {S : Finset ℕ} (g : goodP S) (j : ℕ) :
    diffP (j+1) (polyP S) =
    (∑ i ∈ S, diffP j (polyP (shiftP S i))) + ∑ i ∈ S, diffP j (polyP (hatP S i)) := by
  rw [diff_nextP,delta_polyP g,rhsP,diff_addP,diff_sumP,diff_sumP]

noncomputable def backP (S : Finset ℕ) (j : ℕ) (x : ℚ) :=
  (diffP j (polyP S)).eval (x-j)

lemma back0P (S : Finset ℕ) (x : ℚ) : backP S 0 x = (polyP S).eval x := by
  simp [backP,diffP]

lemma back_nextP (S : Finset ℕ) (j : ℕ) (x : ℚ) :
    backP S (j+1) (x+1) = backP S j (x+1) - backP S j x := by
  simp only [backP,diff_upP,delta_evalP,Nat.cast_succ]
  rw [show x+1-(↑j+1) = x-j by ring,show x-j+1 = x+1-j by ring]

lemma back_jumpP {S : Finset ℕ} (g : goodP S) (j : ℕ) (x : ℚ) :
    backP S (j+1) (x+1) =
      (∑ i ∈ S, backP (shiftP S i) j x) + (∑ i ∈ S, backP (hatP S i) j x) := by
  simp only [backP,jumpP g,eval_add,eval_finsetSum,Nat.cast_succ,
    show x+1-(↑j+1) = x-j by ring]

lemma back_badP {S : Finset ℕ} (g : ¬ goodP S) (j : ℕ) (x : ℚ) :
    backP S j x = 0 := by simp only [backP,bad_polyP g,diff_zeroP,eval_zero]

lemma vanishP (S : Finset ℕ) {j : ℕ} (hj : 1 ≤ j) (hb : topP S ≤ j) :
    diffP j (polyP S) = 0 := by
  induction j generalizing S with
  | zero => omega
  | succ j ih =>
    by_cases g : goodP S
    · rw [jumpP g]
      rcases S.eq_empty_or_nonempty with rfl|h
      · simp
      have hm := g.1 _ (top_memP h)
      refine (congrArg₂ (· + ·) (sum_eq_zero ?_) (sum_eq_zero ?_)).trans (zero_add _)
      · intro i hi
        apply ih _ (by omega)
        rw [top_shP g hi]
        omega
      · intro i hi
        have := top_hatP g hi
        exact ih _ (by omega) (by omega)
    · rw [bad_polyP g,diff_zeroP]

lemma back_vanishP (S : Finset ℕ) {j : ℕ} (hj : 1 ≤ j) (hb : topP S ≤ j) (x : ℚ) :
    backP S j x = 0 := by rw [backP,vanishP S hj hb,eval_zero]

lemma flip_evalP (f : ℚ[X]) (c : ℚ) (i : ℕ) (x : ℚ) :
    (diffP i (f.comp (C c-X))).eval x =
      (-1:ℚ)^i * (diffP i f).eval (c-x-i) := by
  induction i generalizing x with
  | zero => simp [diffP,eval_comp]
  | succ i ih =>
    rw [diff_upP,delta_evalP,ih,ih,diff_upP,delta_evalP,Nat.cast_succ,pow_succ]
    rw [show c-x-(↑i+1)+1 = c-x-i by ring,show c-(x+1)-i = c-x-(↑i+1) by ring]
    ring

noncomputable def reflP (T : Finset ℕ) (m j : ℕ) (x : ℚ) :=
  backP T 0 x - backP T j x - backP T (m-j) x

lemma refl_zeroP {T : Finset ℕ} {m : ℕ} (hm : 1 ≤ m) (ht : topP T < m) :
    reflP T m 0 ↑m = 0 := by
  rw [reflP,Nat.sub_zero,back_vanishP T hm ht.le,sub_self,sub_zero]

lemma refl_symP (T : Finset ℕ) {m j : ℕ} (hj : j ≤ m) (x : ℚ) :
    reflP T m j x = reflP T m (m-j) x := by
  rw [reflP,reflP,Nat.sub_sub_self hj]
  ring

lemma refl_stepP (T : Finset ℕ) {m j : ℕ} (hj : j ≤ m) (x : ℚ) :
    reflP T (m+1) (j+1) (x+1) =
    reflP T (m+1) j (x+1) + backP T j x - backP T (m-j) x := by
  simp only [reflP,Nat.add_sub_add_right,show m+1-j = m-j+1 by omega,
    back_nextP T (m-j) x,back_nextP T j x]
  ring

lemma refl_jumpP {T : Finset ℕ} (g : goodP T) (m j : ℕ) (x : ℚ) :
    reflP T m j (x+1) =
    reflP T m j x + (∑ i ∈ T, reflP (shiftP T i) m j x) +
        (∑ i ∈ T, reflP (hatP T i) m j x) := by
  have e (r : ℕ) := (back_nextP T r x).symm.trans (back_jumpP g r x)
  simp only [reflP,sum_sub_distrib]
  linear_combination e 0 - e j - e (m-j)

lemma subgoodP {S T : Finset ℕ} (g : goodP S) (h : T ⊆ S) : goodP T :=
  ⟨fun _ hi => g.1 _ (h hi),fun _ hi e => g.2 _ (h hi) (h e)⟩

lemma sepP {T : Finset ℕ} {m : ℕ} (g : goodP (insert (m+1) T)) (ht : topP T < m+1) :
    topP T < m := by
  have hm := g.1 (m+1) (mem_insert_self _ _)
  rcases T.eq_empty_or_nonempty with rfl|h
  · rw [show topP ∅ = 0 by simp [topP]]; omega
  by_contra! he
  have hn : m ∈ T := by rw [← show topP T = m by omega]; exact top_memP h
  exact g.2 m (mem_insert_of_mem hn) (mem_insert_self _ _)

lemma good_insertP {T : Finset ℕ} {m : ℕ} (g : goodP T) (ht : topP T < m) :
    goodP (insert (m+1) T) := by
  constructor
  · intro i hi
    rcases mem_insert.mp hi with rfl|h
    · omega
    exact g.1 _ h
  · intro i hi h
    rcases mem_insert.mp hi with hi|hi <;> rcases mem_insert.mp h with h|h
    · omega
    · have := le_topP h; omega
    · have := le_topP hi; omega
    · exact g.2 _ hi h

lemma reflect_boundaryP {T : Finset ℕ} {m : ℕ} (h : topP T ≤ m)
    (symm : ∀ j ≤ m, backP T j ↑m = backP T (m-j) ↑m) :
    ∀ j ≤ m+1, reflP T (m+1) j ↑(m+1) = 0 := by
  intro j hj
  induction j with
  | zero => exact refl_zeroP (by omega) (by omega)
  | succ j ih =>
    rw [Nat.cast_succ,refl_stepP T (by omega : j ≤ m),symm j (by omega),add_sub_cancel_right]
    rw [← Nat.cast_succ]
    exact ih (by omega)

lemma shift_insertP {T : Finset ℕ} {i m : ℕ} (hi : i ≤ m+1) :
    shiftP (insert (m+1) T) i = insert m (shiftP T i) := by
  unfold shiftP; rw [image_insert]; simp [lowerP,hi]

lemma hat_insertP {T : Finset ℕ} {i m : ℕ} (hi : i < m+1) :
    hatP (insert (m+1) T) i = insert m (hatP T i) := by
  rw [hatP,erase_insert_of_ne hi.ne',shift_insertP hi.le]; rfl

lemma reflect_insideP {T : Finset ℕ} {m : ℕ} (ht : topP T < m)
    (g : goodP T) (ih : ∀ U : Finset ℕ, topP U < m → ∀ j ≤ m,
      backP (insert m U) j ↑m = reflP U m j ↑m) :
    ∀ j ≤ m+1, backP (insert (m+1) T) j ↑(m+1) = reflP T (m+1) j ↑(m+1) := by
  have hn : m+1 ∉ T := fun h => by have := le_topP h; omega
  have hs : topP (insert (m+1) T) = m+1 := by
    have e : T.sup id ≤ m+1 := by change topP T ≤ _; omega
    simp [topP,sup_insert,sup_eq_left.mpr e]
  have hm (i : ℕ) (hi : i ∈ T) : i < m+1 := by have := le_topP hi; omega
  have a : shiftP (insert (m+1) T) (m+1) = insert m T := by
    rw [shift_insertP le_rfl,shift_eqP hm]
  have b : hatP (insert (m+1) T) (m+1) = T := by
    rw [hatP,erase_insert hn,shift_eqP hm]
  intro j hj
  cases j with
  | zero =>
    rw [back0P,refl_zeroP (by omega) (by omega)]
    have := poly_atP (insert_nonempty (m+1) T)
    rwa [hs] at this
  | succ j =>
    have j' : j ≤ m := by omega
    have e1 : (∑ i ∈ T, backP (shiftP (insert (m+1) T) i) j ↑m) =
        ∑ i ∈ T, reflP (shiftP T i) m j ↑m := by
      apply sum_congr rfl
      intro i hi
      rw [shift_insertP (hm i hi).le,ih _ (by rw [top_shP g hi]; omega) j j']
    have e2 : (∑ i ∈ T, backP (hatP (insert (m+1) T) i) j ↑m) =
        ∑ i ∈ T, reflP (hatP T i) m j ↑m := by
      apply sum_congr rfl
      intro i hi
      rw [hat_insertP (hm i hi),ih _ ((top_hatP g hi).trans ht) j j']
    rw [Nat.cast_succ,back_jumpP (good_insertP g ht),sum_insert hn,sum_insert hn,
      a,b,ih T ht j j',e1,e2]
    have e := refl_jumpP g m j (m : ℚ)
    rw [show reflP T (m+1) (j+1) (↑m+1) = reflP T m j (↑m+1) + backP T j ↑m by
      simp only [reflP,Nat.add_sub_add_right,back_nextP T j (m:ℚ)]; ring,e]
    ring

lemma reflectedP (m : ℕ) (T : Finset ℕ) (ht : topP T < m) :
    ∀ j ≤ m, backP (insert m T) j ↑m = reflP T m j ↑m := by
  induction m generalizing T with
  | zero => omega
  | succ m ih =>
    by_cases g : goodP T
    · by_cases h : topP T < m
      · exact reflect_insideP h g ih
      have he : topP T = m := by omega
      have gb : ¬goodP (insert (m+1) T) := fun a => h (sepP a ht)
      have sym : ∀ j ≤ m, backP T j ↑m = backP T (m-j) ↑m := by
        intro j hj
        by_cases hm : m = 0
        · have : j = 0 := by omega
          rw [this,hm]
        have hmem : m ∈ T := by
          rw [← he]
          apply top_memP
          by_contra! hz
          rw [hz,show topP ∅ = 0 by simp [topP]] at he; omega
        have lt : topP (T.erase m) < m := by
          rcases (T.erase m).eq_empty_or_nonempty with hz|hu
          · rw [hz,show topP ∅ = 0 by simp [topP]]; omega
          obtain ⟨hne,hin⟩ := mem_erase.mp (top_memP hu)
          have := le_topP hin; omega
        have e := ih (T.erase m) lt
        rw [insert_erase hmem] at e
        rw [e j hj,e _ (by omega),refl_symP _ hj]
      intro j hj
      rw [back_badP gb,reflect_boundaryP (Nat.le_of_lt_succ ht) sym j hj]
    · have gb : ¬goodP (insert (m+1) T) := fun a => g (subgoodP a (subset_insert _ _))
      intro j _
      simp [back_badP gb,reflP,back_badP g]

lemma backwards_extP (f g : ℚ[X]) (m : ℕ)
    (h : ∀ j : ℕ, (diffP j f).eval ((m:ℚ)-j) = (diffP j g).eval ((m:ℚ)-j)) :
    f = g := by
  let l := C (m:ℚ)-X
  let d := max (f.comp l).natDegree (g.comp l).natDegree
  have e : f.comp l = g.comp l := by
    rw [newtonP (f.comp l) 0 d (le_max_left _ _),newtonP (g.comp l) 0 d (le_max_right _ _)]
    refine sum_congr rfl fun j _ => ?_
    simp only [l,flip_evalP,sub_zero,h j]
  have hl : l.comp l = X := by simp [l,sub_comp]
  simpa only [comp_assoc,hl,comp_X] using congrArg (fun f : ℚ[X] => f.comp l) e

lemma back_binP (m j : ℕ) :
    (diffP j (binP 0 m)).eval ((m:ℚ)-j) = if j ≤ m then 1 else 0 := by
  induction j generalizing m with
  | zero => simpa [diffP] using bin_evalP 0 m m
  | succ j ih =>
    cases m with
    | zero => simp [diff_nextP,binP,deltaP,diff_zeroP]
    | succ m =>
      rw [diff_nextP, bin_stepP, Nat.cast_succ,Nat.cast_succ,add_sub_add_right_eq_sub,ih]
      simp

lemma back_pairP {T : Finset ℕ} {m : ℕ} (ht : topP T < m) (j : ℕ) (hj : j ≤ m) :
    backP (insert (m+1) T) j ↑m + backP T j ↑m = backP T (m-j) ↑m := by
  have e := back_nextP (insert (m+1) T) j ↑m
  rw [← Nat.cast_succ,reflectedP _ _ (by omega) _ (by omega),
      reflectedP _ _ (by omega) _ (by omega),Nat.cast_succ,refl_stepP T hj] at e
  linarith

lemma diff_C_mulP (j : ℕ) (a : ℚ) (f : ℚ[X]) :
    diffP j (C a * f) = C a * diffP j f := by
  induction j with
  | zero => rfl
  | succ j ih => rw [diff_upP,ih,delta_C_mulP,diff_upP]

lemma bbsP {T : Finset ℕ} {m : ℕ} (ht : topP T < m) :
    polyP (insert (m+1) T) =
    C ((polyP T).eval (m:ℚ)) * binP 0 m - 2 * polyP T - polyP (insert m T) := by
  have h : polyP (insert (m+1) T) + polyP (insert m T) + (polyP T + polyP T) =
      C ((polyP T).eval (m:ℚ)) * binP 0 m := by
    apply backwards_extP _ _ m
    intro j
    simp only [diff_addP,eval_add,diff_C_mulP,eval_mul,eval_C,back_binP]
    change backP (insert (m+1) T) j ↑m + backP (insert m T) j ↑m +
      (backP T j ↑m + backP T j ↑m) = _ * _
    by_cases hj : j ≤ m
    · rw [ite_eq_left hj,reflectedP _ _ ht j hj,reflP,← back0P T ↑m]
      linarith [back_pairP ht j hj]
    · have b (k : ℕ) (hk : k ≤ m+1) : topP (insert k T) ≤ j := by
        rw [topP,sup_insert]; change k ⊔ topP T ≤ j
        exact sup_le (by omega) (by omega)
      rw [ite_eq_right hj,back_vanishP _ (by omega) (b _ le_rfl),
        back_vanishP _ (by omega) (b _ (by omega)),back_vanishP _ (by omega) (by omega)]
      ring
  rw [← h]
  ring

-- In the alternating recurrence a whole summand is formed from
-- the smaller polynomial and its value at the next integer.
noncomputable def termP (T : Finset ℕ) (k : ℕ) : ℚ[X] :=
  C ((polyP T).eval (k:ℚ)) * binP 0 k - 2 * polyP T

lemma boundaryP (T : Finset ℕ) : polyP (insert (topP T + 1) T) = 0 := by
  apply bad_polyP
  intro h
  exact (lt_irrefl _ (sepP h (Nat.lt_succ_self _)))

lemma alt_expansionP (T : Finset ℕ) (d : ℕ) :
    polyP (insert (topP T + d + 1) T) =
    ∑ j ∈ range d, (-1 : ℚ[X])^j * termP T (topP T + d - j) := by
  induction d with
  | zero => simpa using boundaryP T
  | succ d ih =>
    rw [bbsP (show topP T < topP T + d.succ by omega), sum_range_succ']
    change termP T (topP T + d.succ) - polyP (insert (topP T + d + 1) T) = _
    rw [ih]
    simp only [pow_zero,one_mul,Nat.sub_zero]
    have h : (∑ j ∈ range d, (-1 : ℚ[X])^(j+1) * termP T (topP T + d.succ - (j+1))) =
        -(∑ j ∈ range d, (-1 : ℚ[X])^j * termP T (topP T + d - j)) := by
      rw [← Finset.sum_neg_distrib]
      apply sum_congr rfl
      intro j _
      rw [show topP T + d.succ - (j+1) = topP T + d - j by omega,pow_succ]
      ring
    rw [h]
    ring

-- [REPAIR] The abstract describes an alternating recurrence but
-- does not display it. This is an explicit derivation of such a
-- recurrence from the permutation counts, not a quotation of an
-- unstated equation. The recursive argument T has one fewer peak.
-- The empty set gives 1 and inadmissible peak sets give 0.
def claim_1 : Prop :=
  polyP ∅ = 1 ∧ (∀ S, ¬ goodP S → polyP S = 0) ∧
  ∀ (n : ℕ) (S : Finset ℕ), admP n S → S.Nonempty →
    let m := topP S
    let T := S.erase m
    T.card + 1 = S.card ∧ 0 < m - 1 - topP T ∧
      polyP S = ∑ j ∈ range (m - 1 - topP T), (-1 : ℚ[X])^j * termP T (m - 1 - j)

theorem prove_claim_1 : claim_1 := by
  refine ⟨empty_polyP,fun _ => bad_polyP,?_⟩
  intro n S a h m T
  have g := (adm_goodP a).1
  have hm : 2 ≤ m := g.1 _ (top_memP h)
  have ht : topP T < m := by
    rcases T.eq_empty_or_nonempty with hz|hu
    · rw [hz]; simp [topP]; omega
    obtain ⟨hne,hin⟩ := mem_erase.mp (top_memP hu)
    exact lt_of_le_of_ne (le_topP hin) hne
  have e : insert m T = S := insert_erase (top_memP h)
  have e' : insert (m - 1 + 1) T = S := by rwa [show m-1+1=m by omega]
  have hl : topP T < m-1 := sepP (by rw [e']; exact g) (by omega)
  refine ⟨card_erase_add_one (top_memP h),by omega,?_⟩
  have z := alt_expansionP T (m - 1 - topP T)
  rw [show topP T + (m - 1 - topP T) = m - 1 by omega,e'] at z
  exact z

end Audit.A9843
