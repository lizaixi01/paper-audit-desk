import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4123

open Finset
open scoped symmDiff

def initialN (n : ℕ) : Finset ℕ := Icc 1 n

def layer (U : Finset ℕ) (r : ℕ) := powersetCard r U

def uniformFam (n r : ℕ) (F : Finset (Finset ℕ)) : Prop := F ⊆ layer (initialN n) r

def meetsFam (F : Finset (Finset ℕ)) : Prop :=
  ∀ ⦃A⦄, A ∈ F → ∀ ⦃B⦄, B ∈ F → ¬ Disjoint A B

def fullStar (n r x : ℕ) := (layer (initialN n) r).filter fun A => x ∈ A

def hasCenter (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∃ x ∈ initialN n, ∀ A ∈ F, x ∈ A

def moveS (i j : ℕ) (A : Finset ℕ) := UV.compress {j} {i} A

def moveF (i j : ℕ) (F : Finset (Finset ℕ)) :=
  UV.compression ({j} : Finset ℕ) {i} F

def shiftedFrom (b n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ ⦃i j : ℕ⦄, b ≤ j → j < i → i ≤ n → moveF i j F = F

def shiftedF (n : ℕ) (F : Finset (Finset ℕ)) := shiftedFrom 1 n F

theorem in_initial {n x : ℕ} : x ∈ initialN n ↔ 1 ≤ x ∧ x ≤ n := mem_Icc

theorem initial_card (n : ℕ) : (initialN n).card = n := by simp [initialN,Nat.card_Icc]

theorem initial_mono {m n : ℕ} (h : m ≤ n) : initialN m ⊆ initialN n :=
  fun _ hu => in_initial.mpr ⟨(in_initial.mp hu).1,(in_initial.mp hu).2.trans h⟩

theorem in_layer {U A : Finset ℕ} {r : ℕ} :
    A ∈ layer U r ↔ A ⊆ U ∧ A.card = r := mem_powersetCard

theorem in_star {n r x : ℕ} {A : Finset ℕ} :
    A ∈ fullStar n r x ↔ A ∈ layer (initialN n) r ∧ x ∈ A := mem_filter

theorem move_formula (i j : ℕ) (A : Finset ℕ) :
    moveS i j A = if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A := by
  rw [moveS,UV.compress]
  simp only [disjoint_singleton_left,singleton_subset_iff,and_comm (a := j ∉ A)]
  split
  · rename_i h
    have hne : j ≠ i := by rintro rfl; exact h.2 h.1
    rw [union_singleton, sdiff_singleton_eq_erase,erase_insert_of_ne hne]
  rfl

theorem move_card (i j : ℕ) (A : Finset ℕ) : (moveS i j A).card = A.card :=
  UV.card_compress (by simp) A

theorem moveF_card (i j : ℕ) (F : Finset (Finset ℕ)) : (moveF i j F).card = F.card :=
  UV.card_compression _ _ _

theorem in_move {i j : ℕ} {A : Finset ℕ} {F : Finset (Finset ℕ)} :
    A ∈ moveF i j F ↔ (A ∈ F ∧ moveS i j A ∈ F) ∨
    (A ∉ F ∧ ∃ B ∈ F, moveS i j B = A) := UV.mem_compression

theorem moved_in {F : Finset (Finset ℕ)} {A : Finset ℕ} (h : A ∈ F) (i j : ℕ) :
    moveS i j A ∈ moveF i j F := UV.compress_mem_compression h

theorem move_unchanged {i j : ℕ} {A : Finset ℕ} (h : ¬ (i ∈ A ∧ j ∉ A)) :
    moveS i j A = A := by rw [move_formula,ite_eq_right h]

theorem keep_move {i j : ℕ} {A : Finset ℕ} {F : Finset (Finset ℕ)}
    (ha : A ∈ F) (h : ¬ (i ∈ A ∧ j ∉ A)) : A ∈ moveF i j F :=
  in_move.mpr (.inl ⟨ha,by rwa [move_unchanged h]⟩)

theorem moved_new {i j : ℕ} {A : Finset ℕ} {F : Finset (Finset ℕ)}
    (ha : A ∈ moveF i j F) (h : A ∉ F) :
    j ∈ A ∧ i ∉ A ∧ insert i (A.erase j) ∈ F := by
  obtain ⟨_,B,hb,rfl⟩ := (in_move.mp ha).resolve_left fun he => h he.1
  rw [move_formula] at h ⊢
  split
  · rename_i hm
    have hij : i ≠ j := by rintro rfl;exact hm.2 hm.1
    simp [hij,erase_insert (notMem_mono (erase_subset _ _) hm.2),insert_erase hm.1,hb]
  rename_i hn
  rw [ite_eq_right hn] at h
  exact (h hb).elim

theorem moveF_uniform {i j n r : ℕ} {F : Finset (Finset ℕ)}
    (hj : j ∈ initialN n) (hf : uniformFam n r F) : uniformFam n r (moveF i j F) := by
  intro A ha
  rcases in_move.mp ha with h|⟨_,B,hb,rfl⟩
  · exact hf h.1
  obtain ⟨hu,hc⟩ := in_layer.mp (hf hb)
  apply in_layer.mpr
  refine ⟨?_,(move_card _ _ _).trans hc⟩
  rw [move_formula]
  split
  · exact insert_subset hj ((erase_subset _ _).trans hu)
  exact hu

theorem meet_old_new {i j : ℕ} {F : Finset (Finset ℕ)} {A B : Finset ℕ}
    (hf : meetsFam F) (ha : A ∈ moveF i j F) (ha' : A ∉ F)
    (hb : B ∈ F) (hb' : moveS i j B ∈ F) : ¬Disjoint A B := by
  intro hd
  obtain ⟨hj,hi,hc⟩ := moved_new ha ha'
  have hnj := disjoint_left.mp hd hj
  have hib : i ∈ B := by
    obtain ⟨x,hx,hxb⟩ := not_disjoint_iff.mp (hf hc hb)
    rcases mem_insert.mp hx with rfl|hx
    · exact hxb
    exact (disjoint_left.mp hd (mem_erase.mp hx).2 hxb).elim
  rw [move_formula,ite_eq_left ⟨hib,hnj⟩] at hb'
  apply hf hc hb'
  rw [disjoint_insert_left,disjoint_insert_right]
  refine ⟨?_,notMem_erase _ _,hd.mono (erase_subset _ _) (erase_subset _ _)⟩
  simp [show i ≠ j by rintro rfl; exact hnj hib]

theorem meet_move {F : Finset (Finset ℕ)} (hf : meetsFam F) (i j : ℕ) :
    meetsFam (moveF i j F) := by
  intro A ha B hb
  rcases in_move.mp ha with ha'|ha'
  · rcases in_move.mp hb with hb'|hb'
    · exact hf ha'.1 hb'.1
    exact fun hd => meet_old_new hf hb hb'.1 ha'.1 ha'.2 hd.symm
  rcases in_move.mp hb with hb'|hb'
  · exact meet_old_new hf ha ha'.1 hb'.1 hb'.2
  exact not_disjoint_iff.mpr ⟨j,(moved_new ha ha'.1).1,(moved_new hb hb'.1).1⟩

def pickMove (i j : ℕ) (F : Finset (Finset ℕ)) (A : Finset ℕ) :=
  if moveS i j A ∈ F then A else moveS i j A

theorem move_image (i j : ℕ) (F : Finset (Finset ℕ)) :
    moveF i j F = F.image (pickMove i j F) := by
  ext A
  rw [in_move,mem_image]
  constructor
  · rintro (⟨ha,hb⟩|⟨ha,B,hb,rfl⟩)
    · exact ⟨A,ha,by rw [pickMove,ite_eq_left hb]⟩
    exact ⟨B,hb,by rw [pickMove,ite_eq_right ha]⟩
  rintro ⟨B,hb,rfl⟩
  unfold pickMove
  split
  · exact Or.inl ⟨hb,by assumption⟩
  exact Or.inr ⟨by assumption,B,hb,rfl⟩

theorem pick_inj (i j : ℕ) (F : Finset (Finset ℕ)) :
    Set.InjOn (pickMove i j F) ↑F := by
  rw [← card_image_iff,← move_image,moveF_card]

theorem shifted_mem {b n : ℕ} {F : Finset (Finset ℕ)} (hf : shiftedFrom b n F)
    {A : Finset ℕ} (ha : A ∈ F) {i j : ℕ} (hb : b ≤ j) (hj : j < i)
    (hn : i ≤ n) (hi : i ∈ A) (hja : j ∉ A) : insert j (A.erase i) ∈ F := by
  have h := moved_in ha i j
  rwa [hf hb hj hn,move_formula,ite_eq_left ⟨hi,hja⟩] at h

def sumLabels (A : Finset ℕ) := ∑ i ∈ A, i

def shiftWeight (F : Finset (Finset ℕ)) := ∑ A ∈ F, sumLabels A

theorem shift_decrease {i j : ℕ} {F : Finset (Finset ℕ)} (hj : j < i)
    (hne : moveF i j F ≠ F) : shiftWeight (moveF i j F) < shiftWeight F := by
  have lt : ∀ A : Finset ℕ, pickMove i j F A ≠ A →
      sumLabels (pickMove i j F A) < sumLabels A := by
    intro A h
    unfold pickMove at h ⊢
    split
    · rename_i ht
      rw [ite_eq_left ht] at h
      exact (h rfl).elim
    rename_i ht
    rw [ite_eq_right ht,move_formula] at h
    rw [move_formula]
    split
    · rename_i hx
      have hh := sum_erase_add A (fun x => x) hx.1
      rw [sumLabels,sumLabels,sum_insert (notMem_mono (erase_subset _ _) hx.2)]
      omega
    rename_i hx
    rw [ite_eq_right hx] at h
    exact (h rfl).elim
  rw [shiftWeight,move_image,sum_image (pick_inj i j F),shiftWeight]
  apply sum_lt_sum
  · intro A _
    by_cases h : pickMove i j F A = A
    · rw [h]
    exact (lt A h).le
  by_contra! h
  apply hne
  rw [move_image]
  have hh : F.image (pickMove i j F) = F.image id := by
    apply image_congr
    intro A ha
    change pickMove i j F A = A
    by_contra he
    exact (h A ha).not_gt (lt _ he)
  rw [hh,image_id]

def moveStep (b n : ℕ) (F G : Finset (Finset ℕ)) :=
  ∃ i j : ℕ, b ≤ j ∧ j < i ∧ i ≤ n ∧ moveF i j F = G

def movePath (b n : ℕ) := Relation.ReflTransGen (moveStep b n)

theorem shift_finish (b n : ℕ) (F : Finset (Finset ℕ)) :
    ∃ G, movePath b n F G ∧ shiftedFrom b n G := by
  induction h : shiftWeight F using Nat.strong_induction_on generalizing F with
  | ind k ih =>
    by_cases hs : shiftedFrom b n F
    · exact ⟨F,.refl,hs⟩
    unfold shiftedFrom at hs
    push Not at hs
    obtain ⟨i,j,hb,hj,hn,he⟩ := hs
    obtain ⟨G,hg,hs⟩ := ih _ (h ▸ shift_decrease hj he) (moveF i j F) rfl
    exact ⟨G,.head ⟨i,j,hb,hj,hn,rfl⟩ hg,hs⟩

theorem movePath_card {b n : ℕ} {F G : Finset (Finset ℕ)} (h : movePath b n F G) :
    G.card = F.card := by
  induction h with
  | refl => rfl
  | tail h hs ih =>
    obtain ⟨i,j,_,_,_,rfl⟩ := hs
    rw [moveF_card,ih]

theorem movePath_meets {b n : ℕ} {F G : Finset (Finset ℕ)} (h : movePath b n F G)
    (hf : meetsFam F) : meetsFam G := by
  induction h with
  | refl => exact hf
  | tail h hs ih =>
    obtain ⟨i,j,_,_,_,rfl⟩ := hs
    exact meet_move ih i j

theorem movePath_uniform {b n r : ℕ} {F G : Finset (Finset ℕ)} (h : movePath b n F G)
    (hb : 1 ≤ b) (hf : uniformFam n r F) : uniformFam n r G := by
  induction h with
  | refl => exact hf
  | tail h hs ih =>
    obtain ⟨i,j,h0,h1,h2,rfl⟩ := hs
    exact moveF_uniform (in_initial.mpr ⟨hb.trans h0,h1.le.trans h2⟩) ih

theorem shift_finish_all {n r : ℕ} {F : Finset (Finset ℕ)}
    (hf : uniformFam n r F) (hi : meetsFam F) :
    ∃ G, movePath 1 n F G ∧ shiftedF n G ∧ uniformFam n r G ∧ meetsFam G ∧ G.card = F.card := by
  obtain ⟨G,h,hs⟩ := shift_finish 1 n F
  exact ⟨G,h,hs,movePath_uniform h le_rfl hf,movePath_meets h hi,movePath_card h⟩

def countAt (A : Finset ℕ) (t : ℕ) := (A ∩ initialN t).card

theorem count_mono (A : Finset ℕ) {s t : ℕ} (h : s ≤ t) :
    countAt A s ≤ countAt A t := card_le_card (inter_subset_inter_left (initial_mono h))

theorem count_bound (A : Finset ℕ) (t : ℕ) : countAt A t ≤ A.card :=
  card_le_card inter_subset_left

theorem count_replace {A : Finset ℕ} {i j t : ℕ} (hi : i ∈ A) (hj : j ∉ A)
    (hit : i ∈ initialN t) (hjt : j ∈ initialN t) :
    countAt (insert j (A.erase i)) t = countAt A t := by
  have he : insert j (A.erase i) ∩ initialN t = insert j ((A ∩ initialN t).erase i) := by
    ext x
    simp only [mem_inter,mem_insert,mem_erase]
    by_cases h : x = j
    · subst x; simp [hjt]
    simp [h,and_assoc]
  rw [countAt,countAt,he,card_insert_of_notMem]
  · exact card_erase_add_one (mem_inter.mpr ⟨hi,hit⟩)
  exact fun h => hj (mem_inter.mp (mem_erase.mp h).2).1

theorem hole_before {A B : Finset ℕ} {i : ℕ}
    (hi : 1 ≤ i) (ha : i ∈ A) (hb : i ∈ B) (hle : countAt A i + countAt B i ≤ i) :
    ∃ j : ℕ, 1 ≤ j ∧ j < i ∧ j ∉ A ∧ j ∉ B := by
  have hi' := in_initial.mpr ⟨hi,le_rfl⟩
  have h : 0 < ((A ∩ initialN i) ∩ (B ∩ initialN i)).card :=
    card_pos.mpr ⟨i, mem_inter.mpr ⟨mem_inter.mpr ⟨ha,hi'⟩,mem_inter.mpr ⟨hb,hi'⟩⟩⟩
  have hlt : ((A ∩ initialN i) ∪ (B ∩ initialN i)).card < (initialN i).card := by
    have hc := card_union_add_card_inter (A ∩ initialN i) (B ∩ initialN i)
    unfold countAt at hle
    rw [initial_card]
    omega
  obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hja : j ∉ A := fun hx => hj' (mem_union.mpr (.inl (mem_inter.mpr ⟨hx,hj⟩)))
  have hjb : j ∉ B := fun hx => hj' (mem_union.mpr (.inr (mem_inter.mpr ⟨hx,hj⟩)))
  exact ⟨j,(in_initial.mp hj).1,lt_of_le_of_ne (in_initial.mp hj).2
    (by rintro rfl;exact hja ha),hja,hjb⟩

theorem shifted_cross {n r : ℕ} {F : Finset (Finset ℕ)} (hf : uniformFam n r F)
    (hs : shiftedF n F) (hm : meetsFam F) {A B : Finset ℕ} (ha : A ∈ F) (hb : B ∈ F) :
    ∃ x ∈ A ∩ B, x < countAt A x + countAt B x := by
  induction h : (A ∩ B).card using Nat.strong_induction_on generalizing A with
  | ind k ih =>
    obtain ⟨u,hua,hub⟩ := not_disjoint_iff.mp (hm ha hb)
    have hne : (A ∩ B).Nonempty := ⟨u,mem_inter.mpr ⟨hua,hub⟩⟩
    let i := (A ∩ B).min' hne
    have hi : i ∈ A ∩ B := min'_mem _ _
    obtain ⟨hia,hib⟩ := mem_inter.mp hi
    obtain ⟨hi1,hin⟩ := in_initial.mp ((in_layer.mp (hf ha)).1 hia)
    by_cases hlt : i < countAt A i + countAt B i
    · exact ⟨i,hi,hlt⟩
    obtain ⟨j,hj1,hji,hja,hjb⟩ := hole_before hi1 hia hib (le_of_not_gt hlt)
    have hc := shifted_mem hs ha hj1 hji hin hia hja
    have he : insert j (A.erase i) ∩ B = (A ∩ B).erase i := by
      ext x
      by_cases hx : x = j
      · subst x; simp [hjb]
      simp [hx,and_assoc]
    have hk : (insert j (A.erase i) ∩ B).card < k := by
      rw [he]
      have hh := card_erase_add_one hi
      omega
    obtain ⟨x,hx,ht⟩ := ih _ hk hc rfl
    rw [he] at hx
    have hix : i ≤ x := min'_le _ _ (mem_erase.mp hx).2
    rw [count_replace hia hja (in_initial.mpr ⟨hi1,hix⟩)
      (in_initial.mpr ⟨hj1,hji.le.trans hix⟩)] at ht
    exact ⟨x,(mem_erase.mp hx).2,ht⟩

def thresholds (A : Finset ℕ) :=
  (range (A.card+1)).filter (fun k => k ≤ countAt A (2*k))

theorem threshold_iff (A : Finset ℕ) (k : ℕ) :
    k ∈ thresholds A ↔ k ≤ countAt A (2*k) := by
  rw [thresholds,mem_filter, mem_range]
  exact and_iff_right_of_imp fun h => Nat.lt_succ_of_le (h.trans (count_bound _ _))

def lastHalf (A : Finset ℕ) :=
  (thresholds A).max' ⟨0,(threshold_iff A 0).mpr (Nat.zero_le _)⟩

theorem last_ge {A : Finset ℕ} {k : ℕ} (hk : k ≤ countAt A (2*k)) : k ≤ lastHalf A :=
  le_max' _ _ ((threshold_iff A k).mpr hk)

theorem last_half (A : Finset ℕ) : countAt A (2*lastHalf A) = lastHalf A := by
  have h1 : lastHalf A ≤ countAt A (2*lastHalf A) := (threshold_iff A _).mp (max'_mem _ _)
  by_contra h
  have h2 : lastHalf A+1 ≤ countAt A (2*(lastHalf A+1)) :=
    le_trans (by omega : lastHalf A+1 ≤ countAt A (2*lastHalf A)) (count_mono A (by omega))
  exact (Nat.lt_succ_self _).not_ge (last_ge h2)

theorem last_bound (A : Finset ℕ) : lastHalf A ≤ A.card := by
  exact (last_half A) ▸ (count_bound A (2*lastHalf A))

theorem after_last {A : Finset ℕ} {t : ℕ} (ht : 2*lastHalf A < t) :
    2*countAt A t < t := by
  let k := (t+1)/2
  have hk : k ≤ countAt A (2*k) → False := fun h =>
    (show lastHalf A < k by unfold k;omega).not_ge (last_ge h)
  have hlt := Nat.lt_of_not_ge hk
  have hh := count_mono A (show t ≤ 2*k by unfold k;omega)
  unfold k at *
  omega

theorem last_positive {n r : ℕ} {F : Finset (Finset ℕ)} (hf : uniformFam n r F)
    (hs : shiftedF n F) (hm : meetsFam F) {A : Finset ℕ} (ha : A ∈ F) :
    0 < lastHalf A := by
  obtain ⟨x,hx,h⟩ := shifted_cross hf hs hm ha ha
  have hu := (in_initial.mp ((in_layer.mp (hf ha)).1 (mem_inter.mp hx).1)).1
  by_contra! h0
  have hh := after_last (A := A) (t := x) (by omega)
  omega

def flipHalf (A : Finset ℕ) := A ∆ initialN (2*lastHalf A)

def starMap (A : Finset ℕ) := if 1 ∈ A then A else flipHalf A

theorem symm_size (A B : Finset ℕ) :
    (A ∆ B).card + 2*(A ∩ B).card = A.card + B.card := by
  have hd : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  rw [Finset.symmDiff_def,card_union_of_disjoint hd]
  have h1 := card_sdiff_add_card_inter A B
  have h2 := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at h2
  omega

theorem flip_card (A : Finset ℕ) : (flipHalf A).card = A.card := by
  have h := symm_size A (initialN (2*lastHalf A))
  rw [← countAt,last_half,initial_card] at h
  unfold flipHalf
  omega

theorem flip_count (A : Finset ℕ) {t : ℕ} (ht : 2*lastHalf A ≤ t) :
    countAt (flipHalf A) t = countAt A t := by
  have he : flipHalf A ∩ initialN t = (A ∩ initialN t) ∆ initialN (2*lastHalf A) := by
    ext x
    have hx : x ∈ initialN (2*lastHalf A) → x ∈ initialN t := fun h => initial_mono ht h
    simp only [flipHalf,mem_inter,mem_symmDiff]
    tauto
  have h := symm_size (A ∩ initialN t) (initialN (2*lastHalf A))
  rw [inter_assoc,inter_eq_right.mpr (initial_mono ht),← countAt,last_half,initial_card] at h
  rw [countAt,he,countAt]
  omega

theorem flip_last (A : Finset ℕ) : lastHalf (flipHalf A) = lastHalf A := by
  have h : lastHalf A ≤ lastHalf (flipHalf A) := by
    apply last_ge
    rw [flip_count A le_rfl,last_half]
  apply le_antisymm _ h
  apply last_ge
  rw [← flip_count A (show 2*lastHalf A ≤ 2*lastHalf (flipHalf A) by omega),last_half]

theorem flip_invol (A : Finset ℕ) : flipHalf (flipHalf A) = A := by
  rw [flipHalf,flip_last,flipHalf,symmDiff_symmDiff_cancel_right]

theorem eqsize_missing {A B : Finset ℕ} (hc : A.card = B.card) (h : A ≠ B) :
    (A \ B).Nonempty :=
  sdiff_nonempty.mpr fun he => h (eq_of_subset_of_card_le he hc.ge)

theorem replace_moves {A B : Finset ℕ} {i j : ℕ} (hi : i ∈ A \ B) (hj : j ∈ B \ A) :
    ((insert j (A.erase i)) \ B).card < (A \ B).card := by
  have he : (insert j (A.erase i)) \ B = (A \ B).erase i := by
    ext x
    simp only [mem_sdiff,mem_erase,mem_insert]
    obtain ⟨hj,_⟩ := mem_sdiff.mp hj
    grind
  rw [he]
  exact card_erase_lt_of_mem hi

theorem replace_layer {U A : Finset ℕ} {s i j : ℕ} (ha : A ∈ layer U s)
    (hi : i ∈ A) (hj : j ∉ A) (hu : j ∈ U) : insert j (A.erase i) ∈ layer U s := by
  obtain ⟨hs,hc⟩ := in_layer.mp ha
  refine in_layer.mpr ⟨insert_subset hu ((erase_subset _ _).trans hs),?_⟩
  rw [card_insert_of_notMem (notMem_mono (erase_subset _ _) hj), card_erase_add_one hi,hc]

theorem replace_adj {A : Finset ℕ} {i j : ℕ} (hi : i ∈ A) (hj : j ∉ A) :
    (A ∆ (insert j (A.erase i))).card = 2 := by
  have hij : i ≠ j := by rintro rfl;exact hj hi
  have he : A ∆ insert j (A.erase i) = {i,j} := by
    ext x
    simp only [mem_symmDiff,mem_insert,mem_erase,mem_singleton]
    grind
  rw [he]
  simp [hij]

def johnsonEdge (U : Finset ℕ) (s : ℕ) (A B : Finset ℕ) :=
  A ∈ layer U s ∧ B ∈ layer U s ∧ (A ∆ B).card = 2

theorem johnson_path {M A B : Finset ℕ} {s : ℕ} (ha : A ∈ layer M s) (hb : B ∈ layer M s) :
    Relation.ReflTransGen (johnsonEdge M s) A B := by
  induction h : (A \ B).card using Nat.strong_induction_on generalizing A with
  | ind k ih =>
    by_cases he : A = B
    · rw [he]
    have hc := (in_layer.mp ha).2.trans (in_layer.mp hb).2.symm
    obtain ⟨i,hi⟩ := eqsize_missing hc he
    obtain ⟨j,hj⟩ := eqsize_missing hc.symm (Ne.symm he)
    have hia := (mem_sdiff.mp hi).1
    obtain ⟨hjb,hja⟩ := mem_sdiff.mp hj
    have ht := replace_layer ha hia hja ((in_layer.mp hb).1 hjb)
    have hh := replace_moves hi hj
    rw [h] at hh
    exact .head ⟨ha,ht,replace_adj hia hja⟩ (ih _ hh ht rfl)

def previousFact7 : Prop :=
  ∀ M : Finset ℕ, ∀ s : ℕ, s ≤ M.card →
    (layer M s).Nonempty ∧
    ∀ A ∈ layer M s, ∀ B ∈ layer M s, Relation.ReflTransGen (johnsonEdge M s) A B

theorem prove_previousFact7 : previousFact7 := by
  intro M s hs
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq hs
  exact ⟨⟨A,in_layer.mpr ⟨ha,hc⟩⟩,fun _ h _ h' => johnson_path h h'⟩

theorem exchange_transport {M A B : Finset ℕ} {s : ℕ} {P : Finset ℕ → Prop}
    (ha : A ∈ layer M s) (hb : B ∈ layer M s)
    (hp : P A) (hst : ∀ C D, johnsonEdge M s C D → P C → P D) : P B := by
  induction johnson_path ha hb with
  | refl => exact hp
  | tail h he ih => exact hst _ _ he (ih he.1)

theorem neighbor_union {s : ℕ} {M A B : Finset ℕ} (he : johnsonEdge M s A B) :
    (A ∪ B).card = s+1 := by
  have ha := (in_layer.mp he.1).2
  have hb := (in_layer.mp he.2.1).2
  have hc := he.2.2
  have h1 := symm_size A B
  have h2 := card_union_add_card_inter A B
  omega

theorem disjoint_bridge {s : ℕ} {M A B : Finset ℕ} (hm : 2*s+1 ≤ M.card)
    (he : johnsonEdge M s A B) : ∃ C ∈ layer M s, Disjoint A C ∧ Disjoint B C := by
  have hh := neighbor_union he
  have hle : M.card ≤ (M \ (A ∪ B)).card + (A ∪ B).card := card_le_card_sdiff_add_card
  obtain ⟨C,hc,hc'⟩ := exists_subset_card_eq (show s ≤ (M \ (A ∪ B)).card by omega)
  refine ⟨C,in_layer.mpr ⟨hc.trans sdiff_subset,hc'⟩,?_,?_⟩
  · exact disjoint_right.mpr fun _ h h' => (mem_sdiff.mp (hc h)).2 (mem_union_left _ h')
  exact disjoint_right.mpr fun _ h h' => (mem_sdiff.mp (hc h)).2 (mem_union_right _ h')

theorem slide_tail {n : ℕ} {F : Finset (Finset ℕ)} (hs : shiftedF n F)
    {A T D : Finset ℕ} (ha : A ∈ F) (ht : T ⊆ A) (had : Disjoint A D)
    (htu : T ⊆ initialN n) (hdu : D ⊆ initialN n)
    (hc : T.card = D.card) (hb : ∀ x ∈ T, countAt T x ≤ countAt D x) :
    (A \ T) ∪ D ∈ F := by
  induction h : T.card using Nat.strong_induction_on generalizing A T D with
  | ind k ih =>
    by_cases hne : T.Nonempty
    · let i := T.min' hne
      have hi : i ∈ T := min'_mem _ _
      have hiu := in_initial.mp (htu hi)
      have hpos : 0 < countAt T i := card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,in_initial.mpr ⟨hiu.1,le_rfl⟩⟩⟩
      obtain ⟨j,hj⟩ := card_pos.mp (hpos.trans_le (hb i hi))
      obtain ⟨hjd,hji⟩ := mem_inter.mp hj
      have hja : j ∉ A := fun h => disjoint_left.mp had h hjd
      have hj' := in_initial.mp hji
      have hij : j < i := lt_of_le_of_ne hj'.2 (by rintro rfl;exact hja (ht hi))
      have ha' := shifted_mem hs ha hj'.1 hij hiu.2 (ht hi) hja
      have hu : T.erase i ⊆ insert j (A.erase i) := fun x hx =>
        mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hx).1,ht (mem_erase.mp hx).2⟩)
      have hd : Disjoint (insert j (A.erase i)) (D.erase j) := disjoint_insert_left.mpr
        ⟨notMem_erase _ _,had.mono (erase_subset _ _) (erase_subset _ _)⟩
      have hc' : (T.erase i).card = (D.erase j).card := by
        rw [card_erase_of_mem hi,card_erase_of_mem hjd,hc]
      have hb' : ∀ x ∈ T.erase i, countAt (T.erase i) x ≤ countAt (D.erase j) x := by
        intro x hx
        have hx' := (mem_erase.mp hx).2
        have hix : i ≤ x := min'_le _ _ hx'
        rw [countAt,countAt,erase_inter,erase_inter,
          card_erase_of_mem (mem_inter.mpr ⟨hi,in_initial.mpr ⟨hiu.1,hix⟩⟩),
          card_erase_of_mem (mem_inter.mpr ⟨hjd,initial_mono hix hji⟩)]
        exact Nat.sub_le_sub_right (hb x hx') 1
      have hr := ih _ (by rw [← h];exact card_erase_lt_of_mem hi) ha' hu hd
        ((erase_subset _ _).trans htu) ((erase_subset _ _).trans hdu) hc' hb' rfl
      have he : (insert j (A.erase i) \ T.erase i) ∪ D.erase j = (A \ T) ∪ D := by
        have hjt : j ∉ T := fun h => hja (ht h)
        ext x
        simp only [mem_union,mem_sdiff,mem_insert,mem_erase]
        grind
      rwa [he] at hr
    have he := not_nonempty_iff_eq_empty.mp hne
    have he' := card_eq_zero.mp (hc.symm.trans (card_eq_zero.mpr he))
    simpa only [he,he',sdiff_empty,union_empty] using ha

theorem first_s (U : Finset ℕ) {s : ℕ} (hs : s ≤ U.card) :
    ∃ D ⊆ U, D.card = s ∧ ∀ a ∈ D, ∀ b ∈ U \ D, a < b := by
  obtain ⟨D,hd,hmin⟩ := exists_min_image (layer U s) sumLabels (prove_previousFact7 U s hs).1
  obtain ⟨hu,hc⟩ := in_layer.mp hd
  refine ⟨D,hu,hc,fun a ha b hb => ?_⟩
  obtain ⟨hbu,hbd⟩ := mem_sdiff.mp hb
  have he := hmin _ (replace_layer hd ha hbd hbu)
  have hh := sum_erase_add D (fun x => x) ha
  rw [sumLabels,sumLabels,sum_insert (notMem_mono (erase_subset _ _) hbd)] at he
  have hne : a ≠ b := by rintro rfl;exact hbd ha
  omega

theorem first_s_count {n : ℕ} {U D : Finset ℕ} (hu : U ⊆ initialN n) (hd : D ⊆ U)
    (hp : ∀ a ∈ D, ∀ b ∈ U \ D, a < b) (x : ℕ) :
    countAt D x = min D.card (countAt U x) := by
  by_cases h : U ∩ initialN x ⊆ D
  · have he : D ∩ initialN x = U ∩ initialN x :=
      Subset.antisymm (inter_subset_inter_right hd) (subset_inter h inter_subset_right)
    rw [countAt,he,countAt,min_eq_right (card_le_card h)]
  obtain ⟨b,hb,hbd⟩ := not_subset.mp h
  obtain ⟨hbu,hbx⟩ := mem_inter.mp hb
  have hh : D ⊆ initialN x := by
    intro a ha
    exact in_initial.mpr ⟨(in_initial.mp (hu (hd ha))).1,
      (hp a ha b (mem_sdiff.mpr ⟨hbu,hbd⟩)).le.trans (in_initial.mp hbx).2⟩
  rw [countAt,inter_eq_left.mpr hh,countAt,min_eq_left (card_le_card (subset_inter hd hh))]

def beyond (A : Finset ℕ) := A \ initialN (2*lastHalf A)

def gaps (n : ℕ) (A : Finset ℕ) := (initialN n \ initialN (2*lastHalf A)) \ A

theorem more_gaps {A : Finset ℕ} {n x : ℕ} (hx : 2*lastHalf A < x) (hxn : x ≤ n) :
    countAt (beyond A) x < countAt (gaps n A) x := by
  let U := initialN (2*lastHalf A)
  have hu : U ⊆ initialN x := initial_mono hx.le
  have ht : (beyond A ∩ initialN x).card + lastHalf A = countAt A x := by
    have hh := card_sdiff_add_card_inter (A ∩ initialN x) U
    rw [inter_assoc,inter_eq_right.mpr hu,show (A ∩ U).card = lastHalf A from last_half A] at hh
    rwa [show beyond A ∩ initialN x = (A ∩ initialN x) \ U by
      ext y;simp only [beyond,U,mem_inter,mem_sdiff];tauto]
  have he : (gaps n A ∩ initialN x).card + (beyond A ∩ initialN x).card = x-2*lastHalf A := by
    have h1 : gaps n A ∩ initialN x = (initialN x \ U) \ A := by
      ext y
      have h : y ∈ initialN x → y ∈ initialN n := fun h => initial_mono hxn h
      simp only [gaps,U,mem_sdiff,mem_inter]
      tauto
    have h2 : beyond A ∩ initialN x = (initialN x \ U) ∩ A := by
      ext y;simp only [beyond,U,mem_inter,mem_sdiff];tauto
    rw [h1,h2,card_sdiff_add_card_inter,card_sdiff_of_subset hu]
    simp only [U,initial_card]
  have hh := after_last hx
  change (beyond A ∩ initialN x).card < (gaps n A ∩ initialN x).card
  omega

theorem gap_choice {A : Finset ℕ} {n r : ℕ} (ha : A ∈ layer (initialN n) r) :
    (beyond A).card ≤ (gaps n A).card := by
  have h0 : beyond A ⊆ initialN n := sdiff_subset.trans (in_layer.mp ha).1
  by_cases ht : 2*lastHalf A < n
  · have h := more_gaps ht le_rfl
    rw [countAt,inter_eq_left.mpr h0] at h
    exact h.le.trans (count_bound _ _)
  have he : beyond A = ∅ :=
    sdiff_eq_empty_iff_subset.mpr ((in_layer.mp ha).1.trans (initial_mono (le_of_not_gt ht)))
  rw [he,card_empty];exact Nat.zero_le _

theorem gap_slide {n r : ℕ} {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (hu : uniformFam n r F) (hs : shiftedF n F) (ha : A ∈ F) :
    ∃ P ⊆ gaps n A, P.card = (beyond A).card ∧
      (∀ a ∈ P, ∀ b ∈ gaps n A \ P, a < b) ∧ Disjoint P (beyond A) ∧
      (A \ beyond A) ∪ P ∈ F ∧ Disjoint ((A \ beyond A) ∪ P) (flipHalf A) := by
  obtain ⟨P,hp,hc,ho⟩ := first_s _ (gap_choice (hu ha))
  have ht : beyond A ⊆ A := sdiff_subset
  have htu := ht.trans (in_layer.mp (hu ha)).1
  have hg : gaps n A ⊆ initialN n := sdiff_subset.trans sdiff_subset
  have hd : Disjoint P A := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hp h)).2 h'
  refine ⟨P,hp,hc,ho,disjoint_of_subset_right ht hd,?_,?_⟩
  · apply slide_tail hs ha ht hd.symm htu (hp.trans hg) hc.symm
    intro x hx
    obtain ⟨hx1,hxn⟩ := in_initial.mp (htu hx)
    have h' := (mem_sdiff.mp hx).2
    rw [in_initial] at h'
    rw [first_s_count hg hp ho,hc]
    exact le_min (count_bound _ _) (more_gaps (by omega) hxn).le
  rw [disjoint_union_left]
  constructor
  · apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨ha',ht'⟩ := mem_sdiff.mp hx
    rcases mem_symmDiff.mp hx' with h|h
    · exact ht' (mem_sdiff.mpr h)
    exact h.2 ha'
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨hx1,hx2⟩ := mem_sdiff.mp (hp hx)
  exact (mem_symmDiff.mp hx').elim (fun h => hx2 h.1) fun h => (mem_sdiff.mp hx1).2 h.1

theorem flip_absent {n r : ℕ} {F : Finset (Finset ℕ)} (hf : uniformFam n r F)
    (hs : shiftedF n F) (hm : meetsFam F) {A : Finset ℕ} (ha : A ∈ F) :
    flipHalf A ∉ F := by
  intro hb
  obtain ⟨P,_,_,_,_,hp,hd⟩ := gap_slide hf hs ha
  exact hm hp hb hd

theorem starMap_star {n r : ℕ} {F : Finset (Finset ℕ)} (hn : 2*r ≤ n)
    (hf : uniformFam n r F) (hs : shiftedF n F) (hm : meetsFam F)
    {A : Finset ℕ} (ha : A ∈ F) : starMap A ∈ fullStar n r 1 := by
  rw [in_star, starMap]
  split
  · exact ⟨hf ha,by assumption⟩
  rename_i hm1
  obtain ⟨hu,hc⟩ := in_layer.mp (hf ha)
  have hk := last_bound A
  have hp := last_positive hf hs hm ha
  have hh : initialN (2*lastHalf A) ⊆ initialN n := initial_mono (by omega)
  exact ⟨in_layer.mpr ⟨symmDiff_subset_union.trans (union_subset hu hh),(flip_card A).trans hc⟩,
    mem_symmDiff.mpr (.inr ⟨in_initial.mpr (by omega),hm1⟩)⟩

theorem starMap_injective {n r : ℕ} {F : Finset (Finset ℕ)} (hf : uniformFam n r F)
    (hs : shiftedF n F) (hm : meetsFam F) : Set.InjOn starMap ↑F := by
  intro A ha B hb he
  change A ∈ F at ha
  change B ∈ F at hb
  unfold starMap at he
  split at he <;> split at he
  · exact he
  · exact (flip_absent hf hs hm hb (he ▸ ha)).elim
  · exact (flip_absent hf hs hm ha (he.symm ▸ hb)).elim
  simpa only [flip_invol] using congrArg flipHalf he

def previousFact6 : Prop :=
  ∀ n r : ℕ, 1 ≤ r → 2*r ≤ n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → shiftedF n F → meetsFam F →
    (∀ A ∈ F, lastHalf (starMap A) = lastHalf A ∧
      ∀ k : ℕ, lastHalf A ≤ k → countAt (starMap A) (2*k) = countAt A (2*k)) ∧
    ∀ B ∈ (F.image starMap) \ F, flipHalf B ∈ F ∧ starMap (flipHalf B) = B ∧
      ∀ A ∈ F, starMap A = B → A = flipHalf B

theorem prove_previousFact6 : previousFact6 := by
  intro n r hr hn F hf hs hm
  constructor
  · intro A _
    rw [starMap]
    split
    · exact ⟨rfl,fun _ _ => rfl⟩
    exact ⟨flip_last A,fun _ _ => flip_count A (by omega)⟩
  intro B hb
  obtain ⟨hb',hb⟩ := mem_sdiff.mp hb
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hb'
  have he : starMap A = flipHalf A := by
    rw [starMap] at hb ⊢
    split
    · rename_i h
      rw [ite_eq_left h] at hb
      exact (hb ha).elim
    rfl
  have hh : flipHalf (starMap A) = A := by rw [he,flip_invol]
  rw [hh]
  exact ⟨ha,rfl,fun _ ha' h => starMap_injective hf hs hm ha' ha h⟩

def dropPair (U : Finset ℕ) (i j : ℕ) := (U.erase i).erase j

theorem mem_face {U A : Finset ℕ} {i j s : ℕ} :
    A ∈ layer (dropPair U i j) s ↔ A ∈ layer U s ∧ i ∉ A ∧ j ∉ A := by
  rw [in_layer,in_layer,dropPair,subset_erase,subset_erase]
  tauto

theorem dropPair_large (n r i j : ℕ) (hn : 2*r < n) (hr : 1 ≤ r) :
    2*(r-1)+1 ≤ (dropPair (initialN n) i j).card := by
  have h : ∀ U : Finset ℕ, ∀ x, U.card ≤ (U.erase x).card+1 := by
    intro U x
    by_cases hx : x ∈ U
    · rw [card_erase_add_one hx]
    rw [erase_eq_of_notMem hx]
    omega
  have h1 := h (initialN n) i
  have h2 := h ((initialN n).erase i) j
  rw [initial_card] at h1
  unfold dropPair
  omega

theorem remove_from_layer {A U : Finset ℕ} {r x : ℕ} (ha : A ∈ layer U r) (hx : x ∈ A) :
    A.erase x ∈ layer U (r-1) := by
  obtain ⟨hu,hc⟩ := in_layer.mp ha
  exact in_layer.mpr ⟨(erase_subset _ _).trans hu,by rw [card_erase_of_mem hx,hc]⟩

theorem add_to_layer {A U : Finset ℕ} {r x : ℕ} (hr : 1 ≤ r) (ha : A ∈ layer U (r-1))
    (hxa : x ∉ A) (hxu : x ∈ U) : insert x A ∈ layer U r := by
  obtain ⟨hu,hc⟩ := in_layer.mp ha
  exact in_layer.mpr ⟨insert_subset hxu hu, by rw [card_insert_of_notMem hxa,hc];omega⟩

theorem fullStar_card {n r x : ℕ} (hr : 1 ≤ r) (hx : x ∈ initialN n) :
    (fullStar n r x).card = (n-1).choose (r-1) := by
  have hh : (layer ((initialN n).erase x) (r-1)).card = (n-1).choose (r-1) := by
    rw [layer,card_powersetCard,card_erase_of_mem hx,initial_card]
  rw [← hh]
  apply card_bij (fun A _ => A.erase x)
  · intro A ha
    obtain ⟨hu,hx'⟩ := in_star.mp ha
    obtain ⟨ha,hc⟩ := in_layer.mp (remove_from_layer hu hx')
    exact in_layer.mpr ⟨subset_erase.mpr ⟨ha,notMem_erase _ _⟩,hc⟩
  · intro A ha B hb he
    have h := congrArg (insert x) he
    rwa [insert_erase (in_star.mp ha).2,insert_erase (in_star.mp hb).2] at h
  intro A ha
  obtain ⟨hu,hc⟩ := in_layer.mp ha
  obtain ⟨ht,hn⟩ := subset_erase.mp hu
  exact ⟨insert x A,in_star.mpr
    ⟨add_to_layer hr (in_layer.mpr ⟨ht,hc⟩) hn hx,mem_insert_self _ _⟩,erase_insert hn⟩

theorem move_original {i j : ℕ} {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (ha : A ∈ moveF i j F) (h : i ∈ A ∨ j ∉ A) : A ∈ F := by
  by_contra h'
  obtain ⟨hj,hi,_⟩ := moved_new ha h'
  exact h.elim hi (fun he => he hj)

theorem pre_both {i j : ℕ} {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (ha : A ∈ F) (hn : A ∉ moveF i j F) : i ∈ A ∧ j ∉ A ∧ insert j (A.erase i) ∉ F := by
  have hp : i ∈ A ∧ j ∉ A := by
    by_contra he
    exact hn (keep_move ha he)
  refine ⟨hp.1,hp.2,fun h => hn (in_move.mpr (.inl ⟨ha,?_⟩))⟩
  rwa [move_formula,ite_eq_left hp]

theorem pre_choice {i j : ℕ} {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (ha : insert j A ∈ moveF i j F) (hj : j ∉ A) : insert i A ∈ F ∨ insert j A ∈ F := by
  by_cases h : insert j A ∈ F
  · exact .inr h
  have he := (moved_new ha h).2.2
  rw [erase_insert hj] at he
  exact .inl he

theorem pre_disjoint {i j : ℕ} {F : Finset (Finset ℕ)} {A B : Finset ℕ}
    (hm : meetsFam F) (hne : i ≠ j) (ha : insert i A ∈ F) (hb : insert j B ∈ moveF i j F)
    (haj : j ∉ A) (hbi : i ∉ B) (hbj : j ∉ B) (hd : Disjoint A B) : insert i B ∈ F := by
  refine (pre_choice hb hbj).resolve_right ?_
  intro he
  apply hm ha he
  rw [disjoint_insert_left,disjoint_insert_right,mem_insert]
  exact ⟨not_or.mpr ⟨hne,hbi⟩,haj,hd⟩

theorem pre_star_disjoint {i j n r : ℕ} {F : Finset (Finset ℕ)} (hr : 1 ≤ r)
    (hj : j ∈ initialN n) (hm : meetsFam F) (he : moveF i j F = fullStar n r j)
    {A B : Finset ℕ} (ha : A ∈ layer (dropPair (initialN n) i j) (r-1))
    (hb : B ∈ layer (dropPair (initialN n) i j) (r-1))
    (hd : Disjoint A B) (hf : insert i A ∈ F) : insert i B ∈ F := by
  obtain ⟨hu,hbi,hbj⟩ := mem_face.mp hb
  have hmem : insert j B ∈ moveF i j F := by
    rw [he]
    exact in_star.mpr ⟨add_to_layer hr hu hbj hj,mem_insert_self _ _⟩
  by_cases hij : i = j
  · subst i
    exact move_original hmem (Or.inl (mem_insert_self _ _))
  exact pre_disjoint hm hij hf hmem (mem_face.mp ha).2.2 hbi hbj hd

theorem pre_star_adjacent {i j n r : ℕ} {F : Finset (Finset ℕ)} (hr : 1 ≤ r) (hn : 2*r < n)
    (hj : j ∈ initialN n) (hm : meetsFam F) (he : moveF i j F = fullStar n r j)
    {A B : Finset ℕ} (hab : johnsonEdge (dropPair (initialN n) i j) (r-1) A B)
    (hf : insert i A ∈ F) : insert i B ∈ F := by
  obtain ⟨C,hc,hac,hbc⟩ := disjoint_bridge (dropPair_large _ _ _ _ hn hr) hab
  exact pre_star_disjoint hr hj hm he hc hab.2.1 hbc.symm
    (pre_star_disjoint hr hj hm he hab.1 hc hac hf)

theorem pre_star {i j n r : ℕ} {F : Finset (Finset ℕ)} (hr : 1 ≤ r) (hn : 2*r < n)
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hu : uniformFam n r F)
    (hm : meetsFam F) (he : moveF i j F = fullStar n r j) :
    F = fullStar n r j ∨ F = fullStar n r i := by
  have hc : F.card = (fullStar n r j).card := by rw [← he,moveF_card]
  by_cases hs : F ⊆ fullStar n r j
  · exact Or.inl (eq_of_subset_of_card_le hs hc.ge)
  obtain ⟨A,ha,hna⟩ := not_subset.mp hs
  rw [← he] at hna
  obtain ⟨hia,hja,_⟩ := pre_both ha hna
  have ha' : A.erase i ∈ layer (dropPair (initialN n) i j) (r-1) := by
    apply mem_face.mpr
    exact ⟨remove_from_layer (hu ha) hia,notMem_erase _ _,notMem_mono (erase_subset _ _) hja⟩
  right
  symm
  apply eq_of_subset_of_card_le
  · intro B hb
    obtain ⟨hb',hib⟩ := in_star.mp hb
    by_cases hjb : j ∈ B
    · apply move_original (i := i) (j := j) _ (Or.inl hib)
      rw [he]
      exact in_star.mpr ⟨hb',hjb⟩
    have hb'' : B.erase i ∈ layer (dropPair (initialN n) i j) (r-1) :=
      mem_face.mpr ⟨remove_from_layer hb' hib,notMem_erase _ _,notMem_mono (erase_subset _ _) hjb⟩
    have hp := exchange_transport (P := fun S => insert i S ∈ F) ha' hb''
      (by rwa [insert_erase hia]) (fun _ _ => pre_star_adjacent hr hn hj hm he)
    rwa [insert_erase hib] at hp
  rw [hc,fullStar_card hr hi,fullStar_card hr hj]

def isFull (n r : ℕ) (F : Finset (Finset ℕ)) : Prop := ∃ x ∈ initialN n, F = fullStar n r x

theorem pre_isFull {i j n r : ℕ} {F : Finset (Finset ℕ)} (hr : 1 ≤ r) (hn : 2*r < n)
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hu : uniformFam n r F)
    (hm : meetsFam F) (he : isFull n r (moveF i j F)) : isFull n r F := by
  obtain ⟨x,hx,he⟩ := he
  by_cases h : j = x
  · subst x
    rcases pre_star hr hn hi hj hu hm he with h'|h'
    · exact ⟨j,hj,h'⟩
    exact ⟨i,hi,h'⟩
  refine ⟨x,hx,eq_of_subset_of_card_le ?_ (by rw [← he,moveF_card])⟩
  intro A ha
  have ha' := moved_in ha i j
  rw [he,in_star] at ha'
  refine in_star.mpr ⟨hu ha,?_⟩
  have ht := ha'.2
  rw [move_formula] at ht
  split at ht
  · exact (mem_erase.mp ((mem_insert.mp ht).resolve_left (Ne.symm h))).2
  exact ht

theorem path_isFull {b n r : ℕ} {F G : Finset (Finset ℕ)} (hr : 1 ≤ r) (hn : 2*r < n)
    (hb : 1 ≤ b) (hp : movePath b n F G) (hu : uniformFam n r F) (hm : meetsFam F)
    (hg : isFull n r G) : isFull n r F := by
  induction hp with
  | refl => exact hg
  | tail h hs ih =>
    obtain ⟨i,j,h0,h1,h2,rfl⟩ := hs
    exact ih (pre_isFull hr hn (in_initial.mpr ⟨by omega,h2⟩)
      (in_initial.mpr ⟨by omega,h1.le.trans h2⟩) (movePath_uniform h hb hu)
      (movePath_meets h hm) hg)

theorem shift_down {b n r : ℕ} {F : Finset (Finset ℕ)} (hs : shiftedFrom b n F)
    (hf : uniformFam n r F) {A B : Finset ℕ} (ha : A ∈ F) (hb : B ∈ layer (initialN n) r)
    (hlt : ∀ i ∈ A \ B, ∀ j ∈ B \ A, b ≤ j ∧ j < i) : B ∈ F := by
  induction h : (A \ B).card using Nat.strong_induction_on generalizing A with
  | ind k ih =>
    by_cases he : A = B
    · exact he ▸ ha
    have hc := (in_layer.mp (hf ha)).2.trans (in_layer.mp hb).2.symm
    obtain ⟨i,hi⟩ := eqsize_missing hc he
    obtain ⟨j,hj⟩ := eqsize_missing hc.symm (Ne.symm he)
    obtain ⟨hia,hib⟩ := mem_sdiff.mp hi
    obtain ⟨hjb,hja⟩ := mem_sdiff.mp hj
    obtain ⟨h1,h2⟩ := hlt i hi j hj
    have hn := (in_initial.mp ((in_layer.mp (hf ha)).1 hia)).2
    have hf' := shifted_mem hs ha h1 h2 hn hia hja
    have h' := replace_moves hi hj
    rw [h] at h'
    refine ih _ h' hf' ?_ rfl
    intro x hx y hy
    obtain ⟨hx,hxb⟩ := mem_sdiff.mp hx
    obtain ⟨hyb,hy⟩ := mem_sdiff.mp hy
    have hxa : x ∈ A := by
      rcases mem_insert.mp hx with rfl|h
      · exact (hxb hjb).elim
      exact (mem_erase.mp h).2
    have hya : y ∉ A := fun hya => hy (mem_insert_of_mem (mem_erase.mpr
      ⟨by rintro rfl; exact hib hyb,hya⟩))
    exact hlt x (mem_sdiff.mpr ⟨hxa,hxb⟩) y (mem_sdiff.mpr ⟨hyb,hya⟩)

def tailBlock (n t : ℕ) := Icc (n+1-t) n

theorem tail_mem {x n t : ℕ} : x ∈ tailBlock n t ↔ n+1-t ≤ x ∧ x ≤ n := mem_Icc

theorem tail_layer {n k : ℕ} (hk : k ≤ n) : tailBlock n k ∈ layer (initialN n) k := by
  apply in_layer.mpr
  constructor
  · intro x hx
    rw [tail_mem] at hx
    exact in_initial.mpr (by omega)
  rw [tailBlock,Nat.card_Icc]
  omega

theorem tail_count {n k t : ℕ} (hk : k ≤ n) (ht : t ≤ n) :
    countAt (tailBlock n k) t = t+1-(n+1-k) := by
  have he : tailBlock n k ∩ initialN t = Icc (n+1-k) t := by
    ext x
    rw [mem_inter,tail_mem,in_initial,mem_Icc]
    omega
  rw [countAt,he,Nat.card_Icc]

theorem tail_dominates {n r k : ℕ} {F : Finset (Finset ℕ)} (hs : shiftedF n F)
    (hf : uniformFam n r F) {A B : Finset ℕ} (ha : A ∈ F) (hb : B ∈ layer (initialN n) r)
    (hh : tailBlock n k ⊆ A) (h : ∀ x ∈ A, x ∉ B → x ∈ tailBlock n k) : B ∈ F := by
  refine shift_down hs hf ha hb ?_
  intro i hi j hj
  obtain ⟨hia,hib⟩ := mem_sdiff.mp hi
  obtain ⟨hjb,hja⟩ := mem_sdiff.mp hj
  obtain ⟨hj1,hjn⟩ := in_initial.mp ((in_layer.mp hb).1 hjb)
  have hi' := (tail_mem.mp (h i hia hib)).1
  exact ⟨hj1,lt_of_not_ge fun he => hja (hh (tail_mem.mpr ⟨hi'.trans he,hjn⟩))⟩

theorem last_ne_one {n r : ℕ} {F : Finset (Finset ℕ)} (hf : uniformFam n r F)
    (hs : shiftedF n F) (hm : meetsFam F) {A : Finset ℕ} (ha : A ∈ F) (h1 : 1 ∉ A) :
    lastHalf A ≠ 1 := by
  intro he
  have h := last_half A
  rw [he] at h
  have h2 : 2 ∈ A := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A ∩ initialN (2*1)).card by
      change 0 < countAt A (2*1)
      rw [h];decide)
    obtain ⟨hxa,hx⟩ := mem_inter.mp hx
    rw [in_initial] at hx
    have hx1 : x ≠ 1 := by rintro rfl; exact h1 hxa
    rwa [show x = 2 by omega] at hxa
  have hn := (in_initial.mp ((in_layer.mp (hf ha)).1 h2)).2
  have hflip : flipHalf A = insert 1 (A.erase 2) := by
    rw [flipHalf,he]
    ext x
    simp only [mem_symmDiff,in_initial,mem_insert,mem_erase]
    have hx : (1 ≤ x ∧ x ≤ 2*1) ↔ x = 1 ∨ x = 2 := by omega
    rw [hx]
    grind
  apply flip_absent hf hs hm ha
  rw [hflip]
  exact shifted_mem hs ha le_rfl (by decide) hn h2 h1

theorem initial_star_hit {n r : ℕ} {F : Finset (Finset ℕ)} (hf : uniformFam n r F)
    (hs : shiftedF n F) (hm : meetsFam F) {B : Finset ℕ} (hb : B ∈ F.image starMap)
    (hk : lastHalf B = 1) : B ∈ F := by
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
  rw [starMap] at hk ⊢
  by_cases he : 1 ∈ A
  · rwa [ite_eq_left he]
  rw [ite_eq_right he,flip_last] at hk
  exact (last_ne_one hf hs hm ha he hk).elim

def starPeak (n r : ℕ) := insert 1 (tailBlock n (r-1))

theorem count_insert_le (A : Finset ℕ) (x t : ℕ) :
    countAt (insert x A) t ≤ countAt A t + 1 := by
  refine le_trans (card_le_card ?_) (card_insert_le x (A ∩ initialN t))
  intro y hy
  obtain ⟨hy,hu⟩ := mem_inter.mp hy
  rcases mem_insert.mp hy with rfl|hy
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_inter.mpr ⟨hy,hu⟩)

theorem peak_star {n r : ℕ} (hr : 1 ≤ r) (hn : 2*r < n) :
    starPeak n r ∈ fullStar n r 1 ∧ lastHalf (starPeak n r) = 1 := by
  have h1 : 1 ∉ tailBlock n (r-1) := by rw [tail_mem];omega
  have ha : starPeak n r ∈ fullStar n r 1 :=
    in_star.mpr ⟨add_to_layer hr (tail_layer (by omega)) h1 (in_initial.mpr (by omega)),
      mem_insert_self _ _⟩
  refine ⟨ha,le_antisymm ?_ (last_ge ?_)⟩
  · let k := lastHalf (starPeak n r)
    have hc := (in_layer.mp (in_star.mp ha).1).2
    have hb : k ≤ r := (last_bound _).trans hc.le
    have hh := count_insert_le (tailBlock n (r-1)) 1 (2*k)
    rw [tail_count (by omega) (by omega)] at hh
    have ht : countAt (insert 1 (tailBlock n (r-1))) (2*k) = k := last_half _
    change k ≤ 1
    omega
  exact card_pos.mpr ⟨1,mem_inter.mpr ⟨(in_star.mp ha).2,in_initial.mpr (by decide)⟩⟩

def previousFact10 : Prop :=
  ∀ n r : ℕ, 1 ≤ r → 2*r < n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → shiftedF n F → meetsFam F →
    F.image starMap = fullStar n r 1 → F = fullStar n r 1

theorem prove_previousFact10 : previousFact10 := by
  intro n r hr hn F hf hs hm he
  obtain ⟨ha,hk⟩ := peak_star hr hn
  rw [← he] at ha
  have hp := initial_star_hit hf hs hm ha hk
  symm
  apply eq_of_subset_of_card_le
  · intro B hb
    obtain ⟨hu,hb⟩ := in_star.mp hb
    refine tail_dominates (k := r-1) hs hf hp hu (subset_insert _ _) ?_
    intro x hx hx'
    exact (mem_insert.mp hx).resolve_left (by rintro rfl;exact hx' hb)
  rw [← he,card_image_of_injOn (starMap_injective hf hs hm)]

theorem star_image_bound {n r : ℕ} {F : Finset (Finset ℕ)} (hn : 2*r ≤ n)
    (hu : uniformFam n r F) (hs : shiftedF n F) (hm : meetsFam F) :
    F.image starMap ⊆ fullStar n r 1 ∧ (F.image starMap).card = F.card := by
  exact ⟨image_subset_iff.mpr (fun _ => starMap_star hn hu hs hm),
    card_image_of_injOn (starMap_injective hu hs hm)⟩

def previousFact11 : Prop :=
  ∀ n r : ℕ, 1 ≤ r → 2*r ≤ n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → meetsFam F →
    (∀ x ∈ initialN n, (fullStar n r x).card = (n-1).choose (r-1)) ∧
    F.card ≤ (n-1).choose (r-1) ∧
    (2*r < n → (F.card = (n-1).choose (r-1) ↔ isFull n r F))

theorem prove_previousFact11 : previousFact11 := by
  intro n r hr hn F hf hm
  obtain ⟨G,hp,hs,hu,hm',hc⟩ := shift_finish_all hf hm
  obtain ⟨hsub,hcard⟩ := star_image_bound hn hu hs hm'
  have he := fullStar_card hr (in_initial.mpr (by omega : 1 ≤ 1 ∧ 1 ≤ n))
  have he' := hcard.trans hc
  refine ⟨fun _ => fullStar_card hr,?_,?_⟩
  · rw [← he',← he]
    exact card_le_card hsub
  intro hlt
  constructor
  · intro hd
    have him : G.image starMap = fullStar n r 1 := eq_of_subset_of_card_le hsub
      (by rw [he,he',hd])
    have hg := prove_previousFact10 n r hr hlt G hu hs hm' him
    exact path_isFull hr hlt le_rfl hp hf hm ⟨1,in_initial.mpr (by omega),hg⟩
  rintro ⟨x,hx,rfl⟩
  exact fullStar_card hr hx

def specialC (r : ℕ) := Icc 2 (r+1)

def hilton (n r z : ℕ) (X : Finset ℕ) :=
  insert X ((fullStar n r z).filter fun B => ¬Disjoint B X)

def triangle (n : ℕ) (X : Finset ℕ) :=
  (layer (initialN n) 3).filter fun B => 2 ≤ (B ∩ X).card

def modelH (n r : ℕ) := hilton n r 1 (specialC r)

def modelK (n : ℕ) := triangle n (initialN 3)

def ofTypeH (n r : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∃ z ∈ initialN n, ∃ X ∈ layer (initialN n) r, z ∉ X ∧ F = hilton n r z X

def ofTypeK (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∃ X ∈ layer (initialN n) 3, F = triangle n X

def hmNumber (n r : ℕ) := (n-1).choose (r-1) - (n-r-1).choose (r-1) + 1

def hmMap (r : ℕ) (A : Finset ℕ) := if A = specialC r then A else starMap A

theorem in_C {r x : ℕ} : x ∈ specialC r ↔ 2 ≤ x ∧ x ≤ r+1 := mem_Icc

theorem c_no_one (r : ℕ) : 1 ∉ specialC r := by rw [in_C];omega

theorem c_card (r : ℕ) : (specialC r).card = r := by simp [specialC,Nat.card_Icc]

theorem c_layer {n r : ℕ} (hn : r+1 ≤ n) : specialC r ∈ layer (initialN n) r := by
  refine in_layer.mpr ⟨?_,c_card r⟩
  intro x hx
  rw [in_C] at hx
  exact in_initial.mpr (by omega)

theorem mem_hilton {n r z : ℕ} {A X : Finset ℕ} :
    A ∈ hilton n r z X ↔ A = X ∨ (A ∈ layer (initialN n) r ∧ z ∈ A ∧ ¬Disjoint A X) := by
  rw [hilton,mem_insert,mem_filter,in_star,and_assoc]

theorem mem_triangle {n : ℕ} {A X : Finset ℕ} :
    A ∈ triangle n X ↔ A ∈ layer (initialN n) 3 ∧ 2 ≤ (A ∩ X).card := mem_filter

theorem hm_or {n r : ℕ} {F : Finset (Finset ℕ)} (h : ofTypeH n r F) :
    uniformFam n r F ∧ meetsFam F ∨ r = 0 := by
  by_cases hr : r = 0
  · exact Or.inr hr
  obtain ⟨z,hz,X,hx,hn,rfl⟩ := h
  left
  have hn' : ¬Disjoint X X := by
    obtain ⟨x,h⟩ := card_pos.mp ((in_layer.mp hx).2.symm ▸ Nat.pos_of_ne_zero hr :
      0 < X.card)
    exact not_disjoint_iff.mpr ⟨x,h,h⟩
  constructor
  · intro A ha
    rcases mem_hilton.mp ha with rfl|he
    · exact hx
    exact he.1
  intro A ha B hb
  rcases mem_hilton.mp ha with rfl|ha
  · rcases mem_hilton.mp hb with rfl|hb
    · assumption
    exact fun h => hb.2.2 h.symm
  rcases mem_hilton.mp hb with rfl|hb
  · exact ha.2.2
  exact not_disjoint_iff.mpr ⟨z,ha.2.1,hb.2.1⟩

theorem star_avoid_card {n r z : ℕ} {X : Finset ℕ} (hr : 1 ≤ r)
    (hz : z ∈ initialN n) (hx : X ∈ layer (initialN n) r) (hzx : z ∉ X) :
    ((fullStar n r z).filter fun A => Disjoint A X).card = (n-r-1).choose (r-1) := by
  let U := initialN n \ X
  have hzu : z ∈ U := mem_sdiff.mpr ⟨hz,hzx⟩
  have hh : (layer (U.erase z) (r-1)).card = (n-r-1).choose (r-1) := by
    rw [layer,card_powersetCard,card_erase_of_mem hzu,card_sdiff_of_subset (in_layer.mp hx).1,
      initial_card,(in_layer.mp hx).2]
  have he : ∀ A, A ∈ (fullStar n r z).filter (fun B => Disjoint B X) ↔
      A ∈ layer U r ∧ z ∈ A := by
    intro A
    rw [mem_filter,in_star,in_layer,in_layer,subset_sdiff]
    tauto
  rw [← hh]
  apply card_bij (fun A _ => A.erase z)
  · intro A ha
    obtain ⟨hu,hz'⟩ := (he A).mp ha
    obtain ⟨ha,hc⟩ := in_layer.mp (remove_from_layer hu hz')
    exact in_layer.mpr ⟨subset_erase.mpr ⟨ha,notMem_erase _ _⟩,hc⟩
  · intro A ha B hb had
    have h := congrArg (insert z) had
    rwa [insert_erase ((he A).mp ha).2,insert_erase ((he B).mp hb).2] at h
  intro A ha
  obtain ⟨hu,hc⟩ := in_layer.mp ha
  obtain ⟨ht,hn⟩ := subset_erase.mp hu
  exact ⟨insert z A,(he _).mpr
    ⟨add_to_layer hr (in_layer.mpr ⟨ht,hc⟩) hn hzu,mem_insert_self _ _⟩,erase_insert hn⟩

theorem hilton_card {n r : ℕ} {F : Finset (Finset ℕ)}
    (hr : 1 ≤ r) (hs : ofTypeH n r F) : F.card = hmNumber n r := by
  obtain ⟨z,hz,X,hx,hzx,rfl⟩ := hs
  have hh := card_filter_add_card_filter_not (s := fullStar n r z) (fun A => Disjoint A X)
  rw [star_avoid_card hr hz hx hzx, fullStar_card hr hz] at hh
  have hne : X ∉ (fullStar n r z).filter fun A => ¬Disjoint A X :=
    fun h => hzx (in_star.mp (mem_filter.mp h).1).2
  rw [hilton,card_insert_of_notMem hne,hmNumber]
  omega

theorem three_inter {A X : Finset ℕ} (ha : A.card = 3) (hx : X.card = 3)
    (hh : 2 ≤ (A ∩ X).card) (hne : A ≠ X) : (A ∩ X).card = 2 := by
  by_contra h
  have he : A ∩ X = A := eq_of_subset_of_card_le inter_subset_left (by omega)
  exact hne (eq_of_subset_of_card_le (inter_eq_left.mp he) (by omega))

theorem tri_card_raw {n : ℕ} {X : Finset ℕ} (hx : X ∈ layer (initialN n) 3) :
    (triangle n X).card = 3*(n-3)+1 := by
  obtain ⟨hxu,hxc⟩ := in_layer.mp hx
  have hm : X ∈ triangle n X := mem_triangle.mpr ⟨hx,by rw [inter_self,hxc]; decide⟩
  have he : ((layer X 2) ×ˢ layer (initialN n \ X) 1).card = 3*(n-3) := by
    rw [card_product,layer,layer,card_powersetCard,card_powersetCard,card_sdiff_of_subset hxu,
      initial_card,hxc,Nat.choose_one_right]
    rfl
  rw [← card_erase_add_one hm,← he]
  congr 1
  apply card_bij (fun A _ => (A ∩ X,A \ X))
  · intro A ha
    obtain ⟨hne,h'⟩ := mem_erase.mp ha
    obtain ⟨hu,hh⟩ := mem_triangle.mp h'
    obtain ⟨hau,hac⟩ := in_layer.mp hu
    have hi := three_inter hac hxc hh hne
    refine mem_product.mpr ⟨in_layer.mpr ⟨inter_subset_right,hi⟩,in_layer.mpr ⟨?_,?_⟩⟩
    · exact sdiff_subset_sdiff hau (subset_refl _)
    have hg := card_sdiff_add_card_inter A X
    change (A \ X).card = 1
    omega
  · intro A _ B _ h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    ext x
    have hu := (show x ∈ A ∩ X ↔ x ∈ B ∩ X by rw [h1])
    have hv := (show x ∈ A \ X ↔ x ∈ B \ X by rw [h2])
    simp only [mem_inter,mem_sdiff] at hu hv
    tauto
  rintro ⟨S,T⟩ h
  obtain ⟨hs,ht⟩ := mem_product.mp h
  obtain ⟨hsu,hsc⟩ := in_layer.mp hs
  obtain ⟨htu,htc⟩ := in_layer.mp ht
  change S ⊆ X at hsu
  change S.card = 2 at hsc
  change T ⊆ initialN n \ X at htu
  change T.card = 1 at htc
  obtain ⟨htu,hd⟩ := subset_sdiff.mp htu
  have h1 : (S ∪ T) ∩ X = S := by
    ext x
    simp only [mem_inter,mem_union]
    exact ⟨fun p => p.1.resolve_right fun ht' => disjoint_left.mp hd ht' p.2,
      fun h => ⟨.inl h,hsu h⟩⟩
  have h2 : (S ∪ T) \ X = T := by
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun p => p.1.resolve_left fun hs' => p.2 (hsu hs'),
      fun h => ⟨.inr h,disjoint_left.mp hd h⟩⟩
  refine ⟨S ∪ T,mem_erase.mpr ⟨?_,mem_triangle.mpr ⟨in_layer.mpr
    ⟨union_subset (hsu.trans hxu) htu,?_⟩,by rw [h1,hsc]⟩⟩,Prod.ext h1 h2⟩
  · intro hh
    rw [hh,inter_self] at h1
    rw [← h1] at hsc
    omega
  rw [card_union_of_disjoint (hd.symm.mono_left hsu),hsc,htc]

theorem tri_card {n : ℕ} {F : Finset (Finset ℕ)} (hn : 2*3 < n)
    (hs : ofTypeK n F) : F.card = hmNumber n 3 := by
  obtain ⟨X,hx,rfl⟩ := hs
  rw [tri_card_raw hx,hmNumber]
  have h1 := Nat.choose_succ_succ' (n-4) 1
  have h2 := Nat.choose_succ_succ' (n-3) 1
  have h3 := Nat.choose_succ_succ' (n-2) 1
  rw [show n-4+1 = n-3 by omega,Nat.choose_one_right] at h1
  rw [show n-3+1 = n-2 by omega,Nat.choose_one_right] at h2
  rw [show n-2+1 = n-1 by omega,Nat.choose_one_right] at h3
  norm_num only at h1 h2 h3
  change _ = (n-1).choose 2 - (n-3-1).choose 2 + 1
  rw [show n-3-1 = n-4 by omega]
  omega

theorem modelH_type {n r : ℕ} (hn : r+1 ≤ n) : ofTypeH n r (modelH n r) :=
  ⟨1,in_initial.mpr (by omega),specialC r,c_layer hn,c_no_one r,rfl⟩

theorem modelK_type {n : ℕ} (hn : 3 ≤ n) : ofTypeK n (modelK n) :=
  ⟨initialN 3,in_layer.mpr ⟨initial_mono hn,initial_card 3⟩,rfl⟩

theorem c_in_shifted {n r : ℕ} {F : Finset (Finset ℕ)} (hn : r+1 ≤ n)
    (hu : uniformFam n r F) (hs : shiftedFrom 2 n F) {A : Finset ℕ}
    (ha : A ∈ F) (ha1 : 1 ∉ A) : specialC r ∈ F := by
  refine shift_down hs hu ha (c_layer hn) ?_
  intro i hi j hj
  obtain ⟨hia,hib⟩ := mem_sdiff.mp hi
  have hin := in_initial.mp ((in_layer.mp (hu ha)).1 hia)
  have hi1 : i ≠ 1 := by rintro rfl;exact ha1 hia
  have hj' := in_C.mp (mem_sdiff.mp hj).1
  rw [in_C] at hib
  omega

theorem no_center_C {n r : ℕ} {F : Finset (Finset ℕ)} (hn : r+1 ≤ n)
    (hu : uniformFam n r F) (hs : shiftedF n F) (hns : ¬hasCenter n F) :
    specialC r ∈ F := by
  obtain ⟨A,ha,h1⟩ : ∃ A ∈ F, 1 ∉ A := by
    by_contra! hall
    exact hns ⟨1,in_initial.mpr (by omega),hall⟩
  exact c_in_shifted hn hu (fun _ _ h => hs (by omega)) ha h1

theorem flip_hits_C {n r : ℕ} {F : Finset (Finset ℕ)} (hf : uniformFam n r F)
    (hs : shiftedF n F) (hm : meetsFam F) {A : Finset ℕ} (ha : A ∈ F)
    (hne : A ≠ specialC r) (h1 : 1 ∉ A) : ¬Disjoint (flipHalf A) (specialC r) := by
  intro hd
  let k := lastHalf A
  have hk : 2 ≤ k := by
    have hp := last_positive hf hs hm ha
    have hn := last_ne_one hf hs hm ha h1
    unfold k;omega
  have h : ∀ x ∈ specialC r, x ≤ 2*k → x ∈ A := by
    intro x hx hxt
    have hn := (in_C.mp hx).1
    by_contra he
    exact disjoint_left.mp hd (mem_symmDiff.mpr (.inr ⟨in_initial.mpr ⟨by omega,hxt⟩,he⟩)) hx
  by_cases he : r+1 ≤ 2*k
  · apply hne
    symm
    exact eq_of_subset_of_card_le (fun x hx => h x hx ((in_C.mp hx).2.trans he))
      (by rw [(in_layer.mp (hf ha)).2,c_card])
  have hu : Icc 2 (2*k) ⊆ A ∩ initialN (2*k) := by
    intro x hx
    rw [mem_Icc] at hx
    exact mem_inter.mpr ⟨h x (in_C.mpr (by omega)) hx.2,in_initial.mpr (by omega)⟩
  have hcard := card_le_card hu
  rw [Nat.card_Icc, ← countAt] at hcard
  have hc : countAt A (2*k) = k := last_half _
  omega

theorem hmMap_inj {n r : ℕ} {F : Finset (Finset ℕ)} (hn : 2*r ≤ n) (hu : uniformFam n r F)
    (hs : shiftedF n F) (hm : meetsFam F) : Set.InjOn (hmMap r) ↑F := by
  intro A ha B hb he
  have h1 := (in_star.mp (starMap_star hn hu hs hm ha)).2
  have h2 := (in_star.mp (starMap_star hn hu hs hm hb)).2
  unfold hmMap at he
  split at he <;> split at he
  · exact he
  · rename_i h _
    exact (c_no_one r (h ▸ he.symm ▸ h2)).elim
  · rename_i _ h
    exact (c_no_one r (h ▸ he ▸ h1)).elim
  exact starMap_injective hu hs hm ha hb he

theorem hmMap_range {n r : ℕ} {F : Finset (Finset ℕ)} (hn : 2*r ≤ n) (hu : uniformFam n r F)
    (hs : shiftedF n F) (hm : meetsFam F) (hc : specialC r ∈ F) :
    F.image (hmMap r) ⊆ modelH n r := by
  intro B hb
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
  apply mem_hilton.mpr
  rw [hmMap]
  split
  · exact Or.inl (by assumption)
  rename_i hne
  obtain ⟨hua,h1⟩ := in_star.mp (starMap_star hn hu hs hm ha)
  refine .inr ⟨hua,h1,?_⟩
  rw [starMap]
  split
  · exact hm ha hc
  exact flip_hits_C hu hs hm ha hne (by assumption)

theorem hmMap_C_iff {n r : ℕ} {F : Finset (Finset ℕ)} (hn : 2*r ≤ n) (hu : uniformFam n r F)
    (hs : shiftedF n F) (hm : meetsFam F) :
    specialC r ∈ F.image (hmMap r) ↔ specialC r ∈ F := by
  constructor
  · intro h
    obtain ⟨A,ha,he⟩ := mem_image.mp h
    rw [hmMap] at he
    split at he
    · exact he ▸ ha
    exact (c_no_one r (he ▸ (in_star.mp (starMap_star hn hu hs hm ha)).2)).elim
  intro h
  exact mem_image.mpr ⟨specialC r,h,by simp [hmMap]⟩

theorem shifted_hm_bound {n r : ℕ} {F : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hu : uniformFam n r F) (hs : shiftedF n F) (hm : meetsFam F) (hc : specialC r ∈ F) :
    F.card ≤ hmNumber n r ∧
      (F.card = hmNumber n r ↔ F.image (hmMap r) = modelH n r) := by
  have h1 := hmMap_range hn.le hu hs hm hc
  have h2 := card_image_of_injOn (hmMap_inj hn.le hu hs hm)
  have h3 := hilton_card (by omega : 1 ≤ r) (modelH_type (by omega : r+1 ≤ n))
  rw [← h2,← h3]
  exact ⟨card_le_card h1, fun he => eq_of_subset_of_card_le h1 he.ge,congrArg card⟩

def coreFam (r : ℕ) := layer (initialN (r+1)) r

theorem core_uniform {n r : ℕ} (hn : r+1 ≤ n) : uniformFam n r (coreFam r) := by
  intro A ha
  obtain ⟨hu,hc⟩ := in_layer.mp ha
  exact in_layer.mpr ⟨hu.trans (initial_mono hn),hc⟩

theorem core_nocenter {r n : ℕ} {F : Finset (Finset ℕ)} (hc : coreFam r ⊆ F) :
    ¬hasCenter n F := by
  rintro ⟨i,hi,h⟩
  have he : ∀ j ∈ initialN (r+1), (initialN (r+1)).erase j ∈ F := by
    intro j hj
    exact hc (in_layer.mpr ⟨erase_subset _ _,by rw [card_erase_of_mem hj,initial_card];omega⟩)
  by_cases h' : i ∈ initialN (r+1)
  · exact notMem_erase i _ (h _ (he i h'))
  exact h' (mem_erase.mp (h _ (he 1 (in_initial.mpr (by omega))))).2

theorem core_closed {r i j : ℕ} (h1 : 1 ≤ j) (hj : j < i)
    {A : Finset ℕ} (ha : A ∈ coreFam r) : moveS i j A ∈ coreFam r := by
  obtain ⟨hu,hc⟩ := in_layer.mp ha
  refine in_layer.mpr ⟨?_,(move_card _ _ _).trans hc⟩
  rw [move_formula]
  split
  · rename_i ht
    exact insert_subset (in_initial.mpr ⟨h1,hj.le.trans (in_initial.mp (hu ht.1)).2⟩)
      ((erase_subset _ _).trans hu)
  exact hu

theorem core_preserved {n r : ℕ} {F G : Finset (Finset ℕ)} (hp : movePath 1 n F G)
    (hc : coreFam r ⊆ F) : coreFam r ⊆ G := by
  induction hp with
  | refl => exact hc
  | tail h he ih =>
    obtain ⟨i,j,h1,hj,hn,rfl⟩ := he
    exact fun _ ha => in_move.mpr (.inl ⟨ih ha,ih (core_closed h1 hj ha)⟩)

theorem core_of_C {n r : ℕ} {F : Finset (Finset ℕ)} (hn : r+1 ≤ n)
    (hu : uniformFam n r F) (hs : shiftedF n F) (hc : specialC r ∈ F) : coreFam r ⊆ F := by
  intro B hb
  refine shift_down hs hu hc (core_uniform hn hb) ?_
  intro i hi j hj
  have hi' := in_C.mp (mem_sdiff.mp hi).1
  have hj' := in_initial.mp ((in_layer.mp hb).1 (mem_sdiff.mp hj).1)
  have hh := (mem_sdiff.mp hj).2
  rw [in_C] at hh
  omega

def reading_13 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2*r < n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → shiftedF n F → meetsFam F → ¬hasCenter n F →
    specialC r ∈ F ∧ coreFam r ⊆ F ∧ Set.InjOn (hmMap r) ↑F ∧
    F.image (hmMap r) ⊆ modelH n r ∧ F.card ≤ hmNumber n r ∧
    (F.card = hmNumber n r ↔ F.image (hmMap r) = modelH n r)

theorem prove_reading_13 : reading_13 := by
  intro n r hr hn F hu hs hm hc
  have h := no_center_C (by omega) hu hs hc
  exact ⟨h,core_of_C (by omega) hu hs h,hmMap_inj hn.le hu hs hm,
    hmMap_range hn.le hu hs hm h,shifted_hm_bound hr hn hu hs hm h⟩

def hPeak (n r : ℕ) := insert 1 (insert (r+1) (tailBlock n (r-2)))

theorem hPeak_mem {n r : ℕ} (hr : 2 ≤ r) (hn : 2*r < n) :
    hPeak n r ∈ modelH n r := by
  have h1 : 1 ∉ insert (r+1) (tailBlock n (r-2)) := by rw [mem_insert,tail_mem];omega
  have h2 : r+1 ∉ tailBlock n (r-2) := by rw [tail_mem];omega
  have hh : insert (r+1) (tailBlock n (r-2)) ∈ layer (initialN n) (r-1) := by
    apply add_to_layer (by omega) _ h2 (in_initial.mpr (by omega))
    rw [show r-1-1 = r-2 by omega]
    exact tail_layer (by omega)
  exact mem_hilton.mpr (.inr ⟨add_to_layer (by omega) hh h1 (in_initial.mpr (by omega)),
    mem_insert_self _ _,not_disjoint_iff.mpr
      ⟨r+1,mem_insert_of_mem (mem_insert_self _ _),in_C.mpr (by omega)⟩⟩)

theorem hPeak_last {n r : ℕ} (hr : 3 ≤ r) (hn : 2*r < n) :
    lastHalf (hPeak n r) = 1 ∨ (r = 3 ∧ lastHalf (hPeak n r) = 2) := by
  let k := lastHalf (hPeak n r)
  have h1 : 1 ∈ hPeak n r := mem_insert_self _ _
  have hl : 1 ≤ k := last_ge (A := hPeak n r) (k := 1)
    (card_pos.mpr ⟨1,mem_inter.mpr ⟨h1,in_initial.mpr (by decide)⟩⟩)
  have hc := (hm_or (modelH_type (by omega : r+1 ≤ n))).resolve_right (by omega)
  have hk : k ≤ r := (last_bound _).trans (in_layer.mp (hc.1 (hPeak_mem (by omega) hn))).2.le
  have hstep := count_insert_le (tailBlock n (r-2)) (r+1) (2*k)
  have hi := count_insert_le (insert (r+1) (tailBlock n (r-2))) 1 (2*k)
  rw [tail_count (by omega) (by omega)] at hstep
  have hval : countAt (insert 1 (insert (r+1) (tailBlock n (r-2)))) (2*k) = k :=
    last_half _
  change k = 1 ∨ (r = 3 ∧ k = 2)
  by_cases h2 : r+1 ≤ 2*k
  · omega
  have ha : r+1 ∉ initialN (2*k) := by rw [in_initial];omega
  have he : countAt (insert (r+1) (tailBlock n (r-2))) (2*k) =
      countAt (tailBlock n (r-2)) (2*k) := by
    rw [countAt,insert_inter_of_notMem ha,countAt]
  rw [he,tail_count (by omega) (by omega)] at hi
  omega

theorem hPeak_force {n r : ℕ} {F : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hu : uniformFam n r F) (hs : shiftedF n F) (hc : specialC r ∈ F) (hp : hPeak n r ∈ F) :
    modelH n r ⊆ F := by
  intro B hb
  rcases mem_hilton.mp hb with rfl|⟨hb,h1,hh⟩
  · exact hc
  obtain ⟨x,hx,hxc⟩ := not_disjoint_iff.mp hh
  rw [in_C] at hxc
  have ha : insert 1 (insert x (tailBlock n (r-2))) ∈ F := by
    by_cases he : x = r+1
    · rw [he];exact hp
    have hx' : x ∉ hPeak n r := by
      rw [hPeak,mem_insert,mem_insert,tail_mem]
      omega
    have h := shifted_mem hs hp (show 1 ≤ x by omega) (show x < r+1 by omega)
      (by omega) (mem_insert_of_mem (mem_insert_self _ _)) hx'
    have ht : r+1 ∉ tailBlock n (r-2) := by rw [tail_mem];omega
    rw [hPeak,erase_insert_of_ne (by omega : 1 ≠ r+1),erase_insert ht,insert_comm] at h
    exact h
  refine tail_dominates (k := r-2) hs hu ha hb
    ((subset_insert _ _).trans (subset_insert _ _)) ?_
  intro y hy hy'
  simp only [mem_insert] at hy
  rcases hy with rfl|rfl|hy
  · exact (hy' h1).elim
  · exact (hy' hx).elim
  exact hy

theorem hPeak_two {n : ℕ} : hPeak n 2 ∈ coreFam 2 := by
  have he : tailBlock n (2-2) = ∅ := by
    ext i
    rw [tail_mem]
    simp
  rw [hPeak,he]
  decide

theorem hPeak_flip_three {n : ℕ} (hn : 2*3 < n) (hk : lastHalf (hPeak n 3) = 2) :
    flipHalf (hPeak n 3) = {2,3,n} := by
  rw [flipHalf,hk,hPeak]
  ext x
  simp only [mem_symmDiff,mem_insert,mem_singleton,in_initial,tail_mem]
  omega

theorem triangle_force {n : ℕ} {F : Finset (Finset ℕ)} (hn : 2*3 < n)
    (hu : uniformFam n 3 F) (hs : shiftedF n F) (hp : {2,3,n} ∈ F) : modelK n ⊆ F := by
  intro B hb
  obtain ⟨hb',hh⟩ := mem_triangle.mp hb
  obtain ⟨hbu,hbc⟩ := in_layer.mp hb'
  have hsm : (B \ initialN 3).card ≤ 1 := by
    have h := card_sdiff_add_card_inter B (initialN 3)
    omega
  obtain ⟨y,hy,hyn,hsub⟩ : ∃ y, 3 < y ∧ y ≤ n ∧ B \ initialN 3 ⊆ {y} := by
    by_cases h : (B \ initialN 3).Nonempty
    · obtain ⟨y,hy⟩ := h
      obtain ⟨hyb,hy'⟩ := mem_sdiff.mp hy
      have hyo := in_initial.mp (hbu hyb)
      rw [in_initial] at hy'
      exact ⟨y,by omega,hyo.2,fun t ht => mem_singleton.mpr ((card_le_one_iff.mp hsm) ht hy)⟩
    exact ⟨n,by omega,le_rfl,fun t ht => (h ⟨t,ht⟩).elim⟩
  have hyF : ({2,3,y} : Finset ℕ) ∈ F := by
    by_cases h : y = n
    · rw [h];exact hp
    have hny : y ∉ ({2,3,n} : Finset ℕ) := by simp only [mem_insert,mem_singleton];omega
    have ht := shifted_mem hs hp (by omega : 1 ≤ y) (by omega : y < n) le_rfl
      (by simp : n ∈ ({2,3,n} : Finset ℕ)) hny
    rw [show insert y (({2,3,n} : Finset ℕ).erase n) = {2,3,y} by
      ext x;simp only [mem_insert,mem_erase,mem_singleton];omega] at ht
    exact ht
  refine shift_down hs hu hyF hb' ?_
  intro i hi j hj
  have h1 := (mem_sdiff.mp hi).1
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  have h2 := in_initial.mp (hbu hj)
  have h3 : j ≤ 3 := by
    by_contra! he
    have he' := hsub (mem_sdiff.mpr ⟨hj,by rw [in_initial];omega⟩)
    exact hj' (mem_insert_of_mem (mem_insert_of_mem he'))
  simp only [mem_insert,mem_singleton] at h1 hj'
  omega

def previousFact14 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2*r < n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → shiftedF n F → meetsFam F →
    F.image (hmMap r) = modelH n r →
    F = modelH n r ∨ (r = 3 ∧ F = modelK n)

theorem prove_previousFact14 : previousFact14 := by
  intro n r hr hn F hu hs hm he
  have hc : specialC r ∈ F := (hmMap_C_iff hn.le hu hs hm).mp
    (by rw [he];exact mem_insert_self _ _)
  have hcard : F.card = (modelH n r).card := by
    rw [← he,card_image_of_injOn (hmMap_inj hn.le hu hs hm)]
  by_cases hp : hPeak n r ∈ F
  · exact Or.inl (eq_of_subset_of_card_le (hPeak_force hr hn hu hs hc hp) hcard.le).symm
  have hr' : 3 ≤ r := by
    by_contra! h
    obtain rfl : r = 2 := by omega
    exact hp (core_of_C (by omega) hu hs hc (hPeak_two (n := n)))
  have hmp : hPeak n r ∈ F.image (hmMap r) := by rw [he];exact hPeak_mem hr hn
  have hstar : hPeak n r ∈ F.image starMap := by
    obtain ⟨A,ha,h⟩ := mem_image.mp hmp
    rw [hmMap] at h
    split at h
    · exact (hp (h ▸ ha)).elim
    exact mem_image.mpr ⟨A,ha,h⟩
  rcases hPeak_last hr' hn with h|⟨rfl,h⟩
  · exact (hp (initial_star_hit hu hs hm hstar h)).elim
  have hf := ((prove_previousFact6 n 3 (by decide) hn.le F hu hs hm).2 _
    (mem_sdiff.mpr ⟨hstar,hp⟩)).1
  rw [hPeak_flip_three hn h] at hf
  refine Or.inr ⟨rfl,(eq_of_subset_of_card_le (triangle_force hn hu hs hf) ?_).symm⟩
  rw [hcard,tri_card hn (modelK_type (by omega)),hilton_card (by decide)
    (modelH_type (by omega : 3+1 ≤ n))]

def swapS (i j : ℕ) (A : Finset ℕ) := A.image (Equiv.swap i j)

def swapF (i j : ℕ) (F : Finset (Finset ℕ)) := F.image (swapS i j)

theorem in_swapS {i j x : ℕ} {A : Finset ℕ} :
    x ∈ swapS i j A ↔ Equiv.swap i j x ∈ A := by
  simp only [swapS,mem_image,Equiv.swap_apply_eq_iff (w := x),exists_eq_right]

theorem swapS_twice (i j : ℕ) : Function.Involutive (swapS i j) := by
  intro A
  ext x
  rw [in_swapS,in_swapS,Equiv.swap_apply_self]

theorem in_swapF {i j : ℕ} {A : Finset ℕ} {F : Finset (Finset ℕ)} :
    A ∈ swapF i j F ↔ swapS i j A ∈ F := by
  rw [swapF,mem_image]
  constructor
  · rintro ⟨B,hb,rfl⟩
    rwa [swapS_twice]
  exact fun h => ⟨_,h,swapS_twice _ _ _⟩

theorem swapF_twice (i j : ℕ) (F : Finset (Finset ℕ)) : swapF i j (swapF i j F) = F := by
  ext A
  rw [in_swapF,in_swapF,swapS_twice]

theorem swapF_card (i j : ℕ) (F : Finset (Finset ℕ)) : (swapF i j F).card = F.card :=
  card_image_of_injective _ (swapS_twice i j).injective

theorem swap_initial {n i j x : ℕ} (hi : i ∈ initialN n) (hj : j ∈ initialN n) :
    Equiv.swap i j x ∈ initialN n ↔ x ∈ initialN n := by
  by_cases h : x = i
  · subst x;simp [hi,hj]
  by_cases k : x = j
  · subst x;simp [hi,hj]
  rw [Equiv.swap_apply_of_ne_of_ne h k]

theorem swap_layer {n r i j : ℕ} {A : Finset ℕ} (hi : i ∈ initialN n) (hj : j ∈ initialN n) :
    swapS i j A ∈ layer (initialN n) r ↔ A ∈ layer (initialN n) r := by
  rw [in_layer,in_layer,swapS,card_image_of_injective _ (Equiv.swap _ _).injective,
    image_subset_iff]
  simp only [swap_initial hi hj]
  rfl

theorem swap_uniform {n r i j : ℕ} {F : Finset (Finset ℕ)}
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hu : uniformFam n r F) :
    uniformFam n r (swapF i j F) :=
  fun _ ha => (swap_layer hi hj).mp (hu (in_swapF.mp ha))

theorem swap_meets {i j : ℕ} {F : Finset (Finset ℕ)} (hm : meetsFam F) :
    meetsFam (swapF i j F) := by
  intro A ha B hb
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp (hm (in_swapF.mp ha) (in_swapF.mp hb))
  exact not_disjoint_iff.mpr ⟨_,in_swapS.mp hx,in_swapS.mp hx'⟩

theorem swap_nocenter {n i j : ℕ} {F : Finset (Finset ℕ)}
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (h : ¬hasCenter n F) :
    ¬hasCenter n (swapF i j F) := by
  rintro ⟨x,hx,hc⟩
  exact h ⟨_,(swap_initial hi hj).mpr hx,fun A ha =>
    in_swapS.mp (hc _ (mem_image_of_mem (swapS i j) ha))⟩

theorem swap_inter {i j : ℕ} {A X : Finset ℕ} :
    (swapS i j A ∩ swapS i j X).card = (A ∩ X).card := by
  rw [swapS,swapS,← image_inter _ _ (Equiv.swap i j).injective,
    card_image_of_injective _ (Equiv.swap i j).injective]

theorem swap_triangle {n i j : ℕ} (hi : i ∈ initialN n) (hj : j ∈ initialN n)
    (X : Finset ℕ) : swapF i j (triangle n X) = triangle n (swapS i j X) := by
  ext A
  rw [in_swapF,mem_triangle,mem_triangle,swap_layer hi hj,
    ← swap_inter (A := A) (i := i) (j := j) (X := swapS i j X),swapS_twice]

theorem pair_swap_notdisj {i j : ℕ} {A X : Finset ℕ} :
    ¬ Disjoint (swapS i j A) X ↔ ¬ Disjoint A (swapS i j X) := by
  rw [not_disjoint_iff,not_disjoint_iff]
  constructor
  · rintro ⟨x,ha,hx⟩
    exact ⟨_,in_swapS.mp ha,in_swapS.mpr (by rwa [Equiv.swap_apply_self])⟩
  rintro ⟨x,ha,hx⟩
  exact ⟨_,in_swapS.mpr (by rwa [Equiv.swap_apply_self]),in_swapS.mp hx⟩

theorem swap_hilton {n r i j z : ℕ} (hi : i ∈ initialN n) (hj : j ∈ initialN n)
    (X : Finset ℕ) :
    swapF i j (hilton n r z X) = hilton n r (Equiv.swap i j z) (swapS i j X) := by
  ext A
  rw [in_swapF,mem_hilton,mem_hilton,swap_layer hi hj,in_swapS,pair_swap_notdisj,
    (swapS_twice i j).eq_iff]

theorem swap_typeK {n i j : ℕ} {F : Finset (Finset ℕ)} (hi : i ∈ initialN n)
    (hj : j ∈ initialN n) (h : ofTypeK n F) : ofTypeK n (swapF i j F) := by
  obtain ⟨X,hx,rfl⟩ := h
  exact ⟨_,(swap_layer hi hj).mpr hx,swap_triangle hi hj X⟩

theorem swap_typeH {n r i j : ℕ} {F : Finset (Finset ℕ)} (hi : i ∈ initialN n)
    (hj : j ∈ initialN n) (h : ofTypeH n r F) : ofTypeH n r (swapF i j F) := by
  obtain ⟨z,hz,X,hx,hz',rfl⟩ := h
  exact ⟨_,(swap_initial hi hj).mpr hz,_,(swap_layer hi hj).mpr hx,
    by rw [in_swapS,Equiv.swap_apply_self];exact hz',swap_hilton hi hj X⟩

theorem swap_fixed {i j : ℕ} {A : Finset ℕ} (h : i ∈ A ↔ j ∈ A) : swapS i j A = A := by
  ext x
  rw [in_swapS]
  by_cases h1 : x = i
  · subst x;rw [Equiv.swap_apply_left];exact h.symm
  by_cases h2 : x = j
  · subst x;rw [Equiv.swap_apply_right];exact h
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem swap_one {i j : ℕ} {A : Finset ℕ} (hi : i ∈ A) (hj : j ∉ A) :
    swapS i j A = insert j (A.erase i) := by
  have h : swapS i j (A.erase i) = A.erase i := swap_fixed
    (iff_of_false (notMem_erase _ _) (notMem_mono (erase_subset _ _) hj))
  calc
    _ = swapS i j (insert i (A.erase i)) := by rw [insert_erase hi]
    _ = _ := by rw [swapS,image_insert,Equiv.swap_apply_left,← swapS,h]

def activePart (n r i j : ℕ) (G : Finset (Finset ℕ)) (A : Finset ℕ) : Prop :=
  A ∈ layer (dropPair (initialN n) i j) (r-1) ∧ insert j A ∈ G ∧ insert i A ∉ G

def linkedParts (L : Finset ℕ → Prop) : Prop :=
  ∀ P : Finset ℕ → Prop,
    (∀ A B, L A → L B → Disjoint A B → P A → P B) →
    ∀ A B, L A → L B → P A → P B

theorem parts_congr {L L' : Finset ℕ → Prop} (h : ∀ A, L A ↔ L' A) (hl : linkedParts L') :
    linkedParts L := by
  rwa [show L = L' from funext fun A => propext (h A)]

theorem swap_other {i j : ℕ} {A : Finset ℕ} (hi : i ∉ A) (hj : j ∈ A) :
    swapS i j A = insert i (A.erase j) := by
  rw [swapS, Equiv.swap_comm,← swapS,swap_one hj hi]

theorem active_witness {n r i j : ℕ} {F : Finset (Finset ℕ)}
    (hu : uniformFam n r F) (h : F ≠ moveF i j F) :
    ∃ A, activePart n r i j (moveF i j F) A ∧ insert i A ∈ F := by
  obtain ⟨B,hb⟩ := sdiff_nonempty.mpr (show ¬ F ⊆ moveF i j F from
    fun he => h (eq_of_subset_of_card_le he (moveF_card i j F).le))
  obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
  obtain ⟨hi,hj,_⟩ := pre_both hb hb'
  refine ⟨B.erase i,⟨mem_face.mpr ⟨remove_from_layer (hu hb) hi,notMem_erase _ _,
    notMem_mono (erase_subset _ _) hj⟩,?_,by rwa [insert_erase hi]⟩,by rwa [insert_erase hi]⟩
  have hh := moved_in hb i j
  rwa [move_formula,ite_eq_left ⟨hi,hj⟩] at hh

theorem all_back {n r i j : ℕ} {F : Finset (Finset ℕ)} (hj : j ∈ initialN n)
    (hu : uniformFam n r F)
    (h : ∀ A, activePart n r i j (moveF i j F) A → insert i A ∈ F) :
    F = swapF i j (moveF i j F) := by
  symm
  apply eq_of_subset_of_card_le _ (by rw [swapF_card,moveF_card])
  rw [swapF,image_subset_iff]
  intro A ha
  by_cases hi : i ∈ A
  · have hA := move_original ha (Or.inl hi)
    by_cases hj' : j ∈ A
    · rwa [swap_fixed (iff_of_true hi hj')]
    have hl := ((in_move.mp ha).resolve_right (fun e => e.1 hA)).2
    rw [move_formula,ite_eq_left ⟨hi,hj'⟩] at hl
    rwa [swap_one hi hj']
  by_cases hj' : j ∈ A
  · rw [swap_other hi hj']
    by_cases he : insert i (A.erase j) ∈ moveF i j F
    · exact move_original he (Or.inl (mem_insert_self _ _))
    exact h _ ⟨mem_face.mpr ⟨remove_from_layer (moveF_uniform hj hu ha) hj',
      notMem_mono (erase_subset _ _) hi,notMem_erase _ _⟩,by rwa [insert_erase hj'],he⟩
  rw [swap_fixed (iff_of_false hi hj')]
  exact move_original ha (Or.inr hj')

theorem pre_linked {n r i j : ℕ} {F G : Finset (Finset ℕ)} (hne : i ≠ j)
    (hj : j ∈ initialN n) (hu : uniformFam n r F) (hm : meetsFam F) (he : moveF i j F = G)
    (hl : linkedParts (activePart n r i j G)) :
    F = G ∨ F = swapF i j G := by
  subst G
  by_cases h : F = moveF i j F
  · exact .inl h
  obtain ⟨A,ha,hf⟩ := active_witness hu h
  right
  apply all_back hj hu
  intro B hb
  refine hl (fun C => insert i C ∈ F) ?_ A B ha hb hf
  intro C D hc hd hcd hf'
  exact pre_disjoint hm hne hf' hd.2.1 (mem_face.mp hc.1).2.2
    (mem_face.mp hd.1).2.1 (mem_face.mp hd.1).2.2 hcd

def mixedPart (M Y : Finset ℕ) (s : ℕ) (A : Finset ℕ) :=
  A ∈ layer M s ∧ ¬ Disjoint A Y ∧ ¬ Y ⊆ A

theorem part_bridge {M Y A B : Finset ℕ} {s x y : ℕ}
    (hs : 1 ≤ s) (hm : 2*s+1 ≤ M.card) (hy : y ∈ M) (hyy : y ∈ Y)
    (hx : x ∈ Y) (hxa : x ∈ A) (hya : y ∉ A) (hyb : y ∉ B) (hc : (A ∪ B).card ≤ s+1) :
    ∃ T, mixedPart M Y s T ∧ Disjoint A T ∧ Disjoint B T := by
  have hle : M.card ≤ (M \ (A ∪ B)).card + (A ∪ B).card := card_le_card_sdiff_add_card
  have hy' : y ∈ M \ (A ∪ B) :=
    mem_sdiff.mpr ⟨hy,by simp only [mem_union];tauto⟩
  obtain ⟨T,hyT,hsT,hcT⟩ := exists_subsuperset_card_eq (n := s) (singleton_subset_iff.mpr hy')
    (by rw [card_singleton];exact hs) (by omega)
  have ha : Disjoint A T :=
    disjoint_right.mpr fun _ ht h => (mem_sdiff.mp (hsT ht)).2 (mem_union_left _ h)
  exact ⟨T,⟨in_layer.mpr ⟨hsT.trans sdiff_subset,hcT⟩,
    not_disjoint_iff.mpr ⟨_,singleton_subset_iff.mp hyT,hyy⟩,
    fun h => disjoint_left.mp ha hxa (h hx)⟩,ha,
    disjoint_right.mpr fun _ ht h => (mem_sdiff.mp (hsT ht)).2 (mem_union_right _ h)⟩

theorem mixed_transfer {M Y A B : Finset ℕ} {s x y : ℕ} {P : Finset ℕ → Prop}
    (hs : 1 ≤ s) (hm : 2*s+1 ≤ M.card) (hy : Y ⊆ M)
    (hP : ∀ C D, mixedPart M Y s C → mixedPart M Y s D → Disjoint C D → P C → P D)
    (ha : A ∈ layer M s) (hb : B ∈ layer M s)
    (hx : x ∈ Y) (hxa : x ∈ A) (hxb : x ∈ B)
    (hyy : y ∈ Y) (hya : y ∉ A) (hyb : y ∉ B) (hp : P A) : P B := by
  have hA : A.erase x ∈ layer (dropPair M x y) (s-1) :=
    mem_face.mpr ⟨remove_from_layer ha hxa,notMem_erase _ _,notMem_mono (erase_subset _ _) hya⟩
  have hB : B.erase x ∈ layer (dropPair M x y) (s-1) :=
    mem_face.mpr ⟨remove_from_layer hb hxb,notMem_erase _ _,notMem_mono (erase_subset _ _) hyb⟩
  have add : ∀ C ∈ layer (dropPair M x y) (s-1),
      mixedPart M Y s (insert x C) ∧ y ∉ insert x C := by
    intro C hc
    obtain ⟨hc',hn,hn'⟩ := mem_face.mp hc
    have hny : y ∉ insert x C := by
      rw [mem_insert]
      exact not_or.mpr ⟨fun h => hya (h ▸ hxa),hn'⟩
    exact ⟨⟨add_to_layer hs hc' hn (hy hx),not_disjoint_iff.mpr ⟨x,mem_insert_self _ _,hx⟩,
      fun h => hny (h hyy)⟩,hny⟩
  rw [← insert_erase hxb]
  apply exchange_transport (P := fun C => P (insert x C)) hA hB (by rwa [insert_erase hxa])
  intro C D he hpc
  obtain ⟨hc,hyc⟩ := add C he.1
  obtain ⟨hd,hyd⟩ := add D he.2.1
  have hh : (insert x C ∪ insert x D).card ≤ s+1 := by
    rw [show insert x C ∪ insert x D = insert x (C ∪ D) by ext t;simp only [mem_union,mem_insert];tauto]
    have hle := card_insert_le x (C ∪ D)
    rw [neighbor_union he] at hle
    omega
  obtain ⟨T,ht,hct,hdt⟩ := part_bridge hs hm (hy hyy) hyy hx (mem_insert_self _ _) hyc hyd hh
  exact hP T _ ht hd hdt.symm (hP _ T hc ht hct hpc)

theorem thin_part {M Y V : Finset ℕ} {s x : ℕ} (hs : 1 ≤ s) (hy : Y ⊆ M)
    (h2 : 2 ≤ Y.card) (hx : x ∈ Y) (hv : V ∈ layer (M \ Y) (s-1)) :
    mixedPart M Y s (insert x V) := by
  obtain ⟨hv,hc⟩ := in_layer.mp hv
  obtain ⟨y,hy',hne⟩ := exists_mem_ne h2 x
  have hn : x ∉ V := fun h => (mem_sdiff.mp (hv h)).2 hx
  refine ⟨add_to_layer hs (in_layer.mpr ⟨hv.trans sdiff_subset,hc⟩) hn (hy hx),
    not_disjoint_iff.mpr ⟨x,mem_insert_self _ _,hx⟩,?_⟩
  intro hh
  exact (mem_sdiff.mp (hv ((mem_insert.mp (hh hy')).resolve_left hne))).2 hy'

theorem thin_disjoint {M Y V W : Finset ℕ} {s x z : ℕ} (hx : x ∈ Y) (hz : z ∈ Y) (hne : x ≠ z)
    (hv : V ∈ layer (M \ Y) s) (hw : W ∈ layer (M \ Y) s) (hd : Disjoint V W) :
    Disjoint (insert x V) (insert z W) := by
  rw [disjoint_insert_left,disjoint_insert_right,mem_insert]
  exact ⟨not_or.mpr ⟨hne,fun h => (mem_sdiff.mp ((in_layer.mp hw).1 h)).2 hx⟩,
    fun h => (mem_sdiff.mp ((in_layer.mp hv).1 h)).2 hz,hd⟩

theorem thin_transport {M Y V : Finset ℕ} {s x z : ℕ} {P : Finset ℕ → Prop}
    (hs : 1 ≤ s) (hm : 2*s+1 ≤ M.card) (hy : Y ⊆ M)
    (h2 : 2 ≤ Y.card) (hsy : s ≤ Y.card)
    (hP : ∀ C D, mixedPart M Y s C → mixedPart M Y s D → Disjoint C D → P C → P D)
    (hx : x ∈ Y) (hz : z ∈ Y) (hv : V ∈ layer (M \ Y) (s-1))
    (hp : P (insert x V)) : P (insert z V) := by
  by_cases he : x = z
  · rwa [← he]
  have hxv := thin_part hs hy h2 hx hv
  have hzv := thin_part hs hy h2 hz hv
  obtain ⟨hvu,hvc⟩ := in_layer.mp hv
  by_cases h3 : 2 < Y.card
  · obtain ⟨y,hy',hne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x,z} : Finset ℕ).card < Y.card by rw [card_pair he];exact h3)
    simp only [mem_insert,mem_singleton,not_or] at hne
    have hyn : y ∉ V := fun h => (mem_sdiff.mp (hvu h)).2 hy'
    have h1 : y ∉ insert x V := by simp [hne.1,hyn]
    have h2' : y ∉ insert z V := by simp [hne.2,hyn]
    have hul : (insert x V ∪ insert z V).card ≤ s+1 := by
      rw [show insert x V ∪ insert z V = insert x (insert z V) by
        ext t;simp only [mem_union,mem_insert];tauto]
      have h := card_insert_le x (insert z V)
      rw [(in_layer.mp hzv.1).2] at h
      exact h
    obtain ⟨T,ht,h1t,h2t⟩ := part_bridge hs hm (hy hy') hy' hx (mem_insert_self _ _) h1 h2' hul
    exact hP T _ ht hzv h2t.symm (hP _ T hxv ht h1t hp)
  have ho := card_sdiff_of_subset hy
  have hh := card_sdiff_of_subset hvu
  obtain ⟨W,hw,hwc⟩ := exists_subset_card_eq (show s-1 ≤ ((M \ Y) \ V).card by omega)
  obtain ⟨hw',hwv⟩ := subset_sdiff.mp hw
  have hwo := in_layer.mpr ⟨hw',hwc⟩
  have huw := card_sdiff_of_subset (union_subset hvu hw')
  have huc := card_union_of_disjoint hwv.symm
  obtain ⟨U,hu,huc'⟩ := exists_subset_card_eq (show s-1 ≤ ((M \ Y) \ (V ∪ W)).card by omega)
  obtain ⟨hu',huw'⟩ := subset_sdiff.mp hu
  obtain ⟨huv,huw''⟩ := disjoint_union_right.mp huw'
  have huo := in_layer.mpr ⟨hu',huc'⟩
  have hzw := thin_part hs hy h2 hz hwo
  have hxu := thin_part hs hy h2 hx huo
  have hp' := hP _ _ hxv hzw (thin_disjoint hx hz he hv hwo hwv.symm) hp
  have hp'' := hP _ _ hzw hxu (thin_disjoint hz hx (Ne.symm he) hwo huo huw''.symm) hp'
  exact hP _ _ hxu hzv (thin_disjoint hx hz he huo hv huv) hp''

theorem mixed_linked {M Y : Finset ℕ} {s : ℕ} (hs : 1 ≤ s) (hm : 2*s+1 ≤ M.card)
    (hy : Y ⊆ M) (hsy : s ≤ Y.card) (hys : Y.card ≤ s+1) :
    linkedParts (mixedPart M Y s) := by
  intro P hP A B ha hb hp
  obtain ⟨x,hxa,hx⟩ := not_disjoint_iff.mp ha.2.1
  obtain ⟨y,hyA⟩ := sdiff_nonempty.mpr ha.2.2
  obtain ⟨hyy,hya⟩ := mem_sdiff.mp hyA
  obtain ⟨z,hzb,hz⟩ := not_disjoint_iff.mp hb.2.1
  obtain ⟨w,hwB⟩ := sdiff_nonempty.mpr hb.2.2
  obtain ⟨hww,hwb⟩ := mem_sdiff.mp hwB
  have h2 : 2 ≤ Y.card := by
    by_contra! h
    have e := card_le_one_iff.mp (show Y.card ≤ 1 by omega) hx hyy
    exact hya (e ▸ hxa)
  have ho := card_sdiff_of_subset hy
  obtain ⟨V,hv,hvc⟩ := exists_subset_card_eq (show s-1 ≤ (M \ Y).card by omega)
  have hl := in_layer.mpr ⟨hv,hvc⟩
  have hy' : y ∉ insert x V := by
    rw [mem_insert]
    exact not_or.mpr ⟨fun e => hya (e ▸ hxa),fun h => (mem_sdiff.mp (hv h)).2 hyy⟩
  have hw' : w ∉ insert z V := by
    rw [mem_insert]
    exact not_or.mpr ⟨fun e => hwb (e ▸ hzb),fun h => (mem_sdiff.mp (hv h)).2 hww⟩
  have hp' := mixed_transfer hs hm hy hP ha.1 (thin_part hs hy h2 hx hl).1 hx hxa
    (mem_insert_self _ _) hyy hya hy' hp
  have hp'' := thin_transport hs hm hy h2 hsy hP hx hz hl hp'
  exact mixed_transfer hs hm hy hP (thin_part hs hy h2 hz hl).1 hb.1 hz
    (mem_insert_self _ _) hzb hww hw' hwb hp''

theorem inserted_inter_count {i : ℕ} {A X : Finset ℕ} (ha : i ∉ A) :
    (insert i A ∩ X).card = (A ∩ X).card + (if i ∈ X then 1 else 0) := by
  by_cases h : i ∈ X
  · rw [insert_inter_of_mem h,card_insert_of_notMem (notMem_mono inter_subset_left ha),
      ite_eq_left h]
  rw [insert_inter_of_notMem h,ite_eq_right h,add_zero]

theorem mixed_two {A X : Finset ℕ} {j : ℕ} (hc : X.card = 3) (hj : j ∈ X) (hja : j ∉ A) :
    (¬ Disjoint A (X.erase j) ∧ ¬ X.erase j ⊆ A) ↔ (A ∩ X).card = 1 := by
  have h : A ∩ X.erase j = A ∩ X := by
    rw [inter_erase,erase_eq_of_notMem (notMem_mono inter_subset_left hja)]
  have he : X.erase j ⊆ A ↔ (X.erase j).card ≤ (A ∩ X.erase j).card := by
    constructor
    · intro h'
      rw [inter_eq_right.mpr h']
    exact fun h' => inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right h')
  rw [not_disjoint_iff_nonempty_inter,← card_pos,he,h,card_erase_of_mem hj,hc]
  omega

theorem activeK {n i j : ℕ} {X A : Finset ℕ} (hi : i ∈ initialN n) (hj : j ∈ initialN n)
    (hx : X ∈ layer (initialN n) 3) :
    activePart n 3 i j (triangle n X) A ↔
      (j ∈ X ∧ i ∉ X) ∧ mixedPart (dropPair (initialN n) i j) (X.erase j) 2 A := by
  by_cases ha : A ∈ layer (dropPair (initialN n) i j) 2
  · obtain ⟨ha',hai,haj⟩ := mem_face.mp ha
    have hjl := add_to_layer (r := 3) (by decide) ha' haj hj
    have hil := add_to_layer (r := 3) (by decide) ha' hai hi
    simp only [activePart,mixedPart,show 3-1 = (2 : ℕ) by decide,ha,mem_triangle,hjl,hil,
      true_and,inserted_inter_count haj,inserted_inter_count hai]
    by_cases hjx : j ∈ X
    · rw [mixed_two (in_layer.mp hx).2 hjx haj,ite_eq_left hjx]
      by_cases hix : i ∈ X <;> simp [hix,hjx]
      all_goals simp only [← card_pos,← card_eq_zero]; omega
    rw [ite_eq_right hjx]
    by_cases hix : i ∈ X <;> simp [hix,hjx]
    all_goals try rw [← card_eq_zero]
    all_goals omega
  simp only [activePart,mixedPart,show 3-1 = (2 : ℕ) by decide,ha,false_and,and_false]

theorem linkedK {n i j : ℕ} {X : Finset ℕ} (hn : 2*3 < n)
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hx : X ∈ layer (initialN n) 3) :
    linkedParts (activePart n 3 i j (triangle n X)) := by
  by_cases hp : j ∈ X ∧ i ∉ X
  · apply parts_congr (L' := mixedPart (dropPair (initialN n) i j) (X.erase j) 2)
    · exact fun A => (activeK hi hj hx).trans (and_iff_right hp)
    have h' : X.erase j ∈ layer (dropPair (initialN n) i j) 2 :=
      mem_face.mpr ⟨remove_from_layer hx hp.1,notMem_mono (erase_subset _ _) hp.2,notMem_erase _ _⟩
    obtain ⟨h1,h2⟩ := in_layer.mp h'
    exact mixed_linked (by decide) (dropPair_large n 3 i j hn (by decide)) h1 h2.ge (by omega)
  intro P _ A _ ha
  exact (hp ((activeK hi hj hx).mp ha).1).elim

theorem self_move (i : ℕ) (F : Finset (Finset ℕ)) : moveF i i F = F := by
  symm
  apply eq_of_subset_of_card_le _ (moveF_card _ _ _).le
  exact fun _ ha => keep_move ha fun h => h.2 h.1

def reading_15 : Prop :=
  ∀ n : ℕ, 2*3 < n → ∀ i ∈ initialN n, ∀ j ∈ initialN n, ∀ F : Finset (Finset ℕ),
    uniformFam n 3 F → meetsFam F → ofTypeK n (moveF i j F) → ofTypeK n F

theorem prove_reading_15 : reading_15 := by
  intro n hn i hi j hj F hu hm hg
  by_cases he : i = j
  · subst j;rwa [self_move] at hg
  have hl : linkedParts (activePart n 3 i j (moveF i j F)) := by
    obtain ⟨X,hx,h⟩ := hg
    rw [h];exact linkedK hn hi hj hx
  rcases pre_linked he hj hu hm rfl hl with h|h
  · exact h.symm ▸ hg
  exact h.symm ▸ swap_typeK hi hj hg

theorem activeH_center {n r i j : ℕ} {A X : Finset ℕ} (hr : 2 ≤ r)
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hne : i ≠ j)
    (hx : X ∈ layer (initialN n) r) (hjx : j ∉ X) :
    activePart n r i j (hilton n r j X) A ↔
      mixedPart (dropPair (initialN n) i j) (X.erase i) (r-1) A := by
  by_cases ha : A ∈ layer (dropPair (initialN n) i j) (r-1)
  · obtain ⟨ha',hai,haj⟩ := mem_face.mp ha
    have hjl := add_to_layer (r := r) (by omega) ha' haj hj
    have hil := add_to_layer (r := r) (by omega) ha' hai hi
    have h0 : insert j A ≠ X := fun h => hjx (h ▸ mem_insert_self _ _)
    have h1 : insert i A = X ↔ X.erase i ⊆ A := by
      constructor
      · intro h
        rw [← h,erase_insert hai]
      intro h
      symm
      apply eq_of_subset_of_card_le _ (by rw [(in_layer.mp hil).2,(in_layer.mp hx).2])
      intro t ht
      by_cases he : t = i
      · exact mem_insert.mpr (.inl he)
      exact mem_insert_of_mem (h (mem_erase.mpr ⟨he,ht⟩))
    have h2 : Disjoint A (X.erase i) ↔ Disjoint A X := by
      rw [disjoint_iff_inter_eq_empty,disjoint_iff_inter_eq_empty,inter_erase,
        erase_eq_of_notMem (notMem_mono inter_subset_left hai)]
    simp [activePart,mixedPart,ha,mem_hilton,hjl,h0,h1,Ne.symm hne,haj,
      disjoint_insert_left,hjx,h2]
  simp only [activePart,mixedPart,ha,false_and]

theorem linkedH_center {n r i j : ℕ} {X : Finset ℕ} (hr : 2 ≤ r) (hn : 2*r < n)
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hne : i ≠ j)
    (hx : X ∈ layer (initialN n) r) (hjx : j ∉ X) :
    linkedParts (activePart n r i j (hilton n r j X)) := by
  apply parts_congr (fun _ => activeH_center hr hi hj hne hx hjx)
  have hs : X.erase i ⊆ dropPair (initialN n) i j :=
    subset_erase.mpr ⟨subset_erase.mpr ⟨(erase_subset _ _).trans (in_layer.mp hx).1,
      notMem_erase _ _⟩,notMem_mono (erase_subset _ _) hjx⟩
  apply mixed_linked (by omega) (dropPair_large n r i j hn (by omega)) hs
  · by_cases h : i ∈ X
    · rw [card_erase_of_mem h,(in_layer.mp hx).2]
    rw [erase_eq_of_notMem h,(in_layer.mp hx).2];omega
  have hl := card_le_card (erase_subset i X)
  rw [(in_layer.mp hx).2] at hl
  omega

theorem activeH_other {n r i j z : ℕ} {A X : Finset ℕ} (hr : 2 ≤ r)
    (hi : i ∈ initialN n) (hjz : j ≠ z)
    (_hx : X ∈ layer (initialN n) r) (hzx : z ∉ X)
    (ha : activePart n r i j (hilton n r z X) A) :
    i ≠ z ∧ i ∉ X ∧ j ∈ X ∧ (A = X.erase j ∨ Disjoint A X) := by
  obtain ⟨ha',hai,haj⟩ := mem_face.mp ha.1
  have hil := add_to_layer (r := r) (by omega) ha' hai hi
  have hno : z ∈ insert i A → ¬Disjoint (insert i A) X → False :=
    fun hz hd => ha.2.2 (mem_hilton.mpr (.inr ⟨hil,hz,hd⟩))
  rcases mem_hilton.mp ha.2.1 with he|⟨_,hz,hd⟩
  · have hc := (in_layer.mp ha').2
    obtain ⟨x,hxa⟩ := card_pos.mp (show 0 < A.card by omega)
    have hix : i ∉ X := by
      rw [← he,mem_insert]
      rintro (h|h)
      · exact ha.2.2 (mem_hilton.mpr (.inl (by rwa [h])))
      exact hai h
    have hne : i ≠ z := by
      rintro rfl
      apply hno (mem_insert_self _ _)
      exact not_disjoint_iff.mpr ⟨x,mem_insert_of_mem hxa,by rw [← he];exact mem_insert_of_mem hxa⟩
    exact ⟨hne,hix,by rw [← he];simp,Or.inl (by rw [← he,erase_insert haj])⟩
  have hza := (mem_insert.mp hz).resolve_left (Ne.symm hjz)
  have hdi : Disjoint (insert i A) X := by
    by_contra h
    exact hno (mem_insert_of_mem hza) h
  obtain ⟨hix,hdA⟩ := disjoint_insert_left.mp hdi
  exact ⟨fun e => hai (e ▸ hza),hix,by_contra fun h => hd (disjoint_insert_left.mpr ⟨h,hdA⟩),
    Or.inr hdA⟩

theorem pivot_active {n r i j z : ℕ} {X : Finset ℕ} (hne : i ≠ z) (hix : i ∉ X)
    (hjx : j ∈ X) (hx : X ∈ layer (initialN n) r) (hzx : z ∉ X) :
    activePart n r i j (hilton n r z X) (X.erase j) := by
  refine ⟨mem_face.mpr ⟨remove_from_layer hx hjx,notMem_mono (erase_subset _ _) hix,
    notMem_erase _ _⟩,mem_hilton.mpr (.inl (insert_erase hjx)),?_⟩
  intro h
  rcases mem_hilton.mp h with he|⟨_,hz,_⟩
  · exact hix (he ▸ mem_insert_self _ _)
  exact hzx (mem_erase.mp ((mem_insert.mp hz).resolve_left (Ne.symm hne))).2

theorem linkedH {n r i j z : ℕ} {X : Finset ℕ} (hr : 2 ≤ r) (hn : 2*r < n)
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hne : i ≠ j)
    (hx : X ∈ layer (initialN n) r) (hzx : z ∉ X) :
    linkedParts (activePart n r i j (hilton n r z X)) := by
  by_cases he : j = z
  · subst z;exact linkedH_center hr hn hi hj hne hx hzx
  intro P hP A B ha hb hpa
  obtain ⟨hiz,hix,hjx,ha'⟩ := activeH_other hr hi he hx hzx ha
  have hx' := pivot_active hiz hix hjx hx hzx
  have hp : P (X.erase j) := by
    rcases ha' with rfl|hd
    · exact hpa
    exact hP _ _ ha hx' (disjoint_of_subset_right (erase_subset _ _) hd) hpa
  rcases (activeH_other hr hi he hx hzx hb).2.2.2 with rfl|hd
  · exact hp
  exact hP _ _ hx' hb (disjoint_of_subset_right (erase_subset _ _) hd).symm hp

def reading_16 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2*r < n → ∀ i ∈ initialN n, ∀ j ∈ initialN n, ∀ F : Finset (Finset ℕ),
    uniformFam n r F → meetsFam F → ofTypeH n r (moveF i j F) → ofTypeH n r F

theorem prove_reading_16 : reading_16 := by
  intro n r hr hn i hi j hj F hu hm hg
  by_cases he : i = j
  · subst j;rwa [self_move] at hg
  have hl : linkedParts (activePart n r i j (moveF i j F)) := by
    obtain ⟨z,hz,X,hx,hzx,h⟩ := hg
    rw [h];exact linkedH hr hn hi hj he hx hzx
  rcases pre_linked he hj hu hm rfl hl with h|h
  · exact h.symm ▸ hg
  exact h.symm ▸ swap_typeH hi hj hg

def extremeFam (n r : ℕ) (F : Finset (Finset ℕ)) := ofTypeH n r F ∨ (r = 3 ∧ ofTypeK n F)

def embedsFamily (F G : Finset (Finset ℕ)) :=
  ∃ f : Finset ℕ → Finset ℕ, Set.InjOn f ↑F ∧ F.image f ⊆ G

theorem embeds_subset {F G : Finset (Finset ℕ)} (h : F ⊆ G) : embedsFamily F G :=
  ⟨id,Set.injOn_id _,by rwa [image_id]⟩

theorem embeds_trans {F G H : Finset (Finset ℕ)} (hf : embedsFamily F G) (hg : embedsFamily G H) :
    embedsFamily F H := by
  obtain ⟨f,hf,hf'⟩ := hf
  obtain ⟨g,hg,hg'⟩ := hg
  exact ⟨g ∘ f,hg.comp hf (fun _ ha => hf' (mem_image_of_mem f ha)),
    by rw [← image_image];exact (image_mono g hf').trans hg'⟩

theorem path_embeds {b n : ℕ} {F G : Finset (Finset ℕ)} (hp : movePath b n F G) :
    embedsFamily F G := by
  induction hp with
  | refl => exact embeds_subset (subset_refl _)
  | tail h he ih =>
    obtain ⟨i,j,_,_,_,rfl⟩ := he
    exact embeds_trans ih ⟨_,pick_inj i j _,by rw [move_image]⟩

theorem extreme_card {n r : ℕ} {F : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (h : extremeFam n r F) : F.card = hmNumber n r := by
  rcases h with h|⟨rfl,h⟩
  · exact hilton_card (by omega) h
  exact tri_card hn h

theorem step_extreme {n r i j : ℕ} {F : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hu : uniformFam n r F) (hm : meetsFam F)
    (hg : extremeFam n r (moveF i j F)) : extremeFam n r F := by
  rcases hg with h|⟨rfl,h⟩
  · exact .inl (prove_reading_16 n r hr hn i hi j hj F hu hm h)
  exact .inr ⟨rfl,prove_reading_15 n hn i hi j hj F hu hm h⟩

theorem path_extreme {b n r : ℕ} {F G : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hb : 1 ≤ b) (hp : movePath b n F G) (hu : uniformFam n r F) (hm : meetsFam F)
    (hg : extremeFam n r G) : extremeFam n r F := by
  induction hp with
  | refl => exact hg
  | tail h he ih =>
    obtain ⟨i,j,h0,h1,h2,rfl⟩ := he
    exact ih (step_extreme hr hn (in_initial.mpr ⟨by omega,h2⟩)
      (in_initial.mpr ⟨by omega,h1.le.trans h2⟩) (movePath_uniform h hb hu)
      (movePath_meets h hm) hg)

def hmResult (n r : ℕ) (F : Finset (Finset ℕ)) :=
  embedsFamily F (modelH n r) ∧ F.card ≤ hmNumber n r ∧ (F.card = hmNumber n r → extremeFam n r F)

theorem hm_shifted {n r : ℕ} {F : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hu : uniformFam n r F) (hs : shiftedF n F) (hm : meetsFam F) (hc : ¬hasCenter n F) :
    hmResult n r F := by
  obtain ⟨_,_,hi,hi',hl,he⟩ := prove_reading_13 n r hr hn F hu hs hm hc
  refine ⟨⟨_,hi,hi'⟩,hl,fun h => ?_⟩
  rcases prove_previousFact14 n r hr hn F hu hs hm (he.mp h) with rfl|⟨rfl,rfl⟩
  · exact .inl (modelH_type (by omega))
  exact .inr ⟨rfl,modelK_type (by omega)⟩

theorem hm_path {b n r : ℕ} {F G : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hb : 1 ≤ b) (hp : movePath b n F G) (hu : uniformFam n r F) (hm : meetsFam F)
    (hg : hmResult n r G) : hmResult n r F := by
  have hc := movePath_card hp
  exact ⟨embeds_trans (path_embeds hp) hg.1,hc.ge.trans hg.2.1,fun e =>
    path_extreme hr hn hb hp hu hm (hg.2.2 (hc.trans e))⟩

theorem hm_swap {n r i j : ℕ} {F : Finset (Finset ℕ)} (hi : i ∈ initialN n)
    (hj : j ∈ initialN n) (h : hmResult n r (swapF i j F)) : hmResult n r F := by
  have hc := swapF_card i j F
  refine ⟨embeds_trans ⟨_,(swapS_twice i j).injective.injOn,subset_refl _⟩ h.1,
    hc.ge.trans h.2.1,fun e => ?_⟩
  rcases h.2.2 (hc.trans e) with h'|⟨hr,h'⟩
  · left
    simpa only [swapF_twice] using swap_typeH hi hj h'
  right
  exact ⟨hr,by simpa only [swapF_twice] using swap_typeK hi hj h'⟩

theorem hm_subset {n r : ℕ} {F G : Finset (Finset ℕ)} (h : F ⊆ G) (hg : hmResult n r G) :
    hmResult n r F := by
  refine ⟨embeds_trans (embeds_subset h) hg.1,(card_le_card h).trans hg.2.1,fun e => ?_⟩
  have he := eq_of_subset_of_card_le h (hg.2.1.trans e.ge)
  subst G
  exact hg.2.2 e

theorem hm_core {n r : ℕ} {F : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hu : uniformFam n r F) (hm : meetsFam F) (hc : coreFam r ⊆ F) : hmResult n r F := by
  obtain ⟨G,hp,hs,hu',hm',_⟩ := shift_finish_all hu hm
  exact hm_path hr hn le_rfl hp hu hm
    (hm_shifted hr hn hu' hs hm' (core_nocenter (core_preserved hp hc)))

def coverBy (i j : ℕ) (F : Finset (Finset ℕ)) := ∀ A ∈ F, i ∈ A ∨ j ∈ A

def pairFam (n r : ℕ) := (layer (initialN n) r).filter fun A => 1 ∈ A ∧ 2 ∈ A

theorem pick_low {b i j x : ℕ} (h0 : b ≤ j) (h1 : j < i) (hx : x < b)
    (F : Finset (Finset ℕ)) (A : Finset ℕ) : x ∈ pickMove i j F A ↔ x ∈ A := by
  rw [pickMove]
  split
  · rfl
  rw [move_formula]
  split
  · simp [show x ≠ j by omega,show x ≠ i by omega]
  rfl

theorem path_low {b n : ℕ} {F G : Finset (Finset ℕ)} (hp : movePath b n F G) :
    (∀ A ∈ F, ∃ B ∈ G, ∀ x < b, x ∈ B ↔ x ∈ A) ∧
    (∀ B ∈ G, ∃ A ∈ F, ∀ x < b, x ∈ B ↔ x ∈ A) := by
  induction hp with
  | refl => exact ⟨fun A h => ⟨A,h,fun _ _ => .rfl⟩,fun A h => ⟨A,h,fun _ _ => .rfl⟩⟩
  | tail h he ih =>
    obtain ⟨i,j,h0,h1,_,rfl⟩ := he
    rw [move_image]
    constructor
    · intro A ha
      obtain ⟨B,hb,he⟩ := ih.1 A ha
      exact ⟨_,mem_image_of_mem (pickMove i j _) hb,fun x hx =>
        (pick_low h0 h1 hx _ _).trans (he x hx)⟩
    intro C hc
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hc
    obtain ⟨A,ha,he⟩ := ih.2 B hb
    exact ⟨A,ha,fun x hx => (pick_low h0 h1 hx _ _).trans (he x hx)⟩

theorem pair_meet {n r : ℕ} {G : Finset (Finset ℕ)} (hm : meetsFam G)
    (hc : coverBy 1 2 G) : meetsFam (G ∪ pairFam n r) := by
  have h : ∀ A ∈ G, ∀ B ∈ pairFam n r, ¬Disjoint A B := by
    intro A ha B hb
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hb
    exact not_disjoint_iff.mpr ((hc A ha).elim (fun h => ⟨1,h,h1⟩) fun h => ⟨2,h,h2⟩)
  intro A ha B hb
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · exact hm ha hb
  · exact h A ha B hb
  · exact fun e => h B hb A ha e.symm
  exact not_disjoint_iff.mpr ⟨1,(mem_filter.mp ha).2.1,(mem_filter.mp hb).2.1⟩

theorem missing_small {n r : ℕ} {G : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hu : uniformFam n r G) (hs : shiftedFrom 3 n G) (hc : coverBy 1 2 G)
    (hmiss : ∀ x ∈ initialN 2, ∃ A ∈ G, x ∉ A) :
    coreFam r ⊆ G ∪ pairFam n r := by
  intro B hb
  have hbu : B ∈ layer (initialN n) r := core_uniform (by omega) hb
  by_cases h : 1 ∈ B ∧ 2 ∈ B
  · exact mem_union_right _ (mem_filter.mpr ⟨hbu,h⟩)
  obtain ⟨x,hx,hxb⟩ : ∃ x ∈ initialN 2, x ∉ B := by
    by_cases h1 : 1 ∈ B
    · exact ⟨2,in_initial.mpr (by decide),fun h2 => h ⟨h1,h2⟩⟩
    exact ⟨1,in_initial.mpr (by decide),h1⟩
  obtain ⟨A,ha,hxa⟩ := hmiss x hx
  have hb' : B = (initialN (r+1)).erase x := by
    obtain ⟨hbs,hbc⟩ := in_layer.mp hb
    exact eq_of_subset_of_card_le (subset_erase.mpr ⟨hbs,hxb⟩)
      (by rw [card_erase_of_mem (initial_mono (by omega : 2 ≤ r+1) hx),initial_card,hbc];omega)
  apply mem_union_left
  apply shift_down hs hu ha hbu
  intro i hi j hj
  obtain ⟨hia,hib⟩ := mem_sdiff.mp hi
  obtain ⟨hjb,hja⟩ := mem_sdiff.mp hj
  have hi' := in_initial.mp ((in_layer.mp (hu ha)).1 hia)
  have hj' := in_initial.mp ((in_layer.mp hb).1 hjb)
  have hxi : i ≠ x := by rintro rfl;exact hxa hia
  have hxj : j ≠ x := by rintro rfl;exact hxb hjb
  rw [hb',mem_erase,in_initial] at hib
  have hx' := in_initial.mp hx
  rcases hc A ha with h1|h2
  · have hx1 : x ≠ 1 := by rintro rfl;exact hxa h1
    have hj1 : j ≠ 1 := by rintro rfl;exact hja h1
    omega
  have hx2 : x ≠ 2 := by rintro rfl;exact hxa h2
  have hj2 : j ≠ 2 := by rintro rfl;exact hja h2
  omega

theorem pair_completion {n r : ℕ} {F G : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hu : uniformFam n r F) (hm : meetsFam F) (hc : ¬hasCenter n F)
    (hp : coverBy 1 2 F) (ht : movePath 3 n F G) (hs : shiftedFrom 3 n G) :
    uniformFam n r (G ∪ pairFam n r) ∧ meetsFam (G ∪ pairFam n r) ∧
    coreFam r ⊆ G ∪ pairFam n r := by
  have hgu := movePath_uniform ht (by decide) hu
  have hgp : coverBy 1 2 G := by
    intro B hb
    obtain ⟨A,ha,he⟩ := (path_low ht).2 B hb
    rw [he 1 (by decide),he 2 (by decide)]
    exact hp _ ha
  refine ⟨union_subset hgu (filter_subset _ _),pair_meet (movePath_meets ht hm) hgp,
    missing_small hr hn hgu hs hgp ?_⟩
  intro x hx
  by_contra! h
  refine hc ⟨x,initial_mono (by omega : 2 ≤ n) hx,fun A ha => ?_⟩
  obtain ⟨B,hb,he⟩ := (path_low ht).1 A ha
  exact (he x (by have := in_initial.mp hx;omega)).mp (h B hb)

theorem hm_pair {n r : ℕ} {F : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hu : uniformFam n r F) (hm : meetsFam F) (hc : ¬hasCenter n F) (hp : coverBy 1 2 F) :
    hmResult n r F := by
  obtain ⟨G,ht,hs⟩ := shift_finish 3 n F
  obtain ⟨hu',hm',hc'⟩ := pair_completion hr hn hu hm hc hp ht hs
  exact hm_path hr hn (by decide) ht hu hm
    (hm_subset subset_union_left (hm_core hr hn hu' hm' hc'))

theorem swap_cover {i j x y : ℕ} {F : Finset (Finset ℕ)} (hp : coverBy x y F) :
    coverBy (Equiv.swap i j x) (Equiv.swap i j y) (swapF i j F) := by
  intro A ha
  simpa only [in_swapS] using hp _ (in_swapF.mp ha)

theorem hm_cover {n r i j : ℕ} {F : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hne : i ≠ j)
    (hu : uniformFam n r F) (hm : meetsFam F) (hc : ¬hasCenter n F) (hp : coverBy j i F) :
    hmResult n r F := by
  have h1 : 1 ∈ initialN n := in_initial.mpr (by omega)
  have h2 : 2 ∈ initialN n := in_initial.mpr (by omega)
  have hk := (swap_initial hj h1).mpr hi
  have h0 : 1 ≠ Equiv.swap j 1 i := by
    intro he
    exact hne (by simpa using (Equiv.swap_apply_eq_iff.mp he.symm))
  apply hm_swap hj h1
  apply hm_swap hk h2
  apply hm_pair hr hn (swap_uniform hk h2 (swap_uniform hj h1 hu))
    (swap_meets (swap_meets hm)) (swap_nocenter hk h2 (swap_nocenter hj h1 hc))
  have hp' := swap_cover (i := Equiv.swap j 1 i) (j := 2) (swap_cover (i := j) (j := 1) hp)
  rwa [Equiv.swap_apply_left,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne h0 (by decide)] at hp'

theorem center_after {n i j : ℕ} {F : Finset (Finset ℕ)} (hc : ¬hasCenter n F)
    (he : hasCenter n (moveF i j F)) :
    (∀ A ∈ moveF i j F, j ∈ A) ∧ coverBy j i F := by
  obtain ⟨x,hx,h⟩ := he
  have hxj : x = j := by
    by_contra h'
    apply hc
    refine ⟨x,hx,fun A ha => ?_⟩
    have hh := h _ (moved_in ha i j)
    rw [move_formula] at hh
    split at hh
    · exact (mem_erase.mp ((mem_insert.mp hh).resolve_left h')).2
    exact hh
  subst x
  refine ⟨h,fun A ha => ?_⟩
  by_cases hi : i ∈ A
  · exact .inr hi
  exact .inl (h _ (keep_move ha fun he => hi he.1))

theorem hm_all {n r : ℕ} {F : Finset (Finset ℕ)} (hr : 2 ≤ r) (hn : 2*r < n)
    (hu : uniformFam n r F) (hm : meetsFam F) (hc : ¬hasCenter n F) : hmResult n r F := by
  induction h : shiftWeight F using Nat.strong_induction_on generalizing F with
  | ind k ih =>
    by_cases hs : shiftedF n F
    · exact hm_shifted hr hn hu hs hm hc
    unfold shiftedF shiftedFrom at hs
    push Not at hs
    obtain ⟨i,j,hj,hij,hi,he⟩ := hs
    have hi' : i ∈ initialN n := in_initial.mpr (by omega)
    have hj' : j ∈ initialN n := in_initial.mpr (by omega)
    by_cases hg : hasCenter n (moveF i j F)
    · exact hm_cover hr hn hi' hj' (by omega) hu hm hc (center_after hc hg).2
    have hp : movePath 1 n F (moveF i j F) := .single ⟨i,j,hj,hij,hi,rfl⟩
    exact hm_path hr hn le_rfl hp hu hm (ih _ (h ▸ shift_decrease hij he)
      (moveF_uniform hj' hu) (meet_move hm i j) hg rfl)

def previousFact17 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2*r < n → ∀ F : Finset (Finset ℕ),
    uniformFam n r F → meetsFam F → ¬hasCenter n F →
    F.card ≤ hmNumber n r ∧
    (F.card = hmNumber n r ↔ ofTypeH n r F ∨ (r = 3 ∧ ofTypeK n F))

theorem prove_previousFact17 : previousFact17 := by
  intro n r hr hn F hu hm hc
  obtain ⟨_,h,h'⟩ := hm_all hr hn hu hm hc
  exact ⟨h,h',extreme_card hr hn⟩

open scoped Classical

def sourceFact1 : Prop :=
  ∀ n k : ℕ, 0 < k → 2*k ≤ n → ∀ F, uniformFam n k F → meetsFam F →
    F.card ≤ (n-1).choose (k-1)

theorem prove_sourceFact1 : sourceFact1 :=
  fun n k hk hn F hu hi => (prove_previousFact11 n k hk hn F hu hi).2.1

def sourceFact2 : Prop :=
  ∀ n k : ℕ, 2*k < n → ∀ F, uniformFam n k F → meetsFam F → ¬ hasCenter n F →
    F.card + (n-k-1).choose (k-1) ≤ (n-1).choose (k-1) + 1

theorem prove_sourceFact2 : sourceFact2 := by
  intro n k hn F hu hi hc
  by_cases hk : 2 ≤ k
  · have h := (prove_previousFact17 n k hk hn F hu hi hc).1
    have he := Nat.choose_le_choose (k-1) (by omega : n-k-1 ≤ n-1)
    unfold hmNumber at h
    omega
  by_cases hp : 0 < k
  · have he := prove_sourceFact1 n k hp hn.le F hu hi
    have hk' : k = 1 := by omega
    subst k
    simp at he ⊢
    exact he
  have hk' : k = 0 := by omega
  subst k
  have he := card_le_card hu
  simpa [layer] using he

def beforeX (A B : Finset ℕ) : Prop :=
  ∃ x ∈ A, x ∉ B ∧ ∀ i < x, (i ∈ A ↔ i ∈ B)

def finalX (F : Finset (Finset ℕ)) (A : Finset ℕ) : Prop :=
  A ∈ F ∧ ∀ B ∈ F, B ≠ A → beforeX B A

def traceX (U : Finset ℕ) (k : ℕ) (T P : Finset ℕ) : Finset (Finset ℕ) :=
  (U.powersetCard k).filter fun A => A ∩ T = P

theorem traceX_mem {U T P X : Finset ℕ} {k : ℕ} :
    X ∈ traceX U k T P ↔ (X ⊆ U ∧ X.card = k) ∧ X ∩ T = P := by
  rw [traceX, mem_filter, mem_powersetCard]

theorem traceX_card {U T P : Finset ℕ} {k : ℕ}
    (ht : T ⊆ U) (hp : P ⊆ T) (hk : P.card ≤ k) :
    (traceX U k T P).card = (U.card-T.card).choose (k-P.card) := by
  have he : (traceX U k T P) = ((U \ T).powersetCard (k-P.card)).image (fun X => X ∪ P) := by
    ext A
    simp only [traceX_mem,mem_image,mem_powersetCard]
    constructor
    · rintro ⟨⟨ha,he⟩,rfl⟩
      exact ⟨A \ T, ⟨sdiff_subset_sdiff ha (Subset.refl _),
        by have := card_sdiff_add_card_inter A T; omega⟩,by ext; simp⟩
    · rintro ⟨X,⟨hx,hc⟩,rfl⟩
      have hd : Disjoint X T := disjoint_sdiff_self_left.mono_left hx
      refine ⟨⟨union_subset (hx.trans sdiff_subset) (hp.trans ht),?_⟩,?_⟩
      · rw [card_union_of_disjoint (hd.mono_right hp)]; omega
      · rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hd,empty_union,
          inter_eq_left.mpr hp]
  rw [he,card_image_of_injOn,card_powersetCard,card_sdiff_of_subset ht]
  intro X hx Y hy he
  have h (Z : Finset ℕ) (hz : Z ∈ (U \ T).powersetCard (k-P.card)) :
      (Z ∪ P) \ T = Z := by
    rw [union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr hp,union_empty,
      sdiff_eq_self_of_disjoint (disjoint_sdiff_self_left.mono_left (mem_powersetCard.mp hz).1)]
  exact (h X hx).symm.trans ((congrArg (· \ T) he).trans (h Y hy))

theorem trace_neighbors {U T P Q A : Finset ℕ} {k l : ℕ}
    (ht : T ⊆ U) (hq : Q ⊆ T) (hd : Disjoint P Q)
    (ha : A ∈ traceX U k T P) (hl : Q.card ≤ l) :
    ((traceX U l T Q).filter (Disjoint A)).card =
      (U.card-(k+T.card-P.card)).choose (l-Q.card) := by
  obtain ⟨⟨hau,hac⟩,hat⟩ := traceX_mem.mp ha
  have hq' : Disjoint A Q := by
    refine disjoint_left.mpr fun i hi hj => disjoint_left.mp hd ?_ hj
    rw [← hat]; exact mem_inter.mpr ⟨hi,hq hj⟩
  have e : (traceX U l T Q).filter (Disjoint A) = traceX U l (A ∪ T) Q := by
    ext X
    simp only [mem_filter,traceX_mem]
    constructor
    · rintro ⟨⟨hx,he⟩,hdx⟩
      rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp hdx.symm,empty_union]
      exact ⟨hx,he⟩
    · rintro ⟨hx,he⟩
      refine ⟨⟨hx,?_⟩,disjoint_left.mpr ?_⟩
      · calc
          X ∩ T = X ∩ (A ∪ T) ∩ T := by rw [inter_assoc,inter_eq_right.mpr subset_union_right]
          _ = Q := by rw [he,inter_eq_left.mpr hq]
      · intro i hi hx
        exact disjoint_left.mp hq' hi (he ▸ mem_inter.mpr ⟨hx,mem_union_left _ hi⟩)
  rw [e,traceX_card (union_subset hau ht) (hq.trans subset_union_right) hl]
  have he := card_union_add_card_inter A T
  rw [hat,hac] at he
  rw [show (A ∪ T).card = k + T.card - P.card by omega]

def crossX (F G : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ G, ¬Disjoint A B

def revPt (n : ℕ) (i : Fin n) := n - i.val

def codeX (n : ℕ) (A : Finset ℕ) : Finset (Fin n) :=
  univ.filter fun i => revPt n i ∈ A

def decodeX {n : ℕ} (B : Finset (Fin n)) := B.image (revPt n)

theorem revPt_mem {n : ℕ} (i : Fin n) : revPt n i ∈ initialN n := by
  simp only [initialN, mem_Icc, revPt]; omega

theorem revPt_inj (n : ℕ) : Function.Injective (revPt n) := by
  intro x y h
  apply Fin.ext
  unfold revPt at h
  omega

theorem revPt_surj {n x : ℕ} (hx : x ∈ initialN n) : ∃ i : Fin n, revPt n i = x := by
  rw [initialN,mem_Icc] at hx
  exact ⟨⟨n-x,by omega⟩,show n-(n-x)=x by omega⟩

@[simp] theorem codeX_mem {n : ℕ} {A : Finset ℕ} {i : Fin n} :
    i ∈ codeX n A ↔ revPt n i ∈ A := by simp [codeX]

theorem decodeX_sub {n : ℕ} (B : Finset (Fin n)) : decodeX B ⊆ initialN n := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact revPt_mem i

@[simp] theorem codeX_decodeX {n : ℕ} (B : Finset (Fin n)) :
    codeX n (decodeX B) = B := by
  ext
  simp [decodeX,mem_image,(revPt_inj n).eq_iff]

theorem decodeX_codeX {n : ℕ} {A : Finset ℕ} (ha : A ⊆ initialN n) :
    decodeX (codeX n A) = A := by
  ext x
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact codeX_mem.mp hi
  · intro h
    obtain ⟨i,rfl⟩ := revPt_surj (ha h)
    exact mem_image_of_mem _ (codeX_mem.mpr h)

@[simp] theorem decodeX_card {n : ℕ} (B : Finset (Fin n)) :
    (decodeX B).card = B.card := card_image_of_injective _ (revPt_inj n)

theorem codeX_card {n : ℕ} {A : Finset ℕ} (ha : A ⊆ initialN n) :
    (codeX n A).card = A.card :=
  (decodeX_card _).symm.trans (congrArg card (decodeX_codeX ha))

theorem before_code {n : ℕ} {A B : Finset ℕ}
    (ha : A ⊆ initialN n) (hb : B ⊆ initialN n) :
    beforeX A B ↔ toColex (codeX n B) < toColex (codeX n A) := by
  rw [Finset.Colex.lt_iff_exists_filter_lt]
  constructor
  · rintro ⟨x,xa,xb,h⟩
    obtain ⟨i,rfl⟩ := revPt_surj (ha xa)
    refine ⟨i,mem_sdiff.mpr ⟨codeX_mem.mpr xa,mt codeX_mem.mp xb⟩,?_⟩
    ext j
    simp only [mem_filter,codeX_mem]
    by_cases hij : i < j
    · rw [h _ (by unfold revPt; omega : revPt n j < revPt n i)]
    · simp [hij]
  · rintro ⟨i,hi,h⟩
    rw [mem_sdiff,codeX_mem,codeX_mem] at hi
    refine ⟨_,hi.1,hi.2,?_⟩
    intro x hx
    by_cases hxn : x ∈ initialN n
    · obtain ⟨j,rfl⟩ := revPt_surj hxn
      have hij : i < j := by unfold revPt at hx; omega
      have he := Finset.ext_iff.mp h j
      simpa [hij] using he.symm
    · exact iff_of_false (mt (@ha x) hxn) (mt (@hb x) hxn)

theorem compl_order {n : ℕ} (A B : Finset (Fin n)) :
    toColex Aᶜ < toColex Bᶜ ↔ toColex B < toColex A := by
  rw [Finset.Colex.lt_iff_exists_forall_lt,Finset.Colex.lt_iff_exists_forall_lt]
  simp only [ofColex_toColex,mem_compl,not_not]
  constructor <;> rintro ⟨i,hi,hj,h⟩ <;> exact ⟨i,hj,hi,fun j ha hb => h j hb ha⟩

def lexFam (n k : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  uniformFam n k F ∧ ∀ A ∈ F, ∀ B ∈ layer (initialN n) k, beforeX B A → B ∈ F

theorem last_memberX {n k : ℕ} {F : Finset (Finset ℕ)}
    (hu : uniformFam n k F) (hne : F.Nonempty) : ∃ A, finalX F A := by
  obtain ⟨A,ha,h⟩ := exists_min_image F (fun X => toColex (codeX n X)) hne
  refine ⟨A,ha,?_⟩
  intro B hb hba
  have sa := (mem_powersetCard.mp (hu ha)).1
  have sb := (mem_powersetCard.mp (hu hb)).1
  apply (before_code sb sa).mpr
  refine lt_of_le_of_ne (h B hb) fun he => hba ?_
  simpa [decodeX_codeX sa,decodeX_codeX sb] using
    congrArg decodeX (toColex_inj.mp he.symm)

theorem earlier_transX {n : ℕ} {A B C : Finset ℕ}
    (ha : A ⊆ initialN n) (hb : B ⊆ initialN n) (hc : C ⊆ initialN n)
    (h₁ : beforeX A B) (h₂ : beforeX B C) : beforeX A C :=
  (before_code ha hc).mpr (lt_trans ((before_code hb hc).mp h₂) ((before_code ha hb).mp h₁))

theorem before_irreflX (A : Finset ℕ) : ¬beforeX A A := by
  rintro ⟨x,h,k,_⟩; exact k h

theorem lex_existsX {n k m : ℕ} (hm : m ≤ (layer (initialN n) k).card) :
    ∃ F, lexFam n k F ∧ F.card = m := by
  let U := layer (initialN n) k
  suffices ∀ i : ℕ, i ≤ U.card → ∃ F, lexFam n k F ∧ F.card = U.card-i by
    simpa [U,Nat.sub_sub_self hm] using this (U.card-m) (Nat.sub_le _ _)
  intro i
  induction i with
  | zero => exact fun _ => ⟨U,⟨Subset.refl _,fun _ _ _ h _ => h⟩,by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨F,hf,he⟩ := ih (by omega)
    obtain ⟨A,ha,h⟩ := last_memberX hf.1 (card_pos.mp (by omega))
    refine ⟨F.erase A,⟨(erase_subset _ _).trans hf.1,?_⟩,by rw [card_erase_of_mem ha]; omega⟩
    intro B hb C hc hcb
    obtain ⟨hba,hbf⟩ := mem_erase.mp hb
    refine mem_erase.mpr ⟨?_,hf.2 B hbf C hc hcb⟩
    rintro rfl
    exact before_irreflX B (earlier_transX (mem_powersetCard.mp (hf.1 hbf)).1
      (mem_powersetCard.mp hc).1 (mem_powersetCard.mp (hf.1 hbf)).1 (h B hbf hba) hcb)

theorem lex_subsetX {n k : ℕ} {F G : Finset (Finset ℕ)}
    (hf : lexFam n k F) (hg : lexFam n k G) (hc : F.card ≤ G.card) : F ⊆ G := by
  by_contra h
  obtain ⟨A,ha,hag⟩ := not_subset.mp h
  have h' : ¬G ⊆ F := fun s => not_lt.mpr hc (card_lt_card ⟨s,h⟩)
  obtain ⟨B,hb,hbf⟩ := not_subset.mp h'
  have sa := (mem_powersetCard.mp (hf.1 ha)).1
  have sb := (mem_powersetCard.mp (hg.1 hb)).1
  rcases lt_trichotomy (toColex (codeX n A)) (toColex (codeX n B)) with e|e|e
  · exact hbf (hf.2 A ha B (hg.1 hb) ((before_code sb sa).mpr e))
  · have hAB : A = B := by
      simpa [decodeX_codeX sa,decodeX_codeX sb] using congrArg decodeX (toColex_inj.mp e)
    exact hag (hAB ▸ hb)
  · exact hag (hg.2 B hb A (hf.1 ha) ((before_code sa sb).mpr e))

def dualX (n : ℕ) (F : Finset (Finset ℕ)) :=
  F.image fun A => (codeX n A)ᶜ

theorem codeFamily_card {n k : ℕ} {F : Finset (Finset ℕ)} (h : uniformFam n k F) :
    (F.image (codeX n)).card = F.card := by
  apply card_image_of_injOn
  intro A ha B hb he
  simpa [decodeX_codeX (in_layer.mp (h ha)).1,
    decodeX_codeX (in_layer.mp (h hb)).1] using congrArg decodeX he

theorem dualX_card {n k : ℕ} {F : Finset (Finset ℕ)} (h : uniformFam n k F) :
    (dualX n F).card = F.card := by
  unfold dualX
  apply card_image_of_injOn
  intro A ha B hb he
  exact (decodeX_codeX (in_layer.mp (h ha)).1).symm.trans ((congrArg decodeX
    (compl_injective he)).trans (decodeX_codeX (in_layer.mp (h hb)).1))

theorem dualX_size {n k : ℕ} {F : Finset (Finset ℕ)} (h : uniformFam n k F) :
    Set.Sized (n-k) (dualX n F : Set (Finset (Fin n))) := by
  intro T ht
  obtain ⟨A,ha,rfl⟩ := mem_image.mp ht
  obtain ⟨sa,ca⟩ := in_layer.mp (h ha)
  rw [card_compl,Fintype.card_fin,codeX_card sa,ca]

theorem dualX_init {n k : ℕ} {F : Finset (Finset ℕ)} (hk : k ≤ n) (h : lexFam n k F) :
    Finset.Colex.IsInitSeg (dualX n F) (n-k) := by
  refine ⟨dualX_size h.1,?_⟩
  intro S T hs ht
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hs
  refine mem_image.mpr ⟨decodeX Tᶜ,h.2 A ha _ ?_ ?_,by simp⟩
  · refine in_layer.mpr ⟨decodeX_sub _,?_⟩
    rw [decodeX_card,card_compl,Fintype.card_fin,ht.2,Nat.sub_sub_self hk]
  · rw [before_code (decodeX_sub _) (in_layer.mp (h.1 ha)).1,codeX_decodeX]
    apply (compl_order _ _).mp
    simpa using ht.1

theorem shadow_initX {n k : ℕ} {F : Finset (Finset (Fin n))}
    (h : Finset.Colex.IsInitSeg F k) (r : ℕ) :
    Finset.Colex.IsInitSeg (shadow^[r] F) (k-r) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [Function.iterate_succ_apply',← Nat.sub_sub]
    exact ih.shadow

theorem disjoint_codeX {n : ℕ} {A B : Finset ℕ} (ha : A ⊆ initialN n) :
    Disjoint A B ↔ codeX n B ⊆ (codeX n A)ᶜ := by
  rw [disjoint_left]
  constructor
  · intro h i hi
    exact mem_compl.mpr fun hj => h (codeX_mem.mp hj) (codeX_mem.mp hi)
  · intro h x hx hy
    obtain ⟨i,rfl⟩ := revPt_surj (ha hx)
    exact mem_compl.mp (h (codeX_mem.mpr hy)) (codeX_mem.mpr hx)

theorem shadow_boundX {n a b : ℕ} {F G : Finset (Finset ℕ)}
    (hf : uniformFam n a F) (hg : uniformFam n b G) (hx : crossX F G)
    (hn : a+b ≤ n) :
    (shadow^[n-a-b] (dualX n F)).card + G.card ≤ n.choose b := by
  let D := shadow^[n-a-b] (dualX n F)
  let V := G.image (codeX n)
  have hd : Disjoint D V := by
    apply disjoint_left.mpr
    intro T ht hv
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hv
    obtain ⟨S,hs,he,_⟩ := mem_shadow_iterate_iff_exists_mem_card_add.mp ht
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hs
    exact hx A ha B hb ((disjoint_codeX (in_layer.mp (hf ha)).1).mpr he)
  have sub : D ∪ V ⊆ (univ : Finset (Fin n)).powersetCard b := by
    intro T ht
    refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
    rcases mem_union.mp ht with h|h
    · obtain ⟨S,hs,_,he⟩ := mem_shadow_iterate_iff_exists_mem_card_add.mp h
      have := dualX_size hf hs
      omega
    · obtain ⟨A,ha,rfl⟩ := mem_image.mp h
      rw [codeX_card (in_layer.mp (hg ha)).1,(in_layer.mp (hg ha)).2]
  have hc := card_le_card sub
  rw [card_union_of_disjoint hd,card_powersetCard,card_univ,Fintype.card_fin,
    show V.card = G.card from codeFamily_card hg] at hc
  exact hc

theorem apart_initX {n b : ℕ} {D : Finset (Finset (Fin n))} {G : Finset (Finset ℕ)}
    (hd : Finset.Colex.IsInitSeg D b) (hg : lexFam n b G)
    (hc : D.card + G.card ≤ n.choose b) : Disjoint D (G.image (codeX n)) := by
  apply disjoint_left.mpr
  intro T ht hv
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hv
  let V := G.image (codeX n)
  have sub : (univ : Finset (Fin n)).powersetCard b ⊆ D ∪ V := by
    intro S hs
    have cs := (mem_powersetCard.mp hs).2
    rcases lt_trichotomy (toColex S) (toColex (codeX n B)) with e|e|e
    · exact mem_union_left _ (hd.2 ht ⟨e,cs⟩)
    · rw [toColex_inj.mp e]; exact mem_union_left _ ht
    · refine mem_union_right _ (mem_image.mpr ⟨decodeX S,hg.2 B hb _ ?_ ?_,codeX_decodeX _⟩)
      · exact in_layer.mpr ⟨decodeX_sub _,(decodeX_card _).trans cs⟩
      · rw [before_code (decodeX_sub _) (in_layer.mp (hg.1 hb)).1,codeX_decodeX]
        exact e
  have hl := card_le_card sub
  rw [card_powersetCard,card_univ,Fintype.card_fin] at hl
  have hi : 0 < (D ∩ V).card := card_pos.mpr
    ⟨codeX n B,mem_inter.mpr ⟨ht,mem_image_of_mem _ hb⟩⟩
  have hu := card_union_add_card_inter D V
  rw [show V.card = G.card from codeFamily_card hg.1] at hu
  omega

def sourceFact4 : Prop :=
  ∀ n a b : ℕ, ∀ F G, uniformFam n a F → uniformFam n b G → crossX F G →
    ∀ F' G', lexFam n a F' → lexFam n b G' → F'.card = F.card → G'.card = G.card →
    crossX F' G'

theorem prove_sourceFact4 : sourceFact4 := by
  intro n a b F G hf hg hx L M hL hM eL eM A ha B hb hd
  obtain ⟨sa,ca⟩ := in_layer.mp (hL.1 ha)
  obtain ⟨sb,cb⟩ := in_layer.mp (hM.1 hb)
  have hn := card_le_card (union_subset sa sb)
  rw [card_union_of_disjoint hd,ca,cb,initial_card] at hn
  have hli := dualX_init (by omega) hL
  have he : (dualX n L).card ≤ (dualX n F).card := by
    rw [dualX_card hL.1,dualX_card hf,eL]
  have hk := iterated_kk (k := n-a-b) (dualX_size hf) he hli
  have hc := shadow_boundX hf hg hx hn
  have hs := shadow_initX hli (n-a-b)
  rw [Nat.sub_sub_self (by omega : b ≤ n-a)] at hs
  have hi := apart_initX hs hM (by omega)
  apply disjoint_left.mp hi _ (mem_image_of_mem (codeX n) hb)
  apply mem_shadow_iterate_iff_exists_mem_card_add.mpr
  refine ⟨_,mem_image_of_mem _ ha,(disjoint_codeX sa).mp hd,?_⟩
  rw [card_compl,Fintype.card_fin,codeX_card sa,codeX_card sb,ca,cb]
  omega

theorem cross_lexX {n a b : ℕ} {F G : Finset (Finset ℕ)}
    (hf : uniformFam n a F) (hg : uniformFam n b G) (hx : crossX F G) :
    ∃ L M, lexFam n a L ∧ lexFam n b M ∧ L.card = F.card ∧ M.card = G.card ∧
      crossX L M := by
  obtain ⟨L,hL,eL⟩ := lex_existsX (card_le_card hf)
  obtain ⟨M,hM,eM⟩ := lex_existsX (card_le_card hg)
  exact ⟨L,M,hL,hM,eL,eM,prove_sourceFact4 n a b F G hf hg hx L M hL hM eL eM⟩

theorem cross_flipX {F G : Finset (Finset ℕ)} (h : crossX F G) : crossX G F :=
  fun B hb A ha hd => h A ha B hb hd.symm

def coreX (n a j : ℕ) := (layer (initialN n) a).filter (initialN j ⊆ ·)

def hitX (n b j : ℕ) := (layer (initialN n) b).filter (fun B => ¬Disjoint B (initialN j))

theorem core_memX {n a j : ℕ} {A : Finset ℕ} :
    A ∈ coreX n a j ↔ A ∈ layer (initialN n) a ∧ initialN j ⊆ A := mem_filter

theorem hit_memX {n b j : ℕ} {B : Finset ℕ} :
    B ∈ hitX n b j ↔ B ∈ layer (initialN n) b ∧ ¬Disjoint B (initialN j) := mem_filter

theorem core_earlierX {n j : ℕ} {A B : Finset ℕ} (ha : initialN j ⊆ A)
    (hb : B ⊆ initialN n) (h : beforeX B A) : initialN j ⊆ B := by
  obtain ⟨x,hx,hxa,he⟩ := h
  have xj : j < x := by
    have := (in_initial.mp (hb hx)).1
    by_contra! h
    exact hxa (ha (in_initial.mpr ⟨this,h⟩))
  exact fun i hi => (he i (lt_of_le_of_lt (in_initial.mp hi).2 xj)).mpr (ha hi)

theorem core_lexX (n a j : ℕ) : lexFam n a (coreX n a j) :=
  ⟨filter_subset _ _,fun _ ha _ hb h => core_memX.mpr
    ⟨hb,core_earlierX (core_memX.mp ha).2 (in_layer.mp hb).1 h⟩⟩

theorem hit_lexX (n b j : ℕ) : lexFam n b (hitX n b j) := by
  refine ⟨filter_subset _ _,?_⟩
  intro A ha B hb h
  refine hit_memX.mpr ⟨hb,?_⟩
  obtain ⟨i,hia,hij⟩ := not_disjoint_iff.mp (hit_memX.mp ha).2
  obtain ⟨x,hx,_,he⟩ := h
  by_cases hi : i < x
  · exact not_disjoint_iff.mpr ⟨i,(he i hi).mpr hia,hij⟩
  · exact not_disjoint_iff.mpr ⟨x,hx,in_initial.mpr
      ⟨(in_initial.mp ((in_layer.mp hb).1 hx)).1,(le_of_not_gt hi).trans (in_initial.mp hij).2⟩⟩

theorem core_cardX {n a j : ℕ} (hj : j ≤ a) (ha : a ≤ n) :
    (coreX n a j).card = (n-j).choose (a-j) := by
  have e : coreX n a j = traceX (initialN n) a (initialN j) (initialN j) := by
    ext; simp only [core_memX,traceX_mem,in_layer,inter_eq_right]
  rw [e,traceX_card (initial_mono (hj.trans ha)) (Subset.refl _) (by rw [initial_card]; exact hj),
    initial_card,initial_card]

theorem hit_cardX {n : ℕ} (b : ℕ) {j : ℕ} (hj : j ≤ n) :
    (hitX n b j).card + (n-j).choose b = n.choose b := by
  have e : layer (initialN n) b \ hitX n b j = layer (initialN n \ initialN j) b := by
    ext B
    simp only [mem_sdiff,hit_memX,in_layer,subset_sdiff]
    tauto
  have h := card_sdiff_add_card_eq_card (hit_lexX n b j).1
  rw [e,layer,layer,card_powersetCard,card_powersetCard,card_sdiff_of_subset (initial_mono hj),
    initial_card,initial_card,add_comm] at h
  exact h

theorem avoid_extendX {n a b : ℕ} {B S : Finset ℕ}
    (hn : a+b ≤ n) (hb : B ∈ layer (initialN n) b)
    (hs : S ⊆ initialN n) (hd : Disjoint S B) (hc : S.card ≤ a) :
    ∃ A ∈ layer (initialN n) a, S ⊆ A ∧ Disjoint A B := by
  obtain ⟨sb,cb⟩ := in_layer.mp hb
  have hi : S ⊆ initialN n \ B := subset_sdiff.mpr ⟨hs,hd⟩
  obtain ⟨A,hA,ha,ca⟩ := exists_subsuperset_card_eq hi hc
    (by rw [card_sdiff_of_subset sb,initial_card,cb]; omega)
  obtain ⟨s,d⟩ := subset_sdiff.mp ha
  exact ⟨A,in_layer.mpr ⟨s,ca⟩,hA,d⟩

theorem hit_of_coreX {n a b j : ℕ} {B : Finset ℕ}
    (hn : a+b ≤ n) (hj : j ≤ a) (hb : B ∈ layer (initialN n) b)
    (hx : ∀ A ∈ coreX n a j, ¬Disjoint A B) : B ∈ hitX n b j := by
  refine hit_memX.mpr ⟨hb,fun hd => ?_⟩
  obtain ⟨A,ha,hsa,hda⟩ := avoid_extendX hn hb (initial_mono (by omega)) hd.symm
    (by rw [initial_card]; exact hj)
  exact hx A (core_memX.mpr ⟨ha,hsa⟩) hda

theorem core_of_hitX {n a b j : ℕ} {A : Finset ℕ}
    (hn : a+b ≤ n) (hj : j ≤ n) (hb : 0 < b) (ha : A ∈ layer (initialN n) a)
    (hx : ∀ B ∈ hitX n b j, ¬Disjoint A B) : A ∈ coreX n a j := by
  refine core_memX.mpr ⟨ha,?_⟩
  intro x hxj
  by_contra hxA
  obtain ⟨B,hu,hs,hd⟩ := avoid_extendX (by omega : b+a ≤ n) ha
    (singleton_subset_iff.mpr (initial_mono hj hxj)) (disjoint_singleton_left.mpr hxA)
    (by rw [card_singleton]; omega)
  exact hx B (hit_memX.mpr ⟨hu,not_disjoint_iff.mpr
    ⟨x,singleton_subset_iff.mp hs,hxj⟩⟩) hd.symm

theorem crosses_starX {n a b : ℕ} {F G : Finset (Finset ℕ)}
    (hn : a+b ≤ n) (ha : 0 < a) (hb : 0 < b)
    (hf : uniformFam n a F) (hg : uniformFam n b G) (hx : crossX F G) :
    F.card ≤ (n-1).choose (a-1) ∨ G.card ≤ (n-1).choose (b-1) := by
  obtain ⟨L,M,hl,hm,hcl,hcm,hx'⟩ := cross_lexX hf hg hx
  by_cases hs : F.card ≤ (n-1).choose (a-1)
  · exact Or.inl hs
  right
  have sub : coreX n a 1 ⊆ L :=
    lex_subsetX (core_lexX _ _ _) hl (by rw [hcl,core_cardX ha (by omega)]; exact (not_le.mp hs).le)
  have opp : M ⊆ hitX n b 1 := fun _ h =>
    hit_of_coreX hn ha (hm.1 h) (fun _ he => hx' _ (sub he) _ h)
  have eq : hitX n b 1 = coreX n b 1 := by
    have hi : initialN 1 = {1} := by ext; simp [in_initial]; omega
    ext; simp [hit_memX,core_memX,hi]
  rw [eq] at opp
  rw [← hcm,← core_cardX hb (by omega)]
  exact card_le_card opp

theorem init_succX (d : ℕ) : initialN (d+1) = insert (d+1) (initialN d) := by
  ext; simp only [in_initial,mem_insert]; omega

theorem extremal_crossX (n a b j : ℕ) :
    crossX (coreX n a j) (hitX n b j) := by
  intro A ha B hb hd
  exact (hit_memX.mp hb).2 (hd.symm.mono_right (core_memX.mp ha).2)

def binX (n k : ℤ) : ℕ := if 0 ≤ k ∧ k ≤ n then n.toNat.choose k.toNat else 0

theorem binX_total {u v : ℕ} : binX u v = u.choose v := by
  by_cases h : v ≤ u
  · simp [binX,h]
  · simp [binX,h,Nat.choose_eq_zero_of_lt (not_le.mp h)]

noncomputable def rcX (x : ℝ) (r : ℕ) : ℝ := Ring.choose x r

theorem rcX_nat (m r : ℕ) : rcX m r = m.choose r := Ring.choose_natCast _ _

theorem rcX_step (x : ℝ) (n : ℕ) :
    rcX x (n+1) * (n+1 : ℝ) = rcX x n * (x-n) := by
  have h := Ring.choose_smul_choose x (Nat.le_succ n)
  rw [Nat.choose_succ_self_right,Nat.succ_eq_add_one,Nat.add_sub_cancel_left,Ring.choose_one_right,nsmul_eq_mul,
    mul_comm] at h
  push_cast at h
  exact h

theorem rcX_zero (x : ℝ) : rcX x 0 = 1 := Ring.choose_zero_right _

theorem rcX_cont (k : ℕ) : Continuous (fun x => rcX x k) := by
  induction k with
  | zero => simp only [rcX_zero]; exact continuous_const
  | succ k ih =>
    have he (x : ℝ) : rcX x (k+1) = rcX x k * (x-k) / (k+1:ℝ) :=
      (eq_div_iff (by positivity)).mpr (rcX_step x k)
    simp_rw [he]
    exact (ih.mul (continuous_id.sub continuous_const)).div_const _

theorem rcX_nonneg {k : ℕ} {x : ℝ} (hx : (k:ℝ) ≤ x+1) : 0 ≤ rcX x k := by
  induction k with
  | zero => rw [rcX_zero];norm_num
  | succ k ih =>
    push_cast at hx
    have hp : (0:ℝ) < k+1 := by positivity
    apply nonneg_of_mul_nonneg_left _ hp
    rw [rcX_step]
    exact mul_nonneg (ih (by linarith)) (by linarith)

theorem rcX_pos {k : ℕ} {x : ℝ} (hx : (k:ℝ) < x+1) : 0 < rcX x k := by
  induction k with
  | zero => rw [rcX_zero];norm_num
  | succ k ih =>
    push_cast at hx
    have hp : (0:ℝ) < k+1 := by positivity
    apply pos_of_mul_pos_left _ hp.le
    rw [rcX_step]
    exact mul_pos (ih (by linarith)) (by linarith)

theorem rcX_strict {k : ℕ} {x y : ℝ} (hk : 0 < k) (hx : (k:ℝ) ≤ x+1) (he : x < y) :
    rcX x k < rcX y k := by
  induction k with
  | zero => omega
  | succ k ih =>
    push_cast at hx
    apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ k+1 by positivity)
    rw [rcX_step,rcX_step]
    have e : rcX x k ≤ rcX y k := by
      by_cases h : 0 < k
      · exact (ih h (by linarith)).le
      · rw [Nat.eq_zero_of_not_pos h,rcX_zero,rcX_zero]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos e (by linarith) (by linarith)
      (rcX_pos (by linarith))

theorem rcX_mono {k : ℕ} {x y : ℝ} (hx : (k:ℝ) ≤ x+1) (he : x ≤ y) :
    rcX x k ≤ rcX y k := by
  by_cases h : 0 < k
  · rcases he.eq_or_lt with e|e
    · rw [e]
    exact (rcX_strict h hx e).le
  rw [Nat.eq_zero_of_not_pos h,rcX_zero,rcX_zero]

theorem rcX_pascal (x : ℝ) (k : ℕ) :
    rcX (x+1) (k+1) = rcX x (k+1)+rcX x k := by
  unfold rcX
  rw [Ring.choose_succ_succ,add_comm]

theorem rcX_convex {x y : ℝ} (k : ℕ) (hx : (k:ℝ) ≤ x) (he : x ≤ y) (hy : y ≤ x+1) :
    rcX y (k+1) - rcX x (k+1) ≤ (y-x)*rcX x k := by
  induction k with
  | zero => simp [rcX]
  | succ k ih =>
    push_cast at hx
    have h := ih (by linarith)
    have hp : 0 ≤ rcX x k := rcX_nonneg (by linarith)
    have e := rcX_step x k
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((k+1:ℕ):ℝ)+1 by positivity)
    rw [sub_mul,rcX_step,rcX_step]
    push_cast
    have hi := mul_le_mul_of_nonneg_right h (show 0 ≤ y-((k:ℝ)+1) by linarith)
    have hu := mul_le_mul_of_nonneg_left (show y-((k:ℝ)+1) ≤ x-k by linarith)
      (mul_nonneg (sub_nonneg.mpr he) hp)
    linarith [congrArg (fun q => (y-x)*q) e]

theorem rcX_repr {k M N : ℕ} (hk : k ≤ N) (hm : 1 ≤ M)
    (hM : M ≤ N.choose k) :
    ∃ x : ℝ, (k:ℝ) ≤ x ∧ x ≤ N ∧ rcX x k = M := by
  have lo : rcX k k ≤ (M:ℝ) := by
    rw [rcX_nat,Nat.choose_self]; exact_mod_cast hm
  have hi : (M:ℝ) ≤ rcX N k := by rw [rcX_nat];exact_mod_cast hM
  obtain ⟨x,hx,hc⟩ := intermediate_value_Icc (show (k:ℝ) ≤ N by exact_mod_cast hk)
    (rcX_cont k).continuousOn (show (M:ℝ) ∈ Set.Icc (rcX k k) (rcX N k) from ⟨lo,hi⟩)
  exact ⟨x,hx.1,hx.2,hc⟩

theorem rcX_cancel {k : ℕ} {x y : ℝ} (hk : 0 < k) (hy : (k:ℝ) ≤ y+1)
    (h : rcX x k ≤ rcX y k) : x ≤ y :=
  le_of_not_gt fun e => (rcX_strict hk hy e).not_ge h

theorem rcX_link_gain {x y z : ℝ} {k : ℕ} (hk : 0 < k) (hx : (k:ℝ)+1 ≤ x)
    (hy : (k:ℝ) ≤ y) (hz : (k:ℝ)+1 ≤ z) (hxy : y ≤ x-1)
    (he : rcX x (k+1) = rcX z (k+1) + rcX y k) :
    rcX x k ≤ rcX z k + rcX y (k-1) := by
  have hpos := rcX_nonneg (k := k) (x := y) (by linarith)
  have hup : z ≤ x := rcX_cancel (Nat.succ_pos _) (by push_cast; linarith) (by linarith)
  have hlow : x-1 ≤ z := by
    apply rcX_cancel (Nat.succ_pos k) (by push_cast;linarith)
    have hm := rcX_mono (k := k) (by linarith : (k:ℝ) ≤ y+1) hxy
    have hc := rcX_pascal (x-1) k
    rw [sub_add_cancel] at hc
    linarith
  have he' := rcX_convex k (show (k:ℝ) ≤ z by linarith) hup (by linarith)
  have h1 := rcX_step x k
  have h2 := rcX_step z k
  have h3 := rcX_step y (k-1)
  rw [Nat.sub_add_cancel hk,Nat.cast_sub hk,Nat.cast_one] at h3
  have h4 := mul_le_mul_of_nonneg_right (show y-((k:ℝ)-1) ≤ x-k by linarith)
    (rcX_nonneg (k := k-1) (x := y) (by rw [Nat.cast_sub hk];push_cast;linarith))
  apply le_of_mul_le_mul_right _ (show 0 < x-k by linarith)
  have h5 := congrArg (fun w : ℝ => w*((k:ℝ)+1)) he
  linarith

def haveX {α : Type} [DecidableEq α] (F : Finset (Finset α)) (x : α) :=
  F.filter fun A => x ∈ A

def omitX {α : Type} [DecidableEq α] (F : Finset (Finset α)) (x : α) :=
  F.filter fun A => x ∉ A

def linkX {α : Type} [DecidableEq α] (F : Finset (Finset α)) (x : α) :=
  (haveX F x).image fun A => A.erase x

theorem linkX_iff {α : Type} [DecidableEq α] {F : Finset (Finset α)} {x : α}
    {A : Finset α} : A ∈ linkX F x ↔ x ∉ A ∧ insert x A ∈ F := by
  constructor
  · intro h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    obtain ⟨hb,hx⟩ := mem_filter.mp hB
    exact ⟨notMem_erase _ _,by rwa [insert_erase hx]⟩
  · rintro ⟨hx,h⟩
    exact mem_image.mpr ⟨insert x A,mem_filter.mpr ⟨h,mem_insert_self _ _⟩,erase_insert hx⟩

theorem linkX_card {α : Type} [DecidableEq α] (F : Finset (Finset α)) (x : α) :
    (linkX F x).card = (haveX F x).card := by
  apply card_image_of_injOn
  intro A ha B hb e
  have h := congrArg (insert x) e
  rwa [insert_erase (mem_filter.mp ha).2,insert_erase (mem_filter.mp hb).2] at h

theorem uniform_partsX {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k : ℕ}
    (hs : Set.Sized k (F : Set (Finset α))) (x : α) :
    Set.Sized k (omitX F x : Set (Finset α)) ∧ Set.Sized (k-1) (linkX F x : Set (Finset α)) := by
  refine ⟨fun _ h => hs (mem_filter.mp h).1,?_⟩
  intro A ha
  obtain ⟨hx,h⟩ := linkX_iff.mp ha
  have := hs h
  rw [card_insert_of_notMem hx] at this
  omega

theorem shadow_splitX {α : Type} [DecidableEq α] (F : Finset (Finset α)) (x : α) :
    (shadow (omitX F x)).card + (shadow (linkX F x)).card ≤ (shadow F).card := by
  let T := shadow (linkX F x)
  have nox (B : Finset α) (hb : B ∈ T) : x ∉ B := by
    obtain ⟨A,ha,hsub⟩ := exists_subset_of_mem_shadow hb
    exact fun hx => (linkX_iff.mp ha).1 (hsub hx)
  have ci : (T.image (insert x)).card = T.card := by
    apply card_image_of_injOn
    intro A ha B hb he
    simpa only [erase_insert (nox A ha),erase_insert (nox B hb)] using
      congrArg (fun S : Finset α => S.erase x) he
  have hd : Disjoint (shadow (omitX F x)) (T.image (insert x)) := by
    apply disjoint_left.mpr
    intro B hb hi
    obtain ⟨A,ha,hsub⟩ := exists_subset_of_mem_shadow hb
    obtain ⟨C,_,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp ha).2 (hsub (mem_insert_self _ _))
  have sub : shadow (omitX F x) ∪ T.image (insert x) ⊆ shadow F := by
    refine union_subset (shadow_mono (filter_subset _ _)) ?_
    intro B hb
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hb
    obtain ⟨A,ha,he,hs⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hc
    refine mem_shadow_iff_exists_mem_card_add_one.mpr ⟨insert x A,(linkX_iff.mp ha).2,
      insert_subset_insert x he,?_⟩
    rw [card_insert_of_notMem (nox C hc),card_insert_of_notMem (linkX_iff.mp ha).1,hs]
  have h := card_le_card sub
  rw [card_union_of_disjoint hd,ci] at h
  exact h

theorem union_parametersX {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k : ℕ}
    (hs : Set.Sized k (F : Set (Finset α))) (hp : F.Nonempty) :
    k ≤ (F.biUnion id).card ∧ F.card ≤ (F.biUnion id).card.choose k := by
  have sub (A : Finset α) (ha : A ∈ F) : A ⊆ F.biUnion id :=
    fun _ h => mem_biUnion.mpr ⟨A,ha,h⟩
  obtain ⟨A,ha⟩ := hp
  refine ⟨by rw [← hs ha]; exact card_le_card (sub A ha),?_⟩
  rw [← card_powersetCard]
  exact card_le_card (fun B hb => mem_powersetCard.mpr ⟨sub B hb,hs hb⟩)

theorem union_reprX {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k : ℕ}
    (hs : Set.Sized k (F : Set (Finset α))) (hp : F.Nonempty) :
    ∃ x : ℝ, (k:ℝ) ≤ x ∧ x ≤ (F.biUnion id).card ∧ rcX x k = F.card := by
  obtain ⟨h1,h2⟩ := union_parametersX hs hp
  exact rcX_repr h1 (card_pos.mpr hp) h2

theorem degree_sumX {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k : ℕ}
    (hs : Set.Sized k (F : Set (Finset α))) (S : Finset α)
    (hS : ∀ A ∈ F, A ⊆ S) :
    ∑ x ∈ S, (haveX F x).card = F.card * k := by
  unfold haveX
  simp_rw [card_filter]
  rw [sum_comm]
  have inner (A : Finset α) (ha : A ∈ F) : ∑ x ∈ S, (if x ∈ A then 1 else 0) = k := by
    rw [← card_filter,show S.filter (· ∈ A) = A by
      ext x
      rw [mem_filter]
      exact and_iff_right_of_imp (fun z => hS A ha z),hs ha]
  rw [sum_congr rfl inner,sum_const]; simp

theorem least_linkX {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k : ℕ}
    {x : ℝ} (hs : Set.Sized k (F : Set (Finset α))) (hk : 1 ≤ k)
    (_hx : (k:ℝ) ≤ x) (he : rcX x k = F.card) (hp : F.Nonempty) :
    ∃ i, 0 < (linkX F i).card ∧ ((linkX F i).card : ℝ) * x ≤ F.card * (k:ℝ) := by
  let S := F.biUnion id
  obtain ⟨hS,hm⟩ := union_parametersX hs hp
  obtain ⟨i,hi,hmin⟩ := exists_min_image S (fun j => (haveX F j).card)
    (card_pos.mp (by exact lt_of_lt_of_le hk hS))
  have hc : S.card * (haveX F i).card ≤ F.card * k := by
    rw [← degree_sumX hs S (fun A ha _ h => mem_biUnion.mpr ⟨A,ha,h⟩)]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
      (sum_le_sum hmin : ∑ _j ∈ S, (haveX F i).card ≤ ∑ j ∈ S, (haveX F j).card)
  refine ⟨i,?_,?_⟩
  · obtain ⟨A,ha,h⟩ := mem_biUnion.mp hi
    rw [linkX_card]
    exact card_pos.mpr ⟨A,mem_filter.mpr ⟨ha,h⟩⟩
  · have hSn : (k:ℝ) ≤ S.card := by exact_mod_cast hS
    have hxS : x ≤ S.card := rcX_cancel hk (by linarith)
      (by rw [he,rcX_nat];exact_mod_cast hm)
    rw [linkX_card,mul_comm]
    exact (mul_le_mul_of_nonneg_right hxS (Nat.cast_nonneg _)).trans (by exact_mod_cast hc)

theorem singleton_shadowX {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k : ℕ}
    (hs : Set.Sized k (F : Set (Finset α))) (hp : F.Nonempty) : k ≤ (shadow F).card := by
  obtain ⟨A,ha⟩ := hp
  rw [← hs ha]
  refine card_le_card_of_injOn (fun i => A.erase i) (fun i hi => erase_mem_shadow ha hi) ?_
  intro i hi j hj h
  by_contra e
  have : i ∈ A.erase j := mem_erase.mpr ⟨e,hi⟩
  change A.erase i = A.erase j at h
  rw [← h] at this
  exact notMem_erase _ _ this

theorem rcX_below (x : ℝ) (k : ℕ) :
    rcX (x-1) k * x = rcX x (k+1) * (k+1:ℝ) := by
  have h := rcX_pascal (x-1) k
  rw [sub_add_cancel] at h
  rw [h,add_mul,rcX_step]
  ring

theorem rcX_lovasz_eq {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k : ℕ}
    {x : ℝ} (hs : Set.Sized (k+1) (F : Set (Finset α))) (hx : (k:ℝ)+1 ≤ x)
    (he : rcX x (k+1) = F.card) : rcX x k ≤ (shadow F).card := by
  have hkx : ((k+1:ℕ):ℝ) ≤ x := by push_cast;exact hx
  have hpos : 0 < rcX x (k+1) := rcX_pos (by linarith)
  have hp : F.Nonempty := card_pos.mp (by rw [he] at hpos;exact_mod_cast hpos)
  have hc := singleton_shadowX hs hp
  by_cases hk : k = 0
  · rw [hk,rcX_zero]
    exact_mod_cast (show 1 ≤ (shadow F).card by omega)
  by_cases hx' : (k:ℝ)+1 = x
  · rw [← hx',← Nat.cast_add_one,rcX_nat,Nat.choose_succ_self_right]
    exact_mod_cast hc
  obtain ⟨i,hi,hcap⟩ := least_linkX hs (Nat.succ_pos k) hkx he hp
  have split : (omitX F i).card + (linkX F i).card = F.card := by
    rw [linkX_card,add_comm]
    exact card_filter_add_card_filter_not (fun A : Finset α => i ∈ A)
  have lt : (linkX F i).card < F.card := by
    by_contra! h
    have e : (linkX F i).card = F.card := by omega
    rw [e,Nat.cast_add_one] at hcap
    have ht : x ≤ (k:ℝ)+1 := le_of_mul_le_mul_left hcap (by exact_mod_cast card_pos.mpr hp)
    exact hx' (hx.antisymm ht)
  have lt' : (omitX F i).card < F.card := by omega
  obtain ⟨h₁,h₂⟩ := uniform_partsX hs i
  rw [Nat.add_sub_cancel] at h₂
  obtain ⟨z,hz,_,ez⟩ := union_reprX h₁ (card_pos.mp (by omega))
  obtain ⟨y,hy,_,ey⟩ := union_reprX h₂ (card_pos.mp hi)
  have cy : y ≤ x-1 := by
    apply rcX_cancel (Nat.pos_of_ne_zero hk) (by linarith)
    apply le_of_mul_le_mul_right _ (by linarith : (0:ℝ) < x)
    rw [rcX_below,he,ey]
    simpa using hcap
  have e : rcX x (k+1) = rcX z (k+1) + rcX y k := by
    rw [he,ez,ey]; exact_mod_cast split.symm
  push_cast at hz
  have hz' := rcX_lovasz_eq h₁ hz ez
  have hy' : rcX y (k-1) ≤ (shadow (linkX F i)).card := by
    have h₂' : Set.Sized (k-1+1) (linkX F i : Set (Finset α)) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)];exact h₂
    apply rcX_lovasz_eq h₂'
    · rw [Nat.cast_sub (by omega : 1 ≤ k)];push_cast;linarith
    · rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  refine (rcX_link_gain (by omega) hx hy hz cy e).trans ((add_le_add hz' hy').trans ?_)
  exact_mod_cast shadow_splitX F i
termination_by F.card

theorem rcX_lovasz {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k : ℕ}
    {x : ℝ} (hs : Set.Sized (k+1) (F : Set (Finset α))) (hx : (k:ℝ)+1 ≤ x)
    (he : rcX x (k+1) ≤ F.card) : rcX x k ≤ (shadow F).card := by
  have hp : F.Nonempty := by
    have h : (0:ℝ) < F.card := lt_of_lt_of_le (rcX_pos (by push_cast; linarith)) he
    exact card_pos.mp (by exact_mod_cast h)
  obtain ⟨y,hy,_,ey⟩ := union_reprX hs hp
  have hxy : x ≤ y := rcX_cancel (Nat.succ_pos k) (by linarith) (he.trans ey.ge)
  push_cast at hy
  exact (rcX_mono (by linarith) hxy).trans (rcX_lovasz_eq hs hy ey)

theorem rcX_kk {α : Type} [DecidableEq α] {F : Finset (Finset α)} {b : ℕ}
    {x : ℝ} (d : ℕ) (hs : Set.Sized (b+d) (F : Set (Finset α)))
    (hx : (b:ℝ)+d ≤ x) (he : rcX x (b+d) ≤ F.card) :
    rcX x b ≤ (shadow^[d] F).card := by
  induction d generalizing F with
  | zero => exact he
  | succ d ih =>
    rw [← Nat.add_assoc] at hs he
    rw [Function.iterate_succ_apply]
    push_cast at hx
    have ht := hs.shadow
    rw [Nat.add_sub_cancel] at ht
    exact ih ht (by linarith) (rcX_lovasz hs (by push_cast; linarith) he)

theorem interval_layerX {U T : Finset ℕ} {k : ℕ} (ht : T.card ≤ k) (hu : T ⊆ U) :
    ((layer U k).filter fun A => T ⊆ A).card = (U.card - T.card).choose (k-T.card) := by
  rw [← card_sdiff_of_subset hu,← card_powersetCard]
  apply card_bij' (fun A _ => A \ T) (fun A _ => A ∪ T)
  · intro A ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    obtain ⟨hs,hc⟩ := in_layer.mp ha
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hs Subset.rfl,by rw [card_sdiff_of_subset h,hc]⟩
  · intro A ha
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
    have hd : Disjoint A T := disjoint_left.mpr fun _ ha ht => (mem_sdiff.mp (hs ha)).2 ht
    exact mem_filter.mpr ⟨in_layer.mpr ⟨union_subset (hs.trans sdiff_subset) hu, by
      rw [card_union_of_disjoint hd,hc,Nat.sub_add_cancel ht]⟩,subset_union_right⟩
  · exact fun _ ha => sdiff_union_of_subset (mem_filter.mp ha).2
  · intro A ha
    have hd : Disjoint A T := disjoint_left.mpr fun _ h ht =>
      (mem_sdiff.mp ((mem_powersetCard.mp ha).1 h)).2 ht
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun ⟨h,g⟩ => h.resolve_right g,fun h => ⟨Or.inl h,disjoint_left.mp hd h⟩⟩

def claim_1 : Prop := ∀ n k : ℕ, 0 < k → 2*k ≤ n → ∀ F, uniformFam n k F → meetsFam F →
    F.card ≤ (n-1).choose (k-1)

theorem prove_claim_1 : claim_1 := prove_sourceFact1

def claim_2 : Prop :=
  ∀ n k l : ℕ, ∀ F G, uniformFam n k F → uniformFam n l G → crossX F G →
    ∀ L M, lexFam n k L → lexFam n l M → L.card = F.card → M.card = G.card → crossX L M

theorem prove_claim_2 : claim_2 := prove_sourceFact4

def claim_3 : Prop :=
  ∀ n k : ℕ, 0 < k → 2*k < n → ∀ F, uniformFam n k F → meetsFam F → ¬ hasCenter n F →
    F.card + (n-k-1).choose (k-1) ≤ (n-1).choose (k-1) + 1

theorem prove_claim_3 : claim_3 := fun n k _ => prove_sourceFact2 n k

def largest5 (n k l i : ℕ) : Prop :=
  lexFam n k (hitX n k i) ∧ lexFam n l (coreX n l i) ∧
  crossX (hitX n k i) (coreX n l i) ∧
  (∀ A, uniformFam n k A → crossX A (coreX n l i) → A ⊆ hitX n k i) ∧
  (∀ B, uniformFam n l B → crossX (hitX n k i) B → B ⊆ coreX n l i)

theorem largest_valid5 {n k l i : ℕ} (hn : k+l ≤ n) (hk : 0 < k) (hi : i ≤ l) :
    largest5 n k l i := by
  refine ⟨hit_lexX _ _ _,core_lexX _ _ _,cross_flipX (extremal_crossX _ _ _ _),?_,?_⟩
  · intro A hA h B hb
    exact hit_of_coreX (by omega : l+k ≤ n) hi (hA hb) (fun C hc hd => h B hb C hc hd.symm)
  · intro B hB h A ha
    exact core_of_hitX (by omega : l+k ≤ n) (by omega) hk (hB ha)
      (fun C hc hd => h C hc A ha hd.symm)

def claim_4 : Prop :=
  ∀ n k l : ℕ, 0 < k → 0 < l → k+l ≤ n → ∀ i : ℕ, 1 ≤ i → i ≤ k → largest5 n k l i

theorem refute_claim_4 : ¬claim_4 := by
  intro h
  have he := (h 4 2 1 (by decide) (by decide) (by decide) 2 (by decide) le_rfl).2.2.2.1
  have h₁ : coreX 4 1 2 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro A ha
    obtain ⟨hu,ht⟩ := core_memX.mp ha
    have hf := card_le_card ht
    rw [initial_card,(in_layer.mp hu).2] at hf
    omega
  have hx : {3,4} ∈ layer (initialN 4) 2 := by decide
  have hh := he _ (Subset.refl _) (by simp [crossX,h₁]) hx
  exact (hit_memX.mp hh).2 (by decide)

def arcs5 {α β : Type} (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    (P : Finset α) (Q : Finset β) := ∑ a ∈ P, (Q.filter (R a)).card

theorem arcs_swap5 {α β : Type} (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    (P : Finset α) (Q : Finset β) :
    arcs5 R P Q = ∑ b ∈ Q, (P.filter fun a => R a b).card :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R

theorem arcs_zero5 {α β : Type} {R : α → β → Prop} [∀ a b, Decidable (R a b)]
    {P : Finset α} {Q : Finset β} :
    arcs5 R P Q = 0 ↔ ∀ a ∈ P, ∀ b ∈ Q, ¬R a b := by
  simp only [arcs5,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),card_eq_zero]
  simp [eq_empty_iff_forall_notMem]

theorem arcs_balance5 {α β : Type} [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} [∀ a b, Decidable (R a b)]
    {P X : Finset α} {Q Y : Finset β} {d e : ℕ}
    (hp : ∀ a ∈ P, (Q.filter (R a)).card = d)
    (hq : ∀ b ∈ Q, (P.filter fun a => R a b).card = e)
    (hx : X ⊆ P) (hy : Y ⊆ Q) (hr : ∀ a ∈ X, ∀ b ∈ Y, ¬R a b) :
    P.card * d = Q.card * e ∧
    arcs5 R (P \ X) (Q \ Y) + X.card*d + Y.card*e = P.card*d := by
  have cp (Z : Finset α) (h : Z ⊆ P) : arcs5 R Z Q = Z.card*d := by
    rw [arcs5,sum_congr rfl (fun a ha => hp a (h ha)),sum_const,nsmul_eq_mul,Nat.cast_id]
  have cq (Z : Finset β) (h : Z ⊆ Q) : arcs5 R P Z = Z.card*e := by
    rw [arcs_swap5,sum_congr rfl (fun a ha => hq a (h ha)),sum_const,nsmul_eq_mul,Nat.cast_id]
  have c : arcs5 R (P \ X) Y + arcs5 R X Y = arcs5 R P Y := sum_sdiff hx
  have g : arcs5 R (P \ X) (Q \ Y) + arcs5 R (P \ X) Y = arcs5 R (P \ X) Q := by
    rw [arcs_swap5,arcs_swap5 R _ Y,arcs_swap5 R _ Q]
    exact sum_sdiff hy
  have f : arcs5 R (P \ X) Q + arcs5 R X Q = arcs5 R P Q := sum_sdiff hx
  rw [arcs_zero5.mpr hr,add_zero,cq Y hy] at c
  rw [cp X hx,cp P Subset.rfl] at f
  exact ⟨(cp P Subset.rfl).symm.trans (cq Q Subset.rfl),by omega⟩

theorem ratio_regular5 {α β : Type} [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} [∀ a b, Decidable (R a b)]
    {P X : Finset α} {Q Y : Finset β} {d e : ℕ}
    (hp : ∀ a ∈ P, (Q.filter (R a)).card = d)
    (hq : ∀ b ∈ Q, (P.filter fun a => R a b).card = e)
    (hx : X ⊆ P) (hy : Y ⊆ Q) (hr : ∀ a ∈ X, ∀ b ∈ Y, ¬R a b)
    (he : 0 < e) (hP : 0 < P.card) :
    X.card*Q.card + Y.card*P.card ≤ P.card*Q.card ∧
    (X.card*Q.card + Y.card*P.card = P.card*Q.card →
      ∀ a ∈ P \ X, ∀ b ∈ Q \ Y, ¬R a b) := by
  obtain ⟨h₁,h₂⟩ := arcs_balance5 hp hq hx hy hr
  have E : arcs5 R (P \ X) (Q \ Y)*P.card + (X.card*Q.card + Y.card*P.card)*e =
      P.card*Q.card*e := by
    calc
      _ = (arcs5 R (P \ X) (Q \ Y) + X.card*d + Y.card*e)*P.card := by
        rw [add_mul (X.card*Q.card), mul_assoc X.card,← h₁]
        ring
      _ = _ := by rw [h₂,mul_assoc P.card Q.card,← h₁]; ring
  constructor
  · exact le_of_mul_le_mul_right (le_trans (Nat.le_add_left _ _) E.le) he
  intro h
  rw [h] at E
  exact arcs_zero5.mp ((mul_eq_zero.mp (show arcs5 R (P \ X) (Q \ Y)*P.card = 0 by omega)).resolve_right hP.ne')

def connected5 {α β : Type} (P : Finset α) (Q : Finset β) (R : α → β → Prop) : Prop :=
  ∀ X ⊆ P, ∀ Y ⊆ Q, (∀ a ∈ P, ∀ b ∈ Q, R a b → (a ∈ X ↔ b ∈ Y)) →
    (X = P ∧ Y = Q) ∨ (X = ∅ ∧ Y = ∅)

theorem split_bound5 {p q x y c : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hx' : x ≤ p)
    (hc : 0 < c) (h : x*q + y*p ≤ p*q) :
    x + c*y ≤ max p (c*q) ∧ (x + c*y = max p (c*q) → x*q + y*p = p*q) := by
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left p (c*q)) hx
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right p (c*q)) (sub_nonneg.mpr hx')
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith [mul_le_mul_of_nonneg_left h hc.le]
  intro e
  by_contra ne
  linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne h ne) hc,congrArg (fun z => p*z) e]

theorem biregular_bound5 {α β : Type} [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} [∀ a b, Decidable (R a b)]
    {P X : Finset α} {Q Y : Finset β} {d e : ℕ} {c : ℝ}
    (hp : ∀ a ∈ P, (Q.filter (R a)).card = d)
    (hq : ∀ b ∈ Q, (P.filter fun a => R a b).card = e)
    (hx : X ⊆ P) (hy : Y ⊆ Q) (hr : ∀ a ∈ X, ∀ b ∈ Y, ¬R a b)
    (he : 0 < e) (hc : 0 < c) :
    (X.card:ℝ)+c*Y.card ≤ max (P.card:ℝ) (c*Q.card) ∧
    (connected5 P Q R → (X.card:ℝ)+c*Y.card = max (P.card:ℝ) (c*Q.card) →
      (X=P ∧ Y=∅) ∨ (X=∅ ∧ Y=Q)) := by
  by_cases hP : P.Nonempty
  · obtain ⟨hl,hg⟩ := ratio_regular5 hp hq hx hy hr he (card_pos.mpr hP)
    have e := split_bound5 (p:=(P.card:ℝ)) (q:=(Q.card:ℝ)) (y:=(Y.card:ℝ))
      (by exact_mod_cast card_pos.mpr hP) (Nat.cast_nonneg X.card)
      (by exact_mod_cast card_le_card hx) hc (by exact_mod_cast hl)
    refine ⟨e.1,?_⟩
    intro hconn hh
    have hz := hg (by exact_mod_cast e.2 hh)
    have hu : ∀ a ∈ P, ∀ b ∈ Q, R a b → (a ∈ X ↔ b ∈ Q \ Y) := by
      intro a ha b hb hab
      refine ⟨fun h => mem_sdiff.mpr ⟨hb,fun ht => hr a h b ht hab⟩,?_⟩
      intro h
      by_contra hn
      exact hz a (mem_sdiff.mpr ⟨ha,hn⟩) b h hab
    rcases hconn X hx _ sdiff_subset hu with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · left
      refine ⟨h₁,eq_empty_of_forall_notMem fun b hb => ?_⟩
      have : b ∈ Q \ Y := h₂.symm ▸ hy hb
      exact (mem_sdiff.mp this).2 hb
    · exact Or.inr ⟨h₁,Subset.antisymm hy (sdiff_eq_empty_iff_subset.mp h₂)⟩
  have ep := not_nonempty_iff_eq_empty.mp hP
  have eq : Q = ∅ := by
    apply eq_empty_of_forall_notMem
    intro b hb
    have ht := hq b hb
    simp [ep] at ht
    omega
  have ex := subset_empty.mp (hx.trans ep.subset)
  have ey := subset_empty.mp (hy.trans eq.subset)
  simp [ex,ey,ep,eq]

def claim_5 : Prop :=
  ∀ (α β : Type) (P : Finset α) (Q : Finset β) (R : α → β → Prop) (d e : ℕ)
    (X : Finset α) (Y : Finset β) (c : ℝ),
    (∀ a ∈ P, (Q.filter (R a)).card = d) →
    (∀ b ∈ Q, (P.filter fun a => R a b).card = e) →
    X ⊆ P → Y ⊆ Q → (∀ a ∈ X, ∀ b ∈ Y, ¬R a b) → 0 < c →
    (X.card:ℝ)+c*Y.card ≤ max (P.card:ℝ) (c*Q.card) ∧
    (connected5 P Q R → (X.card:ℝ)+c*Y.card = max (P.card:ℝ) (c*Q.card) →
      (X=P ∧ Y=∅) ∨ (X=∅ ∧ Y=Q))

theorem refute_claim_5 : ¬claim_5 := by
  intro h
  have he := (h Unit Unit {()} {()} (fun _ _ => False) 0 0 {()} {()} 1
    (by simp) (by simp) Subset.rfl Subset.rfl (by simp) (by norm_num)).1
  norm_num at he

def head5 (n k j : ℕ) := (hitX n k j).card
def tail5 (n l j : ℕ) := (coreX n l j).card
def gain5 (n k j : ℕ) := (n-(j+1)).choose (k-1)
def drop5 (n l j : ℕ) := (n-(j+1)).choose (l-j)

theorem star5 {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    head5 n k 1 = (n-1).choose (k-1) := by
  have h : hitX n k 1 = coreX n k 1 := by
    have hi : initialN 1 = {1} := by ext; simp [in_initial]; omega
    ext; simp [hit_memX,core_memX,hi]
  rw [head5,h,core_cardX hk hn]

theorem head_eq5 {n j : ℕ} (k : ℕ) (hj : j ≤ n) :
    head5 n k j = n.choose k - (n-j).choose k :=
  Nat.eq_sub_of_add_eq (hit_cardX k hj)

theorem tail_eq5 {n l j : ℕ} (hj : j ≤ l) (hn : l ≤ n) :
    tail5 n l j = (n-j).choose (l-j) := core_cardX hj hn

theorem head_mono5 (n k : ℕ) {j r : ℕ} (h : j ≤ r) :
    hitX n k j ⊆ hitX n k r := by
  intro A ha
  obtain ⟨hu,hh⟩ := hit_memX.mp ha
  exact hit_memX.mpr ⟨hu,fun hd => hh (hd.mono_right (initial_mono h))⟩

theorem tail_anti5 (n l : ℕ) {j r : ℕ} (h : j ≤ r) :
    coreX n l r ⊆ coreX n l j := by
  intro A ha
  obtain ⟨hu,hh⟩ := core_memX.mp ha
  exact core_memX.mpr ⟨hu,(initial_mono h).trans hh⟩

theorem new_hit5 (n k j : ℕ) :
    hitX n k (j+1) \ hitX n k j =
      traceX (initialN n) k (initialN (j+1)) {j+1} := by
  ext A
  rw [mem_sdiff, hit_memX, hit_memX, traceX_mem, ← in_layer, init_succX]
  have hj : j+1 ∉ initialN j := by simp [in_initial]
  constructor
  · rintro ⟨⟨h,h₁⟩,h₂⟩
    have hd : Disjoint A (initialN j) := by by_contra w; exact h₂ ⟨h,w⟩
    obtain ⟨x,hx,ht⟩ := not_disjoint_iff.mp h₁
    have hxe := (mem_insert.mp ht).resolve_right (disjoint_left.mp hd hx)
    subst x
    refine ⟨h,?_⟩
    ext z
    rw [mem_inter,mem_insert,mem_singleton]
    exact ⟨fun ⟨hz,e⟩ => e.resolve_right (disjoint_left.mp hd hz),
      fun he => he.symm ▸ ⟨hx,Or.inl rfl⟩⟩
  · rintro ⟨h,he⟩
    refine ⟨⟨h,not_disjoint_iff.mpr ⟨j+1,?_,mem_insert_self ..⟩⟩,?_⟩
    · exact (mem_inter.mp (he.symm ▸ (mem_singleton_self (j+1)) :
        j+1 ∈ A ∩ insert (j+1) (initialN j))).1
    rintro ⟨_,hn⟩
    obtain ⟨x,hx,hj'⟩ := not_disjoint_iff.mp hn
    have hh : x ∈ A ∩ insert (j+1) (initialN j) := mem_inter.mpr ⟨hx,mem_insert_of_mem hj'⟩
    rw [he,mem_singleton] at hh
    exact hj (hh ▸ hj')

theorem lost_core5 (n l j : ℕ) :
    coreX n l j \ coreX n l (j+1) =
      traceX (initialN n) l (initialN (j+1)) (initialN j) := by
  ext A
  rw [mem_sdiff,core_memX,core_memX,traceX_mem,← in_layer,init_succX]
  have hj : j+1 ∉ initialN j := by simp [in_initial]
  constructor
  · rintro ⟨⟨h,h₁⟩,h₂⟩
    have ha : j+1 ∉ A := fun hi => h₂ ⟨h,insert_subset hi h₁⟩
    refine ⟨h,?_⟩
    ext z
    rw [mem_inter,mem_insert]
    exact ⟨fun ⟨hz,e⟩ => e.resolve_left (by rintro rfl; contradiction),
      fun hh => ⟨h₁ hh,Or.inr hh⟩⟩
  · rintro ⟨h,he⟩
    refine ⟨⟨h,he ▸ inter_subset_left⟩,fun hh => hj ?_⟩
    rw [← he]
    exact mem_inter.mpr ⟨hh.2 (mem_insert_self ..),mem_insert_self ..⟩

theorem gain_card5 {n k j : ℕ} (hj : j < n) (hk : 0 < k) :
    (hitX n k (j+1) \ hitX n k j).card = gain5 n k j := by
  rw [new_hit5,traceX_card (initial_mono hj) (singleton_subset_iff.mpr
    (in_initial.mpr ⟨by omega,le_rfl⟩)) (by rw [card_singleton]; exact hk),
    initial_card,initial_card,card_singleton]
  rfl

theorem drop_card5 {n l j : ℕ} (hj : j < n) (hl : j ≤ l) :
    (coreX n l j \ coreX n l (j+1)).card = drop5 n l j := by
  rw [lost_core5,traceX_card (initial_mono hj) (initial_mono (Nat.le_succ _))
    (by rw [initial_card]; exact hl),initial_card,initial_card,initial_card]
  rfl

theorem head_step5 {n k j : ℕ} (hj : j < n) (hk : 0 < k) :
    head5 n k (j+1) = head5 n k j + gain5 n k j := by
  rw [← gain_card5 hj hk, add_comm (head5 n k j)]
  exact (card_sdiff_add_card_eq_card (head_mono5 n k (Nat.le_succ j))).symm

theorem tail_step5 {n l j : ℕ} (hj : j < n) (hl : j ≤ l) :
    tail5 n l j = tail5 n l (j+1) + drop5 n l j := by
  rw [← drop_card5 hj hl,add_comm]
  exact (card_sdiff_add_card_eq_card (tail_anti5 n l (Nat.le_succ j))).symm

theorem gap_ratio5 {n k l j : ℕ} {F G : Finset (Finset ℕ)}
    (hn : k+l ≤ n) (hk : 0 < k) (hj : j < l)
    (hp : hitX n k j ⊆ F) (hp' : F ⊆ hitX n k (j+1))
    (hq : G ⊆ coreX n l j) (hx : crossX F G) :
    (F.card-head5 n k j)*drop5 n l j + G.card*gain5 n k j ≤
      tail5 n l j*gain5 n k j := by
  let T := initialN (j+1)
  let S := initialN j
  let P := hitX n k (j+1) \ hitX n k j
  let Q := coreX n l j \ coreX n l (j+1)
  let X := F \ hitX n k j
  let Y := G \ coreX n l (j+1)
  have hjn : j < n := by omega
  have ht : T ⊆ initialN n := initial_mono hjn
  have hs : S ⊆ T := initial_mono (Nat.le_succ j)
  have hu : ({j+1} : Finset ℕ) ⊆ T := singleton_subset_iff.mpr (in_initial.mpr ⟨by omega,le_rfl⟩)
  have hd : Disjoint ({j+1} : Finset ℕ) S := disjoint_singleton_left.mpr
    (by simp [S,in_initial])
  have hsc : S.card = j := initial_card _
  have htc : T.card = j+1 := initial_card _
  have hP (A) (ha : A ∈ P) : (Q.filter (Disjoint A)).card = (n-(k+j)).choose (l-j) := by
    unfold P at ha
    unfold Q
    rw [new_hit5] at ha
    rw [lost_core5,trace_neighbors ht hs hd ha (by omega),initial_card,htc,hsc,card_singleton]
    congr 2
  have hQ (A) (ha : A ∈ Q) :
      (P.filter fun B => Disjoint B A).card = (n-(l+1)).choose (k-1) := by
    unfold Q at ha
    unfold P
    rw [lost_core5] at ha
    rw [show ((hitX n k (j+1) \ hitX n k j).filter fun B => Disjoint B A) =
        ((hitX n k (j+1) \ hitX n k j).filter (Disjoint A)) by
      apply filter_congr; intro B _; exact disjoint_comm]
    rw [new_hit5,trace_neighbors ht hu hd.symm ha (by rw [card_singleton]; exact hk),initial_card,htc,hsc,card_singleton]
    congr 2
    omega
  have hpc : P.card = gain5 n k j := gain_card5 hjn hk
  have hqc : Q.card = drop5 n l j := drop_card5 hjn hj.le
  have hX : X ⊆ P := sdiff_subset_sdiff hp' Subset.rfl
  have hY : Y ⊆ Q := sdiff_subset_sdiff hq Subset.rfl
  have hG : 0 < gain5 n k j := Nat.choose_pos (by omega)
  have h0 : 0 < (n-(l+1)).choose (k-1) := Nat.choose_pos (by omega)
  have h := (ratio_regular5 (R:=fun A B : Finset ℕ => Disjoint A B)
    hP hQ hX hY (fun _ ha _ hb => hx _ (mem_sdiff.mp ha).1 _ (mem_sdiff.mp hb).1)
    h0 (hpc.symm ▸ hG)).1
  have he : X.card = F.card - head5 n k j := card_sdiff_of_subset hp
  rw [he,hpc,hqc] at h
  have hsum : G.card ≤ Y.card + tail5 n l (j+1) := by
    have hh : G ⊆ Y ∪ coreX n l (j+1) := by
      intro A ha
      by_cases h' : A ∈ coreX n l (j+1)
      · exact mem_union_right _ h'
      exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h'⟩)
    exact (card_le_card hh).trans (card_union_le _ _)
  rw [tail_step5 hjn hj.le,add_mul]
  have h' := Nat.mul_le_mul_right (gain5 n k j) hsum
  rw [add_mul] at h'
  rw [Nat.mul_comm (drop5 n l j)]
  omega

theorem gap_real5 {n k l j a b : ℕ} (h : head5 n k j ≤ a)
    (hg : 0 < gain5 n k j)
    (hs : (a-head5 n k j)*drop5 n l j + b*gain5 n k j ≤ tail5 n l j*gain5 n k j) :
    (b:ℝ) + (((a:ℝ)-head5 n k j)/gain5 n k j)*drop5 n l j ≤ tail5 n l j := by
  have hp : (0:ℝ) < gain5 n k j := by exact_mod_cast hg
  have ht : ((a-head5 n k j:ℕ):ℝ)*drop5 n l j + (b:ℝ)*gain5 n k j ≤
      (tail5 n l j:ℝ)*gain5 n k j := by exact_mod_cast hs
  rw [Nat.cast_sub h] at ht
  rw [div_mul_eq_mul_div,add_comm,← le_sub_iff_add_le,div_le_iff₀ hp]
  linarith

theorem gain_rec5 {n k j : ℕ} (hj : j+1 < n) (hk : 0 < k) :
    ((n-(j+1):ℕ):ℝ)*gain5 n k (j+1) =
      ((n-(k+j):ℕ):ℝ)*gain5 n k j := by
  have e := Nat.choose_mul_succ_eq (n-(j+1+1)) (k-1)
  rw [show n-(j+1+1)+1 = n-(j+1) by omega,
    show n-(j+1)-(k-1) = n-(k+j) by omega,mul_comm, mul_comm _ (n-(k+j))] at e
  exact_mod_cast e

theorem drop_rec5 {n l j : ℕ} (hj : j+1 < n) (hl : j < l) :
    ((n-(j+1):ℕ):ℝ)*drop5 n l (j+1) =
      ((l-j:ℕ):ℝ)*drop5 n l j := by
  have e := Nat.add_one_mul_choose_eq (n-(j+1+1)) (l-(j+1))
  rw [show n-(j+1+1)+1 = n-(j+1) by omega, show l-(j+1)+1 = l-j by omega,
    mul_comm _ (l-j)] at e
  exact_mod_cast e

def curved5 (n k r : ℕ) (W : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j+1 < r →
    ((n-(j+1):ℕ):ℝ)*(W (j+1)-W (j+1+1)) ≤ ((n-(k+j):ℕ):ℝ)*(W j-W (j+1))

theorem curve_tail5 {n k l r : ℕ} (hn : k+l ≤ n) (hr : r ≤ l) :
    curved5 n k r (fun j => (tail5 n l j:ℝ)) := by
  intro j _ hj
  have eq (i : ℕ) (hi : i < l) :
      (tail5 n l i:ℝ)-tail5 n l (i+1) = drop5 n l i := by
    rw [sub_eq_iff_eq_add,tail_step5 (by omega : i<n) hi.le,Nat.cast_add,add_comm]
  rw [eq (j+1) (by omega),eq j (by omega),drop_rec5 (by omega) (by omega)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : l-j ≤ n-(k+j))) (by positivity)

theorem curve_mul5 {n k r : ℕ} {W : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : curved5 n k r W) : curved5 n k r (fun i => c*W i) := by
  intro j hj hr
  rw [← mul_sub,← mul_sub,mul_left_comm _ c,mul_left_comm _ c]
  exact mul_le_mul_of_nonneg_left (h j hj hr) hc

theorem curve_sum5 {α : Type} {n k r : ℕ} (S : Finset α) (W : α → ℕ → ℝ)
    (h : ∀ i ∈ S, curved5 n k r (W i)) :
    curved5 n k r (fun j => ∑ i ∈ S, W i j) := by
  intro j hj hr
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, mul_sum]
  exact sum_le_sum fun i hi => h i hi j hj hr

noncomputable def value5 (n k : ℕ) (W : ℕ → ℝ) (i : ℕ) : ℝ := head5 n k i + W i

theorem slope_step5 {n k r : ℕ} {W : ℕ → ℝ}
    (hk : 0 < k) (hn : k+r ≤ n) (h : curved5 n k r W)
    (j : ℕ) (hj : 1 ≤ j) (hr : j+1 < r)
    (he : value5 n k W j ≤ value5 n k W (j+1)) :
    value5 n k W (j+1) ≤ value5 n k W (j+1+1) := by
  unfold value5 at he ⊢
  rw [head_step5 (by omega : j<n) hk,Nat.cast_add] at he
  rw [head_step5 (by omega : j+1<n) hk,Nat.cast_add]
  have ht : W j - W (j+1) ≤ gain5 n k j := by linarith
  have hh := (h j hj hr).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [← gain_rec5 (by omega : j+1 < n) hk] at hh
  have ho := le_of_mul_le_mul_left hh (by exact_mod_cast (by omega : 0 < n-(j+1)))
  linarith

theorem endpoint5 {n k r : ℕ} {W : ℕ → ℝ}
    (hk : 0 < k) (hn : k+r ≤ n) (h : curved5 n k r W)
    (i : ℕ) (hi : 1 ≤ i) (hir : i ≤ r) :
    value5 n k W i ≤ max (value5 n k W r) (value5 n k W 1) := by
  let f := value5 n k W
  by_cases hc : f i ≤ f 1
  · exact le_max_of_le_right hc
  have ha : ∀ j, 1 ≤ j → j ≤ r → f 1 < f j → j < r → f j ≤ f (j+1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _ h'; exact (lt_irrefl _ h').elim
    | succ j hj ih =>
      intro h₁ h₂ h₃
      apply slope_step5 hk hn h j hj h₃
      by_cases hh : f 1 < f j
      · exact ih (by omega) hh (by omega)
      exact (le_of_not_gt hh).trans h₂.le
  have hb : ∀ j, i ≤ j → j ≤ r → f i ≤ f j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hj ih =>
      intro h₁
      have ht := ih (by omega)
      exact ht.trans (ha j (by omega) (by omega) ((lt_of_not_ge hc).trans_le ht) h₁)
  exact le_max_of_le_left (hb r hir le_rfl)

theorem cap_cross5 {n k l j : ℕ} {F G : Finset (Finset ℕ)}
    (hn : k+l ≤ n) (hk : 0 < k) (hj : j ≤ l)
    (hf : uniformFam n k F) (hg : uniformFam n l G) (hx : crossX F G)
    (h : tail5 n l j ≤ G.card) : F.card ≤ head5 n k j := by
  obtain ⟨L,M,hL,hM,eL,eM,hx'⟩ := cross_lexX hf hg hx
  have hs : coreX n l j ⊆ M := lex_subsetX (core_lexX _ _ _) hM (eM.symm ▸ h)
  rw [← eL]
  exact card_le_card ((largest_valid5 hn hk hj).2.2.2.1 L hL.1 (fun A ha B hb => hx' A ha B (hs hb)))

theorem bracket5 {n k r a : ℕ} (hr : 1 ≤ r)
    (h₁ : head5 n k 1 < a) (h₂ : a ≤ head5 n k r) :
    ∃ j, 1 ≤ j ∧ j < r ∧ head5 n k j ≤ a ∧ a ≤ head5 n k (j+1) := by
  induction r, hr using Nat.le_induction with
  | base => omega
  | succ r hr ih =>
    by_cases hb : a ≤ head5 n k r
    · obtain ⟨j,e,f,g,h⟩ := ih hb
      exact ⟨j,e,by omega,g,h⟩
    exact ⟨r,hr,by omega,le_of_not_ge hb,h₂⟩

theorem cross_slice5 {n k l j : ℕ} {F G : Finset (Finset ℕ)}
    (hn : k+l ≤ n) (hk : 0 < k) (hj : j < l)
    (hf : uniformFam n k F) (hg : uniformFam n l G) (hx : crossX F G)
    (h : head5 n k j ≤ F.card) (h' : F.card ≤ head5 n k (j+1)) :
    (G.card:ℝ) + (((F.card:ℝ)-head5 n k j)/gain5 n k j)*drop5 n l j ≤ tail5 n l j := by
  obtain ⟨L,M,hL,hM,eL,eM,hx'⟩ := cross_lexX hf hg hx
  have sub : hitX n k j ⊆ L := lex_subsetX (hit_lexX _ _ _) hL (by rw [eL]; exact h)
  have sup : L ⊆ hitX n k (j+1) := lex_subsetX hL (hit_lexX _ _ _) (by rw [eL]; exact h')
  have inc := (largest_valid5 hn hk hj.le).2.2.2.2 M hM.1
    (fun A ha B hb => hx' A (sub ha) B hb)
  have hG : 0 < gain5 n k j := Nat.choose_pos (by omega)
  apply gap_real5 h hG
  rw [← eL,← eM]
  exact gap_ratio5 hn hk hj sub sup inc hx'

theorem interpolate5 {n k r j a : ℕ} {W : ℕ → ℝ} {b : ℝ}
    (hk : 0 < k) (hn : k+r ≤ n) (hj : 1 ≤ j) (hr : j < r)
    (h : curved5 n k r W) (hl : head5 n k j ≤ a) (hu : a ≤ head5 n k (j+1))
    (hs : b + (((a:ℝ)-head5 n k j)/gain5 n k j)*(W j-W (j+1)) ≤ W j) :
    a + b ≤ max (value5 n k W r) (value5 n k W 1) := by
  let t := ((a:ℝ)-head5 n k j)/gain5 n k j
  have hg : 0 < gain5 n k j := Nat.choose_pos (by omega)
  have hgp : (0:ℝ) < gain5 n k j := by exact_mod_cast hg
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hl)) hgp.le
  have step := head_step5 (by omega : j<n) hk
  have ht' : t ≤ 1 := by
    rw [step] at hu
    apply (div_le_iff₀ hgp).mpr
    rw [one_mul,sub_le_iff_le_add,add_comm]
    exact_mod_cast hu
  have he : t*gain5 n k j = (a:ℝ)-head5 n k j := div_mul_cancel₀ _ hgp.ne'
  have h₁ := mul_le_mul_of_nonneg_left (endpoint5 hk hn h j hj hr.le) (sub_nonneg.mpr ht')
  have h₂ := mul_le_mul_of_nonneg_left (endpoint5 hk hn h (j+1) (by omega) hr) ht
  change b+t*(W j-W (j+1)) ≤ W j at hs
  have e₁ : value5 n k W j = (head5 n k j:ℝ)+W j := rfl
  have e₂ : value5 n k W (j+1) = (head5 n k j:ℝ)+gain5 n k j+W (j+1) := by
    rw [value5, step, Nat.cast_add]
  rw [e₁] at h₁
  rw [e₂] at h₂
  linear_combination hs + h₁ + h₂ - he

theorem weighted5 {n k l r : ℕ} {F G : Finset (Finset ℕ)} {c : ℝ}
    (hn : k+l ≤ n) (hk : 0 < k) (hr : 1 ≤ r) (hℓ : r ≤ l) (hc : 0 < c)
    (hf : uniformFam n k F) (hg : uniformFam n l G) (hx : crossX F G)
    (hlo : tail5 n l r ≤ G.card) (hhi : G.card ≤ tail5 n l 1) :
    (F.card:ℝ)+c*G.card ≤ max ((head5 n k r:ℝ)+c*tail5 n l r)
      ((head5 n k 1:ℝ)+c*tail5 n l 1) := by
  by_cases ha : F.card ≤ head5 n k 1
  · exact le_max_of_le_right (add_le_add (by exact_mod_cast ha)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hhi) hc.le))
  obtain ⟨j,hj,hjr,h,h'⟩ := bracket5 hr (lt_of_not_ge ha) (cap_cross5 hn hk hℓ hf hg hx hlo)
  apply interpolate5 hk (by omega : k+r ≤ n) hj hjr (curve_mul5 hc.le (curve_tail5 hn hℓ)) h h'
  have ht := cross_slice5 hn hk (hjr.trans_le hℓ) hf hg hx h h'
  have hq : (tail5 n l j:ℝ) = (tail5 n l (j+1):ℝ) + drop5 n l j := by
    exact_mod_cast tail_step5 (by omega : j<n) (hjr.trans_le hℓ).le
  rw [← mul_sub, show (tail5 n l j:ℝ)-tail5 n l (j+1) = drop5 n l j by linarith, mul_left_comm _ c, ← mul_add]
  exact mul_le_mul_of_nonneg_left ht hc.le

noncomputable def part5 (n k l r : ℕ) (c : ℝ) : ℝ :=
    ((n.choose k:ℝ) - (n-r).choose k) + c*(n-r).choose (l-r)
noncomputable def starPart5 (n k l : ℕ) (c : ℝ) : ℝ :=
    (n-1).choose (k-1) + c*(n-1).choose (l-1)
noncomputable def opt5 (n k l r : ℕ) (c : ℝ) :=
    max (part5 n k l r c) (starPart5 n k l c)

theorem part_rewrite5 {n k l r : ℕ} (hl : r ≤ l) (hn : l ≤ n) (c : ℝ) :
    part5 n k l r c = (head5 n k r:ℝ) + c*tail5 n l r := by
  rw [part5,head_eq5 k (hl.trans hn),tail_eq5 hl hn,
    Nat.cast_sub (Nat.choose_le_choose k (Nat.sub_le _ _))]

def claim_6 : Prop :=
  ∀ n k l r : ℕ, ∀ c : ℝ, 0 < k → k+l ≤ n → 1 ≤ r → r ≤ l → 0 < c →
  ∀ F G, uniformFam n k F → uniformFam n l G → crossX F G →
    (n-r).choose (l-r) ≤ G.card → G.card ≤ (n-1).choose (l-1) →
    (F.card:ℝ)+c*G.card ≤ opt5 n k l r c

theorem prove_claim_6 : claim_6 := by
  intro n k l r c hk hn hr hl hc F G hf hg hx h₁ h₂
  rw [opt5,part_rewrite5 hl (by omega),starPart5,← star5 hk (by omega : k ≤ n),
    ← tail_eq5 (hr.trans hl) (by omega : l ≤ n)]
  apply weighted5 hn hk hr hl hc hf hg hx
  · rwa [tail_eq5 hl (by omega)]
  · rwa [tail_eq5 (hr.trans hl) (by omega)]

def complementPair5 (n k : ℕ) (F G : Finset (Finset ℕ)) : Prop :=
  F = layer (initialN n) k \ G.image (fun Y => initialN n \ Y)

def equalityList5 (n k l r : ℕ) (c : ℝ) (F G : Finset (Finset ℕ)) : Prop :=
  (starPart5 n k l c ≤ part5 n k l r c ∧ k+l < n ∧
    F = hitX n k r ∧ G = coreX n l r) ∨
  (part5 n k l r c ≤ starPart5 n k l c ∧ k+l < n ∧
    F = fullStar n k 1 ∧ G = fullStar n l 1) ∨
  (n=k+l ∧ c < 1 ∧ G.card = (n-r).choose (l-r) ∧ complementPair5 n k F G) ∨
  (n=k+l ∧ c=1 ∧ (n-r).choose (l-r) ≤ G.card ∧ G.card ≤ (n-1).choose (l-1) ∧
    complementPair5 n k F G) ∨
  (n=k+l ∧ 1 < c ∧ G.card = (n-1).choose (l-1) ∧ complementPair5 n k F G)

def claim_7 : Prop :=
  ∀ n k l r : ℕ, ∀ c : ℝ, 0 < k → k+l ≤ n → 1 ≤ r → r ≤ l → 0 < c →
  ∀ F G, uniformFam n k F → uniformFam n l G → crossX F G →
    (n-r).choose (l-r) ≤ G.card → G.card ≤ (n-1).choose (l-1) →
    ((F.card:ℝ)+c*G.card = opt5 n k l r c ↔ equalityList5 n k l r c F G)

theorem refute_claim_7 : ¬claim_7 := by
  intro h
  let A : Finset (Finset ℕ) := {{2}}
  have ha : uniformFam 3 1 A := by
    intro X hx
    rw [show X = {2} from mem_singleton.mp hx]
    exact in_layer.mpr ⟨singleton_subset_iff.mpr (in_initial.mpr (by decide)),card_singleton _⟩
  have hx : crossX A A := by
    intro X hX Y hY
    rw [mem_singleton.mp hX,mem_singleton.mp hY]
    simp
  have hh := (h 3 1 1 1 1 (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)
    A A ha ha hx (by simp [A]) (by simp [A])).mp
    (by norm_num [A,opt5,part5,starPart5])
  have hx₁ : A ≠ hitX 3 1 1 := by
    intro e
    have he : ({2} : Finset ℕ) ∈ hitX 3 1 1 := e ▸ mem_singleton_self _
    exact (hit_memX.mp he).2 (disjoint_singleton_left.mpr (by simp [in_initial]))
  have hx₂ : A ≠ fullStar 3 1 1 := by
    intro e
    have he : ({2} : Finset ℕ) ∈ fullStar 3 1 1 := e ▸ mem_singleton_self _
    simpa using (mem_filter.mp he).2
  simp [equalityList5,hx₁,hx₂] at hh

theorem layer_size5 (n k : ℕ) : (layer (initialN n) k).card = n.choose k := by
  rw [layer,card_powersetCard,initial_card]

theorem complement_sum5 {n k l : ℕ} {F G : Finset (Finset ℕ)}
    (hn : n=k+l) (hf : uniformFam n k F) (hg : uniformFam n l G) (hx : crossX F G) :
    F.card + G.card ≤ n.choose k ∧
    (complementPair5 n k F G ↔ F.card + G.card = n.choose k) := by
  let T := G.image (fun Y => initialN n \ Y)
  let V := layer (initialN n) k
  have hc : T.card = G.card := by
    apply card_image_iff.mpr
    intro A ha B hb he
    change initialN n \ A = initialN n \ B at he
    have h := congrArg (fun W => initialN n \ W) he
    simpa only [Finset.sdiff_sdiff_eq_self (in_layer.mp (hg ha)).1,
      Finset.sdiff_sdiff_eq_self (in_layer.mp (hg hb)).1] using h
  have ht : T ⊆ V := by
    intro A ha
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp ha
    obtain ⟨hs,he⟩ := in_layer.mp (hg hy)
    exact in_layer.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hs,initial_card,he]; omega⟩
  have hh : F ⊆ V \ T := by
    refine fun A ha => mem_sdiff.mpr ⟨hf ha,?_⟩
    intro h
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp h
    exact hx _ ha Y hy (disjoint_left.mpr fun _ hh => (mem_sdiff.mp hh).2)
  have he := card_sdiff_add_card_eq_card ht
  rw [hc, show V.card = n.choose k from layer_size5 n k] at he
  constructor
  · have hh' := card_le_card hh
    omega
  change F = V \ T ↔ _
  constructor
  · intro e; rwa [e]
  intro e
  exact eq_of_subset_of_card_le hh (by omega)

theorem boundary_iff5 {n k l r : ℕ} {F G : Finset (Finset ℕ)} {c : ℝ}
    (hn : n=k+l) (hk : 0 < k) (hr : 1 ≤ r) (hl : r ≤ l)
    (hf : uniformFam n k F) (hg : uniformFam n l G) (hx : crossX F G)
    (lo : (n-r).choose (l-r) ≤ G.card) (hi : G.card ≤ (n-1).choose (l-1)) :
    ((F.card:ℝ)+c*G.card = opt5 n k l r c ↔ equalityList5 n k l r c F G) := by
  obtain ⟨le,iff⟩ := complement_sum5 hn hf hg hx
  have hj : (n-r).choose k = (n-r).choose (l-r) :=
    Nat.choose_symm_of_eq_add (by omega)
  have ht := hit_cardX (n:=n) k (j:=1) (by omega)
  change head5 n k 1 + (n-1).choose k = _ at ht
  rw [star5 hk (by omega), Nat.choose_symm_of_eq_add
    (show n-1 = k+(l-1) by omega)] at ht
  have le' : (F.card:ℝ)+G.card ≤ n.choose k := by exact_mod_cast le
  have ht' : ((n-1).choose (k-1):ℝ)+(n-1).choose (l-1) = n.choose k := by exact_mod_cast ht
  have lo' : ((n-r).choose (l-r):ℝ) ≤ G.card := by exact_mod_cast lo
  have hi' : (G.card:ℝ) ≤ (n-1).choose (l-1) := by exact_mod_cast hi
  have heq : complementPair5 n k F G ↔ (F.card:ℝ)+G.card = n.choose k := by
    rw [iff];norm_cast
  have bs : part5 n k l r c = (n.choose k:ℝ)+(c-1)*(n-r).choose (l-r) := by
    rw [part5,hj];ring
  have ts : starPart5 n k l c = (n.choose k:ℝ)+(c-1)*(n-1).choose (l-1) := by
    rw [starPart5,← ht'];ring
  have hn' : ¬k+l<n := by omega
  simp only [equalityList5,hn',false_and,and_false,false_or,true_and,lo,hi,heq,show (n=k+l) = True from eq_true hn]
  rw [opt5,bs,ts]
  rcases lt_trichotomy c 1 with hc|hc|hc
  · have hh : c-1 < 0 := by linarith
    rw [max_eq_left (add_le_add_right (mul_le_mul_of_nonpos_left (lo'.trans hi') hh.le) _)]
    simp only [hc, not_lt.mpr hc.le, hc.ne, false_and,or_false,true_and]
    constructor
    · intro e
      have hx0 : (G.card:ℝ) = (n-r).choose (l-r) := by
        by_contra! h'
        have := mul_lt_mul_of_neg_left (lt_of_le_of_ne lo' (Ne.symm h')) hh
        linarith
      exact ⟨by exact_mod_cast hx0, by rw [hx0] at e ⊢; linarith⟩
    rintro ⟨e,h⟩
    rw [e] at h ⊢
    linarith
  · subst c; simp
  · have hh : 0 < c-1 := by linarith
    rw [max_eq_right (add_le_add_right (mul_le_mul_of_nonneg_left (lo'.trans hi') hh.le) _)]
    simp only [hc,not_lt.mpr hc.le, hc.ne',false_and,false_or,true_and]
    constructor
    · intro e
      have hx0 : (G.card:ℝ) = (n-1).choose (l-1) := by
        by_contra! h'
        have := mul_lt_mul_of_pos_left (lt_of_le_of_ne hi' h') hh
        linarith
      exact ⟨by exact_mod_cast hx0, by rw [hx0] at e ⊢;linarith⟩
    rintro ⟨e,h⟩
    rw [e] at h ⊢
    linarith

theorem equality_sufficient5 {n k l r : ℕ} {F G : Finset (Finset ℕ)} {c : ℝ}
    (hn : k+l ≤ n) (hk : 0 < k) (hr : 1 ≤ r) (hl : r ≤ l)
    (hf : uniformFam n k F) (hg : uniformFam n l G) (hx : crossX F G)
    (lo : (n-r).choose (l-r) ≤ G.card) (hi : G.card ≤ (n-1).choose (l-1))
    (h : equalityList5 n k l r c F G) :
    (F.card:ℝ)+c*G.card = opt5 n k l r c := by
  rcases hn.eq_or_lt with he|he
  · exact (boundary_iff5 he.symm hk hr hl hf hg hx lo hi).mpr h
  rcases h with ⟨e,_,rfl,rfl⟩|⟨e,_,rfl,rfl⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
  · rw [opt5,max_eq_left e,part_rewrite5 hl (by omega)]
    rfl
  · have hi₁ := in_initial.mpr (show 1 ≤ 1 ∧ 1 ≤ n by omega)
    rw [opt5,max_eq_right e,starPart5,fullStar_card hk hi₁,fullStar_card (hr.trans hl) hi₁]
  all_goals omega

theorem choose_central5 {n a b : ℕ} (h : a ≤ b) (hs : a+b ≤ n) :
    n.choose a ≤ n.choose b := by
  have aux (k : ℕ) (h₁ : a ≤ k) (h₂ : k ≤ n/2) : n.choose a ≤ n.choose k := by
    induction k, h₁ using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left h₂)
  by_cases hb : b ≤ n/2
  · exact aux b h hb
  rw [← Nat.choose_symm (show b ≤ n by omega)]
  exact aux (n-b) (by omega) (by omega)

theorem disjoint_count5 (n k l : ℕ) :
    n.choose k * (n-k).choose l = n.choose l * (n-l).choose k := by
  have hk := Nat.choose_mul (n:=n) (show k ≤ k+l by omega)
  have hl := Nat.choose_mul (n:=n) (show l ≤ k+l by omega)
  rw [Nat.add_sub_cancel_left] at hk
  rw [Nat.add_sub_cancel] at hl
  rw [← hk,← hl, Nat.choose_symm_of_eq_add (show k+l=k+l from rfl)]

theorem head_swap5 {n k l : ℕ} (hn : k+l ≤ n) (hl : l ≤ k) :
    head5 n l k ≤ head5 n k l := by
  have he : n.choose k*head5 n l k = n.choose l*head5 n k l := by
    refine Nat.add_right_cancel (m:=n.choose k * (n-k).choose l) ?_
    rw [← Nat.mul_add,show head5 n l k + _ = _ from hit_cardX (n:=n) l (j:=k) (by omega),
      disjoint_count5,← Nat.mul_add,show head5 n k l + _ = _ from hit_cardX (n:=n) k (j:=l) (by omega),
      Nat.mul_comm]
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (show l ≤ n by omega))
  exact (Nat.mul_le_mul_right _ (choose_central5 hl (by omega : l+k ≤ n))).trans he.le

theorem walk_up5 {n k l : ℕ} (hn : k+l ≤ n) (hl : l ≤ k)
    {i j : ℕ} (h₁ : 1 ≤ i) (h₂ : i ≤ j) (h₃ : j ≤ l) :
    head5 n k i+tail5 n l i ≤ head5 n k j+tail5 n l j := by
  induction j,h₂ using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have h : drop5 n l j ≤ gain5 n k j :=
      choose_central5 (by omega) (by omega)
    have ht := ih (by omega)
    rw [tail_step5 (by omega : j<n) (by omega : j ≤ l)] at ht
    rw [head_step5 (by omega : j<n) (by omega : 0<k)]
    omega

def step5_8 : Prop :=
  ∀ n k l : ℕ, 0 < l → l ≤ k → k+l ≤ n →
    (n-1).choose (k-1)+(n-1).choose (l-1)+(n-l).choose k ≤ n.choose k+1

theorem prove_step5_8 : step5_8 := by
  intro n k l hp hl hn
  have h := walk_up5 hn hl (i:=1) (j:=l) le_rfl hp le_rfl
  rw [star5 (by omega) (by omega),tail_eq5 (show 1 ≤ l from hp) (by omega),tail_eq5 le_rfl (by omega),
    Nat.sub_self,Nat.choose_zero_right] at h
  have hh : head5 n k l + (n-l).choose k = n.choose k := hit_cardX _ (by omega)
  omega

def step5_9 : Prop :=
  ∀ n k l : ℕ, 0 < l → l ≤ k → k+l ≤ n →
    n.choose l + (n-l).choose k ≤ n.choose k + (n-k).choose l

theorem prove_step5_9 : step5_9 := by
  intro n k l _ hl hn
  have h := head_swap5 hn hl
  have h₁ : head5 n k l + (n-l).choose k = n.choose k := hit_cardX _ (by omega)
  have h₂ : head5 n l k + (n-k).choose l = n.choose l := hit_cardX _ (by omega)
  omega

theorem endpoint_pair5 {n k l : ℕ} {F G : Finset (Finset ℕ)}
    (hn : k+l ≤ n) (hk : 0 < k) (hl : 0 < l)
    (hf : uniformFam n k F) (hg : uniformFam n l G) (hx : crossX F G)
    (hb : G.Nonempty) (hhi : G.card ≤ (n-1).choose (l-1)) :
    F.card+G.card ≤ max (head5 n k l+1) ((n-1).choose (k-1)+(n-1).choose (l-1)) := by
  have h := weighted5 (c:=1) hn hk hl le_rfl (by norm_num) hf hg hx
    (by simpa [tail_eq5 le_rfl (show l ≤ n by omega)] using (show 1 ≤ G.card from card_pos.mpr hb))
    (by rwa [tail_eq5 hl (by omega)])
  rw [star5 hk (by omega),tail_eq5 hl (by omega),tail_eq5 le_rfl (by omega),
    Nat.sub_self,Nat.choose_zero_right,one_mul,one_mul,one_mul,Nat.cast_one] at h
  exact_mod_cast h

theorem pair_bound5 {n k l : ℕ} {F G : Finset (Finset ℕ)}
    (hn : k+l ≤ n) (hk : 0 < k) (hl : 0 < l) (hlk : l ≤ k)
    (hf : uniformFam n k F) (hg : uniformFam n l G) (hx : crossX F G)
    (ha : F.Nonempty) (hb : G.Nonempty) : F.card+G.card ≤ head5 n k l+1 := by
  have ht := prove_step5_8 n k l hl hlk hn
  have hh : head5 n k l + (n-l).choose k = n.choose k := hit_cardX _ (by omega)
  rcases crosses_starX hn hk hl hf hg hx with h|h
  · have hs := endpoint_pair5 (by omega : l+k ≤ n) hl hk hg hf (cross_flipX hx) ha h
    have he := head_swap5 hn hlk
    omega
  · have hs := endpoint_pair5 hn hk hl hf hg hx hb h
    omega

def claim_8 : Prop :=
  ∀ n k l : ℕ, 0 < l → l ≤ k → k+l ≤ n →
    ∀ F G, uniformFam n k F → uniformFam n l G → crossX F G → F.Nonempty → G.Nonempty →
      F.card + G.card + (n-l).choose k ≤ n.choose k+1

theorem prove_claim_8 : claim_8 := by
  intro n k l hl hlk hn F G hf hg hx ha hb
  have h := pair_bound5 hn (by omega) hl hlk hf hg hx ha hb
  have he : head5 n k l + (n-l).choose k = n.choose k := hit_cardX _ (by omega)
  omega

def claim_9 : Prop :=
  ∀ n k : ℕ, 0 < k → 2*k ≤ n →
    ∀ F G, uniformFam n k F → uniformFam n k G → crossX F G → F.Nonempty → G.Nonempty →
      F.card + G.card + (n-k).choose k ≤ n.choose k+1

theorem prove_claim_9 : claim_9 := fun n k hk hn =>
  prove_claim_8 n k k hk le_rfl (by omega)

theorem bin_pair5 {n a b r : ℕ} (hr : 0 < r) (h : a ≤ b) (hn : a+b ≤ n) :
    (n-b).choose r+b.choose r ≤ (n-a).choose r+a.choose r := by
  have step (i : ℕ) (hi : i < n/2) :
      (n-(i+1)).choose r+(i+1).choose r ≤ (n-i).choose r+i.choose r := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have e := Nat.choose_succ_succ (n-(i+1)) s
    rw [show (n-(i+1)).succ = n-i by omega] at e
    rw [e,Nat.choose_succ_succ i s]
    have ht := Nat.choose_le_choose s (by omega : i ≤ n-(i+1))
    omega
  have f (j : ℕ) (hj : a ≤ j) (hj' : j ≤ n/2) :
      (n-j).choose r+j.choose r ≤ (n-a).choose r+a.choose r := by
    induction j,hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (step j hj').trans (ih (by omega))
  by_cases hb : b ≤ n/2
  · exact f b h hb
  have e := f (n-b) (by omega) (by omega)
  rw [Nat.sub_sub_self (show b ≤ n by omega),add_comm] at e
  exact e

theorem core_sub_hit5 (n k : ℕ) {r : ℕ} (hr : 0 < r) :
    coreX n k r ⊆ hitX n k r := by
  intro A ha
  obtain ⟨hl,h⟩ := core_memX.mp ha
  have he := in_initial.mpr (show 1 ≤ 1 ∧ 1 ≤ r by omega)
  exact hit_memX.mpr ⟨hl,not_disjoint_iff.mpr ⟨1,h he,he⟩⟩

theorem middle_prod5 {n k r : ℕ} (hr : 0 < r) (hk : r ≤ k) (hn : k ≤ n) :
    n.choose r * (head5 n k r-tail5 n k r) =
    n.choose k * (n.choose r - ((n-k).choose r + k.choose r)) := by
  have het : head5 n k r+(n-r).choose k = n.choose k := hit_cardX _ (hk.trans hn)
  have el : tail5 n k r ≤ head5 n k r := card_le_card (core_sub_hit5 _ _ hr)
  have h := Nat.mul_sub (n.choose k) (n.choose r) ((n-k).choose r + k.choose r)
  rw [h,Nat.mul_add, disjoint_count5, Nat.choose_mul hk, Nat.mul_comm (n.choose k) (n.choose r),
    ← Nat.mul_add, ← Nat.mul_sub,← tail_eq5 hk hn]
  congr 1
  omega

theorem exchange5 {n k l r : ℕ} (hr : 0 < r) (hl : r ≤ l)
    (h : l ≤ k) (hn : k+l ≤ n) :
    head5 n l r + tail5 n k r ≤ head5 n k r + tail5 n l r := by
  have e : head5 n l r - tail5 n l r ≤ head5 n k r - tail5 n k r := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (show r ≤ n by omega))
    rw [middle_prod5 hr hl (by omega), middle_prod5 hr (hl.trans h) (by omega)]
    exact Nat.mul_le_mul (choose_central5 h (by omega)) (Nat.sub_le_sub_left
      (bin_pair5 hr h (by omega)) _)
  have e₁ : tail5 n k r ≤ head5 n k r := card_le_card (core_sub_hit5 n k hr)
  omega

theorem hit_positive5 {n k r : ℕ} (hk : 0 < k) (hr : 0 < r) (hn : k ≤ n) :
    (hitX n k r).Nonempty := by
  apply Nonempty.mono (head_mono5 n k (show 1 ≤ r from hr))
  rw [← card_pos]
  change 0 < head5 n k 1
  rw [star5 hk hn]
  exact Nat.choose_pos (by omega)

theorem core_positive5 {n l r : ℕ} (hl : r ≤ l) (hn : l ≤ n) :
    (coreX n l r).Nonempty := by
  rw [← card_pos,core_cardX hl hn]
  exact Nat.choose_pos (by omega)

theorem tail_diag5 {n k : ℕ} (hk : k ≤ n) : tail5 n k k = 1 := by
  rw [tail_eq5 le_rfl hk,Nat.sub_self,Nat.choose_zero_right]

theorem general_exchange5 {n k l r : ℕ} (hr : 0 < r) (hrk : r ≤ k)
    (hl : 0 < l) (h : l ≤ k) (hn : k+l ≤ n) :
    head5 n l r + tail5 n k r ≤ head5 n k (min r l) + tail5 n l (min r l) := by
  rcases le_total r l with he|he
  · rw [min_eq_left he]
    exact exchange5 hr he h hn
  rw [min_eq_right he,tail_diag5 (by omega),add_comm (head5 n l r)]
  exact pair_bound5 hn (by omega) hl h (core_lexX _ _ _).1 (hit_lexX _ _ _).1
    (extremal_crossX n k l r) (core_positive5 hrk (by omega))
    (hit_positive5 hl hr (by omega))

def multi5 {ι : Type} (n : ℕ) (k : ι → ℕ) (A : ι → Finset (Finset ℕ)) : Prop :=
  (∀ i, uniformFam n (k i) (A i)) ∧ ∀ i j, i ≠ j → crossX (A i) (A j)

def manyStar5 {ι : Type} [Fintype ι] (n : ℕ) (k : ι → ℕ) :=
  ∑ i, (n-1).choose (k i-1)

def manyHead5 {ι : Type} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (k : ι → ℕ) (p : ι) (r : ℕ) :=
  head5 n (k p) r + ∑ i ∈ univ.erase p, tail5 n (k i) r

theorem aggregate5 {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {k : ι → ℕ}
    {A : ι → Finset (Finset ℕ)} (hp : ∀ i, 0 < k i)
    (hn : ∀ i j, i ≠ j → k i+k j ≤ n)
    (hu : multi5 n k A) (he : ∀ i, (A i).Nonempty)
    (p b : ι) (hpb : p ≠ b) (hb : ∀ i, i ≠ p → k b ≤ k i)
    (ha : (n-1).choose (k p-1) < (A p).card) :
    (∑ i, (A i).card) ≤ max (manyHead5 n k p (k b)) (manyStar5 n k) := by
  let S := (univ : Finset ι).erase p
  let r := k b
  have hnr : k p+r ≤ n := hn _ _ hpb
  have hr : 1 ≤ r := hp b
  have hkp := hp p
  let W : ℕ → ℝ := fun j => ∑ i ∈ S, (tail5 n (k i) j:ℝ)
  have cur : curved5 n (k p) r W := by
    apply curve_sum5 S (fun i j => (tail5 n (k i) j:ℝ))
    intro i hi
    have hnip := (mem_erase.mp hi).1
    exact curve_tail5 (hn p i (Ne.symm hnip)) (hb i hnip)
  have hr₁ : head5 n (k p) 1 < (A p).card := by rwa [star5 hkp (by omega)]
  have hr₂ : (A p).card ≤ head5 n (k p) r := by
    exact cap_cross5 hnr hkp (show r ≤ k b from le_rfl) (hu.1 p) (hu.1 b) (hu.2 p b hpb)
      (by rw [tail_diag5 (by dsimp [r] at *;omega)];exact card_pos.mpr (he b))
  obtain ⟨j,hj,hjr,hj₁,hj₂⟩ := bracket5 hr hr₁ hr₂
  let t : ℝ := ((A p).card - (head5 n (k p) j:ℝ))/gain5 n (k p) j
  have hS : (∑ i ∈ S, ((A i).card:ℝ)) + t*(W j-W (j+1)) ≤ W j := by
    unfold W
    rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have h₀ := (mem_erase.mp hi).1
    have hni := hn p i (Ne.symm h₀)
    have hji := hjr.trans_le (hb i h₀)
    have e := cross_slice5 hni hkp hji (hu.1 p) (hu.1 i) (hu.2 p i (Ne.symm h₀)) hj₁ hj₂
    have eq : (tail5 n (k i) j:ℝ) = (tail5 n (k i) (j+1):ℝ) + drop5 n (k i) j := by
      exact_mod_cast tail_step5 (by omega : j<n) hji.le
    rw [show (tail5 n (k i) j:ℝ)-tail5 n (k i) (j+1) = drop5 n (k i) j by linarith]
    exact e
  have e := interpolate5 hkp hnr hj hjr cur hj₁ hj₂ hS
  have e₁ : value5 n (k p) W 1 = (manyStar5 n k:ℝ) := by
    rw [value5,star5 hkp (by omega),manyStar5,← add_sum_erase _ _ (mem_univ p)]
    push_cast
    congr 1
    apply sum_congr rfl
    intro i hi
    have hn' := hn i p (mem_erase.mp hi).1
    rw [tail_eq5 (show 1 ≤ k i from hp i) (by omega)]
  have e₂ : value5 n (k p) W r = (manyHead5 n k p (k b):ℝ) := by
    simp only [value5,W,manyHead5,S,r,Nat.cast_add,Nat.cast_sum]
  rw [e₁,e₂] at e
  rw [← add_sum_erase _ _ (mem_univ p)]
  exact_mod_cast e

theorem switch_winner5 {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {k : ι → ℕ}
    (hp : ∀ i, 0 < k i) (hn : ∀ i j, i ≠ j → k i+k j ≤ n)
    (a b p q : ι) (hmax : ∀ i, k i ≤ k a) (hmin : ∀ i, k b ≤ k i)
    (hqp : q ≠ p) (hnext : ∀ i, i ≠ p → k q ≤ k i) (hab : a ≠ b) :
    manyHead5 n k p (k q) ≤ manyHead5 n k a (k b) := by
  by_cases hc : a = p
  · subst p
    rw [show k q = k b from le_antisymm (hnext b hab.symm) (hmin _)]
  have e : min (k q) (k p) = k b := by
    apply le_antisymm _ (le_min (hmin q) (hmin p))
    by_cases ht : b = p
    · subst b;exact min_le_right _ _
    exact (min_le_left _ _).trans (hnext _ ht)
  have h := general_exchange5 (hp q) (hnext a hc) (hp p) (hmax _) (hn _ _ hc)
  rw [e] at h
  have ht : ∀ i, tail5 n (k i) (k q) ≤ tail5 n (k i) (k b) :=
    fun i => card_le_card (tail_anti5 _ _ (hmin q))
  unfold manyHead5
  rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hc,mem_univ a⟩ : a ∈ (univ : Finset ι).erase p),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hc,mem_univ p⟩ : p ∈ (univ : Finset ι).erase a),
    ← add_assoc,← add_assoc,erase_right_comm]
  exact Nat.add_le_add h (sum_le_sum (fun i _ => ht i))

theorem mixed_total5 {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {k : ι → ℕ}
    {A : ι → Finset (Finset ℕ)}
    (hp : ∀ i, 0 < k i) (hn : ∀ i j, i ≠ j → k i+k j ≤ n)
    (hu : multi5 n k A) (he : ∀ i, (A i).Nonempty)
    (a b : ι) (hab : a ≠ b) (hmax : ∀ i, k i ≤ k a) (hmin : ∀ i, k b ≤ k i) :
    (∑ i, (A i).card) ≤ max (manyHead5 n k a (k b)) (manyStar5 n k) := by
  by_cases hall : ∀ i, (A i).card ≤ (n-1).choose (k i-1)
  · exact le_max_of_le_right (sum_le_sum (fun i _ => hall i))
  obtain ⟨p,hs⟩ := not_forall.mp hall
  have hh : ((univ : Finset ι).erase p).Nonempty := by
    by_cases h : a=p
    · exact ⟨b,mem_erase.mpr ⟨by rw [← h];exact hab.symm,mem_univ b⟩⟩
    exact ⟨a,mem_erase.mpr ⟨h,mem_univ a⟩⟩
  obtain ⟨q,hq,h⟩ := exists_min_image _ k hh
  have h' (i) (hi : i ≠ p) := h i (mem_erase.mpr ⟨hi,mem_univ _⟩)
  have hqp := (mem_erase.mp hq).1
  exact (aggregate5 hp hn hu he p q hqp.symm h' (lt_of_not_ge hs)).trans
    (max_le_max (switch_winner5 hp hn a b p q hmax hmin hqp h' hab) le_rfl)

theorem layers_order5 {n t q : ℕ} {k : Fin (t+2) → ℕ} (ho : Antitone k)
    (hn : k 0+k 1 ≤ n+q) (i j : Fin (t+2)) (h : i ≠ j) :
    k i + k j ≤ n+q := by
  by_cases h₁ : i = 0
  · subst i
    have hj : 1 ≤ j := by
      change (1 : Fin (t+2)).val ≤ j.val
      rw [Fin.val_one]
      have h' : j.val ≠ 0 := fun e => h (Fin.ext e.symm)
      omega
    exact (Nat.add_le_add_left (ho hj) _).trans hn
  have hi : 1 ≤ i := by
    change (1 : Fin (t+2)).val ≤ i.val
    rw [Fin.val_one]
    have h' : i.val ≠ 0 := fun e => h₁ (Fin.ext e)
    omega
  rw [add_comm (k i)]
  exact (Nat.add_le_add (ho (Fin.zero_le j)) (ho hi)).trans hn

def low5 {t : ℕ} (k : Fin (t+2) → ℕ) := k (Fin.last (t+1))

def firstBound5 {t : ℕ} (n : ℕ) (k : Fin (t+2) → ℕ) :=
  n.choose (k 0) - (n-low5 k).choose (k 0) +
    ∑ i ∈ univ.erase (0 : Fin (t+2)), (n-low5 k).choose (k i-low5 k)

def qOne5 (n t : ℕ) (k : Fin (t+2) → ℕ) : Prop :=
  ∀ A, multi5 n k A → (∀ i, (A i).Nonempty) →
    (∑ i, (A i).card) ≤ max (firstBound5 n k) (manyStar5 n k)

def claim_10 : Prop :=
  ∀ n t : ℕ, ∀ k : Fin (t+2) → ℕ, Antitone k → (∀ i, 0 < k i) →
    k 0 + k 1 ≤ n → qOne5 n t k

theorem prove_claim_10 : claim_10 := by
  intro n t k ho hp hn A hu he
  have hl (i : Fin (t+2)) : low5 k ≤ k i := ho (Fin.le_last i)
  have hm (i) : k i ≤ k 0 := ho (Fin.zero_le i)
  have hk (i) : k i ≤ n := (hm i).trans (by omega)
  have h : manyHead5 n k 0 (low5 k) = firstBound5 n k := by
    unfold manyHead5 firstBound5
    rw [head_eq5 _ ((hl 0).trans (hk 0))]
    congr 1
    exact sum_congr rfl fun i _ => tail_eq5 (hl i) (hk i)
  rw [← h]
  exact mixed_total5 hp (layers_order5 (q:=0) ho hn) hu he 0 (Fin.last (t+1))
    (by simp [Fin.ext_iff]) hm hl

def claim_11 : Prop :=
  ∀ n t : ℕ, ∀ k : Fin (t+2) → ℕ, Antitone k → (∀ i, 0 < k i) →
    k 0 + k 1 ≤ n → (∀ i, i ≠ 0 → k i = k 1) → qOne5 n t k

theorem prove_claim_11 : claim_11 := fun n t k ho hp hn _ => prove_claim_10 n t k ho hp hn

def corTerm5 (n k t : ℕ) := n.choose k - (n-k).choose k + (t-1)
def corOpt5 (n k t : ℕ) := max (corTerm5 n k t) (t * (n-1).choose (k-1))

def claim_12 : Prop :=
  ∀ n k t : ℕ, 0 < k → 2*k ≤ n → 2 ≤ t →
    (∀ A : Fin t → Finset (Finset ℕ), multi5 n (fun _ => k) A → (∀ i, (A i).Nonempty) →
      (∑ i, (A i).card) ≤ corOpt5 n k t) ∧
    (∃ A : Fin t → Finset (Finset ℕ), multi5 n (fun _ => k) A ∧ (∀ i, (A i).Nonempty) ∧
      (∑ i, (A i).card) = corOpt5 n k t)

theorem core_cross5 {n k l r : ℕ} (hr : 0 < r) : crossX (coreX n k r) (coreX n l r) :=
  fun _ ha _ hb => extremal_crossX _ _ _ _ _ ha _ (core_sub_hit5 n l hr hb)

theorem prove_claim_12 : claim_12 := by
  intro n k t hk hn ht
  let a : Fin t := ⟨0,by omega⟩
  let b : Fin t := ⟨1,by omega⟩
  have hab : a ≠ b := by simp [a,b]
  have hn' : k ≤ n := by omega
  have hhead : manyHead5 (ι:=Fin t) n (fun _ => k) a k = corTerm5 n k t := by
    simp [manyHead5,corTerm5,head_eq5 _ hn',tail_diag5 hn',card_erase_of_mem]
  have hstar : manyStar5 (ι:=Fin t) n (fun _ => k) = t*(n-1).choose (k-1) := by
    simp [manyStar5]
  constructor
  · intro A hu he
    rw [corOpt5,← hhead,← hstar]
    exact mixed_total5 (k:=fun _ => k) (fun _ => hk) (fun _ _ _ => by omega)
      hu he a b hab (fun _ => le_rfl) (fun _ => le_rfl)
  unfold corOpt5
  rcases le_total (corTerm5 n k t) (t*(n-1).choose (k-1)) with h|h
  · rw [max_eq_right h]
    refine ⟨fun _ => coreX n k 1,⟨fun _ => (core_lexX ..).1,fun _ _ _ => core_cross5 (by decide)⟩,
      fun _ => core_positive5 hk hn',?_⟩
    simp [core_cardX (show 1 ≤ k from hk) hn']
  rw [max_eq_left h,← hhead]
  let F (i : Fin t) := if i=a then hitX n k k else coreX n k k
  refine ⟨F,⟨?_,?_⟩,?_,?_⟩
  · intro i
    unfold F
    split
    · exact (hit_lexX ..).1
    · exact (core_lexX ..).1
  · intro i j hij
    by_cases hi : i=a
    · have hj : j ≠ a := fun h => hij (hi.trans h.symm)
      rw [show F i = _ from ite_eq_left hi,show F j = _ from ite_eq_right hj]
      exact cross_flipX (extremal_crossX _ _ _ _)
    rw [show F i = _ from ite_eq_right hi]
    unfold F
    split
    · exact extremal_crossX _ _ _ _
    · exact core_cross5 hk
  · intro i
    unfold F
    split
    · exact hit_positive5 hk hk hn'
    · exact core_positive5 le_rfl hn'
  rw [manyHead5,← add_sum_erase _ _ (mem_univ a)]
  have ha : F a = hitX n k k := ite_eq_left rfl
  rw [ha]
  congr 1
  apply sum_congr rfl
  intro i hi
  have e : F i = coreX n k k := ite_eq_right (mem_erase.mp hi).1
  rw [e]; rfl

theorem first_mark5 {n k : ℕ} (hk : 0 < k) (hn : 0 < n) :
    n*(n-1).choose (k-1) = k*n.choose k := by
  have h := Nat.add_one_mul_choose_eq (n-1) (k-1)
  rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel hk,mul_comm _ k] at h
  exact h

theorem two_extremes5 {n k t : ℕ} {A : Fin t → Finset (Finset ℕ)}
    (hk : 0 < k) (hn : 2*k ≤ n) (ht : 2 ≤ t)
    (hu : multi5 n (fun _ => k) A) :
    (∑ i, (A i).card) ≤ max (n.choose k) (corOpt5 n k t) := by
  have hp : (univ : Finset (Fin t)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨p,ph,hm⟩ := exists_max_image univ (fun i => (A i).card) hp
  have he : ((univ : Finset (Fin t)).erase p).card = t-1 := by
    rw [card_erase_of_mem ph,card_univ,Fintype.card_fin]
  obtain ⟨q,qh,hq⟩ := exists_max_image (univ.erase p) (fun i => (A i).card)
    (card_pos.mp (by rw [he];omega))
  have h := sum_le_card_nsmul (univ.erase p) (fun i => (A i).card) (A q).card hq
  rw [he,nsmul_eq_mul,Nat.cast_id] at h
  rw [← add_sum_erase _ _ ph]
  apply (Nat.add_le_add_left h (A p).card).trans
  by_cases e : (A q).card = 0
  · rw [e,mul_zero,add_zero]
    have hl := card_le_card (hu.1 p)
    rw [layer_size5] at hl
    exact le_max_of_le_left hl
  have h1 := hu.2 p q (Ne.symm (mem_erase.mp qh).1)
  have h2 := hm q (mem_univ _)
  have hs : (A q).card ≤ (n-1).choose (k-1) :=
    (crosses_starX (by omega : k+k ≤ n) hk hk (hu.1 p) (hu.1 q) h1).elim h2.trans id
  have hw := weighted5 (c:=((t-1:ℕ):ℝ)) (by omega : k+k ≤ n) hk hk le_rfl
    (by exact_mod_cast (by omega : 0 < t-1)) (hu.1 p) (hu.1 q) h1
    (by rw [tail_diag5 (by omega)];omega)
    (by rw [tail_eq5 (show 1 ≤ k from hk) (by omega)];exact hs)
  rw [tail_diag5 (by omega),Nat.cast_one,mul_one,star5 hk (by omega),
    tail_eq5 (show 1 ≤ k from hk) (by omega)] at hw
  apply le_max_of_le_right
  have hn' : (n-1).choose (k-1)+(t-1)*(n-1).choose (k-1) = t*(n-1).choose (k-1) := by
    rw [← one_add_mul, Nat.add_sub_of_le (by omega : 1 ≤ t)]
  rw [corOpt5,corTerm5,← head_eq5 k (by omega : k ≤ n),← hn']
  exact_mod_cast hw

theorem hilton5 {n k t : ℕ} (hk : 0 < k) (hn : 2*k ≤ n) (ht : 2 ≤ t) :
    (t*k ≤ n → max (n.choose k) (corOpt5 n k t) ≤ n.choose k) ∧
    (n ≤ t*k → max (n.choose k) (corOpt5 n k t) ≤ t*(n-1).choose (k-1)) := by
  let S := (n-1).choose (k-1)
  let H := head5 n k k
  let D := (n-k).choose k
  have he : H+D = n.choose k := hit_cardX _ (by omega)
  have h₁ : n*S = k*n.choose k := first_mark5 hk (by omega)
  have h₂ : n-k ≤ k*D := by
    rw [show k*D = (n-k)*(n-k-1).choose (k-1) from (first_mark5 hk (by omega : 0<n-k)).symm]
    exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
  have h₃ : 1 ≤ S := Nat.choose_pos (by omega)
  have e : corOpt5 n k t = max (H+(t-1)) (t*S) := by
    rw [corOpt5,corTerm5,← head_eq5 k (by omega : k ≤ n)]
  rw [e]
  constructor
  · intro hc
    have h₄ : t*S ≤ n.choose k := by
      apply Nat.le_of_mul_le_mul_left _ hk
      rw [← h₁,mul_left_comm,← mul_assoc]
      exact Nat.mul_le_mul_right S hc
    have h₅ : t-1 ≤ D := by
      apply Nat.le_of_mul_le_mul_left _ hk
      rw [Nat.mul_sub_left_distrib,mul_one,mul_comm k t]
      omega
    exact max_le le_rfl (max_le (by omega) h₄)
  intro hc
  have h₄ : n.choose k ≤ t*S := by
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [← h₁,mul_left_comm k t,← mul_assoc]
    exact Nat.mul_le_mul_right S hc
  have h₅ : H+(t-1) ≤ t*S := by
    apply Nat.le_of_mul_le_mul_left _ hk
    have e₀ : k*(H+D) = n*S := by rw [he,h₁]
    rw [mul_add] at e₀
    rw [mul_add,Nat.mul_sub_left_distrib,mul_one,mul_left_comm k t S,← mul_assoc t k S,mul_comm k t]
    have hd := Nat.le_mul_of_pos_right (t*k-n) h₃
    rw [Nat.sub_mul] at hd
    have hx := Nat.mul_le_mul_right S hc
    omega
  exact max_le h₄ (max_le h₅ le_rfl)

def claim_13 : Prop :=
  ∀ n k t : ℕ, 0 < k → 2*k ≤ n → 2 ≤ t →
  ∀ A : Fin t → Finset (Finset ℕ), multi5 n (fun _ => k) A →
    (t*k ≤ n → (∑ i, (A i).card) ≤ n.choose k) ∧
    (n ≤ t*k → (∑ i, (A i).card) ≤ t*(n-1).choose (k-1))

theorem prove_claim_13 : claim_13 := by
  intro n k t hk hn ht A hu
  have h := two_extremes5 hk hn ht hu
  obtain ⟨h₁,h₂⟩ := hilton5 hk hn ht
  exact ⟨fun hc => h.trans (h₁ hc),fun hc => h.trans (h₂ hc)⟩

theorem strict_gain5 {x y z : ℝ} {k : ℕ} (hk : 0 < k)
    (hy : (k:ℝ) ≤ y) (hz : (k:ℝ)+1 ≤ z) (hxy : y < x-1)
    (he : rcX x (k+1) = rcX z (k+1) + rcX y k) :
    rcX x k < rcX z k + rcX y (k-1) := by
  have hpos := rcX_nonneg (k := k) (x := y) (by linarith)
  have hup : z ≤ x := rcX_cancel (Nat.succ_pos _) (by push_cast; linarith) (by linarith)
  have hlow : x-1 ≤ z := by
    apply rcX_cancel (Nat.succ_pos k) (by push_cast;linarith)
    have hm := rcX_mono (k := k) (by linarith : (k:ℝ) ≤ y+1) hxy.le
    have hc := rcX_pascal (x-1) k
    rw [sub_add_cancel] at hc
    linarith
  have he' := rcX_convex k (show (k:ℝ) ≤ z by linarith) hup (by linarith)
  have h1 := rcX_step x k
  have h2 := rcX_step z k
  have h3 := rcX_step y (k-1)
  rw [Nat.sub_add_cancel hk,Nat.cast_sub hk,Nat.cast_one] at h3
  have h4 := mul_lt_mul_of_pos_right (show y-((k:ℝ)-1) < x-k by linarith)
    (rcX_pos (k := k-1) (x := y) (by rw [Nat.cast_sub hk];push_cast;linarith))
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ x-k by linarith)
  have h5 := congrArg (fun w : ℝ => w*((k:ℝ)+1)) he
  linarith

theorem strict_link5 {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k : ℕ}
    {x : ℝ} (hs : Set.Sized k (F : Set (Finset α))) (hk : 1 ≤ k)
    (hx : x < ((F.biUnion id).card : ℝ)) (hp : F.Nonempty) :
    ∃ i, 0 < (linkX F i).card ∧ ((linkX F i).card : ℝ) * x < F.card * (k:ℝ) := by
  let S := F.biUnion id
  obtain ⟨hS,hm⟩ := union_parametersX hs hp
  obtain ⟨i,hi,hmin⟩ := exists_min_image S (fun j => (haveX F j).card)
    (card_pos.mp (by exact lt_of_lt_of_le hk hS))
  have hc : S.card * (haveX F i).card ≤ F.card * k := by
    rw [← degree_sumX hs S (fun A ha _ h => mem_biUnion.mpr ⟨A,ha,h⟩)]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
      (sum_le_sum hmin : ∑ _j ∈ S, (haveX F i).card ≤ ∑ j ∈ S, (haveX F j).card)
  refine ⟨i,?_,?_⟩
  · obtain ⟨A,ha,h⟩ := mem_biUnion.mp hi
    rw [linkX_card]
    exact card_pos.mpr ⟨A,mem_filter.mpr ⟨ha,h⟩⟩
  · obtain ⟨A,ha,h⟩ := mem_biUnion.mp hi
    have hi' : 0 < (haveX F i).card := card_pos.mpr ⟨A,mem_filter.mpr ⟨ha,h⟩⟩
    rw [linkX_card,mul_comm]
    exact (mul_lt_mul_of_pos_right hx (by exact_mod_cast hi' : (0:ℝ) < (haveX F i).card)).trans_le
      (by exact_mod_cast hc)

theorem strict_one5 {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k : ℕ}
    {x : ℝ} (hs : Set.Sized (k+1) (F : Set (Finset α))) (hx : (k:ℝ)+1 ≤ x)
    (he : rcX x (k+1) = F.card) (hk : 0 < k)
    (hu : x < ((F.biUnion id).card:ℝ)) : rcX x k < (shadow F).card := by
  have hpos : 0 < rcX x (k+1) := rcX_pos (by push_cast;linarith)
  have hp : F.Nonempty := card_pos.mp (by rw [he] at hpos;exact_mod_cast hpos)
  obtain ⟨i,hi,hcap⟩ := strict_link5 hs (Nat.succ_pos k) hu hp
  have split : (omitX F i).card + (linkX F i).card = F.card := by
    rw [linkX_card,add_comm]
    exact card_filter_add_card_filter_not (fun A : Finset α => i ∈ A)
  have lt : (linkX F i).card < F.card := by
    by_contra! h
    have e : (linkX F i).card = F.card := by omega
    rw [e,Nat.cast_add_one] at hcap
    have ht : x < (k:ℝ)+1 := lt_of_mul_lt_mul_left hcap (by positivity)
    exact ht.not_ge hx
  obtain ⟨h₁,h₂⟩ := uniform_partsX hs i
  rw [Nat.add_sub_cancel] at h₂
  obtain ⟨z,hz,_,ez⟩ := union_reprX h₁ (card_pos.mp (by omega))
  obtain ⟨y,hy,_,ey⟩ := union_reprX h₂ (card_pos.mp hi)
  have cy : y < x-1 := by
    by_contra! hy'
    have h' := rcX_mono (k:=k) (show (k:ℝ) ≤ x-1+1 by linarith) hy'
    have h'' := mul_le_mul_of_nonneg_right h' (show 0 ≤ x by linarith)
    rw [rcX_below,he,ey] at h''
    rw [Nat.cast_add_one] at hcap
    exact hcap.not_ge h''
  have e : rcX x (k+1) = rcX z (k+1) + rcX y k := by
    rw [he,ez,ey]; exact_mod_cast split.symm
  push_cast at hz
  have hz' := rcX_lovasz_eq h₁ hz ez
  have hy' : rcX y (k-1) ≤ (shadow (linkX F i)).card := by
    have h₂' : Set.Sized (k-1+1) (linkX F i : Set (Finset α)) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)];exact h₂
    apply rcX_lovasz_eq h₂'
    · rw [Nat.cast_sub (by omega : 1 ≤ k)];push_cast;linarith
    · rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  refine (strict_gain5 hk hy hz cy e).trans_le ((add_le_add hz' hy').trans ?_)
  exact_mod_cast shadow_splitX F i

theorem strict_iter5 {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {k d : ℕ} {x : ℝ} (hs : Set.Sized (k+d+1) (F : Set (Finset α)))
    (hk : 0 < k) (hx : (k:ℝ)+d+1 ≤ x) (he : rcX x (k+d+1) = F.card)
    (hu : x < ((F.biUnion id).card:ℝ)) :
    rcX x k < (shadow^[d+1] F).card := by
  have h₁ := strict_one5 hs (by push_cast;linarith) he (by omega) hu
  have h₂ := hs.shadow
  rw [Nat.add_sub_cancel] at h₂
  have hp : (shadow F).Nonempty := by
    have hv : 0 < rcX x (k+d) := rcX_pos (by push_cast;linarith)
    exact card_pos.mp (by exact_mod_cast hv.trans h₁)
  obtain ⟨y,hy,_,ey⟩ := union_reprX h₂ hp
  have hxy : x < y := by
    by_contra! h
    have h' := rcX_mono (k:=k+d) (by linarith : ((k+d:ℕ):ℝ) ≤ y+1) h
    rw [ey] at h'
    exact h₁.not_ge h'
  rw [Function.iterate_succ_apply]
  exact (rcX_strict hk (by linarith) hxy).trans_le
    (rcX_kk d h₂ (by push_cast at hy;exact hy) ey.le)

def disjointFamily5 (n k : ℕ) (G : Finset (Finset ℕ)) :=
  (layer (initialN n) k).filter fun A => ∃ B ∈ G, Disjoint A B

def complement5 (n : ℕ) (G : Finset (Finset ℕ)) := G.image (fun A => initialN n \ A)

theorem complement_info5 {n l : ℕ} {G : Finset (Finset ℕ)} (hg : uniformFam n l G) :
    uniformFam n (n-l) (complement5 n G) ∧ (complement5 n G).card = G.card := by
  constructor
  · intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨hs,he⟩ := in_layer.mp (hg hb)
    exact in_layer.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hs,initial_card,he]⟩
  apply card_image_iff.mpr
  intro A ha B hb he
  change initialN n \ A = initialN n \ B at he
  have h := congrArg (fun W => initialN n \ W) he
  simpa only [Finset.sdiff_sdiff_eq_self (in_layer.mp (hg ha)).1,
    Finset.sdiff_sdiff_eq_self (in_layer.mp (hg hb)).1] using h

theorem iter_disjoint5 {n k l d : ℕ} {G : Finset (Finset ℕ)} (hn : n-l = k+d)
    (hg : uniformFam n l G) :
    disjointFamily5 n k G = shadow^[d] (complement5 n G) := by
  have h := (complement_info5 hg).1
  ext A
  rw [disjointFamily5,mem_filter,mem_shadow_iterate_iff_exists_mem_card_add]
  constructor
  · rintro ⟨ha,B,hb,hd⟩
    have hm : initialN n \ B ∈ complement5 n G := mem_image_of_mem _ hb
    refine ⟨_,hm,subset_sdiff.mpr ⟨(in_layer.mp ha).1,hd⟩,?_⟩
    rw [(in_layer.mp (h hm)).2,hn,(in_layer.mp ha).2]
  rintro ⟨C,hc,hac,he⟩
  obtain ⟨hs,ht⟩ := in_layer.mp (h hc)
  refine ⟨in_layer.mpr ⟨hac.trans hs,by omega⟩,?_⟩
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hc
  exact ⟨B,hb,(subset_sdiff.mp hac).2⟩

theorem support_full5 {n k r : ℕ} {F : Finset (Finset ℕ)}
    (hf : uniformFam n k F) (hr : r ≤ n) (hc : F.card = (n-r).choose k)
    (hu : (F.biUnion id).card ≤ n-r) :
    ∃ T ∈ layer (initialN n) r, F = layer (initialN n \ T) k := by
  let S := F.biUnion id
  have hs : S ⊆ initialN n := by
    intro x hx
    obtain ⟨A,ha,h⟩ := mem_biUnion.mp hx
    exact (in_layer.mp (hf ha)).1 h
  have he : r ≤ (initialN n \ S).card := by
    rw [card_sdiff_of_subset hs,initial_card]
    change S.card ≤ n-r at hu
    omega
  obtain ⟨T,hT,hcT⟩ := exists_subset_card_eq he
  have ht := hT.trans sdiff_subset
  refine ⟨T,in_layer.mpr ⟨ht,hcT⟩,eq_of_subset_of_card_le ?_ ?_⟩
  · intro A ha
    refine in_layer.mpr ⟨subset_sdiff.mpr ⟨(in_layer.mp (hf ha)).1,?_⟩,(in_layer.mp (hf ha)).2⟩
    exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hT h')).2 (mem_biUnion.mpr ⟨A,ha,h⟩)
  rw [layer, card_powersetCard,card_sdiff_of_subset ht, initial_card,hcT,hc]

def claim_14 : Prop :=
  ∀ n k l r : ℕ, 0 < k → k+l < n → 1 ≤ r → r ≤ l →
  ∀ G, uniformFam n l G → G.card = (n-r).choose (l-r) →
    (n-r).choose k ≤ (disjointFamily5 n k G).card ∧
    ((disjointFamily5 n k G).card ≤ (n-r).choose k →
      ∃ R ∈ layer (initialN n) r, G = (layer (initialN n) l).filter (R ⊆ ·))

theorem prove_claim_14 : claim_14 := by
  intro n k l r hk hn _ hr G hg hgc
  obtain ⟨d,he⟩ : ∃ d, n-l = k+d+1 := ⟨n-l-k-1,by omega⟩
  let F := complement5 n G
  obtain ⟨hf,hc⟩ := complement_info5 hg
  have hq : F.card = (n-r).choose (n-l) := by
    rw [show F.card = G.card from hc,hgc]
    exact Nat.choose_symm_of_eq_add (by omega)
  have hs : Set.Sized (k+d+1) (F : Set (Finset ℕ)) := by
    intro A ha
    exact (in_layer.mp (hf ha)).2.trans he
  have hy : rcX (n-r:ℕ) (k+d+1) = F.card := by rw [rcX_nat,hq,he]
  have hxy : (k:ℝ)+d+1 ≤ ((n-r:ℕ):ℝ) := by exact_mod_cast (by omega : k+d+1 ≤ n-r)
  rw [iter_disjoint5 (show n-l = k+(d+1) by omega) hg]
  constructor
  · have h := rcX_kk (b:=k) (d+1) (by rw [← add_assoc]; exact hs) (by push_cast;linarith : (k:ℝ)+((d+1:ℕ):ℝ) ≤ ((n-r:ℕ):ℝ))
      (by rw [← add_assoc];exact hy.le)
    rw [rcX_nat] at h
    exact_mod_cast h
  intro hne
  have hu : (F.biUnion id).card ≤ n-r := by
    by_contra! hu
    have h' := strict_iter5 hs hk hxy hy (by exact_mod_cast hu)
    rw [rcX_nat] at h'
    exact (not_lt.mpr hne) (by exact_mod_cast h')
  obtain ⟨R,hR,hf'⟩ := support_full5 hf (by omega : r ≤ n) hq hu
  refine ⟨R,hR,eq_of_subset_of_card_le ?_ ?_⟩
  · intro B hb
    have ht : initialN n \ B ∈ layer (initialN n \ R) (n-l) := by
      rw [← hf']
      exact mem_image_of_mem _ hb
    refine mem_filter.mpr ⟨hg hb,fun x hx => ?_⟩
    by_contra hnB
    have h₀ := (in_layer.mp hR).1 hx
    exact (mem_sdiff.mp ((in_layer.mp ht).1 (mem_sdiff.mpr ⟨h₀,hnB⟩))).2 hx
  obtain ⟨hrt,heq⟩ := in_layer.mp hR
  rw [interval_layerX (by omega) hrt,initial_card,heq,hgc]

def qCross5 (q : ℕ) (F G : Finset (Finset ℕ)) : Prop :=
  ∀ X ∈ F, ∀ Y ∈ G, q ≤ (X ∩ Y).card

def qForbid5 (n m l q : ℕ) := ∑ i ∈ range q, m.choose i * (n-m).choose (l-i)

def qBall5 (n l q : ℕ) (X : Finset ℕ) :=
  (layer (initialN n) l).filter fun Y => q ≤ (Y ∩ X).card

theorem trace_count5 {n m l i : ℕ} {X : Finset ℕ}
    (hx : X ∈ layer (initialN n) m) (hi : i ≤ l) :
    ((layer (initialN n) l).filter fun Y => (Y ∩ X).card = i).card =
      m.choose i * (n-m).choose (l-i) := by
  obtain ⟨hu,hc⟩ := in_layer.mp hx
  have e : (fun Y : Finset ℕ => (Y ∩ X).card = i) =
      (fun Y : Finset ℕ => Y ∩ X ∈ layer X i) := by
    funext Y
    simp only [in_layer,inter_subset_right,true_and]
  have he : (layer (initialN n) l).filter (fun Y => (Y ∩ X).card=i) =
      (layer (initialN n) l).filter (fun Y => Y ∩ X ∈ layer X i) :=
    filter_congr (fun _ _ => iff_of_eq (congrFun e _))
  have h (P : Finset ℕ) (hp : P ∈ layer X i) :
      ((layer (initialN n) l).filter fun Y => Y ∩ X=P).card =
        (n-m).choose (l-i) := by
    obtain ⟨h₁,h₂⟩ := in_layer.mp hp
    change (traceX _ _ _ _).card = _
    rw [traceX_card hu h₁ (by omega),initial_card,hc,h₂]
  rw [he,← sum_card_fiberwise_eq_card_filter _ _ (fun Y => Y ∩ X),
    sum_congr rfl h,sum_const,nsmul_eq_mul,Nat.cast_id,layer,card_powersetCard,hc]

theorem qball_card5 {n m l q : ℕ} {X : Finset ℕ}
    (hx : X ∈ layer (initialN n) m) (hq : q ≤ l) :
    (qBall5 n l q X).card + qForbid5 n m l q = n.choose l := by
  have h (i : ℕ) (h : i ∈ range q) := trace_count5 (l:=l) (i:=i) hx ((mem_range.mp h).le.trans hq)
  have hh := sum_card_fiberwise_eq_card_filter (layer (initialN n) l) (range q)
    (fun Y => (Y ∩ X).card)
  rw [sum_congr rfl h] at hh
  rw [qBall5,qForbid5,hh,← layer_size5]
  simp only [mem_range]
  have e := card_filter_add_card_filter_not (s:=layer (initialN n) l)
    (fun Y => q ≤ (Y ∩ X).card)
  simpa only [not_le] using e

noncomputable def pairSet5 (n k q : ℕ) :=
  ((layer (initialN n) k).powerset ×ˢ (layer (initialN n) k).powerset).filter
    (fun p => p.1.Nonempty ∧ p.2.Nonempty ∧ qCross5 q p.1 p.2)

theorem in_pair5 {n k q : ℕ} {F G : Finset (Finset ℕ)} :
    (F,G) ∈ pairSet5 n k q ↔ uniformFam n k F ∧ uniformFam n k G ∧
        F.Nonempty ∧ G.Nonempty ∧ qCross5 q F G := by
  simp only [pairSet5,mem_filter,mem_product,mem_powerset,uniformFam,and_assoc]

def bestPair5 (n k q : ℕ) (F G : Finset (Finset ℕ)) :=
  (F,G) ∈ pairSet5 n k q ∧
  (∀ A B, (A,B) ∈ pairSet5 n k q → A.card+B.card ≤ F.card+G.card) ∧
  ∀ A B, (A,B) ∈ pairSet5 n k q → F.card+G.card ≤ A.card+B.card → F.card ≤ A.card

theorem best_exists5 {n k q : ℕ} {F G : Finset (Finset ℕ)}
    (h : (F,G) ∈ pairSet5 n k q) : ∃ A B, bestPair5 n k q A B := by
  let M := pairSet5 n k q
  obtain ⟨⟨L,R⟩,hr,hm⟩ := exists_max_image M (fun p => p.1.card+p.2.card) ⟨(F,G),h⟩
  let S := M.filter fun p => L.card+R.card ≤ p.1.card+p.2.card
  have hr' : (L,R) ∈ S := mem_filter.mpr ⟨hr,le_rfl⟩
  obtain ⟨⟨A,B⟩,ha,hmin⟩ := exists_min_image S (fun p => p.1.card) ⟨_,hr'⟩
  obtain ⟨hM,h₁⟩ := mem_filter.mp ha
  refine ⟨A,B,hM,fun X Y h => (hm (X,Y) h).trans h₁,?_⟩
  exact fun X Y hx he => hmin (X,Y) (mem_filter.mpr ⟨hx,h₁.trans he⟩)

theorem qFlip5 {q : ℕ} {F G : Finset (Finset ℕ)} (h : qCross5 q F G) : qCross5 q G F := by
  intro X hx Y hy
  rw [inter_comm]
  exact h Y hy X hx

theorem atom5 {n k q : ℕ} {A B C D : Finset (Finset ℕ)}
    (hp : bestPair5 n k q A B) (ht : (C,D) ∈ pairSet5 n k q)
    (e₁ : C.card=A.card) (e₂ : D.card=B.card) (hi : (A ∩ C).Nonempty) :
    A = C := by
  obtain ⟨ha,hb,ha',hb',hx⟩ := in_pair5.mp hp.1
  obtain ⟨hc,hd,_,_,hy⟩ := in_pair5.mp ht
  have he : A.card ≤ B.card :=
    hp.2.2 B A (in_pair5.mpr ⟨hb,ha,hb',ha',qFlip5 hx⟩) (by omega)
  have he' : (A ∩ C,B ∪ D) ∈ pairSet5 n k q := by
    refine in_pair5.mpr ⟨inter_subset_left.trans ha,union_subset hb hd,hi,hb'.mono subset_union_left,?_⟩
    intro X hX Y hY
    rcases mem_union.mp hY with h|h
    · exact hx X (mem_inter.mp hX).1 Y h
    exact hy X (mem_inter.mp hX).2 Y h
  have hs := hp.2.1 _ _ he'
  have h₁ := card_union_add_card_inter A C
  have h₂ := card_union_add_card_inter B D
  have h₃ := card_pos.mpr hi
  have hd' : (B ∩ D).Nonempty := card_pos.mp (by omega)
  have h₄ : (A ∪ C,B ∩ D) ∈ pairSet5 n k q := by
    refine in_pair5.mpr ⟨union_subset ha hc,inter_subset_left.trans hb,ha'.mono subset_union_left,hd',?_⟩
    intro X hX Y hY
    rcases mem_union.mp hX with h|h
    · exact hx X h Y (mem_inter.mp hY).1
    exact hy X h Y (mem_inter.mp hY).2
  have h₅ := hp.2.1 _ _ h₄
  have h₆ := hp.2.2 _ _ he' (by omega)
  exact (eq_of_subset_of_card_le inter_subset_left h₆).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (e₁.le.trans h₆))

def flip5 (x y : ℕ) (X : Finset ℕ) := X.map (Equiv.swap x y).toEmbedding

theorem flip5_mem {x y z : ℕ} {X : Finset ℕ} :
    z ∈ flip5 x y X ↔ Equiv.swap x y z ∈ X := by
  rw [flip5,mem_map_equiv,Equiv.symm_swap]

theorem flip5_eq {x y : ℕ} {X : Finset ℕ} (h : x ∈ X ↔ y ∈ X) : flip5 x y X = X := by
  ext z
  rw [flip5_mem]
  by_cases hx : z=x
  · rw [hx,Equiv.swap_apply_left]
    exact h.symm
  by_cases hy : z=y
  · rw [hy,Equiv.swap_apply_right]
    exact h
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]

theorem flipped_uniform5 {n k x y : ℕ} {A : Finset (Finset ℕ)}
    (ha : uniformFam n k A) (hx : x ∈ initialN n) (hy : y ∈ initialN n) :
    uniformFam n k (A.image (flip5 x y)) := by
  intro S hs
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hs
  obtain ⟨h₁,h₂⟩ := in_layer.mp (ha ht)
  refine in_layer.mpr ⟨?_,by rw [flip5,card_map,h₂]⟩
  intro z hz
  have e : z ∈ flip5 x y (initialN n) := flip5_mem.mpr (h₁ (flip5_mem.mp hz))
  rwa [flip5_eq (iff_of_true hx hy)] at e

theorem fixed_flip5 {n k q : ℕ} {A B : Finset (Finset ℕ)}
    (hp : bestPair5 n k q A B) {x y : ℕ} (hx : x ∈ initialN n) (hy : y ∈ initialN n)
    {Z : Finset ℕ} (hz : Z ∈ A) (hf : x ∈ Z ↔ y ∈ Z) :
    ∀ W ∈ A, flip5 x y W ∈ A := by
  obtain ⟨ha,hb,ha',hb',hh⟩ := in_pair5.mp hp.1
  have hj : Function.Injective (flip5 x y) := map_injective _
  have he : (A.image (flip5 x y),B.image (flip5 x y)) ∈ pairSet5 n k q := by
    refine in_pair5.mpr ⟨flipped_uniform5 ha hx hy,flipped_uniform5 hb hx hy,
      ha'.image _, hb'.image _,?_⟩
    intro X hX Y hY
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hX
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hY
    rw [flip5,flip5,← map_inter,card_map]
    exact hh _ hu _ hv
  have h := atom5 hp he (card_image_of_injective _ hj) (card_image_of_injective _ hj)
    ⟨Z,mem_inter.mpr ⟨hz,mem_image.mpr ⟨Z,hz,flip5_eq hf⟩⟩⟩
  intro W hw
  rw [h]
  exact mem_image_of_mem _ hw

theorem separator5 {n k q : ℕ} {A B : Finset (Finset ℕ)}
    (hp : bestPair5 n k q A B) (hq : 0 < q) (hn : 2*k < n+q) :
    ∃ X ∈ A, ∃ x ∈ X, ∃ y ∈ initialN n \ X, ∀ W ∈ A, ¬ (x ∈ W ↔ y ∈ W) := by
  obtain ⟨ha,hb,ha',⟨Z,hz⟩,hh⟩ := in_pair5.mp hp.1
  obtain ⟨X,hx,hmin⟩ := exists_min_image A (fun X => (X ∩ Z).card) ha'
  obtain ⟨hs,hc⟩ := in_layer.mp (ha hx)
  obtain ⟨ht,he⟩ := in_layer.mp (hb hz)
  have h₁ := hh X hx Z hz
  obtain ⟨x,hxi⟩ := card_pos.mp (hq.trans_le h₁)
  obtain ⟨hxX,hxZ⟩ := mem_inter.mp hxi
  have h₂ := card_union_add_card_inter X Z
  have h₃ : (initialN n \ (X ∪ Z)).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset (union_subset hs ht),initial_card]
    omega
  obtain ⟨y,hy⟩ := h₃
  obtain ⟨hyU,hy'⟩ := mem_sdiff.mp hy
  have hyX : y ∉ X := fun e => hy' (mem_union_left _ e)
  have hyZ : y ∉ Z := fun e => hy' (mem_union_right _ e)
  refine ⟨X,hx,x,hxX,y,mem_sdiff.mpr ⟨hyU,hyX⟩,?_⟩
  intro W hw h
  have hc := hmin _ (fixed_flip5 hp (hs hxX) hyU hw h X hx)
  have hu : flip5 x y X ∩ Z ⊆ (X ∩ Z).erase x := by
    intro z hZ
    obtain ⟨hf,hz⟩ := mem_inter.mp hZ
    rw [flip5_mem] at hf
    have hx' : z ≠ x := by rintro rfl; rw [Equiv.swap_apply_left] at hf;contradiction
    have hy' : z ≠ y := by rintro rfl;contradiction
    rw [Equiv.swap_apply_of_ne_of_ne hx' hy'] at hf
    exact mem_erase.mpr ⟨hx',mem_inter.mpr ⟨hf,hz⟩⟩
  have hi := hc.trans (card_le_card hu)
  rw [card_erase_of_mem hxi] at hi
  omega

theorem atom_pair5 {n k q : ℕ} {A B : Finset (Finset ℕ)}
    (hp : bestPair5 n k q A B) (hq : 0 < q) (hn : 2*k < n+q) :
    ∃ X ∈ A, ∀ W ∈ A, W = X ∨ W = initialN n \ X := by
  obtain ⟨X,hx,x,hxX,y,hy,sep⟩ := separator5 hp hq hn
  obtain ⟨hyU,hyX⟩ := mem_sdiff.mp hy
  have ha := (in_pair5.mp hp.1).1
  have hs := (in_layer.mp (ha hx)).1
  have hxy : x ≠ y := fun e => hyX (e ▸ hxX)
  refine ⟨X,hx,?_⟩
  intro W hw
  have hsw := (in_layer.mp (ha hw)).1
  have h := sep W hw
  have h₁ (u : ℕ) (hu : u ∈ X) : ¬(u ∈ W ↔ y ∈ W) := by
    have h' := sep _ (fixed_flip5 hp (hs hxX) (hs hu) hx (iff_of_true hxX hu) W hw)
    have hyu : y ≠ u := by rintro rfl;contradiction
    rwa [flip5_mem,Equiv.swap_apply_left,flip5_mem,Equiv.swap_apply_of_ne_of_ne hxy.symm hyu] at h'
  have h₂ (v : ℕ) (hv : v ∈ initialN n) (hnv : v ∉ X) : ¬(x ∈ W ↔ v ∈ W) := by
    have h' := sep _ (fixed_flip5 hp hyU hv hx (iff_of_false hyX hnv) W hw)
    have hxv : x ≠ v := by rintro rfl;contradiction
    rwa [flip5_mem,Equiv.swap_apply_of_ne_of_ne hxy hxv,flip5_mem,Equiv.swap_apply_left] at h'
  by_cases hwx : x ∈ W
  · left
    have hwy : y ∉ W := fun g => h (iff_of_true hwx g)
    ext u
    constructor
    · intro hu
      by_contra hz
      exact h₂ u (hsw hu) hz (iff_of_true hwx hu)
    · intro hu
      by_contra hz
      exact h₁ u hu (iff_of_false hz hwy)
  right
  have hwy : y ∈ W := by by_contra hz;exact h (iff_of_false hwx hz)
  ext u
  rw [mem_sdiff]
  constructor
  · exact fun hu => ⟨hsw hu,fun h' => h₁ u h' (iff_of_true hu hwy)⟩
  · rintro ⟨hu,he⟩
    by_contra hz
    exact h₂ u hu he (iff_of_false hwx hz)

theorem small_atom5 {n k q : ℕ} {A B : Finset (Finset ℕ)}
    (hp : bestPair5 n k q A B) (hq : 0 < q) (h : q ≤ k) (hn : 2*k < n+q) :
    A.card+B.card + qForbid5 n k k q ≤ n.choose k+1 := by
  obtain ⟨X,hx,ha⟩ := atom_pair5 hp hq hn
  obtain ⟨hu,hv,_,_,hc⟩ := in_pair5.mp hp.1
  have hs : B ⊆ qBall5 n k q X := fun Y hy =>
    mem_filter.mpr ⟨hv hy,qFlip5 hc Y hy X hx⟩
  have he := qball_card5 (hu hx) h
  by_cases h₀ : initialN n \ X ∈ A
  · have ht : A ⊆ ({X,initialN n \ X} : Finset (Finset ℕ)) := by
      intro W hw
      rw [mem_insert,mem_singleton]
      exact ha W hw
    have ht' := (card_le_card ht).trans (card_insert_le _ _)
    rw [card_singleton] at ht'
    have hh : X ∉ B := by
      intro hxB
      have hd := hc _ h₀ X hxB
      have hi : Disjoint (initialN n \ X) X :=
        disjoint_left.mpr fun _ hi => (mem_sdiff.mp hi).2
      rw [disjoint_iff_inter_eq_empty.mp hi,card_empty] at hd
      omega
    have hi : X ∈ qBall5 n k q X := by
      exact mem_filter.mpr ⟨hu hx, by rw [inter_self,(in_layer.mp (hu hx)).2];exact h⟩
    have hle := card_le_card (insert_subset hi hs)
    rw [card_insert_of_notMem hh] at hle
    omega
  have he' : A ⊆ {X} := fun W hw => mem_singleton.mpr ((ha W hw).resolve_right
    (fun ht => h₀ (ht ▸ hw)))
  have ht := card_le_card he'
  rw [card_singleton] at ht
  have hl := card_le_card hs
  omega

def claim_15 : Prop :=
  ∀ n k q : ℕ, 0 < q → q < k → 2*k < n+q →
    ∀ F G, uniformFam n k F → uniformFam n k G → F.Nonempty → G.Nonempty → qCross5 q F G →
      F.card + G.card + qForbid5 n k k q ≤ n.choose k+1

theorem prove_claim_15 : claim_15 := by
  intro n k q hq hk hn F G hf hg hF hG hx
  have e := in_pair5.mpr ⟨hf,hg,hF,hG,hx⟩
  obtain ⟨A,B,h⟩ := best_exists5 e
  have ht := h.2.1 _ _ e
  exact (Nat.add_le_add_right ht _).trans (small_atom5 h hq hk.le hn)

theorem star_cross5 {n k l r q : ℕ} (hq : q ≤ r) :
    qCross5 q (coreX n k r) (coreX n l r) := by
  intro X hx Y hy
  have h : initialN r ⊆ X ∩ Y :=
    subset_inter (core_memX.mp hx).2 (core_memX.mp hy).2
  exact hq.trans (by simpa only [initial_card] using card_le_card h)

def claim_16 : Prop :=
  ∀ n k l q : ℕ, 4 ≤ n → 2 ≤ k → 2 ≤ l → q < min k l → k+l < n+q →
  (n,q) ≠ (k+l,1) → n.choose k ≤ n.choose l →
  ∀ F G, uniformFam n k F → uniformFam n l G → F.Nonempty → G.Nonempty → qCross5 q F G →
    F.card+G.card+qForbid5 n k l q ≤ n.choose k+1

theorem refute_claim_16 : ¬claim_16 := by
  intro h
  have hh := h 6 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (coreX 6 2 1) (coreX 6 3 1) (core_lexX ..).1 (core_lexX ..).1
    (core_positive5 (by decide) (by decide)) (core_positive5 (by decide) (by decide))
    (star_cross5 le_rfl)
  rw [core_cardX (by decide) (by decide),core_cardX (by decide) (by decide)] at hh
  exact (by decide +kernel : ¬ ((6-1:ℕ).choose (2-1)+(6-1:ℕ).choose (3-1) +
    qForbid5 6 2 3 1 ≤ Nat.choose 6 2 + 1)) hh

def qMulti5 {ι : Type} (n q : ℕ) (k : ι → ℕ) (A : ι → Finset (Finset ℕ)) : Prop :=
  (∀ i, uniformFam n (k i) (A i)) ∧ (∀ i, (A i).Nonempty) ∧
    ∀ i j, i ≠ j → qCross5 q (A i) (A j)

def qFirst5 {t : ℕ} (n q : ℕ) (k : Fin (t+2) → ℕ) :=
  n.choose (k 0) - qForbid5 n (low5 k) (k 0) q +
    ∑ i ∈ univ.erase (0 : Fin (t+2)), (n-low5 k).choose (k i-low5 k)

def qStars5 {t : ℕ} (n q : ℕ) (k : Fin (t+2) → ℕ) :=
  ∑ i, (n-q).choose (k i-q)

def claim_17 : Prop :=
  ∀ n k q t : ℕ, 0 < q → q < k → 2*k < n+q → 2 ≤ t →
  ∀ A : Fin t → Finset (Finset ℕ), qMulti5 n q (fun _ => k) A →
    (∑ i, (A i).card) ≤ max (n.choose k - qForbid5 n k k q + (t-1)) (t*(n-q).choose (k-q))

def claim_18 : Prop :=
  ∀ n t q : ℕ, ∀ k : Fin (t+2) → ℕ, Antitone k → 0 < q → q < low5 k → k 0+k 1 < n+q →
  ∀ A, qMulti5 n q k A → (∑ i, (A i).card) ≤ max (qFirst5 n q k) (qStars5 n q k)

theorem four_triples5 :
    qMulti5 5 2 (fun _ : Fin 3 => 3) (fun _ => layer (initialN 4) 3) ∧
    (layer (initialN 4) 3).card = 4 := by
  have h : (layer (initialN 4) 3).card = 4 := by rw [layer_size5];decide
  refine ⟨⟨?_, fun _ => card_pos.mp (by rw [h]; decide),?_⟩,h⟩
  · intro _ S hs
    obtain ⟨h₁,h₂⟩ := in_layer.mp hs
    exact in_layer.mpr ⟨h₁.trans (initial_mono (by decide)),h₂⟩
  intro _ _ _ X hx Y hy
  obtain ⟨hx',h₁⟩ := in_layer.mp hx
  obtain ⟨hy',h₂⟩ := in_layer.mp hy
  have h₃ := card_le_card (union_subset hx' hy')
  rw [initial_card] at h₃
  have h₄ := card_union_add_card_inter X Y
  omega

theorem refute_claim_17 : ¬claim_17 := by
  intro h
  have hh := h 5 3 2 3 (by decide) (by decide) (by decide) (by decide) _ four_triples5.1
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,four_triples5.2,Nat.cast_id] at hh
  exact (by decide +kernel : ¬ (3*4 ≤ max (Nat.choose 5 3 - qForbid5 5 3 3 2 + (3-1))
    (3*Nat.choose (5-2) (3-2)))) hh

theorem constant_q5 (n t k q : ℕ) :
    qFirst5 n q (fun _ : Fin (t+2) => k) = n.choose k - qForbid5 n k k q + (t+2-1) ∧
    qStars5 n q (fun _ : Fin (t+2) => k) = (t+2)*(n-q).choose (k-q) := by
  simp [qFirst5,qStars5,low5,card_erase_of_mem]

theorem specialize_q5 (h : claim_18) : claim_17 := by
  intro n k q t hq hk hn ht A ha
  obtain ⟨s,rfl⟩ : ∃ s, t=s+2 := ⟨t-2,by omega⟩
  have he := h n s q (fun _ => k) (fun _ _ _ => le_rfl) hq hk (by omega) A ha
  rwa [(constant_q5 n s k q).1,(constant_q5 n s k q).2] at he

theorem refute_claim_18 : ¬claim_18 := fun h => refute_claim_17 (specialize_q5 h)

def claim_19 : Prop := (claim_18 → claim_17) ∧ (claim_17 → claim_10) ∧ (claim_18 → claim_10)

theorem prove_claim_19 : claim_19 := ⟨specialize_q5,fun _ => prove_claim_10,fun _ => prove_claim_10⟩

def buildBall5 {t : ℕ} (n q : ℕ) (k : Fin (t+2) → ℕ) (i : Fin (t+2)) :=
  if i = 0 then qBall5 n (k 0) q (initialN (low5 k))
  else coreX n (k i) (low5 k)

def buildStar5 {t : ℕ} (n q : ℕ) (k : Fin (t+2) → ℕ) (i : Fin (t+2)) := coreX n (k i) q

theorem ball_core5 (n k l q m : ℕ) :
    qCross5 q (qBall5 n k q (initialN m)) (coreX n l m) := by
  intro X hx Y hy
  exact (mem_filter.mp hx).2.trans
    (card_le_card (inter_subset_inter Subset.rfl (core_memX.mp hy).2))

theorem two_examples5 {n t q : ℕ} {k : Fin (t+2) → ℕ} (ho : Antitone k)
    (hl : q ≤ low5 k) (hn : k 0 ≤ n) :
    (qMulti5 n q k (buildBall5 n q k) ∧
      (∑ i, (buildBall5 n q k i).card) = qFirst5 n q k) ∧
    (qMulti5 n q k (buildStar5 n q k) ∧
      (∑ i, (buildStar5 n q k i).card) = qStars5 n q k) := by
  have hki (i : Fin (t+2)) : low5 k ≤ k i := ho (Fin.le_last i)
  have hin (i : Fin (t+2)) : k i ≤ n := (ho (Fin.zero_le i)).trans hn
  have h₀ : initialN (low5 k) ∈ layer (initialN n) (low5 k) :=
    in_layer.mpr ⟨initial_mono ((hki 0).trans hn),initial_card _⟩
  have hne : (qBall5 n (k 0) q (initialN (low5 k))).Nonempty := by
    obtain ⟨A,ha⟩ := core_positive5 (hki 0) hn
    obtain ⟨ha',ht⟩ := core_memX.mp ha
    exact ⟨A,mem_filter.mpr ⟨ha',by rw [inter_eq_right.mpr ht, initial_card];exact hl⟩⟩
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,⟨⟨?_,?_,?_⟩,?_⟩⟩
  · intro i
    unfold buildBall5
    split
    · subst i
      exact filter_subset _ _
    exact (core_lexX ..).1
  · intro i
    unfold buildBall5
    split
    · exact hne
    exact core_positive5 (hki i) (hin i)
  · intro i j hij
    unfold buildBall5
    split_ifs with h h' h'
    · exact (hij (h.trans h'.symm)).elim
    · exact ball_core5 _ _ _ _ _
    · exact qFlip5 (ball_core5 _ _ _ _ _)
    exact star_cross5 hl
  · rw [← add_sum_erase _ _ (mem_univ (0 : Fin (t+2))),qFirst5]
    congr 1
    · rw [buildBall5,ite_eq_left rfl]
      exact Nat.eq_sub_of_add_eq (qball_card5 h₀ (hl.trans (hki 0)))
    apply sum_congr rfl
    intro i hi
    rw [buildBall5,ite_eq_right (mem_erase.mp hi).1]
    exact core_cardX (hki _) (hin _)
  · exact fun _ => (core_lexX ..).1
  · exact fun i => core_positive5 (hl.trans (hki i)) (hin i)
  · exact fun _ _ _ => star_cross5 le_rfl
  exact sum_congr rfl fun i _ => core_cardX (hl.trans (hki i)) (hin i)

def claim_20 : Prop :=
  ∀ n t q : ℕ, ∀ k : Fin (t+2) → ℕ, Antitone k → 0 < q → q < low5 k → k 0+k 1 < n+q →
    (qStars5 n q k ≤ qFirst5 n q k →
      qMulti5 n q k (buildBall5 n q k) ∧
        (∑ i, (buildBall5 n q k i).card) = max (qFirst5 n q k) (qStars5 n q k)) ∧
    (qFirst5 n q k ≤ qStars5 n q k →
      qMulti5 n q k (buildStar5 n q k) ∧
        (∑ i, (buildStar5 n q k i).card) = max (qFirst5 n q k) (qStars5 n q k))

theorem prove_claim_20 : claim_20 := by
  intro n t q k ho _ hl hn
  have hl' : low5 k ≤ k 1 := ho (Fin.le_last _)
  obtain ⟨⟨h,e⟩,⟨h',e'⟩⟩ := two_examples5 ho hl.le (by omega : k 0 ≤ n)
  exact ⟨fun hh => ⟨h,e.trans (max_eq_left hh).symm⟩,
    fun hh => ⟨h',e'.trans (max_eq_right hh).symm⟩⟩

def step5_23 : Prop :=
  ∀ n k l i : ℕ, 1 ≤ l → l ≤ k → n ≥ k+l → 2 ≤ i → i ≤ l →
    (n-i).choose (l+1-i) ≤ (n-i).choose (k-1)

theorem prove_step5_23 : step5_23 := by
  intro n k l i hp hl hn hi hi'
  exact choose_central5 (by omega) (by omega)

theorem trace_free5 {U T P : Finset ℕ} {k : ℕ}
    (ht : T ⊆ U) (hp : P ⊆ T) (hk : P.card ≤ k) :
    traceX U k T P = (layer (U \ T) (k-P.card)).image (fun X => X ∪ P) := by
  ext A
  simp only [traceX_mem,mem_image,in_layer]
  constructor
  · rintro ⟨⟨ha,he⟩,rfl⟩
    exact ⟨A \ T, ⟨sdiff_subset_sdiff ha Subset.rfl,
      by have := card_sdiff_add_card_inter A T;omega⟩,sdiff_union_inter _ _⟩
  rintro ⟨X,⟨hx,hc⟩,rfl⟩
  have hd : Disjoint X T := disjoint_sdiff_self_left.mono_left hx
  refine ⟨⟨union_subset (hx.trans sdiff_subset) (hp.trans ht),?_⟩,?_⟩
  · rw [card_union_of_disjoint (hd.mono_right hp)];omega
  rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hd,empty_union,inter_eq_left.mpr hp]

theorem connected_trace5 {U T P Q : Finset ℕ} {k l : ℕ}
    (ht : T ⊆ U) (hp : P ⊆ T) (hq : Q ⊆ T) (hd : Disjoint P Q)
    (hk : P.card ≤ k) (hl : Q.card ≤ l)
    (hn : k-P.card+(l-Q.card) < (U \ T).card) :
    connected5 (traceX U k T P) (traceX U l T Q) (fun A B => Disjoint A B) := by
  rw [trace_free5 ht hp hk,trace_free5 ht hq hl]
  intro X hx Y hy e
  let M := U \ T
  let a := k-P.card
  let b := l-Q.card
  have h (A) (ha : A ∈ layer M a) (B) (hb : B ∈ layer M b) (hed : Disjoint A B) :
      A ∪ P ∈ X ↔ B ∪ Q ∈ Y := by
    have he₁ : Disjoint A T := disjoint_sdiff_self_left.mono_left (in_layer.mp ha).1
    have he₂ : Disjoint B T := disjoint_sdiff_self_left.mono_left (in_layer.mp hb).1
    refine e _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb) ?_
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hed,he₁.mono_right hq⟩,
      disjoint_union_right.mpr ⟨(he₂.mono_right hp).symm,hd⟩⟩
  change a+b < M.card at hn
  have step (A D) (ad : johnsonEdge M a A D) (ha : A ∪ P ∈ X) : D ∪ P ∈ X := by
    have hu := neighbor_union ad
    have he := card_le_card_sdiff_add_card (s:=M) (t:=A ∪ D)
    obtain ⟨B,hb,hbc⟩ := exists_subset_card_eq (show b ≤ (M \ (A ∪ D)).card by omega)
    have hb' := in_layer.mpr ⟨hb.trans sdiff_subset,hbc⟩
    have hab : Disjoint (A ∪ D) B := (subset_sdiff.mp hb).2.symm
    exact (h D ad.2.1 B hb' (disjoint_union_left.mp hab).2).mpr
      ((h A ad.1 B hb' (disjoint_union_left.mp hab).1).mp ha)
  have friend (B) (hb : B ∈ layer M b) :
      ∃ A ∈ layer M a, (A ∪ P ∈ X ↔ B ∪ Q ∈ Y) := by
    have h₁ := card_le_card_sdiff_add_card (s:=M) (t:=B)
    have h₂ := (in_layer.mp hb).2
    obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (show a ≤ (M \ B).card by omega)
    have ha' := in_layer.mpr ⟨ha.trans sdiff_subset,hc⟩
    exact ⟨A,ha',h A ha' B hb (subset_sdiff.mp ha).2⟩
  by_cases hX : X.Nonempty
  · left
    obtain ⟨W,hw⟩ := hX
    obtain ⟨A,ha,rfl⟩ := mem_image.mp (hx hw)
    have allA (D) (hd : D ∈ layer M a) : D ∪ P ∈ X :=
      exchange_transport (P:=fun D => D ∪ P ∈ X) ha hd hw step
    constructor
    · refine Subset.antisymm hx ?_
      intro W hW
      obtain ⟨D,hd,rfl⟩ := mem_image.mp hW
      exact allA D hd
    · refine Subset.antisymm hy ?_
      intro W hW
      obtain ⟨B,hb,rfl⟩ := mem_image.mp hW
      obtain ⟨D,hd,hi⟩ := friend B hb
      exact hi.mp (allA D hd)
  right
  refine ⟨not_nonempty_iff_eq_empty.mp hX,eq_empty_of_forall_notMem ?_⟩
  intro W hW
  obtain ⟨B,hb,rfl⟩ := mem_image.mp (hy hW)
  obtain ⟨D,_,hi⟩ := friend B hb
  exact hX ⟨_,hi.mpr hW⟩

noncomputable def endVal5 (n k l : ℕ) (c : ℝ) (i : ℕ) : ℝ :=
  (head5 n k i:ℝ)+c*tail5 n l i

theorem gap_eq5 {n k l j : ℕ} {F G : Finset (Finset ℕ)}
    (hn : k+l < n) (hk : 0 < k) (hj : j < l)
    (hp : hitX n k j ⊆ F) (hp' : F ⊆ hitX n k (j+1))
    (hq : G ⊆ coreX n l j) (hx : crossX F G)
    {c : ℝ} (hc : 0 < c)
    (e₁ : endVal5 n k l c j ≤ (F.card:ℝ)+c*G.card)
    (e₂ : endVal5 n k l c (j+1) ≤ (F.card:ℝ)+c*G.card) :
    (F.card = head5 n k j ∧ G.card = tail5 n l j) ∨
    (F.card = head5 n k (j+1) ∧ G.card = tail5 n l (j+1)) := by
  let T := initialN (j+1)
  let S := initialN j
  let P := hitX n k (j+1) \ hitX n k j
  let Q := coreX n l j \ coreX n l (j+1)
  let X := F \ hitX n k j
  let Y := G \ coreX n l (j+1)
  have hjn : j < n := by omega
  have ht : T ⊆ initialN n := initial_mono hjn
  have hs : S ⊆ T := initial_mono (Nat.le_succ j)
  have hu : ({j+1} : Finset ℕ) ⊆ T := singleton_subset_iff.mpr (in_initial.mpr ⟨by omega,le_rfl⟩)
  have hd : Disjoint ({j+1} : Finset ℕ) S := disjoint_singleton_left.mpr
    (by simp [S,in_initial])
  have hsc : S.card = j := initial_card _
  have htc : T.card = j+1 := initial_card _
  have hP (A) (ha : A ∈ P) : (Q.filter (Disjoint A)).card = (n-(k+j)).choose (l-j) := by
    unfold P at ha
    unfold Q
    rw [new_hit5] at ha
    rw [lost_core5,trace_neighbors ht hs hd ha (by omega),initial_card,htc,hsc,card_singleton]
    congr 2
  have hQ (A) (ha : A ∈ Q) :
      (P.filter fun B => Disjoint B A).card = (n-(l+1)).choose (k-1) := by
    unfold Q at ha
    unfold P
    rw [lost_core5] at ha
    rw [show ((hitX n k (j+1) \ hitX n k j).filter fun B => Disjoint B A) =
        ((hitX n k (j+1) \ hitX n k j).filter (Disjoint A)) by
      apply filter_congr; intro B _; exact disjoint_comm]
    rw [new_hit5,trace_neighbors ht hu hd.symm ha (by rw [card_singleton]; exact hk),initial_card,htc,hsc,card_singleton]
    congr 2
    omega
  have hpc : P.card = gain5 n k j := gain_card5 hjn hk
  have hqc : Q.card = drop5 n l j := drop_card5 hjn hj.le
  have hX : X ⊆ P := sdiff_subset_sdiff hp' Subset.rfl
  have hY : Y ⊆ Q := sdiff_subset_sdiff hq Subset.rfl
  have h0 : 0 < (n-(l+1)).choose (k-1) := Nat.choose_pos (by omega)
  have hconn : connected5 P Q (fun A B => Disjoint A B) := by
    unfold P Q
    rw [new_hit5,lost_core5]
    exact connected_trace5 ht hu hs hd (by rw [card_singleton];exact hk)
      (by rw [initial_card];omega) (by rw [card_sdiff_of_subset ht,initial_card,htc,initial_card,card_singleton];omega)
  obtain ⟨hmax,he⟩ := biregular_bound5 (R:=fun A B : Finset ℕ => Disjoint A B)
    hP hQ hX hY (fun _ ha _ hb => hx _ (mem_sdiff.mp ha).1 _ (mem_sdiff.mp hb).1) h0 hc
  have h₁ : (F.card:ℝ) = (head5 n k j:ℝ) + X.card := by
    exact_mod_cast (by rw [add_comm];exact (card_sdiff_add_card_eq_card hp).symm :
      F.card = head5 n k j+X.card)
  have h₂ : (G.card:ℝ) ≤ (tail5 n l (j+1):ℝ) + Y.card := by
    have ht' : G ⊆ coreX n l (j+1) ∪ Y := by
      intro A ha
      by_cases h : A ∈ coreX n l (j+1)
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_sdiff.mpr ⟨ha,h⟩)
    exact_mod_cast (card_le_card ht').trans (card_union_le _ _)
  have ht' : (tail5 n l j:ℝ) = (tail5 n l (j+1):ℝ)+Q.card := by
    rw [hqc]; exact_mod_cast tail_step5 hjn hj.le
  have hh' : (head5 n k (j+1):ℝ) = (head5 n k j:ℝ)+P.card := by
    rw [hpc];exact_mod_cast head_step5 hjn hk
  unfold endVal5 at e₁ e₂
  have ha := mul_le_mul_of_nonneg_left h₂ hc.le
  have he₁ : c*Q.card ≤ (X.card:ℝ)+c*Y.card := by
    rw [ht'] at e₁
    linarith
  have he₂ : (P.card:ℝ) ≤ (X.card:ℝ)+c*Y.card := by linarith
  rcases he hconn (le_antisymm hmax (max_le he₂ he₁)) with ⟨e,f⟩|⟨e,f⟩
  · right
    rw [e] at h₁
    rw [f,card_empty,Nat.cast_zero,add_zero] at h₂
    have h₃ : (G.card:ℝ) = tail5 n l (j+1) := by
      apply le_antisymm h₂
      apply le_of_mul_le_mul_left _ hc
      linarith
    exact ⟨by exact_mod_cast h₁.trans hh'.symm,by exact_mod_cast h₃⟩
  left
  rw [e,card_empty,Nat.cast_zero,add_zero] at h₁
  rw [f,← ht'] at h₂
  have h₃ : (G.card:ℝ) = tail5 n l j := by
    apply le_antisymm h₂
    apply le_of_mul_le_mul_left _ hc
    linarith
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₃⟩

theorem endCap5 {n k l r i : ℕ} {c : ℝ} (hk : 0 < k) (hn : k+l ≤ n)
    (hl : r ≤ l) (hc : 0 < c) (hi : 1 ≤ i) (hir : i ≤ r) :
    endVal5 n k l c i ≤ opt5 n k l r c := by
  rw [opt5,part_rewrite5 hl (by omega),starPart5,← star5 hk (by omega : k ≤ n),
    ← tail_eq5 (show 1 ≤ l by omega) (by omega : l ≤ n)]
  exact endpoint5 hk (by omega : k+r ≤ n) (curve_mul5 hc.le (curve_tail5 hn hl)) i hi hir

theorem no_peak5 {n k l j : ℕ} {c : ℝ} (hk : 0 < k) (hn : k+l < n)
    (hj : j+1 < l) (hc : 0 < c)
    (h : endVal5 n k l c j ≤ endVal5 n k l c (j+1)) :
    endVal5 n k l c (j+1) < endVal5 n k l c (j+1+1) := by
  unfold endVal5 at h ⊢
  rw [head_step5 (by omega : j<n) hk,tail_step5 (by omega : j<n) (by omega : j ≤ l),
      Nat.cast_add,Nat.cast_add] at h
  rw [head_step5 (by omega : j+1<n) hk,tail_step5 (by omega : j+1<n) hj.le,
      Nat.cast_add,Nat.cast_add]
  have h₁ : c*drop5 n l j ≤ gain5 n k j := by linarith
  have hp : 0 < drop5 n l j := Nat.choose_pos (by omega)
  have hh : c*drop5 n l (j+1) < gain5 n k (j+1) := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) (n-(j+1)))
    rw [gain_rec5 (by omega) hk, mul_left_comm _ c,drop_rec5 (by omega) (by omega),mul_left_comm c]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (by exact_mod_cast (by omega : l-j < n-(k+j))) (by positivity))
      (mul_le_mul_of_nonneg_left h₁ (by positivity))
  linarith

theorem indices5 {n k l r : ℕ} {F G : Finset (Finset ℕ)} {c : ℝ}
    (hk : 0 < k) (hn : k+l < n) (hr : 1 ≤ r) (hl : r ≤ l) (hc : 0 < c)
    (hf : uniformFam n k F) (hg : uniformFam n l G) (hx : crossX F G)
    (lo : (n-r).choose (l-r) ≤ G.card) (hi : G.card ≤ (n-1).choose (l-1))
    (e : (F.card:ℝ)+c*G.card = opt5 n k l r c) :
    ∃ i, (i=1 ∨ i=r) ∧ F.card = head5 n k i ∧ G.card = tail5 n l i := by
  have hb (i : ℕ) (hi : 1 ≤ i) (hir : i ≤ r) :
      endVal5 n k l c i ≤ (F.card:ℝ)+c*G.card :=
    (endCap5 hk hn.le hl hc hi hir).trans_eq e.symm
  have hhi : G.card ≤ tail5 n l 1 := by rwa [tail_eq5 (by omega) (by omega)]
  by_cases hs : F.card ≤ head5 n k 1
  · refine ⟨1,Or.inl rfl,?_⟩
    have h := hb 1 le_rfl hr
    unfold endVal5 at h
    have hl' : (G.card:ℝ) ≤ tail5 n l 1 := by exact_mod_cast hhi
    have h₁ : (F.card:ℝ) ≤ head5 n k 1 := by exact_mod_cast hs
    have e₁ : (F.card:ℝ) = head5 n k 1 := by
      linarith [mul_le_mul_of_nonneg_left hl' hc.le]
    have e₂ : (G.card:ℝ) = tail5 n l 1 := by
      apply le_antisymm hl' (le_of_mul_le_mul_left _ hc)
      linarith
    exact ⟨by exact_mod_cast e₁,by exact_mod_cast e₂⟩
  have htop := cap_cross5 hn.le hk hl hf hg hx
    (by rwa [tail_eq5 hl (by omega)])
  obtain ⟨j,hj,hjr,h₁,h₂⟩ := bracket5 hr (not_le.mp hs) htop
  obtain ⟨L,M,hL,hM,eL,eM,he⟩ := cross_lexX hf hg hx
  have eq : ∀ i, 1 ≤ i → i ≤ r → F.card = head5 n k i ∧ G.card = tail5 n l i →
      i=1 ∨ i=r := by
    intro i hi hir he'
    by_contra! hg'
    have eq' : endVal5 n k l c i = (F.card:ℝ)+c*G.card := by
      rw [endVal5,he'.1,he'.2]
    have h₁' := hb (i-1) (by omega) (by omega)
    have h₂' := hb (i+1) (by omega) (by omega)
    rw [← eq'] at h₁' h₂'
    have hj' := no_peak5 (j:=i-1) hk hn (by omega) hc
      (by rw [Nat.sub_add_cancel hi];exact h₁')
    rw [Nat.sub_add_cancel hi] at hj'
    exact hj'.not_ge h₂'
  have sub : hitX n k j ⊆ L := lex_subsetX (hit_lexX ..) hL (by rw [eL]; exact h₁)
  have sup : L ⊆ hitX n k (j+1) := lex_subsetX hL (hit_lexX ..) (by rw [eL]; exact h₂)
  have inc := (largest_valid5 hn.le hk (hjr.le.trans hl)).2.2.2.2 M hM.1
    (fun A ha B hB => he A (sub ha) B hB)
  have h := gap_eq5 hn hk (hjr.trans_le hl) sub sup inc he hc
    (by rw [eL,eM];exact hb j hj hjr.le)
    (by rw [eL,eM];exact hb (j+1) (by omega) hjr)
  rw [eL,eM] at h
  rcases h with h|h
  · exact ⟨j,eq _ hj hjr.le h,h⟩
  exact ⟨j+1,eq _ (by omega) hjr h,h⟩

def meetsBlock5 (n k : ℕ) (R : Finset ℕ) :=
  (layer (initialN n) k).filter fun X => ¬Disjoint X R

theorem block_card5 {n k i : ℕ} {R : Finset ℕ} (hR : R ∈ layer (initialN n) i) :
    (meetsBlock5 n k R).card = head5 n k i := by
  obtain ⟨hr,hi⟩ := in_layer.mp hR
  have hn : i ≤ n := by simpa only [initial_card,hi] using card_le_card hr
  have e : layer (initialN n) k \ meetsBlock5 n k R = layer (initialN n \ R) k := by
    ext B
    simp only [mem_sdiff,meetsBlock5,mem_filter,in_layer,subset_sdiff]
    tauto
  have ht := card_sdiff_add_card_eq_card (show meetsBlock5 n k R ⊆ layer (initialN n) k
    from filter_subset _ _)
  rw [e,layer_size5,layer,card_powersetCard,card_sdiff_of_subset hr,initial_card,hi] at ht
  rw [head_eq5 _ hn];omega

theorem classify_shape5 {n k l i : ℕ} {F G : Finset (Finset ℕ)}
    (hk : 0 < k) (hn : k+l < n) (hi : 1 ≤ i) (hl : i ≤ l)
    (hf : uniformFam n k F) (hg : uniformFam n l G) (hx : crossX F G)
    (h₁ : F.card = head5 n k i) (h₂ : G.card = tail5 n l i) :
    ∃ R ∈ layer (initialN n) i, F = meetsBlock5 n k R ∧
      G = (layer (initialN n) l).filter (R ⊆ ·) := by
  have hd : Disjoint F (disjointFamily5 n k G) := by
    apply disjoint_left.mpr
    intro X hx' hG
    obtain ⟨Y,hy,hdis⟩ := (mem_filter.mp hG).2
    exact hx _ hx' Y hy hdis
  have hu := card_le_card (union_subset hf
    (show disjointFamily5 n k G ⊆ layer (initialN n) k from filter_subset _ _))
  rw [card_union_of_disjoint hd,layer_size5] at hu
  have he : head5 n k i + (n-i).choose k = n.choose k := hit_cardX k (by omega)
  rw [tail_eq5 hl (by omega)] at h₂
  obtain ⟨R,hR,hg'⟩ := (prove_claim_14 n k l i hk hn hi hl G hg h₂).2 (by omega)
  refine ⟨R,hR,eq_of_subset_of_card_le ?_ (by rw [block_card5 hR,h₁]),hg'⟩
  intro X ha
  refine mem_filter.mpr ⟨hf ha,?_⟩
  intro h
  obtain ⟨hs,hc⟩ := in_layer.mp hR
  obtain ⟨Y,hy,hr,hd'⟩ := avoid_extendX (by omega : l+k ≤ n) (hf ha) hs h.symm (by omega)
  exact hx X ha Y (by rw [hg'];exact mem_filter.mpr ⟨hy,hr⟩) hd'.symm

def claim_21 : Prop :=
  ∀ n k l r : ℕ, ∀ c : ℝ, 0 < k → k+l < n → 1 ≤ r → r ≤ l → 0 < c →
  ∀ F G, uniformFam n k F → uniformFam n l G → crossX F G →
    (n-r).choose (l-r) ≤ G.card → G.card ≤ (n-1).choose (l-1) →
    ((F.card:ℝ)+c*G.card = opt5 n k l r c ↔
      ∃ i, (i=1 ∨ i=r) ∧ endVal5 n k l c i = opt5 n k l r c ∧
      ∃ R ∈ layer (initialN n) i, F = meetsBlock5 n k R ∧
        G = (layer (initialN n) l).filter (R ⊆ ·))

theorem prove_claim_21 : claim_21 := by
  intro n k l r c hk hn hr hl hc F G hf hg hx lo hi
  constructor
  · intro h
    obtain ⟨i,e,h₁,h₂⟩ := indices5 hk hn hr hl hc hf hg hx lo hi h
    rw [h₁,h₂] at h
    exact ⟨i,e,h,classify_shape5 hk hn (by omega) (by omega) hf hg hx h₁ h₂⟩
  rintro ⟨i,e,ev,R,hR,rfl,rfl⟩
  obtain ⟨hs,he⟩ := in_layer.mp hR
  rw [block_card5 hR,interval_layerX (by omega) hs,initial_card,he]
  rw [endVal5,tail_eq5 (by omega) (by omega)] at ev
  exact ev

def step5_25 : Prop :=
  ∀ n k l r : ℕ, ∀ c : ℝ, 0 < k → n=k+l → 1 ≤ r → r ≤ l → 0 < c →
  ∀ F G, uniformFam n k F → uniformFam n l G → crossX F G →
    (n-r).choose (l-r) ≤ G.card → G.card ≤ (n-1).choose (l-1) →
    ((F.card:ℝ)+c*G.card = opt5 n k l r c ↔ equalityList5 n k l r c F G)

theorem prove_step5_25 : step5_25 := by
  intro n k l r c hk hn hr hl _ F G hf hg hx lo hi
  exact boundary_iff5 hn hk hr hl hf hg hx lo hi

def step5_26 : Prop :=
  ∀ n k l r : ℕ, 0 < k → k+l < n → 1 ≤ r → r ≤ l →
    ∀ c : ℝ, 0 < c → ∀ i : ℕ, 2 ≤ i → i < r →
      ¬ (endVal5 n k l c (i-1) ≤ endVal5 n k l c i ∧
        endVal5 n k l c (i+1) ≤ endVal5 n k l c i)

theorem prove_step5_26 : step5_26 := by
  rintro n k l r hk hn _ hl c hc i hi hir ⟨h₁,h₂⟩
  have ht := no_peak5 (j:=i-1) hk hn (by omega) hc
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ i)];exact h₁)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at ht
  exact ht.not_ge h₂

theorem fs_cross_example5 :
    let A := hitX 5 2 2
    let B := coreX 5 2 2
    lexFam 5 2 A ∧ lexFam 5 2 B ∧ crossX A B ∧
      (5-1:ℕ).choose (2-1) < A.card ∧ B.Nonempty ∧ ¬coreX 5 2 1 ⊆ B := by
  refine ⟨hit_lexX ..,core_lexX ..,cross_flipX (extremal_crossX _ _ _ _),?_,
    core_positive5 le_rfl (by decide),?_⟩
  · change _ < head5 5 2 2
    rw [head_eq5 2 (by decide)]
    decide
  intro h
  have he := card_le_card h
  rw [core_cardX (by decide) (by decide),core_cardX (by decide) (by decide)] at he
  exact (by decide : ¬ Nat.choose (5-1) (2-1) ≤ Nat.choose (5-2) (2-2)) he

theorem second_term5 {n l : ℕ} (hl : 3 ≤ l) (hn : l+1 ≤ n) :
    (n-1).choose (l-1) = (n-2).choose (l-1)+(n-3).choose (l-2)+(n-3).choose (l-3) ∧
    (n-3).choose (n-2) ≠ (n-3).choose (l-2) := by
  have h := Nat.choose_succ_succ (n-2) (l-2)
  have h' := Nat.choose_succ_succ (n-3) (l-3)
  rw [show (n-2).succ=n-1 by omega, show (l-2).succ=l-1 by omega] at h
  rw [show (n-3).succ=n-2 by omega, show (l-3).succ=l-2 by omega] at h'
  exact ⟨by omega,by rw [Nat.choose_eq_zero_of_lt (show n-3<n-2 by omega)]
                     exact (Nat.choose_pos (by omega : l-2 ≤ n-3)).ne⟩

theorem shifted_bin5 {a b c d : ℕ} (h : b ≤ d) (he : a+d ≤ c+b) :
    a.choose b ≤ c.choose d := by
  have hd : a+(d-b) ≤ c := by omega
  apply le_trans _ (Nat.choose_le_choose _ hd)
  suffices ∀ j, a.choose b ≤ (a+j).choose (b+j) by
    have hx := this (d-b)
    rwa [Nat.add_sub_of_le h] at hx
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc,Nat.choose_succ_succ]
    omega

theorem printed_induction5 {n k l : ℕ} (hl : 1 ≤ l) (hk : l ≤ k) (hn : k+l ≤ n) :
    (n-1).choose (l-1)+((n-l)-(l-1)).choose (k-l) ≤
      (n-1).choose (k-1)+((n-1)-(k-1)).choose (l-1) := by
  by_cases h : l=1
  · subst l
    simp [add_comm]
  have he := prove_step5_9 (n-1) (k-1) (l-1) (by omega) (by omega) (by omega)
  have ht := shifted_bin5 (a:=(n-l)-(l-1)) (b:=k-l) (c:=(n-1)-(l-1)) (d:=k-1)
    (by omega) (by omega)
  omega

theorem before_projection5 :
    let X := layer (initialN 5 \ initialN 2) (2-1)
    let A₀ := hitX 5 2 2 \ hitX 5 2 1
    let B₀ := coreX 5 2 2 \ coreX 5 2 2
    A₀.card + B₀.card = max X.card X.card ∧ A₀ ≠ X ∧ A₀ ≠ ∅ := by
  let X := layer (initialN 5 \ initialN 2) (2-1)
  let A := hitX 5 2 2 \ hitX 5 2 1
  have ha : A.card = 3 := by
    rw [show A.card = gain5 5 2 1 from gain_card5 (by decide) (by decide)]
    decide
  have hx : X.card = 3 := by
    rw [show X.card = ((initialN 5 \ initialN 2).powersetCard (2-1)).card from rfl,
      card_powersetCard,card_sdiff_of_subset (initial_mono (by decide)),initial_card,initial_card]
    decide
  have hd : A ≠ X := by
    intro h
    obtain ⟨B,hb⟩ := card_pos.mp (by omega : 0 < A.card)
    have he := (in_layer.mp (hit_memX.mp (mem_sdiff.mp hb).1).1).2
    have he' := (in_layer.mp (show B ∈ X from h ▸ hb)).2
    omega
  refine ⟨?_,hd,card_pos.mp (by omega : 0 < A.card) |>.ne_empty⟩
  rw [sdiff_self,max_self]
  change A.card + 0 = X.card
  exact ha.trans hx.symm

end Audit.A4123
