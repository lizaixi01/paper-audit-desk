import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4068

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

def favors (i j : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, i ∈ A → j ∉ A → swapS i j A ∈ F

theorem favors_from_inactive {n r i j : ℕ} {F : Finset (Finset ℕ)} (hu : uniformFam n r F)
    (h : ∀ A, ¬activePart n r j i F A) : favors i j F := by
  intro A ha hi hj
  rw [swap_one hi hj]
  by_contra he
  exact h _ ⟨mem_face.mpr ⟨remove_from_layer (hu ha) hi,notMem_mono (erase_subset _ _) hj,
    notMem_erase _ _⟩,by rwa [insert_erase hi],he⟩

theorem favors_keeps {i j : ℕ} {F : Finset (Finset ℕ)} (h : favors i j F) : moveF i j F = F := by
  symm
  apply eq_of_subset_of_card_le _ (moveF_card _ _ _).le
  intro A ha
  refine in_move.mpr (.inl ⟨ha,?_⟩)
  rw [move_formula]
  split
  · rename_i hi
    rw [← swap_one hi.1 hi.2]
    exact h _ ha hi.1 hi.2
  exact ha

def scoreK (X : Finset ℕ) (i : ℕ) := if i ∈ X then 1 else 0

def scoreH (z : ℕ) (X : Finset ℕ) (i : ℕ) := if i = z then 2 else scoreK X i

theorem favors_hilton {n r i j z : ℕ} {X : Finset ℕ} (hr : 2 ≤ r)
    (_hi : i ∈ initialN n) (hj : j ∈ initialN n) (hz : z ∈ initialN n)
    (hx : X ∈ layer (initialN n) r) (hzx : z ∉ X)
    (hle : scoreH z X i ≤ scoreH z X j) : favors i j (hilton n r z X) := by
  have h : ofTypeH n r (hilton n r z X) := ⟨z,hz,X,hx,hzx,rfl⟩
  apply favors_from_inactive ((hm_or h).resolve_right (by omega)).1
  intro A ha
  by_cases hi : i = z
  · have hj' : j = z := by
      by_contra he
      simp only [scoreH,scoreK,hi,he,ite_true,ite_false] at hle
      split at hle <;> omega
    subst i;subst j;exact ha.2.2 ha.2.1
  obtain ⟨hj',hjx,hix,_⟩ := activeH_other hr hj hi hx hzx ha
  simp [scoreH,scoreK,hi,hj',hix,hjx] at hle

theorem modelH_shifted {n r : ℕ} (hr : 2 ≤ r) (hn : r+1 ≤ n) : shiftedF n (modelH n r) := by
  intro i j h0 h1 h2
  apply favors_keeps
  apply favors_hilton hr (in_initial.mpr (by omega)) (in_initial.mpr (by omega))
    (in_initial.mpr (by omega)) (c_layer hn) (c_no_one r)
  simp only [scoreH,scoreK,in_C]
  split_ifs <;> omega

open scoped Classical

def claim_1 : Prop :=
  ∀ n k : ℕ, 0 < k → 2*k ≤ n → ∀ F, uniformFam n k F → meetsFam F →
    F.card ≤ (n-1).choose (k-1)

theorem prove_claim_1 : claim_1 :=
  fun n k hk hn F hu hi => (prove_previousFact11 n k hk hn F hu hi).2.1

def claim_2 : Prop :=
  ∀ n k : ℕ, 2*k < n → ∀ F, uniformFam n k F → meetsFam F → ¬ hasCenter n F →
    F.card + (n-k-1).choose (k-1) ≤ (n-1).choose (k-1) + 1

theorem prove_claim_2 : claim_2 := by
  intro n k hn F hu hi hc
  by_cases hk : 2 ≤ k
  · have h := (prove_previousFact17 n k hk hn F hu hi hc).1
    have he := Nat.choose_le_choose (k-1) (by omega : n-k-1 ≤ n-1)
    unfold hmNumber at h
    omega
  by_cases hp : 0 < k
  · have he := prove_claim_1 n k hp hn.le F hu hi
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

theorem trace_regular {U T P Q : Finset ℕ} {k l : ℕ}
    (ht : T ⊆ U) (hp : P ⊆ T) (hq : Q ⊆ T) (hd : Disjoint P Q)
    (hk : P.card ≤ k) (hl : Q.card ≤ l)
    (he : k-P.card = l-Q.card) (hsize : k + T.card + l ≤ U.card + P.card + Q.card)
    {F G : Finset (Finset ℕ)} (hc : crossX F G) :
    (F ∩ traceX U k T P).card ≤ (traceX U l T Q \ G).card := by
  let X := traceX U k T P
  let Y := traceX U l T Q
  let d := (U.card-(k+T.card-P.card)).choose (l-Q.card)
  have hd' : 0 < d := Nat.choose_pos (by omega)
  have count : ∀ A ∈ F ∩ X, ((Y \ G).filter (Disjoint A)).card = d := by
    intro A ha
    obtain ⟨ha,hx⟩ := mem_inter.mp ha
    have e : (Y \ G).filter (Disjoint A) = Y.filter (Disjoint A) := by
      ext B
      simp only [mem_filter,mem_sdiff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hg => hc A ha B hg h.2⟩,h.2⟩⟩
    rw [e]
    exact trace_neighbors ht hq hd hx hl
  have count' : ∀ B ∈ Y \ G, ((F ∩ X).filter (Disjoint B)).card ≤ d := by
    intro B hb
    refine (card_le_card (filter_subset_filter _ (inter_subset_right (s₁:=F) (s₂:=X)))).trans ?_
    have hv := trace_neighbors ht hp hd.symm (mem_sdiff.mp hb).1 hk
    rw [he,show l + T.card - Q.card = k+T.card-P.card by omega] at hv
    exact hv.le
  apply le_of_mul_le_mul_right _ hd'
  change (F ∩ X).card * d ≤ (Y \ G).card * d
  calc
    _ = ∑ A ∈ F ∩ X, ∑ B ∈ Y \ G, if Disjoint A B then 1 else (0:ℕ) := by
      simp only [sum_boole,Nat.cast_id]
      rw [sum_congr rfl count,sum_const,smul_eq_mul]
    _ = ∑ B ∈ Y \ G, ∑ A ∈ F ∩ X, if Disjoint B A then 1 else (0:ℕ) := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => if_congr disjoint_comm rfl rfl
    _ ≤ ∑ _ ∈ Y \ G, d := by
      simp only [sum_boole,Nat.cast_id]
      exact sum_le_sum count'
    _ = _ := by rw [sum_const,smul_eq_mul]


theorem prefix_witness {n k t : ℕ} {F : Finset (Finset ℕ)} {A B : Finset ℕ}
    (hu : uniformFam n k F) (hl : finalX F A) (hb : B ∈ F)
    (hne : B ∉ traceX (initialN n) k (initialN t) (A ∩ initialN t)) :
    ¬ Disjoint B (initialN t \ A) := by
  have h : B ∩ initialN t ≠ A ∩ initialN t :=
    fun e => hne (mem_filter.mpr ⟨hu hb,e⟩)
  obtain ⟨x,hx,hna,he⟩ := hl.2 B hb (by rintro rfl; exact h rfl)
  have ht : x ≤ t := by
    by_contra! hn
    apply h
    ext i
    simp only [mem_inter]
    exact and_congr_left fun hi => he i ((in_initial.mp hi).2.trans_lt hn)
  have hx' := in_initial.mp ((in_layer.mp (hu hb)).1 hx)
  exact not_disjoint_iff.mpr ⟨x,hx,mem_sdiff.mpr ⟨in_initial.mpr ⟨hx'.1,ht⟩,hna⟩⟩

def lastPeakX (A : Finset ℕ) (l : ℕ) : Prop :=
  1 ≤ l ∧ countAt A (2*l-1) = l ∧
    ∀ m, l < m → countAt A (2*m-1) ≠ m

theorem peak_existsX {n k : ℕ} {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (hu : uniformFam n k F) (hs : shiftedF n F) (hi : meetsFam F) (ha : A ∈ F) :
    ∃ l, lastPeakX A l ∧ countAt A (2*l) = l := by
  obtain ⟨x,_,hx⟩ := shifted_cross hu hs hi ha ha
  let R := (range (2*A.card+1)).filter fun t => t < 2*countAt A t
  have mem (t : ℕ) : t ∈ R ↔ t < 2*countAt A t := by
    have := count_bound A t
    simp only [R,mem_filter,mem_range]
    omega
  have hm : R.Nonempty := ⟨x,(mem x).mpr (by omega)⟩
  let t := R.max' hm
  have ht := (mem t).mp (max'_mem R hm)
  have hb (u : ℕ) (h : t < u) : 2*countAt A u ≤ u := by
    by_contra! hu'
    exact h.not_ge (le_max' _ _ ((mem u).mpr hu'))
  have he := hb (t+1) (by omega)
  have hp := count_mono A (by omega : t ≤ t+1)
  refine ⟨countAt A t,⟨by omega,?_,?_⟩,?_⟩
  · rw [show 2*countAt A t-1=t by omega]
  · intro m h
    have := hb (2*m-1) (by omega)
    omega
  · rw [show 2*countAt A t=t+1 by omega]
    omega

theorem peak_countX {A : Finset ℕ} {l : ℕ}
    (hl : lastPeakX A l) : countAt A (2*l) = l := by
  by_cases h : ∃ x : ℕ, countAt A (2*x-1) = x ∧ l < x
  · obtain ⟨x,hx,hlt⟩ := h
    exact (hl.2.2 x hlt hx).elim
  have hp := count_mono A (show 2*l-1 ≤ 2*l by omega)
  rw [hl.2.1] at hp
  by_contra! hn
  let R := (range (2*A.card+1)).filter fun t => t < 2*countAt A t
  have mem (t : ℕ) : t ∈ R ↔ t < 2*countAt A t := by
    have := count_bound A t
    simp only [R,mem_filter,mem_range]
    omega
  have hmem := (mem (2*l)).mpr (by omega)
  have hm : R.Nonempty := ⟨_,hmem⟩
  let t := R.max' hm
  have ht := (mem t).mp (max'_mem R hm)
  have hb : 2*countAt A (t+1) ≤ t+1 := by
    by_contra! hu'
    have : t+1 ≤ t := le_max' _ _ ((mem _).mpr hu')
    omega
  have hb' : 2*l ≤ t := le_max' _ _ hmem
  have := count_mono A (show t ≤ t+1 by omega)
  apply h
  exact ⟨countAt A t,by rw [show 2*countAt A t-1=t by omega], by omega⟩

theorem before_one {A B : Finset ℕ} {n : ℕ}
    (ha : 1 ∉ A) (hb : 1 ∈ B) (ua : A ⊆ initialN n) (ub : B ⊆ initialN n) : beforeX B A := by
  refine ⟨1,hb,ha,fun i hi => ⟨fun h => ?_,fun h => ?_⟩⟩
  · exact False.elim (hi.not_ge (in_initial.mp (ub h)).1)
  · exact False.elim (hi.not_ge (in_initial.mp (ua h)).1)

def switchX (n k : ℕ) (F : Finset (Finset ℕ)) (A : Finset ℕ) (l : ℕ) :=
  let T := initialN (2*l)
  (F \ traceX (initialN n) k T (A ∩ T)) ∪ traceX (initialN n) k T (T \ A)

theorem regular_gain {U T P Q : Finset ℕ} {k : ℕ}
    (ht : T ⊆ U) (hp : P ⊆ T) (hq : Q ⊆ T) (hd : Disjoint P Q) (hne : P ≠ Q)
    (hk : P.card ≤ k) (he : P.card = Q.card)
    (hsize : 2*k + T.card ≤ U.card + 2*P.card)
    {F : Finset (Finset ℕ)} (hi : meetsFam F) :
    F.card ≤ ((F \ traceX U k T P) ∪ traceX U k T Q).card := by
  let X := traceX U k T P
  let Y := traceX U k T Q
  have h : (F ∩ X).card ≤ (Y \ F).card :=
    trace_regular ht hp hq hd hk (by omega : Q.card ≤ k) (by omega) (by omega)
      (show crossX F F from fun _ ha _ hb => hi ha hb)
  have heq : (F \ X) ∩ Y = F ∩ Y := by
    ext A
    simp only [mem_inter,mem_sdiff]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun h' => hne ?_⟩,h.2⟩⟩
    exact (traceX_mem.mp h').2.symm.trans (traceX_mem.mp h.2).2
  change F.card ≤ ((F \ X) ∪ Y).card
  have e := card_union_add_card_inter (F \ X) Y
  rw [heq, inter_comm F Y] at e
  have := card_sdiff_add_card_inter F X
  have := card_sdiff_add_card_inter Y F
  omega

theorem last_not_oneX {n k : ℕ} {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (hu : uniformFam n k F) (hl : finalX F A) (hc : ¬ hasCenter n F)
    (hn : 1 ≤ n) : 1 ∉ A := by
  intro ha
  apply hc
  refine ⟨1,in_initial.mpr ⟨le_rfl,hn⟩,fun B hb => ?_⟩
  by_contra h
  obtain ⟨x,hx,hnx,he⟩ := hl.2 B hb (by rintro rfl; exact h ha)
  have hx' := (in_initial.mp ((in_layer.mp (hu hb)).1 hx)).1
  rcases hx'.eq_or_lt with e | e
  · rw [← e] at hx; contradiction
  · exact h ((he 1 e).mpr ha)

theorem switch_lemmaX {n k l : ℕ} {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (hn : 2*k < n) (hu : uniformFam n k F) (hi : meetsFam F)
    (hc : ¬ hasCenter n F) (hl : finalX F A) (hp : lastPeakX A l) :
    uniformFam n k (switchX n k F A l) ∧ meetsFam (switchX n k F A l) ∧
    (∀ B ∈ switchX n k F A l, beforeX B A) ∧ F.card ≤ (switchX n k F A l).card := by
  let T := initialN (2*l)
  let P := A ∩ T
  let Q := T \ A
  let X := traceX (initialN n) k T P
  let Y := traceX (initialN n) k T Q
  have ha := (in_layer.mp (hu hl.1))
  have ht : T.card = 2*l := initial_card _
  have hpc : P.card = l := peak_countX hp
  have hlk : l ≤ k := hpc.symm.trans_le ((card_le_card inter_subset_left).trans_eq ha.2)
  have hqc : Q.card = l := by
    have e := card_sdiff_add_card_inter T A
    rw [inter_comm T A] at e
    change Q.card + P.card = _ at e
    omega
  have ht' : T ⊆ initialN n := initial_mono (by omega)
  have ho := last_not_oneX hu hl hc (by omega)
  have h1 : 1 ∈ Q := mem_sdiff.mpr ⟨in_initial.mpr ⟨le_rfl,by have := hp.1; omega⟩,ho⟩
  have yh : ∀ B ∈ Y, Q ⊆ B := by
    intro B hb
    exact (traceX_mem.mp hb).2.symm.subset.trans inter_subset_left
  have cross : crossX (F \ X) Y := by
    intro B hb C hc'
    exact fun hd => prefix_witness hu hl (mem_sdiff.mp hb).1 (mem_sdiff.mp hb).2
      (hd.mono_right (yh C hc'))
  refine ⟨union_subset (sdiff_subset.trans hu) (filter_subset _ _),?_,?_,?_⟩
  · intro B hb C hh
    rcases mem_union.mp hb with hb|hb <;> rcases mem_union.mp hh with hh|hh
    · exact hi (mem_sdiff.mp hb).1 (mem_sdiff.mp hh).1
    · exact cross _ hb _ hh
    · exact fun h => cross _ hh _ hb h.symm
    · exact not_disjoint_iff.mpr ⟨1,yh _ hb h1,yh _ hh h1⟩
  · intro B hb
    rcases mem_union.mp hb with hb|hb
    · obtain ⟨hbf,hnx⟩ := mem_sdiff.mp hb
      exact hl.2 B hbf (by rintro rfl; exact hnx (mem_filter.mpr ⟨hu hbf,rfl⟩))
    · exact before_one ho (yh _ hb h1) ha.1 (traceX_mem.mp hb).1.1
  · have hd : Disjoint P Q := disjoint_sdiff_self_right.mono_left inter_subset_left
    have hne : P ≠ Q := fun h => ho (mem_inter.mp (show 1 ∈ P by rwa [h])).1
    exact regular_gain (P:=P) (Q:=Q) ht' inter_subset_right sdiff_subset hd hne
      (hpc.trans_le hlk) (hpc.trans hqc.symm) (by rw [ht,hpc,initial_card n];omega) hi

def claim_3 : Prop :=
  ∀ n k : ℕ, 0 < k → 2*k < n → ∀ F, uniformFam n k F → meetsFam F →
    ¬ hasCenter n F → shiftedF n F → ∀ A, finalX F A →
      (∃ l, lastPeakX A l) ∧ ∀ l, lastPeakX A l →
        uniformFam n k (switchX n k F A l) ∧ meetsFam (switchX n k F A l) ∧
        (∀ B ∈ switchX n k F A l, beforeX B A) ∧ F.card ≤ (switchX n k F A l).card

theorem prove_claim_3 : claim_3 := by
  intro n k _ hn F hu hi hc hs A hl
  obtain ⟨l,h,_⟩ := peak_existsX hu hs hi hl.1
  exact ⟨⟨l,h⟩, fun _ hp => switch_lemmaX hn hu hi hc hl hp⟩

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

def claim_4 : Prop :=
  ∀ n a b : ℕ, ∀ F G, uniformFam n a F → uniformFam n b G → crossX F G →
    ∀ F' G', lexFam n a F' → lexFam n b G' → F'.card = F.card → G'.card = G.card →
    crossX F' G'

theorem prove_claim_4 : claim_4 := by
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
  exact ⟨L,M,hL,hM,eL,eM,prove_claim_4 n a b F G hf hg hx L M hL hM eL eM⟩

def blockX (n a t : ℕ) (A : Finset ℕ) :=
  traceX (initialN n) a (initialN t) (A ∩ initialN t)

def canSwapX (n a b : ℕ) (H : Finset (Finset ℕ)) (A : Finset ℕ) : Prop :=
  ∃ t ≤ n, 2 * countAt A t + b = a + t ∧ Disjoint H (blockX n a t A)

theorem cross_flipX {F G : Finset (Finset ℕ)} (h : crossX F G) : crossX G F :=
  fun B hb A ha hd => h A ha B hb hd.symm

theorem cross_replaceX {n a b : ℕ} {F G H : Finset (Finset ℕ)}
    (hn : a+b ≤ n) (hf : uniformFam n a F) (hg : uniformFam n b G)
    (hx : crossX F G) (hH : lexFam n a H) (hsub : H ⊆ F)
    (hswap : ∀ A ∈ F, A ∉ H → canSwapX n a b H A) :
    ∃ G', uniformFam n b G' ∧ crossX H G' ∧ F.card + G.card ≤ H.card + G'.card := by
  by_cases hEq : F ⊆ H
  · exact ⟨G,hg,fun A ha => hx A (hsub ha),Nat.add_le_add_right (card_le_card hEq) _⟩
  obtain ⟨W,hw,hw'⟩ := not_subset.mp hEq
  obtain ⟨A,hl⟩ := last_memberX hf ⟨W,hw⟩
  have ha : A ∉ H := by
    intro ham
    apply hw'
    by_cases e : W = A
    · exact e.symm ▸ ham
    exact hH.2 A ham W (hf hw) (hl.2 W hw e)
  obtain ⟨t,ht,he,hd⟩ := hswap A hl.1 ha
  let T := initialN t
  let P := A ∩ T
  let Q := T \ A
  let X := blockX n a t A
  let Y := traceX (initialN n) b T Q
  have hp : P.card ≤ a := by
    rw [← (in_layer.mp (hf hl.1)).2]
    exact card_le_card inter_subset_left
  have epq : Q.card + P.card = t := by
    unfold Q P
    rw [inter_comm,card_sdiff_add_card_inter,initial_card]
  change 2*P.card + b = a+t at he
  have gain : (F ∩ X).card ≤ (Y \ G).card :=
    trace_regular (T := T) (P := P) (Q := Q) (initial_mono ht) inter_subset_right sdiff_subset
      (disjoint_sdiff_self_right.mono_left inter_subset_left) hp
      (by omega) (by omega) (by unfold T; rw [initial_card,initial_card]; omega) hx
  have hax : A ∈ X := traceX_mem.mpr ⟨in_layer.mp (hf hl.1),rfl⟩
  have hsize : (F \ X).card < F.card :=
    card_lt_card ⟨sdiff_subset,fun s => (mem_sdiff.mp (s hl.1)).2 hax⟩
  have hf' : uniformFam n a (F \ X) := sdiff_subset.trans hf
  have hg' : uniformFam n b (G ∪ Y) := by
    refine union_subset hg ?_
    exact fun _ hu => in_layer.mpr (traceX_mem.mp hu).1
  have hx' : crossX (F \ X) (G ∪ Y) := by
    intro B hb C hc
    obtain ⟨hbf,hbx⟩ := mem_sdiff.mp hb
    rcases mem_union.mp hc with h|h
    · exact hx B hbf C h
    · have heq := (traceX_mem.mp h).2
      have sq : Q ⊆ C := heq ▸ inter_subset_left
      exact fun hdis => prefix_witness hf hl hbf hbx (hdis.mono_right sq)
  obtain ⟨G',ug',xg',bound⟩ := cross_replaceX hn hf' hg' hx' hH
    (fun _ h => mem_sdiff.mpr ⟨hsub h,disjoint_left.mp hd h⟩)
    (fun A h => hswap A (mem_sdiff.mp h).1)
  refine ⟨G',ug',xg',?_⟩
  have c1 := card_sdiff_add_card_inter F X
  have c2 := card_sdiff_add_card_inter Y G
  have c3 := card_union_add_card_inter G Y
  rw [inter_comm] at c3
  omega
termination_by F.card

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

theorem count_monoX (A : Finset ℕ) {s t : ℕ} (h : s ≤ t) :
    countAt A s ≤ countAt A t := card_le_card (inter_subset_inter (Subset.refl _) (initial_mono h))

theorem find_balanceX {a b s : ℕ} {A : Finset ℕ} (ca : A.card = a)
    (hs : s ≤ a+b) (hi : a+s ≤ 2*countAt A s + b) :
    ∃ t ∈ Icc s (a+b), 2*countAt A t+b = a+t := by
  have ex : ∃ t, s ≤ t ∧ 2*countAt A t + b ≤ a+t := by
    have h : countAt A (a+b) ≤ A.card := card_le_card inter_subset_left
    exact ⟨a+b,hs,by omega⟩
  let t := Nat.find ex
  have ht : s ≤ t ∧ 2*countAt A t + b ≤ a+t := Nat.find_spec ex
  have hl : t ≤ a+b := Nat.find_min' ex ⟨hs,by
    have h : countAt A (a+b) ≤ A.card := card_le_card inter_subset_left
    omega⟩
  refine ⟨t,mem_Icc.mpr ⟨ht.1,hl⟩,?_⟩
  by_cases e : t = s
  · rw [← e] at hi; omega
  have hx : ¬(s ≤ t-1 ∧ 2*countAt A (t-1)+b ≤ a+(t-1)) :=
    Nat.find_min ex (show t-1 < t by omega)
  have := count_monoX A (Nat.sub_le t 1)
  omega

def twoX (n a d : ℕ) := (coreX n a d).filter fun A => d+1 ∈ A ∨ d+2 ∈ A

theorem twoX_mem {n a d : ℕ} {A : Finset ℕ} :
    A ∈ twoX n a d ↔ A ∈ layer (initialN n) a ∧ initialN d ⊆ A ∧
      (d+1 ∈ A ∨ d+2 ∈ A) := by rw [twoX,mem_filter,core_memX,and_assoc]

theorem twoX_lex (n a d : ℕ) : lexFam n a (twoX n a d) := by
  refine ⟨(filter_subset _ _).trans (core_lexX n a d).1,?_⟩
  intro A ha B hb hba
  obtain ⟨_,hda,h⟩ := twoX_mem.mp ha
  refine twoX_mem.mpr ⟨hb,core_earlierX hda (in_layer.mp hb).1 hba,?_⟩
  obtain ⟨x,hx,hxa,he⟩ := hba
  have hx' := (in_initial.mp ((in_layer.mp hb).1 hx)).1
  have dx : d < x := by
    by_contra! he'; exact hxa (hda (in_initial.mpr ⟨hx',he'⟩))
  by_cases e : x = d+1
  · exact .inl (e ▸ hx)
  by_cases e' : x = d+2
  · exact .inr (e' ▸ hx)
  exact h.imp (he _ (by omega)).mpr (he _ (by omega)).mpr

theorem init_succX (d : ℕ) : initialN (d+1) = insert (d+1) (initialN d) := by
  ext; simp only [in_initial,mem_insert]; omega

theorem twoX_card {n a d : ℕ} (hd : d+1 ≤ a) (hn : d+2 ≤ n) :
    (twoX n a d).card = (n-(d+1)).choose (a-(d+1)) + (n-(d+2)).choose (a-(d+1)) := by
  let S := insert (d+2) (initialN d)
  let R := traceX (initialN n) a (initialN (d+2)) S
  have hnot : d+1 ∉ S := by simp [S,in_initial]
  have hr (A : Finset ℕ) : A ∈ R ↔ A ∈ layer (initialN n) a ∧ initialN d ⊆ A ∧
      d+2 ∈ A ∧ d+1 ∉ A := by
    change A ∈ traceX _ _ _ _ ↔ _
    rw [traceX_mem,← in_layer]
    have hsd : S ⊆ initialN (d+2) := by
      rw [init_succX,init_succX]; exact insert_subset_insert _ (subset_insert _ _)
    constructor
    · rintro ⟨hu,he⟩
      have hsa : S ⊆ A := he ▸ inter_subset_left
      obtain ⟨h₁,h₂⟩ := insert_subset_iff.mp hsa
      exact ⟨hu,h₂,h₁,fun hx => hnot (he ▸ mem_inter.mpr
        ⟨hx,in_initial.mpr (by omega)⟩)⟩
    · rintro ⟨hu,hda,h₂,h₁⟩
      refine ⟨hu,Subset.antisymm ?_ (subset_inter (insert_subset_iff.mpr ⟨h₂,hda⟩) hsd)⟩
      intro x hx
      obtain ⟨hxa,hx⟩ := mem_inter.mp hx
      rw [init_succX,init_succX,mem_insert,mem_insert] at hx
      exact mem_insert.mpr (hx.imp_right fun h => h.resolve_left fun he => h₁ (he ▸ hxa))
  have eq : twoX n a d = coreX n a (d+1) ∪ R := by
    ext A
    rw [twoX_mem,mem_union,core_memX,init_succX,insert_subset_iff,hr]; tauto
  have dis : Disjoint (coreX n a (d+1)) R := by
    apply disjoint_left.mpr
    intro A ha hA
    have hh := (core_memX.mp ha).2
    exact (hr A |>.mp hA).2.2.2 (hh (in_initial.mpr (by omega)))
  have cs : S.card = d+1 := by
    rw [show S = _ from rfl,card_insert_of_notMem (by simp [in_initial]),initial_card]
  have hs : S ⊆ initialN (d+2) := by
    rw [init_succX,init_succX]; exact insert_subset_insert _ (subset_insert _ _)
  have hc : (coreX n a (d+1)).card = (n-(d+1)).choose (a-(d+1)) := by
    by_cases h : a ≤ n
    · exact core_cardX hd h
    rw [Nat.choose_eq_zero_of_lt (by omega : n-(d+1) < a-(d+1)),card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro A ha
    obtain ⟨sa,ca⟩ := in_layer.mp (core_memX.mp ha).1
    have he := card_le_card sa; rw [initial_card,ca] at he; omega
  rw [eq,card_union_of_disjoint dis,hc]
  unfold R
  rw [traceX_card (initial_mono hn) hs (by omega),initial_card,initial_card,cs]

theorem two_balanceX {n a d : ℕ} {A : Finset ℕ} (h : A ∈ twoX n a d) :
    d+1 ≤ countAt A (d+2) := by
  obtain ⟨_,hs,h⟩ := twoX_mem.mp h
  obtain ⟨x,hx,hxa⟩ : ∃ x : ℕ, (x = d+1 ∨ x = d+2) ∧ x ∈ A := by
    rcases h with h|h
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,h⟩
  have sub : insert x (initialN d) ⊆ A ∩ initialN (d+2) :=
    subset_inter (insert_subset_iff.mpr ⟨hxa,hs⟩) (insert_subset_iff.mpr
      ⟨in_initial.mpr (by omega),initial_mono (by omega)⟩)
  have hc := card_le_card sub
  rw [card_insert_of_notMem (by rw [in_initial]; omega),initial_card] at hc
  exact hc

theorem to_core_swap {n a b j s : ℕ} {A : Finset ℕ}
    (hn : a+b ≤ n) (ha : A ∈ layer (initialN n) a) (he : A ∉ coreX n a j)
    (hs : s ≤ a+b) (hi : a+s ≤ 2*countAt A s + b) (hgap : a < s+b) :
    canSwapX n a b (coreX n a j) A := by
  obtain ⟨t,ht,h⟩ := find_balanceX (in_layer.mp ha).2 hs hi
  rw [mem_Icc] at ht
  refine ⟨t,by omega,h,disjoint_left.mpr ?_⟩
  intro B hb hb'
  have sb := (core_memX.mp hb).2
  have eq := (traceX_mem.mp hb').2
  rcases le_total j t with hj|hj
  · apply he
    refine core_memX.mpr ⟨ha,?_⟩
    exact (subset_inter sb (initial_mono hj)).trans
      (show B ∩ initialN t ⊆ A by rw [eq]; exact inter_subset_left)
  · have e : countAt A t = t := by
      unfold countAt
      rw [← eq,inter_eq_right.mpr ((initial_mono hj).trans sb),initial_card]
    omega

theorem to_hit_swap {n a b j : ℕ} {B : Finset ℕ}
    (hn : a+b ≤ n) (hb : B ∈ layer (initialN n) b) (he : B ∉ hitX n b j)
    (hi : ∃ s ≤ b+a, b+s ≤ 2*countAt B s + a ∧ 0 < countAt B s) :
    canSwapX n b a (hitX n b j) B := by
  obtain ⟨s,hs,h,hp⟩ := hi
  obtain ⟨t,ht,h⟩ := find_balanceX (in_layer.mp hb).2 hs h
  rw [mem_Icc] at ht
  refine ⟨t,by omega,h,disjoint_left.mpr ?_⟩
  intro C hc hc'
  have eq := (traceX_mem.mp hc').2
  apply he
  refine hit_memX.mpr ⟨hb,?_⟩
  rcases le_total s j with hj|hj
  · exact not_disjoint_iff_nonempty_inter.mpr
      (card_pos.mp (lt_of_lt_of_le hp (count_monoX B hj)))
  obtain ⟨x,hxc,hx⟩ := not_disjoint_iff.mp (hit_memX.mp hc).2
  have hxt := initial_mono (hj.trans ht.1) hx
  exact not_disjoint_iff.mpr ⟨x,(mem_inter.mp (eq ▸ mem_inter.mpr ⟨hxc,hxt⟩ :
    x ∈ B ∩ initialN t)).1,hx⟩

theorem two_forceX {n a b d : ℕ} {B : Finset ℕ} (hn : a+b ≤ n)
    (hd : d+1 ≤ a) (hn' : d+2 ≤ n) (hb : B ∈ layer (initialN n) b)
    (hx : ∀ A ∈ twoX n a d, ¬Disjoint A B) :
    0 < countAt B d ∨ 2 ≤ countAt B (d+2) := by
  by_cases h : 0 < countAt B d
  · exact Or.inl h
  have dis : Disjoint (initialN d) B := by
    apply Disjoint.symm
    exact not_not.mp (mt not_disjoint_iff_nonempty_inter.mp (mt card_pos.mpr h))
  have every (x : ℕ) (e : x = d+1 ∨ x = d+2) : x ∈ B := by
    by_contra he
    have he' : Disjoint (insert x (initialN d)) B := disjoint_insert_left.mpr ⟨he,dis⟩
    obtain ⟨A,ha,hs,hda⟩ := avoid_extendX hn hb
      (insert_subset_iff.mpr ⟨in_initial.mpr (by omega),initial_mono (by omega)⟩) he'
      (by rw [card_insert_of_notMem (by rw [in_initial]; omega),initial_card]; exact hd)
    obtain ⟨hxa,hda'⟩ := insert_subset_iff.mp hs
    exact hx A (twoX_mem.mpr ⟨ha,hda',Or.imp (fun h : x = d+1 => h ▸ hxa) (fun h : x = d+2 => h ▸ hxa) e⟩) hda
  have hp : ({d+1,d+2} : Finset ℕ) ⊆ B ∩ initialN (d+2) := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_inter,in_initial]
    exact ⟨⟨every _ (.inl rfl),by omega⟩,every _ (.inr rfl),by omega⟩
  have hc := card_le_card hp
  rw [card_pair (by omega)] at hc
  exact Or.inr hc

def boundX (n a b j : ℕ) (F G : Finset (Finset ℕ)) : Prop :=
  F.card + G.card + (n-j).choose b ≤ n.choose b + (n-j).choose (a-j)

theorem reduce_coreX {n a b j : ℕ} {L M : Finset (Finset ℕ)}
    (hn : a+b ≤ n) (hj : j ≤ a) (hl : lexFam n a L) (hm : lexFam n b M)
    (hx : crossX L M) (hc : (n-j).choose (a-j) ≤ L.card)
    (h : ∀ A ∈ L, ∃ s ≤ a+b, a+s ≤ 2*countAt A s+b ∧ a < s+b) :
    boundX n a b j L M := by
  have ec := core_cardX hj (by omega : a ≤ n)
  have hs := lex_subsetX (core_lexX n a j) hl (ec.trans_le hc)
  have hw : ∀ A ∈ L, A ∉ coreX n a j → canSwapX n a b (coreX n a j) A := by
    intro A ha he
    obtain ⟨s,h₁,h₂,h₃⟩ := h A ha
    exact to_core_swap hn (hl.1 ha) he h₁ h₂ h₃
  obtain ⟨G,hg,hx',hu⟩ := cross_replaceX hn hl.1 hm.1 hx (core_lexX _ _ _) hs hw
  have sub : G ⊆ hitX n b j :=
    fun _ h => hit_of_coreX hn hj (hg h) (fun _ he => hx' _ he _ h)
  have := card_le_card sub
  have := hit_cardX b (show j ≤ n by omega)
  unfold boundX
  omega

theorem reduce_hitX {n a b j : ℕ} {L M : Finset (Finset ℕ)}
    (hn : a+b ≤ n) (hj : j ≤ a) (hb : b ≥ 1)
    (hl : lexFam n a L) (hm : lexFam n b M) (hx : crossX L M)
    (hc : L.card ≤ (n-j).choose (a-j))
    (h : ∀ B ∈ M, ∃ s ≤ b+a, b+s ≤ 2*countAt B s+a ∧ 0 < countAt B s) :
    boundX n a b j L M := by
  have ec := core_cardX hj (by omega : a ≤ n)
  have eh := hit_cardX b (show j ≤ n by omega)
  by_cases hu : M.card ≤ (hitX n b j).card
  · unfold boundX; omega
  have hs := lex_subsetX (hit_lexX n b j) hm (le_of_not_ge hu)
  have hw : ∀ B ∈ M, B ∉ hitX n b j → canSwapX n b a (hitX n b j) B :=
    fun _ hB he => to_hit_swap hn (hm.1 hB) he (h _ hB)
  obtain ⟨F,hf,hx',hv⟩ := cross_replaceX (by omega : b+a ≤ n)
    hm.1 hl.1 (cross_flipX hx) (hit_lexX _ _ _) hs hw
  have sub : F ⊆ coreX n a j := fun _ ha => core_of_hitX hn (by omega) hb (hf ha)
    (fun _ he hd => hx' _ he _ ha hd.symm)
  have := card_le_card sub
  unfold boundX; omega

def upperX (n a b : ℕ) :=
  (n+b-1-a).choose (b-1) + (n+b-2-a).choose (b-1)

def lowerX (n a b : ℕ) :=
  (n-a+b-3).choose (b-3) + (n-a+b-4).choose (b-3)

theorem point_oneX {n a b j : ℕ} {F G : Finset (Finset ℕ)}
    (hn : a+b ≤ n) (hj : j ≤ a) (hf : uniformFam n a F) (hg : uniformFam n b G)
    (hx : crossX F G) (hab : a < b) (hc : (n-j).choose (a-j) ≤ F.card) :
    boundX n a b j F G := by
  obtain ⟨L,M,hl,hm,hcl,hcm,hx'⟩ := cross_lexX hf hg hx
  unfold boundX; rw [← hcl,← hcm]
  refine reduce_coreX hn hj hl hm hx' (by omega) ?_
  exact fun _ _ => ⟨0,by omega,by omega,by omega⟩

theorem upper_twoX {n a b : ℕ} (hn : a+b ≤ n) (hab : b ≤ a) (hb : 1 ≤ b) :
    (twoX n a (a-b)).card = upperX n a b := by
  rw [twoX_card (by omega) (by omega),upperX]
  congr 2 <;> omega

theorem lower_twoX {n a b : ℕ} (hn : a+b ≤ n) (hab : b ≤ a) (hb : 3 ≤ b) :
    (twoX n a (a-b+2)).card = lowerX n a b := by
  rw [twoX_card (by omega) (by omega),lowerX]
  congr 2 <;> omega

theorem point_twoX {n a b j : ℕ} {F G : Finset (Finset ℕ)}
    (hn : a+b ≤ n) (hj : j ≤ a) (hf : uniformFam n a F) (hg : uniformFam n b G)
    (hx : crossX F G) (hab : b ≤ a) (hb : 1 ≤ b)
    (hc : (n-j).choose (a-j) ≤ F.card) (hu : F.card ≤ upperX n a b) :
    boundX n a b j F G := by
  obtain ⟨L,M,hl,hm,hcl,hcm,hx'⟩ := cross_lexX hf hg hx
  unfold boundX; rw [← hcl,← hcm]
  have hi := lex_subsetX hl (twoX_lex n a (a-b))
    (by rw [upper_twoX hn hab hb,hcl]; exact hu)
  refine reduce_coreX hn hj hl hm hx' (by omega) ?_
  intro A ha
  have := two_balanceX (hi ha)
  exact ⟨a-b+2,by omega,by omega,by omega⟩

theorem point_threeX {n a b j : ℕ} {F G : Finset (Finset ℕ)}
    (hn : a+b ≤ n) (hj : j ≤ a) (hf : uniformFam n a F) (hg : uniformFam n b G)
    (hx : crossX F G) (hab : b ≤ a) (hb : 3 ≤ b)
    (hc : F.card ≤ (n-j).choose (a-j)) (hu : lowerX n a b ≤ F.card) :
    boundX n a b j F G := by
  obtain ⟨L,M,hl,hm,hcl,hcm,hx'⟩ := cross_lexX hf hg hx
  unfold boundX; rw [← hcl,← hcm]
  have hi := lex_subsetX (twoX_lex n a (a-b+2)) hl
    (by rw [lower_twoX hn hab hb,hcl]; exact hu)
  refine reduce_hitX hn hj (by omega) hl hm hx' (by omega) ?_
  intro B hB
  rcases two_forceX (d := a-b+2) hn (by omega) (by omega) (hm.1 hB)
      (fun _ h => hx' _ (hi h) B hB) with h|h
  · exact ⟨a-b+2,by omega,by omega,h⟩
  · exact ⟨a-b+2+2,by omega,by omega,by omega⟩

theorem extremal_crossX (n a b j : ℕ) :
    crossX (coreX n a j) (hitX n b j) := by
  intro A ha B hb hd
  exact (hit_memX.mp hb).2 (hd.symm.mono_right (core_memX.mp ha).2)

theorem extremal_sizeX {n a b j : ℕ} (hn : a+b ≤ n) (hj : j ≤ a) :
    (coreX n a j).card + (hitX n b j).card + (n-j).choose b =
      n.choose b + (n-j).choose (a-j) := by
  rw [core_cardX hj (by omega),add_assoc,hit_cardX b (by omega),add_comm]

def binX (n k : ℤ) : ℕ := if 0 ≤ k ∧ k ≤ n then n.toNat.choose k.toNat else 0

theorem binX_total {u v : ℕ} : binX u v = u.choose v := by
  by_cases h : v ≤ u
  · simp [binX,h]
  · simp [binX,h,Nat.choose_eq_zero_of_lt (not_le.mp h)]

def claim_5 : Prop :=
  ∀ n a b : ℕ, a+b ≤ n → ∀ F G, uniformFam n a F → uniformFam n b G → crossX F G →
    ∀ j : ℕ, 1 ≤ j →
    let u := binX (n-j : ℤ) (a-j : ℤ)
    ((a < b ∧ u ≤ F.card) ∨
      (b ≤ a ∧ u ≤ F.card ∧ F.card ≤ binX (n+b-1-a : ℤ) (b-1 : ℤ)
        + binX (n+b-2-a : ℤ) (b-1 : ℤ)) ∨
      (b ≤ a ∧ binX (n-a+b-3 : ℤ) (b-3 : ℤ)
        + binX (n-a+b-4 : ℤ) (b-3 : ℤ) ≤ F.card ∧ F.card ≤ u)) →
    F.card + G.card + binX (n-j : ℤ) b ≤ n.choose b + u

theorem refute_claim_5 : ¬claim_5 := by
  intro h
  have he := h 5 2 2 (by decide) ∅ (layer (initialN 5) 2)
    (empty_subset _) (Subset.refl _) (by simp [crossX]) 2 (by decide)
    (Or.inr (Or.inr ⟨le_rfl,by decide,by decide⟩))
  rw [card_empty,layer,card_powersetCard,initial_card] at he
  revert he; decide

def indexRangeX : Prop :=
  ∀ n a b : ℕ, a+b ≤ n → ∀ F G, uniformFam n a F → uniformFam n b G → crossX F G →
    ∀ j : ℕ, 1 ≤ j → j ≤ a →
    ((a < b ∧ (n-j).choose (a-j) ≤ F.card) ∨
      (b ≤ a ∧ 1 ≤ b ∧ (n-j).choose (a-j) ≤ F.card ∧ F.card ≤ upperX n a b) ∨
      (b ≤ a ∧ 3 ≤ b ∧ lowerX n a b ≤ F.card ∧ F.card ≤ (n-j).choose (a-j))) →
    boundX n a b j F G

theorem index_range_proofX : indexRangeX := by
  intro n a b hn F G hf hg hx j _ hj h
  rcases h with ⟨h,c⟩|⟨h,hb,c,v⟩|⟨h,hb,v,c⟩
  · exact point_oneX hn hj hf hg hx h c
  · exact point_twoX hn hj hf hg hx h hb c v
  · exact point_threeX hn hj hf hg hx h hb c v

noncomputable def rcX (x : ℝ) (r : ℕ) : ℝ := Ring.choose x r

theorem rcX_nat (m r : ℕ) : rcX m r = m.choose r := Ring.choose_natCast _ _

theorem rcX_step (x : ℝ) (n : ℕ) :
    rcX x (n+1) * (n+1 : ℝ) = rcX x n * (x-n) := by
  have h := Ring.choose_smul_choose x (Nat.le_succ n)
  rw [Nat.choose_succ_self_right,Nat.succ_eq_add_one,Nat.add_sub_cancel_left,Ring.choose_one_right,nsmul_eq_mul,
    mul_comm] at h
  push_cast at h
  exact h

theorem rcX_half : rcX (7/2) 2 = 35/8 ∧ rcX (7/2) 3 = 35/16 := by
  have a := rcX_step (7/2) 1
  have b := rcX_step (7/2) 2
  rw [show rcX (7/2) 1 = 7/2 from Ring.choose_one_right _] at a
  norm_num at a b
  constructor <;> linarith

def realSumX (n a b : ℕ) (α : ℝ) (F G : Finset (Finset ℕ)) : Prop :=
  (F.card : ℝ) + G.card ≤ (n.choose b : ℝ) + rcX (n-α) (n-a) - rcX (n-α) b

def claim_6 : Prop :=
  ∀ n a b : ℕ, a+b < n → a ≤ b → ∀ F G, uniformFam n a F → uniformFam n b G →
    crossX F G → ∀ α : ℝ, 1 ≤ α →
    rcX (n-α) (n-a) ≤ (F.card : ℝ) → F.card ≤ (n-1).choose (n-a) → realSumX n a b α F G

def claim_7 : Prop :=
  ∀ n a b : ℕ, a+b < n → b < a → ∀ F G, uniformFam n a F → uniformFam n b G →
    crossX F G → ∀ α : ℝ, (a : ℝ)-b+1 ≤ α →
    rcX (n-α) (n-a) ≤ (F.card : ℝ) → F.card ≤ (n-a+b-1).choose (n-a) → realSumX n a b α F G

theorem refute_claim_6 : ¬claim_6 := by
  intro h
  have ec : (coreX 5 2 1).card = 4 :=
    (core_cardX (by decide) (by decide)).trans (by decide)
  have eh := hit_cardX 2 (show 1 ≤ 5 by decide)
  norm_num [Nat.choose] at eh
  have ex := h 5 2 2 (by decide) le_rfl _ _ (core_lexX 5 2 1).1 (hit_lexX 5 2 1).1
    (extremal_crossX _ _ _ _) (3/2) (by norm_num)
    (by norm_num [ec,show (5:ℝ)-3/2=7/2 by norm_num,rcX_half.2])
    (by rw [ec]; decide)
  unfold realSumX at ex
  rw [ec,show (hitX 5 2 1).card = 4 by omega] at ex
  norm_num [Nat.choose,show (5:ℝ)-3/2=7/2 by norm_num,rcX_half.1,rcX_half.2] at ex

theorem refute_claim_7 : ¬claim_7 := by
  intro h
  have ec : (coreX 6 3 2).card = 4 :=
    (core_cardX (by decide) (by decide)).trans (by decide)
  have eh := hit_cardX 2 (show 2 ≤ 6 by decide)
  norm_num [Nat.choose] at eh
  have ex := h 6 3 2 (by decide) (by decide) _ _ (core_lexX 6 3 2).1 (hit_lexX 6 2 2).1
    (extremal_crossX _ _ _ _) (5/2) (by norm_num)
    (by norm_num [ec,show (6:ℝ)-5/2=7/2 by norm_num,rcX_half.2])
    (by rw [ec]; decide)
  unfold realSumX at ex
  rw [ec,show (hitX 6 2 2).card = 9 by omega] at ex
  norm_num [Nat.choose,show (6:ℝ)-5/2=7/2 by norm_num,rcX_half.1,rcX_half.2] at ex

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

theorem rcX_slope {b : ℕ} {x y t : ℝ}
    (hb : (b:ℝ) ≤ x+1) (he : x ≤ y) (ht : y ≤ t) :
    b * (y-x) * rcX x b ≤ t * (rcX y b - rcX x b) := by
  induction b with
  | zero => simp [rcX_zero]
  | succ b ih =>
    push_cast at hb ⊢
    have hbase := ih (by linarith)
    have hp := rcX_nonneg (k := b) (x := x) (by linarith)
    have hd := mul_nonneg (sub_nonneg.mpr he) hp
    have hmul := mul_le_mul_of_nonneg_right hbase (show 0 ≤ y-b by linarith)
    have hh := mul_nonneg hd (show 0 ≤ (b:ℝ)*(y-x) + (t-x) + b by
      exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr he))
        (sub_nonneg.mpr (he.trans ht))) (Nat.cast_nonneg _))
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<b+1 by positivity)
    rw [mul_assoc _ (rcX x (b+1)),rcX_step,mul_assoc t,sub_mul,rcX_step,rcX_step]
    linarith

theorem rcX_ratio {x t : ℝ} {b i : ℕ} (hbi : b ≤ i)
    (hi : (i:ℝ) ≤ x+1) (ht : x ≤ t) :
    rcX x i * rcX t b ≤ rcX t i * rcX x b := by
  induction i, hbi using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ i h ih =>
    push_cast at hi
    have hp := rcX_nonneg (k := i) (x := t) (by linarith)
    have hb : (b:ℝ) ≤ i := by exact_mod_cast h
    have hp' := rcX_nonneg (k := b) (x := x) (by linarith)
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < i+1 by positivity)
    rw [mul_right_comm,rcX_step,mul_right_comm (rcX t _),rcX_step]
    linarith [mul_le_mul_of_nonneg_right (ih (by linarith)) (show 0 ≤ x-i by linarith),
      mul_le_mul_of_nonneg_left ht (mul_nonneg hp hp')]

theorem rcX_slope_ratio {x y t : ℝ} {b i : ℕ} (hbi : b ≤ i)
    (hb : 2 ≤ b) (hi : (i:ℝ) ≤ x) (he : x ≤ y) (ht : y ≤ t)
    (hw : (i:ℝ)+b ≤ t+2) :
    (rcX y i - rcX x i) * rcX t b * ((b:ℝ)*(b-1)) ≤
    rcX t i * (rcX y b - rcX x b) * ((b:ℝ)*(b-1)+((i:ℝ)-b)*t) := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  induction i, hbi using Nat.le_induction with
  | base => simp [mul_comm]
  | succ i h ih =>
    push_cast at hi hw ⊢
    have hle : (b:ℝ) ≤ i := by exact_mod_cast h
    have htm : x ≤ t := he.trans ht
    have mt : 0 ≤ t-i := by linarith
    have hi' : (i:ℝ) ≤ x := by linarith
    have hrec := ih hi' (by linarith)
    have hv := rcX_ratio (x:=x) (t:=t) h (by linarith) htm
    have hc := rcX_slope (b:=b) (by linarith) he ht
    have hix := rcX_nonneg (k:=i) (x:=x) (by linarith)
    have hit := rcX_nonneg (k:=i) (x:=t) (by linarith)
    have hbt := rcX_nonneg (k:=b) (x:=t) (by linarith)
    have hd := sub_nonneg.mpr (rcX_mono (k:=b) (by linarith) he)
    have hiD := sub_nonneg.mpr (rcX_mono (k:=i) (by linarith) he)
    have hh : 0 ≤ (b:ℝ)*(b-1) := by exact mul_nonneg (by linarith) (by linarith)
    have h1 := mul_le_mul_of_nonneg_right hrec mt
    have h2 := mul_le_mul_of_nonneg_left ht (mul_nonneg (mul_nonneg hiD hbt) hh)
    have h3 := mul_le_mul_of_nonneg_right hv (mul_nonneg (sub_nonneg.mpr he) hh)
    have h4 := mul_le_mul_of_nonneg_right hc (mul_nonneg hit (show 0 ≤ (b:ℝ)-1 by linarith))
    have h5 := mul_le_mul_of_nonneg_left (show (b:ℝ)-1 ≤ t-i by linarith)
      (mul_nonneg (mul_nonneg hit hd) (show 0 ≤ t by linarith))
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < i+1 by positivity)
    rw [mul_right_comm _ _ ((i:ℝ)+1),mul_right_comm _ (rcX t b),sub_mul,rcX_step,rcX_step,
      mul_right_comm (rcX t (i+1) * _) _ ((i:ℝ)+1),mul_right_comm (rcX t (i+1)),rcX_step]
    linarith only [h1,h2,h3,h4,h5]

theorem rcX_factor {K b : ℕ} (hb : 2 ≤ b) (hK : b ≤ K) :
    rcX ((K+b-2:ℕ):ℝ) b * ((b:ℝ)*(b-1)) =
    rcX ((K+b-2:ℕ):ℝ) K * ((K:ℝ)*(K-1)) := by
  let m := b-2
  have e : b = m+2 := by unfold m;omega
  rw [e]
  have ha : K+(m+2)-2 = K+m := by omega
  rw [ha]
  have sym : rcX ((K+m:ℕ):ℝ) m = rcX ((K+m:ℕ):ℝ) K := by
    rw [rcX_nat,rcX_nat,← Nat.choose_symm (show K ≤ K+m by omega),Nat.add_sub_cancel_left]
  have e1 := rcX_step ((K+m:ℕ):ℝ) (m+1)
  have e2 := rcX_step ((K+m:ℕ):ℝ) m
  rw [sym] at e2
  push_cast at e1 e2 ⊢
  linear_combination ((m:ℝ)+1)*e1 + ((K:ℝ)-1)*e2

theorem rcX_gap {x y : ℝ} {K b : ℕ} (hb : 2 ≤ b) (hK : b ≤ K)
    (hx : (K:ℝ) ≤ x) (he : x ≤ y) (hy : y ≤ (K:ℝ)+b-2) :
    rcX x b - rcX x K ≤ rcX y b - rcX y K := by
  let t : ℝ := ((K+b-2:ℕ):ℝ)
  have htf : t = (K:ℝ)+b-2 := by
    unfold t;rw [Nat.cast_sub (by omega : 2 ≤ K+b)];push_cast;rfl
  have hbk : (b:ℝ) ≤ K := by exact_mod_cast hK
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hr := rcX_slope_ratio (t:=t) hK hb hx he (by linarith) (by linarith)
  have hf : rcX t b * ((b:ℝ)*(b-1)) = rcX t K * ((K:ℝ)*(K-1)) := rcX_factor hb hK
  rw [mul_assoc,hf] at hr
  have hpos : 0 < rcX t K := rcX_pos (by linarith)
  have hcoef : (b:ℝ)*(b-1)+((K:ℝ)-b)*t ≤ (K:ℝ)*(K-1) := by rw [htf];linarith
  have hdp := sub_nonneg.mpr (rcX_mono (k:=b) (by linarith) he)
  have h := hr.trans (mul_le_mul_of_nonneg_left hcoef (mul_nonneg hpos.le hdp))
  have hp : 0 < rcX t K * ((K:ℝ)*(K-1)) :=
    mul_pos hpos (mul_pos (by linarith) (by linarith))
  have hfinal : rcX y K - rcX x K ≤ rcX y b - rcX x b := by
    apply le_of_mul_le_mul_right _ hp
    rw [← mul_assoc (rcX y b - _),mul_comm (rcX y b - _) (rcX t K)]
    exact h
  linarith

theorem rcX_cross {n a b : ℕ} {F G : Finset (Finset ℕ)} {x : ℝ}
    (hn : a+b ≤ n) (hb : 2 ≤ b) (hf : uniformFam n a F) (hg : uniformFam n b G)
    (hx : crossX F G) (hl : ((n-a:ℕ):ℝ) ≤ x) (hi : rcX x (n-a) ≤ F.card)
    (hu : F.card ≤ (n-a+b-2).choose (n-a)) :
    (F.card:ℝ) + G.card ≤ n.choose b + rcX x (n-a) - rcX x b := by
  let K := n-a
  have hk : b ≤ K := by unfold K; omega
  have hK : K ≤ K+b-2 := by omega
  have hp : 1 ≤ F.card := by
    have h : (0:ℝ) < F.card := (rcX_pos (by linarith)).trans_le hi
    exact_mod_cast (show (0:ℝ) < F.card from h)
  obtain ⟨y,hy,hy',ey⟩ := rcX_repr hK hp hu
  have hxy := rcX_cancel (show 0 < K by omega) (by linarith : (K:ℝ) ≤ y+1)
    (hi.trans ey.ge)
  rw [Nat.cast_sub (by omega : 2 ≤ K+b)] at hy'
  push_cast at hy'
  have hgap := rcX_gap hb hk hl hxy hy'
  rw [ey] at hgap
  have hc := shadow_boundX hf hg hx hn
  have hkk : rcX y b ≤ (shadow^[K-b] (dualX n F)).card := by
    refine rcX_kk _ ?_ ?_ ?_
    · rw [Nat.add_sub_of_le hk];exact dualX_size hf
    · rw [← Nat.cast_add,Nat.add_sub_of_le hk];exact hy
    · rw [Nat.add_sub_of_le hk,dualX_card hf,ey]
  have hcn : (rcX y b) + G.card ≤ (n.choose b : ℝ) :=
    (add_le_add_left hkk (G.card:ℝ)).trans (by exact_mod_cast hc)
  change (F.card:ℝ)+G.card ≤ n.choose b + rcX x K - rcX x b
  linarith

theorem relabel_pairX {n a b : ℕ} {F G : Finset (Finset ℕ)} {U : Finset ℕ}
    (hc : U.card = n) (hf : F ⊆ layer U a) (hg : G ⊆ layer U b) (hx : crossX F G) :
    ∃ L M, uniformFam n a L ∧ uniformFam n b M ∧ L.card = F.card ∧ M.card = G.card ∧
      crossX L M := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq U (initialN n) (by rw [hc,initial_card])
  let f (A : Finset ℕ) := A.map σ.toEmbedding
  have inj : Function.Injective f := by
    intro A B h
    exact (map_injective σ.toEmbedding) h
  have Hu {k : ℕ} {H : Finset (Finset ℕ)} (hh : H ⊆ layer U k) :
      uniformFam n k (H.image f) := by
    intro X h
    obtain ⟨A,ha,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂⟩ := in_layer.mp (hh ha)
    exact in_layer.mpr ⟨by rw [← hσ]; exact map_subset_map.mpr h₁,by unfold f;rw [card_map,h₂]⟩
  refine ⟨_,_,Hu hf,Hu hg,card_image_of_injective _ inj,card_image_of_injective _ inj,?_⟩
  intro X h Y g
  obtain ⟨A,ha,rfl⟩ := mem_image.mp h
  obtain ⟨B,hb,rfl⟩ := mem_image.mp g
  obtain ⟨x,h₁,h₂⟩ := not_disjoint_iff.mp (hx A ha B hb)
  exact not_disjoint_iff.mpr ⟨σ x,mem_map.mpr ⟨x,h₁,rfl⟩,mem_map.mpr ⟨x,h₂,rfl⟩⟩

theorem link_eraseX {i k : ℕ} {F : Finset (Finset ℕ)} {U : Finset ℕ}
    (hu : F ⊆ layer U k) : linkX F i ⊆ layer (U.erase i) (k-1) := by
  intro A h
  obtain ⟨hi,ha⟩ := linkX_iff.mp h
  obtain ⟨hs,hc⟩ := in_layer.mp (hu ha)
  rw [card_insert_of_notMem hi] at hc
  exact in_layer.mpr ⟨fun x hx => mem_erase.mpr ⟨by rintro rfl;exact hi hx,
    hs (mem_insert_of_mem hx)⟩,by omega⟩

theorem omit_eraseX {i k : ℕ} {F : Finset (Finset ℕ)} {U : Finset ℕ}
    (hu : F ⊆ layer U k) : omitX F i ⊆ layer (U.erase i) k := by
  intro A h
  obtain ⟨ha,hi⟩ := mem_filter.mp h
  obtain ⟨hs,hc⟩ := in_layer.mp (hu ha)
  exact in_layer.mpr ⟨fun x hx => mem_erase.mpr ⟨by rintro rfl; exact hi hx,hs hx⟩,hc⟩

theorem omit_sumX (F : Finset (Finset ℕ)) (i : ℕ) :
    (omitX F i).card + (haveX F i).card = F.card := by
  rw [add_comm];exact card_filter_add_card_filter_not (fun A : Finset ℕ => i ∈ A)

theorem star_pairX {n k i : ℕ} {F : Finset (Finset ℕ)}
    (hu : uniformFam n k F) (hi : meetsFam F) (h : i ∈ initialN n) :
    ∃ L M, uniformFam (n-1) k L ∧ uniformFam (n-1) (k-1) M ∧
      L.card = (omitX F i).card ∧ L.card + M.card = F.card ∧ crossX L M := by
  have hx : crossX (omitX F i) (linkX F i) := by
    intro A ha B hb hd
    obtain ⟨hA,hAi⟩ := mem_filter.mp ha
    exact hi hA (linkX_iff.mp hb).2 (disjoint_insert_right.mpr ⟨hAi,hd⟩)
  obtain ⟨L,M,hL,hM,cL,cM,hc⟩ := relabel_pairX
    (show ((initialN n).erase i).card = n-1 by rw [card_erase_of_mem h,initial_card])
    (omit_eraseX hu) (link_eraseX hu) hx
  exact ⟨L,M,hL,hM,cL,by rw [cL,cM,linkX_card,omit_sumX],hc⟩

def maxDegX (n : ℕ) (F : Finset (Finset ℕ)) :=
  (initialN n).sup fun i => (haveX F i).card

def diversityX (n : ℕ) (F : Finset (Finset ℕ)) := F.card - maxDegX n F

theorem popularX {n : ℕ} (hn : 0 < n) (F : Finset (Finset ℕ)) :
    ∃ i ∈ initialN n, (omitX F i).card = diversityX n F := by
  obtain ⟨i,hi,h⟩ := exists_mem_eq_sup (s := initialN n) (card_pos.mp (by rwa [initial_card]))
    (fun i => (haveX F i).card)
  refine ⟨i,hi,?_⟩
  unfold diversityX maxDegX
  rw [h]
  have := omit_sumX F i
  omega

theorem diversity_leX {n i : ℕ} (F : Finset (Finset ℕ)) (hi : i ∈ initialN n) :
    diversityX n F ≤ (omitX F i).card := by
  have h : (haveX F i).card ≤ maxDegX n F := le_sup (f:=fun i => (haveX F i).card) hi
  have := omit_sumX F i
  unfold diversityX
  omega

theorem diversity_iffX {n L : ℕ} {F : Finset (Finset ℕ)} (hn : 0 < n) :
    L ≤ diversityX n F ↔ ∀ i ∈ initialN n, L ≤ (omitX F i).card := by
  refine ⟨fun h _ hi => h.trans (diversity_leX F hi),fun h => ?_⟩
  obtain ⟨i,hi,e⟩ := popularX hn F
  exact (h _ hi).trans_eq e

def onlyX (F : Finset (Finset ℕ)) (i j : ℕ) := haveX (omitX F j) i

theorem only_memX {F : Finset (Finset ℕ)} {i j : ℕ} {A : Finset ℕ} :
    A ∈ onlyX F i j ↔ (A ∈ F ∧ j ∉ A) ∧ i ∈ A := by simp only [onlyX,haveX,omitX,mem_filter]

theorem only_smallX {n k i j : ℕ} {F : Finset (Finset ℕ)}
    (hn : 2*k ≤ n) (hk : 2 ≤ k) (hu : uniformFam n k F) (hi : meetsFam F)
    (hi' : i ∈ initialN n) (hj : j ∈ initialN n) (hne : i ≠ j) :
    (onlyX F i j).card ≤ (n-3).choose (k-2) ∨
    (onlyX F j i).card ≤ (n-3).choose (k-2) := by
  let U := ((initialN n).erase j).erase i
  have uc : U.card = n-2 := by
    unfold U
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne,hi'⟩),card_erase_of_mem hj,initial_card]
    omega
  have hx : crossX (linkX (omitX F j) i) (linkX (omitX F i) j) := by
    intro A ha B hb hd
    obtain ⟨hA,hAj⟩ := mem_filter.mp (linkX_iff.mp ha).2
    obtain ⟨hB,hBi⟩ := mem_filter.mp (linkX_iff.mp hb).2
    apply hi hA hB
    exact disjoint_insert_left.mpr ⟨hBi,disjoint_insert_right.mpr
      ⟨fun h => hAj (mem_insert_of_mem h),hd⟩⟩
  have hL : linkX (omitX F j) i ⊆ layer U (k-1) := link_eraseX (omit_eraseX hu)
  have hM : linkX (omitX F i) j ⊆ layer U (k-1) := by
    unfold U; rw [erase_right_comm]; exact link_eraseX (omit_eraseX hu)
  obtain ⟨L,M,u,v,hc,hd,h⟩ := relabel_pairX uc hL hM hx
  have he := crosses_starX (by omega : k-1+(k-1) ≤ n-2) (by omega) (by omega) u v h
  rw [hc,hd,linkX_card,linkX_card] at he
  exact he

theorem pick_avoidsX {x i j : ℕ} {A : Finset ℕ} (F : Finset (Finset ℕ))
    (h : x ≠ j) (hx : x ∉ A) : x ∉ pickMove i j F A := by
  unfold pickMove
  split
  · exact hx
  rw [move_formula]
  split
  · simp [h,hx]
  exact hx

theorem omit_moveX {x i j : ℕ} (F : Finset (Finset ℕ)) (h : x ≠ j) :
    (omitX F x).card ≤ (omitX (moveF i j F) x).card := by
  refine card_le_card_of_injOn (pickMove i j F) ?_ (fun _ ha _ hb =>
    pick_inj i j F (mem_filter.mp ha).1 (mem_filter.mp hb).1)
  intro A ha
  obtain ⟨hA,hx⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨by rw [move_image]; exact mem_image_of_mem _ hA,pick_avoidsX F h hx⟩

theorem omit_one_moveX {i j : ℕ} (F : Finset (Finset ℕ)) (hj : 1 ≤ j) (h : j < i) :
    (omitX (moveF i j F) 1).card ≤ (omitX F 1).card := by
  suffices (haveX F 1).card ≤ (haveX (moveF i j F) 1).card by
    have h₁ := omit_sumX F 1
    have h₂ := omit_sumX (moveF i j F) 1
    rw [moveF_card] at h₂
    omega
  refine card_le_card_of_injOn (pickMove i j F) ?_ (fun _ ha _ hb =>
    pick_inj i j F (mem_filter.mp ha).1 (mem_filter.mp hb).1)
  intro A ha
  obtain ⟨hA,hx⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨by rw [move_image]; exact mem_image_of_mem _ hA,?_⟩
  unfold pickMove
  split
  · exact hx
  rw [move_formula]
  split
  · exact mem_insert_of_mem (mem_erase.mpr ⟨by omega,hx⟩)
  exact hx

theorem shift_divX {n k i j : ℕ} {F : Finset (Finset ℕ)}
    (hn : 2*k ≤ n) (hk : 2 ≤ k) (hu : uniformFam n k F) (hi : meetsFam F)
    (hi' : i ∈ initialN n) (hj : j ∈ initialN n) :
    diversityX n F ≤ diversityX n (moveF i j F) + (n-3).choose (k-2) := by
  by_cases h : i = j
  · subst j
    have e : moveF i i F = F := by
      ext A
      simp [in_move,move_formula]
    rw [e]
    omega
  obtain ⟨x,hx,he⟩ := popularX (by omega : 0 < n) (moveF i j F)
  rw [← he]
  by_cases hxj : x = j
  · subst x
    have he₁ : omitX (omitX F j) i ⊆ omitX (moveF i j F) j := by
      intro A ha
      obtain ⟨hA,hai⟩ := mem_filter.mp ha
      obtain ⟨hb,haj⟩ := mem_filter.mp hA
      exact mem_filter.mpr ⟨keep_move hb (fun e => hai e.1),haj⟩
    have e : omitX (omitX F i) j = omitX (omitX F j) i := by
      ext; simp only [omitX,mem_filter];tauto
    have hc := card_le_card he₁
    rcases only_smallX hn hk hu hi hi' hj h with hm|hm
    · have h₁ := omit_sumX (omitX F j) i
      have := diversity_leX F hj
      unfold onlyX at hm
      omega
    · have h₁ := omit_sumX (omitX F i) j
      rw [e] at h₁
      have := diversity_leX F hi'
      unfold onlyX at hm
      omega
  exact (diversity_leX F hx).trans ((omit_moveX (i:=i) F hxj).trans (Nat.le_add_right _ _))

theorem full_move_divX {n k i j : ℕ} {F : Finset (Finset ℕ)}
    (hk : 2 ≤ k) (hu : uniformFam n k F) (hi : meetsFam F)
    (hi' : i ∈ initialN n) (hj : j ∈ initialN n) :
    diversityX n F ≤ diversityX n (moveF i j F) + (n-3).choose (k-2) := by
  by_cases hn : 2*k ≤ n
  · exact shift_divX hn hk hu hi hi' hj
  by_cases hij : i = j
  · subst j
    have eq : moveF i i F = F := by ext;simp [in_move,move_formula]
    rw [eq];omega
  have hn' := in_initial.mp hi'
  have hn'' := in_initial.mp hj
  obtain ⟨x,hx,he⟩ := popularX (by omega : 0 < n) (moveF i j F)
  rw [← he]
  by_cases hxj : x = j
  swap
  · exact (diversity_leX F hx).trans ((omit_moveX (i:=i) F hxj).trans (Nat.le_add_right _ _))
  subst x
  let G := moveF i j F
  let T := (n-3).choose (k-2)
  have ub : (onlyX G j i).card ≤ (n-2).choose (k-1) := by
    have hh := card_le_card (link_eraseX (i:=j) (omit_eraseX (i:=i) (moveF_uniform (i:=i) hj hu)))
    rw [linkX_card,layer,card_powersetCard,card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hij,hj⟩),
      card_erase_of_mem hi',initial_card] at hh
    exact hh
  have half : (n-2).choose (k-1) ≤ T+T := by
    by_cases h : 3 ≤ n
    · have e := Nat.add_one_mul_choose_eq (n-3) (k-2)
      rw [show n-3+1=n-2 by omega,show k-2+1=k-1 by omega] at e
      apply le_of_mul_le_mul_right _ (by omega : 0 < k-1)
      rw [← e]
      unfold T
      nlinarith [Nat.mul_le_mul_right ((n-3).choose (k-2)) (show n-2 ≤ 2*(k-1) by omega)]
    rw [Nat.choose_eq_zero_of_lt (by omega : n-2 < k-1)]; omega
  have sub : haveX (haveX G j) i ⊆ haveX (haveX F j) i := by
    intro A ha
    obtain ⟨hA,hai⟩ := mem_filter.mp ha
    obtain ⟨hg,haj⟩ := mem_filter.mp hA
    have haf : A ∈ F := by
      by_contra h
      exact (moved_new hg h).2.1 hai
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨haf,haj⟩,hai⟩
  have eq (H : Finset (Finset ℕ)) : omitX (haveX H j) i = onlyX H j i := by
    ext; simp only [only_memX,omitX,haveX,mem_filter];tauto
  have sp (H : Finset (Finset ℕ)) := omit_sumX (haveX H j) i
  have spF := sp F
  have spG := sp G
  rw [eq] at spF spG
  have s := card_le_card sub
  have coF := omit_sumX F j
  have coG := omit_sumX G j
  have ce : G.card = F.card := moveF_card i j F
  have h₁ := diversity_leX F hj
  change diversityX n F ≤ (omitX G j).card + T
  by_cases low : (onlyX F j i).card ≤ T
  · have sub' : omitX (omitX F i) j ⊆ omitX G j := by
      intro A ha
      obtain ⟨hA,haj⟩ := mem_filter.mp ha
      obtain ⟨hb,hai⟩ := mem_filter.mp hA
      exact mem_filter.mpr ⟨keep_move hb (fun e => hai e.1),haj⟩
    have h₀ := card_le_card sub'
    have h₂ := diversity_leX F hi'
    have h₃ := omit_sumX (omitX F i) j
    unfold onlyX at low
    omega
  omega

theorem point_three_smallX {n a b j : ℕ} {F G : Finset (Finset ℕ)}
    (hn : a+b ≤ n) (hj : j ≤ a) (hf : uniformFam n a F) (hg : uniformFam n b G)
    (hx : crossX F G) (hb : 1 ≤ b) (hb' : b ≤ 2)
    (hc : F.card ≤ (n-j).choose (a-j)) (hu : 0 < F.card) :
    boundX n a b j F G := by
  obtain ⟨L,M,hl,hm,hcl,hcm,hx'⟩ := cross_lexX hf hg hx
  unfold boundX; rw [← hcl,← hcm]
  have hi := lex_subsetX (core_lexX n a a) hl
    (by rw [core_cardX le_rfl (by omega),Nat.sub_self,Nat.choose_zero_right,hcl]; exact hu)
  refine reduce_hitX hn hj hb hl hm hx' (by omega) ?_
  intro B hB
  have hA : initialN a ∈ coreX n a a := core_memX.mpr
    ⟨in_layer.mpr ⟨initial_mono (by omega),initial_card _⟩,Subset.refl _⟩
  have hc' : 0 < countAt B a := card_pos.mpr
    (not_disjoint_iff_nonempty_inter.mp (cross_flipX hx' _ hB _ (hi hA)))
  exact ⟨a,by omega,by omega,hc'⟩

theorem shift_div_allX {n k i j : ℕ} {F : Finset (Finset ℕ)}
    (hu : uniformFam n k F) (hi : meetsFam F)
    (hi' : i ∈ initialN n) (hj : j ∈ initialN n) :
    diversityX n F ≤ diversityX n (moveF i j F) + binX (n-3 : ℤ) (k-2 : ℤ) := by
  by_cases h : F.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp [diversityX]
  obtain ⟨A,ha⟩ := h
  obtain ⟨sa,ca⟩ := in_layer.mp (hu ha)
  have hkn := card_le_card sa
  rw [ca,initial_card] at hkn
  have hn := in_initial.mp hi'
  by_cases ek : 2 ≤ k ∧ 3 ≤ n
  · have e : binX (n-3 : ℤ) (k-2 : ℤ) = (n-3).choose (k-2) := by
      rw [← binX_total, Nat.cast_sub ek.2, Nat.cast_sub ek.1]; norm_num
    rw [e]
    exact full_move_divX ek.1 hu hi hi' hj
  have hc : ∃ x ∈ initialN n, ∀ B ∈ F, x ∈ B := by
    obtain ⟨x,hx,_⟩ := not_disjoint_iff.mp (hi ha ha)
    refine ⟨x,sa hx,fun B hb => ?_⟩
    by_cases he : k = n
    · obtain ⟨sb,cb⟩ := in_layer.mp (hu hb)
      rw [eq_of_subset_of_card_le sb (by rw [initial_card,cb,he])]
      exact sa hx
    have h₁ : A = {x} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
      (by rw [ca,card_singleton]; omega) |>.symm
    have h' := hi ha hb
    rwa [h₁,disjoint_singleton_left,not_not] at h'
  obtain ⟨x,hx,he⟩ := hc
  have h0 : omitX F x = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun B hb => (mem_filter.mp hb).2 (he B (mem_filter.mp hb).1))
  have := diversity_leX F hx
  rw [h0,card_empty] at this
  omega

def claim_8 : Prop :=
  ∀ n k : ℕ, ∀ F, uniformFam n k F → meetsFam F → ∀ i ∈ initialN n, ∀ j ∈ initialN n,
    (haveX F j).card ≤ (haveX F i).card →
    (diversityX n F : ℤ) - diversityX n (moveF j i F) ≤ (binX (n-3 : ℤ) (k-2 : ℤ) : ℤ)

theorem prove_claim_8 : claim_8 := by
  intro n k F hu hi i h₁ j h₂ _
  have := shift_div_allX hu hi h₂ h₁
  omega

theorem choose_upX {a b n : ℕ} (h : a ≤ b) (hb : b ≤ n/2) :
    n.choose a ≤ n.choose b := by
  induction b,h using Nat.le_induction with
  | base => exact le_rfl
  | succ b h ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem peak_twoX {n k l : ℕ} {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (hn : 2*k < n) (hu : uniformFam n k F) (hc : ¬hasCenter n F)
    (hl : finalX F A) (hp : lastPeakX A l) : 2 ≤ l := by
  have ho := last_not_oneX hu hl hc (by omega)
  obtain ⟨h₁,h₂,_⟩ := hp
  by_contra! h
  have e : l = 1 := by omega
  have e₁ : initialN 1 = {1} := by ext; simp [in_initial]; omega
  have ee : A ∩ initialN 1 = ∅ := by rw [e₁];simp [ho]
  rw [e,show 2*1-1=1 from rfl,countAt,ee,card_empty] at h₂
  omega

theorem switch_weightX {n k l : ℕ} {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (hn : 2*k < n) (hu : uniformFam n k F) (hc : ¬hasCenter n F)
    (hl : finalX F A) (hp : lastPeakX A l) :
    (omitX (switchX n k F A l) 1).card < (omitX F 1).card ∧
      diversityX n F ≤ diversityX n (switchX n k F A l) + (n-4).choose (k-2) := by
  let T := initialN (2*l)
  let X := traceX (initialN n) k T (A ∩ T)
  let G := switchX n k F A l
  have ho := last_not_oneX hu hl hc (by omega)
  have h₂ := peak_twoX hn hu hc hl hp
  have hA := in_layer.mp (hu hl.1)
  have hpc : (A ∩ T).card = l := peak_countX hp
  have hkl : l ≤ k := hpc.symm.trans_le ((card_le_card inter_subset_left).trans_eq hA.2)
  have cx : X.card ≤ (n-4).choose (k-2) := by
    have ht : T ⊆ initialN n := initial_mono (by omega)
    unfold X
    rw [traceX_card ht inter_subset_right (by omega),hpc,initial_card]
    have ht' : T.card = 2*l := initial_card _
    exact (Nat.choose_le_choose _ (by omega : n-T.card ≤ n-4)).trans (choose_upX (by omega) (by omega))
  have sub : omitX G 1 ⊆ omitX F 1 \ X := by
    intro B hb
    obtain ⟨hb,h₁⟩ := mem_filter.mp hb
    rcases mem_union.mp hb with hd|hd
    · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hd).1,h₁⟩,(mem_sdiff.mp hd).2⟩
    · have hh : T \ A ⊆ B := (traceX_mem.mp hd).2.symm.subset.trans inter_subset_left
      exact (h₁ (hh (mem_sdiff.mpr ⟨in_initial.mpr (by omega),ho⟩))).elim
  constructor
  · refine card_lt_card ⟨sub.trans sdiff_subset,fun s => ?_⟩
    have ha := sub (s (mem_filter.mpr ⟨hl.1,ho⟩))
    exact (mem_sdiff.mp ha).2 (traceX_mem.mpr ⟨hA,rfl⟩)
  · obtain ⟨x,hx,h⟩ := popularX (by omega : 0 < n) G
    have hs : omitX F x \ X ⊆ omitX G x := by
      intro B hb
      obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
      obtain ⟨hB,he⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_union_left _ (mem_sdiff.mpr ⟨hB,hb'⟩),he⟩
    have h₁ := card_le_card hs
    have h₂' := card_sdiff_add_card_inter (omitX F x) X
    have h₃ : (omitX F x ∩ X).card ≤ X.card := card_le_card inter_subset_right
    have h₄ := diversity_leX F hx
    change diversityX n F ≤ diversityX n G + _
    omega

theorem div_lowerX {n k : ℕ} (hk : 3 ≤ k) (hn : 2*k < n) :
    0 < (n-4).choose (k-3) ∧
    (n-4).choose (k-3) ≤ (n-4).choose (k-2) ∧
    (n-4).choose (k-2) ≤ (n-3).choose (k-2) :=
  ⟨Nat.choose_pos (by omega),choose_upX (by omega) (by omega),
    Nat.choose_le_choose _ (by omega)⟩

theorem cap_diversityX {n k : ℕ} {F : Finset (Finset ℕ)} (hk : 3 ≤ k) (hn : 2*k < n)
    (hu : uniformFam n k F) (hi : meetsFam F) (hd : (n-4).choose (k-3) ≤ diversityX n F) :
    ∃ G, uniformFam n k G ∧ meetsFam G ∧ F.card ≤ G.card ∧
      (n-4).choose (k-3) ≤ diversityX n G ∧
      diversityX n G ≤ (n-3).choose (k-2)+(n-4).choose (k-2) := by
  classical
  let feasible (G : Finset (Finset ℕ)) := meetsFam G ∧ F.card ≤ G.card ∧
    (n-4).choose (k-3) ≤ diversityX n G
  let S := (layer (initialN n) k).powerset.filter feasible
  have hS (G : Finset (Finset ℕ)) : G ∈ S ↔ uniformFam n k G ∧ feasible G := by
    rw [show S = _ from rfl,mem_filter,mem_powerset]; rfl
  have hf : F ∈ S := (hS _).mpr ⟨hu,hi,le_rfl,hd⟩
  obtain ⟨G,hg,hmin⟩ := exists_min_image S (fun G => (omitX G 1).card) ⟨F,hf⟩
  let S' := S.filter fun H => (omitX H 1).card ≤ (omitX G 1).card
  have hgs : G ∈ S' := mem_filter.mpr ⟨hg,le_rfl⟩
  obtain ⟨H,hh,hweight⟩ := exists_min_image S' shiftWeight ⟨G,hgs⟩
  obtain ⟨hh,h1⟩ := mem_filter.mp hh
  obtain ⟨uH,iH,cH,dH⟩ := (hS H).mp hh
  refine ⟨H,uH,iH,cH,dH,?_⟩
  by_contra! hbig
  obtain ⟨hpos,ht,hT⟩ := div_lowerX hk hn
  have shifted : shiftedF n H := by
    intro i j hj hij hin
    by_contra he
    have i₁ : i ∈ initialN n := in_initial.mpr (by omega)
    have j₁ : j ∈ initialN n := in_initial.mpr (by omega)
    have bound := shift_divX hn.le (by omega) uH iH i₁ j₁
    have mv : moveF i j H ∈ S := (hS _).mpr ⟨moveF_uniform j₁ uH,meet_move iH i j,
      (by rw [moveF_card];exact cH),by omega⟩
    have mv' : moveF i j H ∈ S' := mem_filter.mpr ⟨mv,(omit_one_moveX H hj hij).trans h1⟩
    exact (shift_decrease hij he).not_ge (hweight _ mv')
  have nc : ¬hasCenter n H := by
    rintro ⟨i,hI,e⟩
    have he : omitX H i = ∅ := eq_empty_iff_forall_notMem.mpr fun A ha =>
      (mem_filter.mp ha).2 (e _ (mem_filter.mp ha).1)
    have h := diversity_leX H hI
    rw [he,card_empty] at h
    omega
  have ne : H.Nonempty := by
    by_contra h
    apply nc
    rw [not_nonempty_iff_eq_empty.mp h]
    exact ⟨1,in_initial.mpr (by omega),by simp⟩
  obtain ⟨A,hl⟩ := last_memberX uH ne
  obtain ⟨l,hp,_⟩ := peak_existsX uH shifted iH hl.1
  obtain ⟨uw,iw,_,cw⟩ := switch_lemmaX hn uH iH nc hl hp
  obtain ⟨dw,dw'⟩ := switch_weightX hn uH nc hl hp
  have mem : switchX n k H A l ∈ S := (hS _).mpr ⟨uw,iw,cH.trans cw,by omega⟩
  exact (lt_of_lt_of_le dw h1).not_ge (hmin _ mem)

theorem cap_sizeX {n k : ℕ} {F : Finset (Finset ℕ)} (hk : 3 ≤ k) (hn : 2*k < n)
    (hu : uniformFam n k F) (hi : meetsFam F) (hd : (n-4).choose (k-3) ≤ diversityX n F) :
    F.card + (n-4).choose (k-1) ≤ (n-1).choose (k-1) + (n-4).choose (k-3) := by
  obtain ⟨G,hg,ig,cg,dg,gb⟩ := cap_diversityX hk hn hu hi hd
  obtain ⟨i,hi',he⟩ := popularX (by omega : 0 < n) G
  obtain ⟨L,M,uL,uM,cL,cM,hx⟩ := star_pairX hg ig hi'
  have hU : upperX (n-1) k (k-1) =
      (n-3).choose (k-2)+(n-4).choose (k-2) := by
    unfold upperX; congr 2 <;> omega
  have hb := point_twoX (j:=3) (by omega : k+(k-1) ≤ n-1) hk uL uM hx
    (by omega) (by omega) (by rw [cL,he];exact dg) (by rw [cL,he,hU];exact gb)
  unfold boundX at hb
  rw [cM,show n-1-3=n-4 by omega] at hb
  omega

def claim_9 : Prop :=
  ∀ n k : ℕ, 0 < k → 2*k < n → ∀ F, uniformFam n k F → meetsFam F →
    ∀ u : ℝ, 3 ≤ u → u ≤ k →
    rcX (n-u-1) (n-k-1) ≤ (diversityX n F : ℝ) →
    (F.card : ℝ) ≤ (n-1).choose (k-1) + rcX (n-u-1) (n-k-1) - rcX (n-u-1) (k-1)

theorem prove_claim_9 : claim_9 := by
  intro n k _ hn F hu hi u h₁ h₂ hd
  have hk : 3 ≤ k := by exact_mod_cast (show (3:ℝ) ≤ k by linarith)
  have h₃ : (2:ℝ)*k < n := by exact_mod_cast hn
  have h₄ : (3:ℝ) ≤ k := by exact_mod_cast hk
  have e : ((n-k-1:ℕ):ℝ) = (n:ℝ)-k-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n-k),Nat.cast_sub (by omega : k ≤ n)]
    norm_num
  have hl : ((n-k-1:ℕ):ℝ) ≤ n-u-1 := by linarith
  by_cases h : (n-4).choose (k-3) ≤ diversityX n F
  · have hc := cap_sizeX hk hn hu hi h
    have hcast : (F.card:ℝ)+(n-4).choose (k-1) ≤ (n-1).choose (k-1) +
        ((n-4).choose (k-3) : ℝ) := by exact_mod_cast hc
    have hm : ((n-4:ℕ):ℝ) = (n:ℝ)-4 := by rw [Nat.cast_sub (by omega : 4 ≤ n)];norm_num
    have eb : ((k-1:ℕ):ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)];norm_num
    have hg := rcX_gap (by omega : 2 ≤ k-1) (by omega : k-1 ≤ n-k-1)
      hl (by linarith : (n:ℝ)-u-1 ≤ ((n-4:ℕ):ℝ)) (by linarith)
    rw [rcX_nat,rcX_nat,show (n-4).choose (n-k-1) = (n-4).choose (k-3) by
      rw [← Nat.choose_symm (by omega : k-3 ≤ n-4)]
      congr 1;omega] at hg
    linarith
  obtain ⟨i,hi',he⟩ := popularX (by omega : 0 < n) F
  obtain ⟨L,M,uL,uM,cL,cM,hx⟩ := star_pairX hu hi hi'
  have he' : n-1-k = n-k-1 := by omega
  have cap : L.card ≤ (n-1-k+(k-1)-2).choose (n-1-k) := by
    rw [show n-1-k+(k-1)-2=n-4 by omega,cL,he,
      ← Nat.choose_symm (by omega : n-1-k ≤ n-4),show n-4-(n-1-k)=k-3 by omega]
    omega
  have hsum := rcX_cross (x := n-u-1) (by omega : k+(k-1) ≤ n-1)
    (by omega) uL uM hx (by rw [he'];exact hl) (by rw [he',cL,he];exact hd) cap
  rw [← Nat.cast_add,cM,he'] at hsum
  exact hsum

theorem binX_nonneg {n k : ℤ} (hn : 0 ≤ n) (hk : 0 ≤ k) :
    binX n k = n.toNat.choose k.toNat := by
  rw [← binX_total,Int.toNat_of_nonneg hn,Int.toNat_of_nonneg hk]

theorem nonempty_indicesX {n a b : ℕ} {F G : Finset (Finset ℕ)}
    (hn : a+b ≤ n) (hf : uniformFam n a F) (hg : uniformFam n b G)
    (hx : crossX F G) (hF : F.Nonempty) (hG : G.Nonempty) (j : ℕ) (_hj : 1 ≤ j)
    (h : let u := binX (n-j : ℤ) (a-j : ℤ)
        (a < b ∧ u ≤ F.card) ∨
        (b ≤ a ∧ u ≤ F.card ∧ F.card ≤ binX (n+b-1-a : ℤ) (b-1 : ℤ)
          + binX (n+b-2-a : ℤ) (b-1 : ℤ)) ∨
        (b ≤ a ∧ binX (n-a+b-3 : ℤ) (b-3 : ℤ)
          + binX (n-a+b-4 : ℤ) (b-3 : ℤ) ≤ F.card ∧ F.card ≤ u)) :
    F.card + G.card + binX (n-j : ℤ) b ≤ n.choose b + binX (n-j : ℤ) (a-j : ℤ) := by
  have hab : 1 ≤ a ∧ 1 ≤ b := by
    obtain ⟨A,hA⟩ := hF
    obtain ⟨B,hB⟩ := hG
    obtain ⟨x,ha,hb⟩ := not_disjoint_iff.mp (hx A hA B hB)
    rw [← (in_layer.mp (hf hA)).2,← (in_layer.mp (hg hB)).2]
    exact ⟨card_pos.mpr ⟨_,ha⟩,card_pos.mpr ⟨_,hb⟩⟩
  have hu : binX (n+b-1-a : ℤ) (b-1 : ℤ) + binX (n+b-2-a : ℤ) (b-1 : ℤ) =
      upperX n a b := by
    rw [binX_nonneg (by omega) (by omega),binX_nonneg (by omega) (by omega)]
    unfold upperX
    congr 2 <;> omega
  dsimp only at h
  rw [hu] at h
  have hfc := card_pos.mpr hF
  by_cases hja : j ≤ a
  · have hE : binX (n-j : ℤ) (a-j : ℤ) = (n-j).choose (a-j) := by
      rw [binX_nonneg (by omega) (by omega)];congr 1 <;> omega
    have hB : binX (n-j : ℤ) b = (n-j).choose b := by
      rw [binX_nonneg (by omega) (by omega)];congr 1; omega
    rw [hE] at h
    rw [hB,hE]
    rcases h with ⟨e,h⟩|⟨e,h,h'⟩|⟨e,h,h'⟩
    · exact point_oneX hn hja hf hg hx e h
    · exact point_twoX hn hja hf hg hx e hab.2 h h'
    by_cases h3 : 3 ≤ b
    · have hlow : lowerX n a b =
          binX (n-a+b-3 : ℤ) (b-3 : ℤ) + binX (n-a+b-4 : ℤ) (b-3 : ℤ) := by
        rw [binX_nonneg (by omega) (by omega),binX_nonneg (by omega) (by omega)]
        unfold lowerX
        congr 2 <;> omega
      exact point_threeX hn hja hf hg hx e h3 h' (hlow.trans_le h)
    exact point_three_smallX hn hja hf hg hx hab.2 (by omega) h' hfc
  have h0 : binX (n-j : ℤ) (a-j : ℤ) = 0 := by
    exact ite_eq_right (by omega : ¬(0 ≤ (a-j:ℤ) ∧ (a-j:ℤ) ≤ (n-j:ℤ)))
  rw [h0] at h ⊢
  have hc : (n-a).choose (a-a) ≤ F.card := by simpa using hfc
  have ht : boundX n a b a F G := by
    rcases h with ⟨e,_⟩|⟨e,_,h'⟩|⟨_,_,h'⟩
    · exact point_oneX hn le_rfl hf hg hx e hc
    · exact point_twoX hn le_rfl hf hg hx e hab.2 hc h'
    omega
  have hb : binX (n-j : ℤ) b ≤ (n-a-1).choose b := by
    by_cases hnj : j ≤ n
    · rw [binX_nonneg (by omega) (by omega),Int.toNat_natCast]
      exact Nat.choose_le_choose _ (by omega)
    unfold binX; rw [ite_eq_right (by omega)]; omega
  have hv : (n-a-1).choose b < (n-a).choose b := by
    have f := Nat.choose_succ_succ' (n-a-1) (b-1)
    rw [show n-a-1+1=n-a by omega,show b-1+1=b by omega] at f
    have := Nat.choose_pos (by omega : b-1 ≤ n-a-1)
    omega
  unfold boundX at ht
  rw [Nat.sub_self,Nat.choose_zero_right] at ht
  omega

def witnessX (n k u : ℕ) :=
  (layer (initialN n) k).filter fun A =>
    Icc 2 u ⊆ A ∨ (1 ∈ A ∧ ¬Disjoint A (Icc 2 u))

theorem witness_memX {n k u : ℕ} {A : Finset ℕ} :
    A ∈ witnessX n k u ↔ A ∈ layer (initialN n) k ∧
      (Icc 2 u ⊆ A ∨ (1 ∈ A ∧ ¬Disjoint A (Icc 2 u))) := mem_filter

theorem witness_meetsX {n k u : ℕ} (hu : 2 ≤ u) : meetsFam (witnessX n k u) := by
  intro A ha B hb hd
  have h : 2 ∈ Icc 2 u := mem_Icc.mpr ⟨le_rfl,hu⟩
  rcases (witness_memX.mp ha).2 with hA|hA <;>
    rcases (witness_memX.mp hb).2 with hB|hB
  · exact disjoint_left.mp hd (hA h) (hB h)
  · exact hB.2 (hd.symm.mono_right hA)
  · exact hA.2 (hd.mono_right hB)
  · exact disjoint_left.mp hd hA.1 hB.1

theorem witness_divX {n k u : ℕ}
    (hu : 3 ≤ u) (hk : u ≤ k+1) (hn : k < n) :
    diversityX n (witnessX n k u) = (n-u).choose (k-(u-1)) ∧
      (witnessX n k u).card + (n-u).choose (k-1) =
        (n-1).choose (k-1) + (n-u).choose (k-(u-1)) := by
  let F := witnessX n k u
  let P := Icc 2 u
  let T := initialN u
  have ht : T ⊆ initialN n := initial_mono (by omega)
  have hp : P ⊆ T := by
    intro i hi
    rw [mem_Icc] at hi
    exact in_initial.mpr (by omega)
  have cp : P.card = u-1 := by unfold P; rw [Nat.card_Icc];omega
  have h1 : 1 ∈ T := in_initial.mpr (by omega)
  have hp₂ : 2 ∈ P := mem_Icc.mpr (by omega)
  have hpt : T = insert 1 P := by
    ext; simp only [T,P,in_initial,mem_insert,mem_Icc];omega
  have e : omitX F 1 = traceX (initialN n) k T P := by
    ext A
    rw [omitX,mem_filter,witness_memX,traceX_mem,← in_layer]
    constructor
    · rintro ⟨⟨ha,h⟩,he⟩
      have s := h.resolve_right (fun hh => he hh.1)
      refine ⟨ha,Subset.antisymm ?_ (subset_inter s hp)⟩
      intro x hx
      obtain ⟨hx,hxt⟩ := mem_inter.mp hx
      rw [hpt,mem_insert] at hxt
      exact hxt.resolve_left (fun e => he (e ▸ hx))
    · rintro ⟨ha,he⟩
      refine ⟨⟨ha,Or.inl (he.symm.subset.trans inter_subset_left)⟩,fun hh => ?_⟩
      have h' : 1 ∈ P := he ▸ mem_inter.mpr ⟨hh,h1⟩
      exact (by simp [P] at h')
  have ce : (omitX F 1).card = (n-u).choose (k-(u-1)) := by
    rw [e,traceX_card ht hp (by omega),cp,initial_card,show T.card = u from initial_card _]
  have e' : fullStar n k 1 \ haveX F 1 = traceX (initialN n) k T {1} := by
    ext A
    simp only [mem_sdiff,in_star,haveX,mem_filter,F,witness_memX,traceX_mem,← in_layer]
    constructor
    · rintro ⟨⟨ha,h₁⟩,hh⟩
      have dis : Disjoint A P := by
        by_contra hd; exact hh ⟨⟨ha,.inr ⟨h₁,hd⟩⟩,h₁⟩
      refine ⟨ha,Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_inter.mpr ⟨h₁,h1⟩))⟩
      intro x hx
      obtain ⟨hx,hxt⟩ := mem_inter.mp hx
      rw [hpt,mem_insert] at hxt
      exact mem_singleton.mpr (hxt.resolve_right (disjoint_left.mp dis hx))
    · rintro ⟨ha,he⟩
      have h₁ : 1 ∈ A := (mem_inter.mp (he.symm ▸ mem_singleton_self _ : 1 ∈ A ∩ T)).1
      have dis : Disjoint A P := by
        apply disjoint_left.mpr
        intro x hx hxp
        have := mem_singleton.mp (he ▸ mem_inter.mpr ⟨hx,hp hxp⟩ : x ∈ ({1}:Finset ℕ))
        subst x; simp [P] at hxp
      refine ⟨⟨ha,h₁⟩,fun h => ?_⟩
      exact disjoint_left.mp dis ((h.1.2.resolve_right fun h => h.2 dis) hp₂) hp₂
  have sub : haveX F 1 ⊆ fullStar n k 1 := by
    intro A ha
    obtain ⟨hh,h'⟩ := mem_filter.mp ha
    exact in_star.mpr ⟨(witness_memX.mp hh).1,h'⟩
  have c := card_sdiff_add_card_eq_card sub
  rw [e',traceX_card ht (singleton_subset_iff.mpr h1) (by rw [card_singleton];omega),
    initial_card,initial_card,card_singleton,fullStar_card (by omega) (ht h1)] at c
  have cf := omit_sumX F 1
  refine ⟨le_antisymm ((diversity_leX F (ht h1)).trans_eq ce) ?_,?_⟩
  swap
  · change F.card + _ = _
    omega
  rw [← ce]
  apply (diversity_iffX (by omega : 0 < n)).mpr
  intro i hi
  by_cases e₁ : i = 1
  · rw [e₁]
  let f (A : Finset ℕ) := if i ∈ A then insert 1 (A.erase i) else A
  have map (A : Finset ℕ) (ha : A ∈ omitX F 1) : f A ∈ omitX F i := by
    obtain ⟨hA,hx⟩ := mem_filter.mp ha
    unfold f
    split
    swap
    · exact mem_filter.mpr ⟨hA,by assumption⟩
    rename_i hia
    obtain ⟨hL,hdis⟩ := witness_memX.mp hA
    have hs := hdis.resolve_right (fun h => hx h.1)
    obtain ⟨hu',hc⟩ := in_layer.mp hL
    refine mem_filter.mpr ⟨witness_memX.mpr ⟨in_layer.mpr ?_,Or.inr
      ⟨mem_insert_self _ _,?_⟩⟩,by simp [e₁]⟩
    · refine ⟨insert_subset (ht h1) ((erase_subset _ _).trans hu'),?_⟩
      rw [card_insert_of_notMem (notMem_mono (erase_subset _ _) hx),card_erase_of_mem hia];omega
    · have hx' : ∃ j ∈ P, j ≠ i := by
        by_cases h : 2 = i
        · exact ⟨3,mem_Icc.mpr (by omega),by omega⟩
        exact ⟨2,hp₂,h⟩
      obtain ⟨j,hj,hj'⟩ := hx'
      exact not_disjoint_iff.mpr ⟨j,mem_insert_of_mem (mem_erase.mpr ⟨hj',hs hj⟩),hj⟩
  have inv (A : Finset ℕ) (ha : A ∈ omitX F 1) : moveS 1 i (f A) = A := by
    have hx := (mem_filter.mp ha).2
    unfold f
    split
    · rename_i h
      rw [move_formula,ite_eq_left ⟨mem_insert_self _ _,by simp [e₁]⟩,
        erase_insert (notMem_mono (erase_subset _ _) hx),insert_erase h]
    · exact move_unchanged fun h => hx h.1
  exact card_le_card_of_injOn f (fun A ha => map A ha)
    (fun A ha B hb e => (inv A ha).symm.trans ((congrArg (moveS 1 i) e).trans (inv B hb)))

def claim_10 : Prop :=
  ∀ n k u : ℕ, 2*k < n → 3 ≤ u → u ≤ k →
    ∃ F, uniformFam n k F ∧ meetsFam F ∧
      (n-u-1).choose (n-k-1) ≤ diversityX n F ∧
      F.card + (n-u-1).choose (k-1) = (n-1).choose (k-1) + (n-u-1).choose (n-k-1)

theorem prove_claim_10 : claim_10 := by
  intro n k u hn hu hk
  obtain ⟨e,h⟩ := witness_divX (n:=n) (k:=k) (u:=u+1) (by omega) (by omega) (by omega)
  have sym : (n-u-1).choose (n-k-1) = (n-u-1).choose (k-u) := by
    rw [← Nat.choose_symm (by omega : k-u ≤ n-u-1),show n-u-1-(k-u)=n-k-1 by omega]
  rw [Nat.add_sub_cancel,← Nat.sub_sub] at e h
  rw [sym]
  exact ⟨witnessX n k (u+1),filter_subset _ _,witness_meetsX (by omega),e.ge,h⟩

def claim_11 : Prop :=
  ∀ n k u : ℕ, 2*k < n → 3 ≤ u → u ≤ k →
    let A := witnessX n k u
    uniformFam n k A ∧ meetsFam A ∧ (n-u-1).choose (n-k-1) ≤ diversityX n A ∧
      A.card + (n-u-1).choose (k-1) = (n-1).choose (k-1) + (n-u-1).choose (n-k-1)

theorem refute_claim_11 : ¬claim_11 := by
  intro h
  have e := (h 9 4 4 (by decide) (by decide) le_rfl).2.2.2
  have v := (witness_divX (n:=9) (k:=4) (u:=4) (by decide) (by decide) (by decide)).2
  norm_num [Nat.choose] at e v
  omega

def sixSeed : Finset (Finset ℕ) :=
  {{1,2,6},{2,3,6},{3,4,6},{4,5,6},{1,5,6},{2,4,5},{1,3,5},{1,2,4},{2,3,5},{1,3,4}}

theorem sixSeed_ok : sixSeed.card = 10 ∧ (∀ A ∈ sixSeed, A ⊆ initialN 6 ∧ A.card = 3) ∧
    (∀ A ∈ sixSeed, ∀ B ∈ sixSeed, ¬Disjoint A B) ∧
    (∀ i ∈ initialN 6, (omitX sixSeed i).card = 5) := by
  refine ⟨by decide,by decide,?_,?_⟩
  · decide
  · intro i hi
    obtain ⟨h1,h2⟩ := in_initial.mp hi
    interval_cases i <;> decide

def sixFamily : Finset (Finset ℕ) :=
  (layer (initialN 19) 6).filter fun A =>
    A ∩ initialN 6 ∈ sixSeed ∨ 4 ≤ (A ∩ initialN 6).card

theorem sixFamily_intersects : meetsFam sixFamily := by
  intro A ha B hb hd
  have dis : Disjoint (A ∩ initialN 6) (B ∩ initialN 6) :=
    hd.mono inter_subset_left inter_subset_left
  have hc : (A ∩ initialN 6).card + (B ∩ initialN 6).card ≤ 6 := by
    rw [← card_union_of_disjoint dis,← initial_card 6]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have he := sixSeed_ok.2.1
  rcases (mem_filter.mp ha).2 with hA|hA <;> rcases (mem_filter.mp hb).2 with hB|hB
  · exact sixSeed_ok.2.2.1 _ hA _ hB dis
  · have := (he _ hA).2;omega
  · have := (he _ hB).2;omega
  · omega

theorem trace_sumX {U T : Finset ℕ} {P : Finset (Finset ℕ)} {k : ℕ}
    (ht : T ⊆ U) (hp : ∀ A ∈ P, A ⊆ T ∧ A.card ≤ k) :
    (P.biUnion (traceX U k T)).card =
      ∑ A ∈ P, (U.card-T.card).choose (k-A.card) := by
  rw [card_biUnion]
  · exact sum_congr rfl fun A ha => traceX_card ht (hp A ha).1 (hp A ha).2
  · intro A _ B _ h
    exact disjoint_left.mpr fun _ ha hb =>
      h ((traceX_mem.mp ha).2.symm.trans (traceX_mem.mp hb).2)

theorem sixFamily_outside (i : ℕ) (hi : i ∈ initialN 19) (ho : i ∉ initialN 6) :
    1833 ≤ (omitX sixFamily i).card := by
  let U := (initialN 19).erase i
  have ht : initialN 6 ⊆ U := fun x hx =>
    mem_erase.mpr ⟨by rintro rfl; contradiction,initial_mono (by decide) hx⟩
  have sub : sixSeed.biUnion (traceX U 6 (initialN 6)) ⊆ omitX sixFamily i := by
    intro A h
    obtain ⟨B,hb,ht'⟩ := mem_biUnion.mp h
    obtain ⟨⟨ha,hc⟩,he⟩ := traceX_mem.mp ht'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨in_layer.mpr ⟨ha.trans (erase_subset _ _),hc⟩,
      Or.inl (by rwa [he])⟩,fun h => notMem_erase _ _ (ha h)⟩
  have cu : U.card = 18 := by unfold U;rw [card_erase_of_mem hi,initial_card]
  have h (A : Finset ℕ) (ha : A ∈ sixSeed) : A ⊆ initialN 6 ∧ A.card ≤ 6 :=
    ⟨(sixSeed_ok.2.1 _ ha).1,by rw [(sixSeed_ok.2.1 _ ha).2];decide⟩
  apply le_trans _ (card_le_card sub)
  rw [trace_sumX ht h,cu,initial_card]
  have ht' (A : Finset ℕ) (ha : A ∈ sixSeed) :
      (18-6).choose (6-A.card) = 220 := by rw [(sixSeed_ok.2.1 _ ha).2];decide
  rw [sum_congr rfl ht',sum_const,sixSeed_ok.1]
  decide

theorem sixFamily_inside (i : ℕ) (hi : i ∈ initialN 6) :
    1833 ≤ (omitX sixFamily i).card := by
  let U := (initialN 6).erase i
  let L := omitX sixSeed i
  let M := layer U 4
  let H := layer U 5
  let P := L ∪ M ∪ H
  have cu : U.card = 5 := by unfold U; rw [card_erase_of_mem hi,initial_card]
  have cL : L.card = 5 := sixSeed_ok.2.2.2 _ hi
  have cM : M.card = 5 := by unfold M layer; rw [card_powersetCard,cu];decide
  have cH : H.card = 1 := by unfold H layer; rw [card_powersetCard,cu];decide
  have sl (A : Finset ℕ) (ha : A ∈ L) : A.card = 3 :=
    (sixSeed_ok.2.1 _ (mem_filter.mp ha).1).2
  have sm (A : Finset ℕ) (ha : A ∈ M) : A.card = 4 := (in_layer.mp ha).2
  have sh (A : Finset ℕ) (ha : A ∈ H) : A.card = 5 := (in_layer.mp ha).2
  have dm : Disjoint L M := by
    apply disjoint_left.mpr
    intro A h g; have := sl A h;have := sm A g;omega
  have dh : Disjoint (L ∪ M) H := by
    apply disjoint_left.mpr
    intro A h g; have := sh A g
    rcases mem_union.mp h with h|h
    · have := sl A h;omega
    · have := sm A h;omega
  have hp (A : Finset ℕ) (ha : A ∈ P) : A ⊆ U ∧ (A ∈ sixSeed ∨ 4 ≤ A.card) := by
    rcases mem_union.mp ha with hm|hh
    · rcases mem_union.mp hm with hl|hm
      · obtain ⟨hx,hi'⟩ := mem_filter.mp hl
        exact ⟨fun _ h => mem_erase.mpr ⟨by rintro rfl; contradiction,(sixSeed_ok.2.1 _ hx).1 h⟩,
          Or.inl hx⟩
      exact ⟨(in_layer.mp hm).1,.inr (sm _ hm).ge⟩
    exact ⟨(in_layer.mp hh).1,.inr (by rw [sh _ hh];decide)⟩
  have hs (A : Finset ℕ) (ha : A ∈ P) : A ⊆ initialN 6 ∧ A.card ≤ 6 := by
    have sub := (hp _ ha).1
    exact ⟨sub.trans (erase_subset _ _),(card_le_card sub).trans (by rw [cu];decide)⟩
  have sub : P.biUnion (traceX (initialN 19) 6 (initialN 6)) ⊆ omitX sixFamily i := by
    intro A h
    obtain ⟨B,hb,hh⟩ := mem_biUnion.mp h
    obtain ⟨ha,he⟩ := traceX_mem.mp hh
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨in_layer.mpr ha,by rw [he]; exact (hp B hb).2⟩,?_⟩
    intro hi'
    exact notMem_erase _ _ ((hp _ hb).1 (he ▸ mem_inter.mpr ⟨hi',hi⟩))
  apply le_trans _ (card_le_card sub)
  rw [trace_sumX (initial_mono (by decide)) hs,initial_card,initial_card]
  unfold P
  rw [sum_union dh,sum_union dm,
    sum_congr (s₁:=L) rfl (fun A h => show (19-6).choose (6-A.card) = 286 by rw [sl A h];decide),
    sum_congr (s₁:=M) rfl (fun A h => show (19-6).choose (6-A.card) = 78 by rw [sm A h];decide),
    sum_congr (s₁:=H) rfl (fun A h => show (19-6).choose (6-A.card) = 13 by rw [sh A h];decide),
    sum_const,sum_const,sum_const,cL,cM,cH]
  decide

def claim_12 : Prop :=
  ∀ n k : ℕ, 0 < k → 3*k ≤ n → ∀ F, uniformFam n k F → meetsFam F →
    diversityX n F ≤ binX (n-3 : ℤ) (k-2 : ℤ)

theorem refute_claim_12 : ¬claim_12 := by
  intro h
  have hc := h 19 6 (by decide) (by decide) sixFamily (filter_subset _ _) sixFamily_intersects
  have hd : 1833 ≤ diversityX 19 sixFamily := by
    apply (diversity_iffX (by decide : 0 < 19)).mpr
    intro i hi
    by_cases h : i ∈ initialN 6
    · exact sixFamily_inside i h
    exact sixFamily_outside i hi h
  have he : binX (19-3 : ℤ) (6-2 : ℤ) = 1820 := by decide
  have hbad : 1833 ≤ 1820 := hd.trans (hc.trans_eq he)
  omega

theorem codeX_inclX {n : ℕ} {A B : Finset ℕ} (ha : A ⊆ initialN n)
    (he : codeX n A ⊆ codeX n B) : A ⊆ B := by
  intro x hx
  obtain ⟨i,rfl⟩ := revPt_surj (ha hx)
  exact codeX_mem.mp (he (codeX_mem.mpr hx))

def claim_13 : Prop :=
  ∀ n : ℕ,
    (∀ F : Finset (Finset ℕ), F ⊆ (initialN n).powerset →
      IsAntichain (· ⊆ ·) (F : Set (Finset ℕ)) → F.card ≤ n.choose ((n+1)/2)) ∧
    ∃ F : Finset (Finset ℕ), F ⊆ (initialN n).powerset ∧
      IsAntichain (· ⊆ ·) (F : Set (Finset ℕ)) ∧ F.card = n.choose ((n+1)/2)

theorem prove_claim_13 : claim_13 := by
  intro n
  constructor
  · intro F hs ha
    have hi : IsAntichain (· ⊆ ·) (F.image (codeX n) : Set (Finset (Fin n))) := by
      intro A hA B hB hne sub
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hA
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hB
      exact ha hS hT (fun h => hne (congrArg (codeX n) h))
        (codeX_inclX (mem_powerset.mp (hs hS)) sub)
    have hf : (F.image (codeX n)).card = F.card := by
      apply card_image_of_injOn
      intro A hA B hB he
      exact Subset.antisymm (codeX_inclX (mem_powerset.mp (hs hA)) he.subset)
        (codeX_inclX (mem_powerset.mp (hs hB)) he.symm.subset)
    have h := hi.sperner
    rw [hf,Fintype.card_fin] at h
    rw [show (n+1)/2=n-n/2 by omega,Nat.choose_symm (by omega : n/2 ≤ n)]
    exact h
  refine ⟨layer (initialN n) ((n+1)/2),fun _ h => mem_powerset.mpr (in_layer.mp h).1,?_,?_⟩
  · intro A ha B hb hne sub
    exact hne (eq_of_subset_of_card_le sub (by rw [(in_layer.mp ha).2,(in_layer.mp hb).2]))
  · rw [layer,card_powersetCard,initial_card]

theorem max_div_sumX {n : ℕ} (F : Finset (Finset ℕ)) (_hn : 0 < n) :
    maxDegX n F + diversityX n F = F.card := by
  unfold maxDegX diversityX
  apply Nat.add_sub_of_le
  exact Finset.sup_le fun _ _ => card_le_card (filter_subset _ _)

def degree_boundX (n k : ℕ) (C : ℝ) : Prop :=
  ∀ F, uniformFam n k F → meetsFam F →
    (maxDegX n F : ℝ) + C * diversityX n F ≤ (n-1).choose (k-1)

theorem upper_CX {n k : ℕ} (C : ℝ) (hn : 2*k < n) (hk : 2 ≤ k)
    (h : degree_boundX n k C) :
    C * ((k:ℝ)-1) ≤ n-k-1 := by
  let F := witnessX n k 3
  have hd := h F (filter_subset _ _) (witness_meetsX (by decide))
  obtain ⟨h₁,h₂⟩ := witness_divX (n:=n) (k:=k) (u:=3) le_rfl (by omega) (by omega)
  have eq := max_div_sumX F (by omega : 0 < n)
  change diversityX n F = (n-3).choose (k-2) at h₁
  change F.card + (n-3).choose (k-1) = (n-1).choose (k-1) + (n-3).choose (k-2) at h₂
  have ec : maxDegX n F + (n-3).choose (k-1) = (n-1).choose (k-1) := by omega
  rw [h₁,← ec,Nat.cast_add] at hd
  have d : C * (n-3).choose (k-2) ≤ ((n-3).choose (k-1):ℝ) := by linarith
  have hc := Nat.choose_succ_right_eq (n-3) (k-2)
  rw [show k-2+1=k-1 by omega,show n-3-(k-2)=n-k-1 by omega] at hc
  have hc' := congrArg (Nat.cast : ℕ → ℝ) hc
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_sub (by omega : 1 ≤ n-k),Nat.cast_sub (by omega : k ≤ n),Nat.cast_one] at hc'
  have hp : (0:ℝ) < (n-3).choose (k-2) := by exact_mod_cast Nat.choose_pos (by omega : k-2 ≤ n-3)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_right_comm, mul_comm ((n:ℝ)-k-1) ((n-3).choose (k-2):ℝ),← hc']
  exact mul_le_mul_of_nonneg_right d (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ k)))

def uniform_CX : Prop :=
  IsGreatest {C : ℝ | ∀ n k : ℕ, 0 < k → 2*k < n → degree_boundX n k C} 1

theorem uniform_CX_proof : uniform_CX := by
  constructor
  · intro n k hk hn F hu hi
    rw [one_mul,← Nat.cast_add,max_div_sumX F (by omega : 0 < n)]
    exact_mod_cast prove_claim_1 n k hk hn.le F hu hi
  intro C h
  by_contra! h'
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(C-1))
  have h₁ : 0 < C-1 := by linarith
  rw [div_lt_iff₀ h₁] at hm
  have e := upper_CX C (by omega : 2*(m+2)<2*(m+2)+1) (by omega) (h _ _ (by omega) (by omega))
  push_cast at e
  nlinarith

noncomputable def saturatedX (n k : ℕ) :=
  ((layer (initialN n) k).powerset).filter fun F =>
    meetsFam F ∧ 0 < diversityX n F ∧
      ∀ G, uniformFam n k G → meetsFam G → F ⊆ G → G = F

noncomputable def ratioX (n k : ℕ) (F : Finset (Finset ℕ)) : ℝ :=
  (((n-1).choose (k-1) : ℝ) - maxDegX n F) / diversityX n F

theorem extend_to_satX {n k : ℕ} {F : Finset (Finset ℕ)} (hn : 0 < n)
    (hu : uniformFam n k F) (hi : meetsFam F) (hd : 0 < diversityX n F) :
    ∃ G ∈ saturatedX n k, F ⊆ G := by
  let R := (layer (initialN n) k).powerset.filter fun G => meetsFam G ∧ F ⊆ G
  obtain ⟨G,hG,hs⟩ := exists_max_image R card
    ⟨F,mem_filter.mpr ⟨mem_powerset.mpr hu, hi, Subset.rfl⟩⟩
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hG
  refine ⟨G,mem_filter.mpr ⟨h₁,h₂,?_,?_⟩,h₃⟩
  · exact (diversity_iffX (L:=1) hn).mpr fun i hi' =>
      (hd.trans_le (diversity_leX F hi')).trans_le
        (card_le_card (filter_subset_filter _ h₃))
  · intro H hh hm hs'
    exact (eq_of_subset_of_card_le hs'
      (hs H (mem_filter.mpr ⟨mem_powerset.mpr hh,hm,h₃.trans hs'⟩))).symm

theorem sat_aboveX {n k : ℕ} {F : Finset (Finset ℕ)}
    (hn : 2*k < n) (hk : 0 < k) (hf : F ∈ saturatedX n k) : 1 < ratioX n k F := by
  obtain ⟨hf',hi,hd,_⟩ := mem_filter.mp hf
  obtain ⟨_,hb,he⟩ := prove_previousFact11 n k hk hn.le F (mem_powerset.mp hf') hi
  have hl : F.card < (n-1).choose (k-1) := by
    apply lt_of_le_of_ne hb
    intro h
    obtain ⟨x,hx,rfl⟩ := (he hn).mp h
    have h₁ := diversity_leX (fullStar n k x) hx
    have h₂ : omitX (fullStar n k x) x = ∅ := by ext; simp [omitX,fullStar]
    rw [h₂,card_empty] at h₁
    omega
  unfold ratioX
  rw [lt_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < diversityX n F),one_mul,lt_sub_iff_add_lt,add_comm]
  exact_mod_cast (max_div_sumX F (by omega : 0<n)).trans_lt hl

theorem degree_testX {n k : ℕ} (hn : 2*k < n) (hk : 0 < k) {c : ℝ} (h : 1 ≤ c) :
    degree_boundX n k c ↔ ∀ F ∈ saturatedX n k, c ≤ ratioX n k F := by
  constructor
  · intro he F hf
    obtain ⟨h₁,h₂,h₃,_⟩ := mem_filter.mp hf
    rw [ratioX,le_div_iff₀ (by exact_mod_cast h₃ : (0:ℝ) < diversityX n F),
      le_sub_iff_add_le,add_comm]
    exact he F (mem_powerset.mp h₁) h₂
  intro he F hu hi
  by_cases hd : 0 < diversityX n F
  · obtain ⟨G,hG,hs⟩ := extend_to_satX (by omega) hu hi hd
    have hm : maxDegX n F ≤ maxDegX n G := by
      apply Finset.sup_le
      intro i hx
      exact (card_le_card (filter_subset_filter (fun A => i ∈ A) hs)).trans
        (le_sup (f:=fun i => (haveX G i).card) hx)
    have hl : diversityX n F ≤ diversityX n G :=
      (diversity_iffX (by omega)).mpr fun i hx => (diversity_leX F hx).trans
        (card_le_card (filter_subset_filter _ hs))
    have hp := (mem_filter.mp hG).2.2.1
    specialize he G hG
    rw [ratioX,le_div_iff₀ (by exact_mod_cast hp : (0:ℝ) < diversityX n G),
      le_sub_iff_add_le,add_comm] at he
    exact (add_le_add (Nat.cast_le.mpr hm) (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hl) (by linarith : 0 ≤ c))).trans he
  have hb := uniform_CX_proof.1 n k hk hn F hu hi
  rw [Nat.eq_zero_of_not_pos hd,Nat.cast_zero,mul_zero] at hb ⊢
  exact hb

def claim_14 : Prop :=
  (∀ n k : ℕ, 2*k < n → 2 ≤ k →
    ∃ F ∈ saturatedX n k,
      let c := ratioX n k F
      1 < c ∧ c * ((k:ℝ)-1) ≤ n-k-1 ∧
      IsLeast (ratioX n k '' (saturatedX n k : Set (Finset (Finset ℕ)))) c ∧
      IsGreatest {x : ℝ | degree_boundX n k x} c ∧
      (maxDegX n F : ℝ) + c * diversityX n F = (n-1).choose (k-1)) ∧
  (∀ n : ℕ, 2 < n → ∀ c : ℝ, degree_boundX n 1 c) ∧ uniform_CX

theorem prove_claim_14 : claim_14 := by
  refine ⟨?_,?_,uniform_CX_proof⟩
  · intro n k hn hk
    have hh := (witness_divX (n:=n) (k:=k) (u:=3) le_rfl (by omega) (by omega)).1
    have hp : 0 < diversityX n (witnessX n k 3) := by rw [hh]; exact Nat.choose_pos (by omega)
    obtain ⟨G,hG,_⟩ := extend_to_satX (k:=k) (by omega) (filter_subset _ _)
      (witness_meetsX (by decide)) hp
    obtain ⟨F,hF,hmin⟩ := exists_min_image (saturatedX n k) (ratioX n k) ⟨G,hG⟩
    have ht := sat_aboveX hn (by omega) hF
    have hb := (degree_testX hn (by omega) ht.le).mpr hmin
    refine ⟨F,hF,ht,upper_CX _ hn hk hb,⟨⟨F,hF,rfl⟩,?_⟩,⟨hb,?_⟩,?_⟩
    · rintro _ ⟨H,hH,rfl⟩
      exact hmin H hH
    · intro c hc
      by_cases hc' : 1 ≤ c
      · exact (degree_testX hn (by omega) hc').mp hc F hF
      exact (le_of_not_ge hc').trans ht.le
    · have hd := (mem_filter.mp hF).2.2.1
      have hpos : (0:ℝ) < diversityX n F := by exact_mod_cast hd
      rw [ratioX,div_mul_cancel₀ _ hpos.ne',add_sub_cancel]
  intro n hn c F hu hi
  have he := prove_previousFact11 n 1 le_rfl hn.le F hu hi
  have hd : diversityX n F = 0 := by
    by_contra! h
    have h' : 0 < F.card := by unfold diversityX at h; omega
    have h'' : F.card = (n-1).choose 0 := by
      have := he.2.1
      simp at this ⊢
      omega
    obtain ⟨x,hx,rfl⟩ := (he.2.2 hn).mp h''
    have h₁ := diversity_leX (fullStar n 1 x) hx
    have h₂ : omitX (fullStar n 1 x) x = ∅ := by ext; simp [omitX,fullStar]
    rw [h₂,card_empty] at h₁
    omega
  have hb := uniform_CX_proof.1 n 1 (by decide) hn F hu hi
  rw [hd,Nat.cast_zero,mul_zero] at hb ⊢
  exact hb

def avoidZX (A T : Finset ℕ) : ℝ := if Disjoint A T then 1 else 0

noncomputable def delZX (A T : Finset ℕ) : ℝ := ∑ x ∈ A, avoidZX (A.erase x) T

theorem avoid_symX (A T : Finset ℕ) : avoidZX A T = avoidZX T A := by
  unfold avoidZX
  congr 1
  exact propext disjoint_comm

theorem avoid_eraseX (A T : Finset ℕ) (x : ℕ) :
    avoidZX (A.erase x) T = avoidZX A (T.erase x) := by
  unfold avoidZX
  congr 1
  rw [disjoint_iff_inter_eq_empty,disjoint_iff_inter_eq_empty]
  congr 1
  ext
  simp [and_left_comm]

theorem del_flipX (A T : Finset ℕ) :
    delZX A T = ((A.card:ℝ)-T.card)*avoidZX A T + ∑ x ∈ T, avoidZX A (T.erase x) := by
  let f := fun x => avoidZX A (T.erase x) - avoidZX A T
  have ha : ∑ x ∈ A, f x = ∑ x ∈ A ∩ T, f x := by
    symm
    apply sum_subset inter_subset_left
    intro x hx hxt
    dsimp [f]
    rw [erase_eq_of_notMem (fun ht => hxt (mem_inter.mpr ⟨hx,ht⟩)), sub_self]
  have ht : ∑ x ∈ T, f x = ∑ x ∈ A ∩ T, f x := by
    symm
    apply sum_subset inter_subset_right
    intro x hx hxt
    dsimp [f]
    rw [← avoid_eraseX,erase_eq_of_notMem (fun ha => hxt (mem_inter.mpr ⟨ha,hx⟩)),sub_self]
  have he := ha.trans ht.symm
  simp only [f,sum_sub_distrib,sum_const,nsmul_eq_mul] at he
  simp only [delZX,avoid_eraseX]
  linarith

theorem del_symX {A T : Finset ℕ} (he : A.card = T.card) : delZX A T = delZX T A := by
  rw [del_flipX,he,sub_self,zero_mul,zero_add]
  apply sum_congr rfl
  intro x _
  exact avoid_symX _ _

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

def incZX (T A : Finset ℕ) : ℝ := if T ⊆ A then 1 else 0

theorem inc_avoid_sumX {U H T : Finset ℕ} {k : ℕ} (hh : H ⊆ U) (ht : T ⊆ U)
    (hk : T.card ≤ k) :
    (∑ A : ↥(layer U k), incZX T A * avoidZX A H) =
      ((U.card-H.card-T.card).choose (k-T.card):ℝ) * avoidZX T H := by
  rw [← Finset.sum_subtype (layer U k) (p:=fun a => a ∈ layer U k)
    (fun _ => Iff.rfl) (fun A => incZX T A * avoidZX A H)]
  by_cases h : Disjoint T H
  · have hs : T ⊆ U \ H := fun a ha => mem_sdiff.mpr ⟨ht ha,disjoint_left.mp h ha⟩
    have he : (layer U k).filter (fun A => T ⊆ A ∧ Disjoint A H) =
        (layer (U \ H) k).filter (fun A => T ⊆ A) := by
      ext A
      simp only [mem_filter,in_layer,subset_sdiff]
      tauto
    have hf (A : Finset ℕ) : incZX T A * avoidZX A H =
        if T ⊆ A ∧ Disjoint A H then (1:ℝ) else 0 := by
      simp only [incZX,avoidZX]
      split_ifs <;> simp_all
    simp only [hf,sum_boole,he,interval_layerX hk hs,card_sdiff_of_subset hh]
    simp only [avoidZX,ite_eq_left h,mul_one]
  rw [show avoidZX T H = 0 by simp [avoidZX,h],mul_zero]
  apply sum_eq_zero
  intro A _
  by_cases e : T ⊆ A
  · simp [avoidZX,show ¬Disjoint A H from fun ha => h (Disjoint.mono_left e ha)]
  simp [incZX,e]

noncomputable def momentZX {U : Finset ℕ} {k : ℕ} (f : ↥(layer U k) → ℝ)
    (T : Finset ℕ) : ℝ := ∑ A : ↥(layer U k), incZX T A * f A

theorem alt_momentX {U T : Finset ℕ} {k : ℕ} (f : ↥(layer U k) → ℝ)
    (h : ∀ V ⊂ T, momentZX f V = 0) :
    (∑ A : ↥(layer U k), avoidZX A T * f A) = (-1:ℝ)^T.card * momentZX f T := by
  have hf (A : Finset ℕ) : avoidZX A T = ∑ V ∈ T.powerset, (-1:ℝ)^V.card * incZX V A := by
    have he : T.powerset.filter (fun V => V ⊆ A) = (T ∩ A).powerset := by
      ext; simp
    simp only [incZX,mul_ite,mul_one,mul_zero,← sum_filter,he]
    have h₀ := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x:=T ∩ A))
    push_cast at h₀
    rw [h₀,avoid_symX]
    simp [avoidZX,disjoint_iff_inter_eq_empty]
  simp only [hf,sum_mul]
  rw [sum_comm,sum_eq_single_of_mem T (mem_powerset.mpr Subset.rfl)]
  · simp only [mul_assoc,← mul_sum,momentZX]
  intro V hv hne
  have hv' : V ⊂ T := ⟨mem_powerset.mp hv,fun e => hne (Subset.antisymm (mem_powerset.mp hv) e)⟩
  have hh := h V hv'
  unfold momentZX at hh
  simp only [mul_assoc,← mul_sum,hh,mul_zero]

noncomputable def weightZX (n k : ℕ) (A B : Finset ℕ) : ℝ :=
  ((n:ℝ)-2*k+1)*delZX A B - ((k:ℝ)-1)*(n-k-1)*avoidZX A B

noncomputable def multZX (n k t : ℕ) : ℝ :=
  ((n-k-t).choose (k-t) : ℝ)

noncomputable def eigenZX (n k t : ℕ) : ℝ :=
  (-1:ℝ)^t * multZX n k t * ((n:ℝ)+k-1-t*(n+1-(t:ℝ)))

theorem mul_slopeZX {n k t : ℕ} (hn : 2*k ≤ n) (ht : t ≤ k) :
    ((n:ℝ)-2*k+1)*((n-(k-1)-t).choose (k-t) : ℝ) =
    ((n:ℝ)-k+1-t)*multZX n k t := by
  by_cases hk : k = 0
  · have he : t = 0 := by omega
    simp [multZX,hk,he]
  have e := Nat.choose_mul_succ_eq (n-k-t) (k-t)
  rw [show n-k-t+1 = n-(k-1)-t by omega,show n-(k-1)-t-(k-t)=n-2*k+1 by omega] at e
  have h := congrArg (Nat.cast : ℕ → ℝ) e
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hn,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_sub (by omega : t ≤ n-(k-1)),
    Nat.cast_sub (by omega : k-1 ≤ n), Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at h
  unfold multZX
  linarith

theorem inc_weightX {U T B : Finset ℕ} {k : ℕ} (hb : B ∈ layer U k)
    (hn : 2*k ≤ U.card) (ht : T ⊆ U) (hk : T.card ≤ k) :
    (∑ A : ↥(layer U k), incZX T A * weightZX U.card k A B) =
      multZX U.card k T.card *
      (((U.card:ℝ)-k+1-T.card)*delZX B T - ((k:ℝ)-1)*(U.card-k-1)*avoidZX B T) := by
  obtain ⟨hb',hbc⟩ := in_layer.mp hb
  have hD : (∑ A : ↥(layer U k), incZX T A * delZX A B) =
      ((U.card-(k-1)-T.card).choose (k-T.card):ℝ)*delZX B T := by
    have he (A : ↥(layer U k)) : delZX A B = ∑ x ∈ B, avoidZX A (B.erase x) := by
      rw [del_symX ((in_layer.mp A.property).2.trans hbc.symm),delZX]
      exact sum_congr rfl (fun _ _ => avoid_symX _ _)
    simp only [he,mul_sum]
    rw [sum_comm,delZX,mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [inc_avoid_sumX ((erase_subset x B).trans hb') ht hk,card_erase_of_mem hx,hbc,avoid_symX T]
  simp only [weightZX,mul_sub,mul_left_comm (incZX T _),sum_sub_distrib,← mul_sum]
  rw [hD,inc_avoid_sumX hb' ht hk,hbc,avoid_symX T,← mul_assoc,mul_slopeZX hn hk]
  unfold multZX
  ring

theorem weight_momentX {U T : Finset ℕ} {k : ℕ} (hn : 2*k ≤ U.card)
    (ht : T ⊆ U) (hk : T.card ≤ k) (f : ↥(layer U k) → ℝ)
    (h : ∀ V ⊂ T, momentZX f V = 0) :
    momentZX (U:=U) (k:=k) (fun A => ∑ B : ↥(layer U k), weightZX U.card k A B * f B) T =
      eigenZX U.card k T.card * momentZX f T := by
  have h₁ := alt_momentX f h
  have h₂ : (∑ B : ↥(layer U k), delZX B T * f B) =
      ((k:ℝ)-T.card)*((-1:ℝ)^T.card * momentZX f T) := by
    have he (B : ↥(layer U k)) : delZX B T =
        ((k:ℝ)-T.card)*avoidZX B T + ∑ x ∈ T, avoidZX B (T.erase x) := by
      rw [del_flipX,(in_layer.mp B.property).2]
    simp only [he,add_mul,mul_assoc,sum_mul,sum_add_distrib,← mul_sum,h₁]
    rw [sum_comm,add_eq_left]
    apply sum_eq_zero
    intro x hx
    have hss := erase_ssubset hx
    rw [alt_momentX f (fun V hv => h V (ssubset_trans hv hss)),h _ hss,mul_zero]
  unfold momentZX at h₁ h₂ ⊢
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  have he (B : ↥(layer U k)) := inc_weightX B.property hn ht hk
  simp only [← sum_mul,he]
  simp only [mul_assoc,sub_mul,sum_sub_distrib,← mul_sum,h₁,h₂]
  unfold eigenZX
  ring

noncomputable def residualZX (n k t : ℕ) : ℝ :=
  (t:ℝ)*(n+1-(t:ℝ))-n-k+1

noncomputable def gapZX (n k : ℕ) : ℝ := ((k:ℝ)-1)*multZX n k 1

theorem rec_multZX {n k t : ℕ} (hn : 2*k ≤ n) (ht : t < k) :
    ((n:ℝ)-k-t)*multZX n k (t+1) = ((k:ℝ)-t)*multZX n k t := by
  have h := Nat.add_one_mul_choose_eq (n-k-(t+1)) (k-(t+1))
  rw [show n-k-(t+1)+1=n-k-t by omega,show k-(t+1)+1=k-t by omega,mul_comm _ (k-t)] at h
  have he := congrArg (Nat.cast : ℕ → ℝ) h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ht.le,
    Nat.cast_sub (by omega : t ≤ n-k), Nat.cast_sub (by omega : k ≤ n)] at he
  exact he

theorem halfZX {n k t : ℕ} (hn : 3*k ≤ n+1) (hp : 0 < t) (ht : t < k) :
    2*multZX n k (t+1) ≤ multZX n k t := by
  have e := rec_multZX (by omega : 2*k ≤ n) ht
  have h : (3:ℝ)*k ≤ n+1 := by exact_mod_cast hn
  have h₁ : (1:ℝ) ≤ t := by exact_mod_cast hp
  have h₂ : (t:ℝ) < k := by exact_mod_cast ht
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h₂)
  nlinarith [show 0 ≤ multZX n k (t+1) by unfold multZX; positivity]

theorem res_stepZX {n k t : ℕ} (hn : 3*k ≤ n+1) (ht : 3 ≤ t) (hs : t ≤ k) :
    residualZX n k (t+1) ≤ 2*residualZX n k t := by
  have ha : (3:ℝ) ≤ t := by exact_mod_cast ht
  have hb : (t:ℝ) ≤ k := by exact_mod_cast hs
  have hc : (3:ℝ)*k ≤ n+1 := by exact_mod_cast hn
  simp only [residualZX,Nat.cast_add,Nat.cast_one]
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show (0:ℝ) ≤ n-t by linarith)]

theorem res_nonnegZX {n k t : ℕ} (hn : 3*k ≤ n+1) (ht : 2 ≤ t) (hs : t ≤ k) :
    0 ≤ residualZX n k t := by
  have ha : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hb : (t:ℝ) ≤ k := by exact_mod_cast hs
  have hc : (3:ℝ)*k ≤ n+1 := by exact_mod_cast hn
  unfold residualZX
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show (0:ℝ) ≤ n-t-1 by linarith)]

theorem gap_twoZX {n k : ℕ} (hn : 3*k ≤ n+1) (hk : 2 ≤ k) :
    residualZX n k 2 * multZX n k 2 = gapZX n k := by
  have h := rec_multZX (by omega : 2*k ≤ n) (by omega : 1 < k)
  norm_num [residualZX,gapZX] at h ⊢
  linarith

theorem res_highZX {n k t : ℕ} (hn : 3*k ≤ n+1) (ht : 4 ≤ t) (hs : t ≤ k) :
    residualZX n k t * multZX n k t ≤ gapZX n k := by
  induction t,ht using Nat.le_induction with
  | base =>
    have h₁ := halfZX hn (by decide : 0 < 2) (by omega)
    have h₂ := halfZX hn (by decide : 0 < 3) (by omega)
    have he : residualZX n k 4 ≤ 4*residualZX n k 2 := by
      have h : (3:ℝ)*k ≤ n+1 := by exact_mod_cast hn
      norm_num [residualZX]
      linarith
    rw [← gap_twoZX hn (by omega)]
    calc
      _ ≤ (4*residualZX n k 2)*multZX n k 4 := mul_le_mul_of_nonneg_right he (by
        unfold multZX; positivity)
      _ = residualZX n k 2*(4*multZX n k 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (res_nonnegZX hn le_rfl (by omega))
  | succ t ht ih =>
    apply le_trans _ (ih (by omega))
    calc
      _ ≤ (2*residualZX n k t)*multZX n k (t+1) :=
        mul_le_mul_of_nonneg_right (res_stepZX hn (by omega) (by omega)) (by
          unfold multZX; positivity)
      _ = residualZX n k t * (2*multZX n k (t+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (halfZX hn (by omega) hs)
        (res_nonnegZX hn (by omega) (by omega))

theorem gap_posZX {n k : ℕ} (hn : 3*k ≤ n+1) (hk : 2 ≤ k) : 0 < gapZX n k := by
  apply mul_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < k)))
  unfold multZX
  exact_mod_cast (Nat.choose_pos (by omega : k-1 ≤ n-k-1))

theorem eigen_lowerZX {n k t : ℕ} (hn : 3*k ≤ n+1) (hk : 2 ≤ k) (ht : 1 ≤ t) (hs : t ≤ k) :
    0 ≤ eigenZX n k t + gapZX n k := by
  have he : eigenZX n k t = -((-1:ℝ)^t) * (residualZX n k t * multZX n k t) := by
    unfold eigenZX residualZX
    ring
  by_cases h₁ : t = 1
  · rw [h₁]
    norm_num [eigenZX,gapZX]
    linarith
  rw [he]
  by_cases h₂ : t = 2
  · rw [h₂,gap_twoZX hn hk]
    norm_num
  have hp := mul_nonneg (res_nonnegZX hn (by omega : 2 ≤ t) hs)
    (show 0 ≤ multZX n k t by unfold multZX; positivity)
  by_cases h₃ : t = 3
  · subst t
    norm_num
    linarith [gap_posZX hn hk]
  have hl : (-1:ℝ)^t ≤ 1 := by simpa using le_abs_self ((-1:ℝ)^t)
  linarith [mul_le_mul_of_nonneg_right hl hp,res_highZX hn (by omega : 4 ≤ t) hs]

theorem gap_idZX {n k : ℕ} (hn : 3*k ≤ n+1) (hk : 2 ≤ k) :
    (eigenZX n k 0 + gapZX n k) * ((n-2).choose (k-2) : ℝ) =
    gapZX n k * (n.choose k : ℝ) := by
  have h₁ := Nat.add_one_mul_choose_eq (n-1) (k-1)
  have h₂ := Nat.add_one_mul_choose_eq (n-2) (k-2)
  rw [show n-1+1=n by omega,show k-1+1=k by omega] at h₁
  rw [show n-2+1=n-1 by omega,show k-2+1=k-1 by omega] at h₂
  have he₁ := congrArg (Nat.cast : ℕ → ℝ) h₁
  have he₂ := congrArg (Nat.cast : ℕ → ℝ) h₂
  rw [Nat.cast_mul,Nat.cast_mul] at he₁ he₂
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at he₂
  have hm := rec_multZX (by omega : 2*k ≤ n) (by omega : 0 < k)
  norm_num [eigenZX,gapZX] at hm ⊢
  have hc : multZX n k 0 * k = ((n:ℝ)-k)*multZX n k 1 := by linarith
  apply mul_left_cancel₀ (by exact_mod_cast (by omega : k ≠ 0) : (k:ℝ) ≠ 0)
  linear_combination
    ((n:ℝ)+k-1) * ((n-2).choose (k-2):ℝ) * hc +
    multZX n k 1 * n * he₂ + multZX n k 1 * (k-1:ℝ) * he₁

noncomputable def densityZX (n k : ℕ) : ℝ := gapZX n k / ((n-2).choose (k-2))

noncomputable def systemZX (U : Finset ℕ) (k : ℕ) :
    Matrix ↥(layer U k) ↥(layer U k) ℝ :=
  Matrix.of fun A B => weightZX U.card k A B +
    (if A = B then gapZX U.card k else 0) - densityZX U.card k

theorem self_adjZX (U : Finset ℕ) (k : ℕ) : (systemZX U k).IsHermitian := by
  ext A B
  simp only [Matrix.conjTranspose_apply,star_trivial,systemZX,Matrix.of_apply,weightZX]
  rw [del_symX ((in_layer.mp B.property).2.trans (in_layer.mp A.property).2.symm),
    avoid_symX B.val A.val]
  simp only [eq_comm]

theorem zero_momentZX {U : Finset ℕ} {k : ℕ} (f : ↥(layer U k) → ℝ) :
    momentZX f ∅ = ∑ A, f A := by simp [momentZX,incZX]

theorem diagZX {U : Finset ℕ} {k : ℕ} (f : ↥(layer U k) → ℝ)
    (A : ↥(layer U k)) : (systemZX U k).mulVec f A =
    (∑ B : ↥(layer U k), weightZX U.card k A B * f B) + gapZX U.card k * f A -
      densityZX U.card k * ∑ B, f B := by
  simp only [Matrix.mulVec,dotProduct,systemZX,Matrix.of_apply,sub_mul,add_mul,
    sum_sub_distrib,sum_add_distrib,ite_mul,zero_mul,← mul_sum,sum_ite_eq,mem_univ,ite_true]

theorem basis_momentZX {U : Finset ℕ} {k : ℕ} (f : ↥(layer U k) → ℝ)
    (A : ↥(layer U k)) : momentZX f A = f A := by
  unfold momentZX
  rw [sum_eq_single_of_mem A (mem_univ A)]
  · simp [incZX]
  intro B _ hne
  have hn : ¬ A.val ⊆ B.val := by
    intro h
    exact hne (Subtype.ext (eq_of_subset_of_card_le h
      (by rw [(in_layer.mp A.property).2,(in_layer.mp B.property).2])).symm)
  simp [incZX,hn]

theorem first_momentZX {U : Finset ℕ} {k : ℕ} (f : ↥(layer U k) → ℝ)
    (hf : f ≠ 0) :
    ∃ T ⊆ U, T.card ≤ k ∧ momentZX f T ≠ 0 ∧ ∀ V ⊂ T, momentZX f V = 0 := by
  let R := U.powerset.filter fun T => T.card ≤ k ∧ momentZX f T ≠ 0
  have h : R.Nonempty := by
    have hx : ∃ A, f A ≠ 0 := by by_contra! e; exact hf (funext e)
    obtain ⟨A,hA⟩ := hx
    obtain ⟨hs,hk⟩ := in_layer.mp A.property
    exact ⟨A,mem_filter.mpr ⟨mem_powerset.mpr hs,hk.le,by rwa [basis_momentZX]⟩⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_image R card h
  obtain ⟨ht,hk,hp⟩ := mem_filter.mp hT
  have hs := mem_powerset.mp ht
  refine ⟨T,hs,hk,hp,?_⟩
  intro V hv
  by_contra ne
  exact (card_lt_card hv).not_ge (hmin V (mem_filter.mpr
    ⟨mem_powerset.mpr (hv.1.trans hs),(card_lt_card hv).le.trans hk,ne⟩))

theorem eigenvalue_posZX {U : Finset ℕ} {k : ℕ} (hn : 3*k ≤ U.card+1) (hk : 2 ≤ k)
    {f : ↥(layer U k) → ℝ} (hf : f ≠ 0) {x : ℝ}
    (he : (systemZX U k).mulVec f = x • f) : 0 ≤ x := by
  obtain ⟨T,ht,hc,hm,hsmall⟩ := first_momentZX f hf
  have h := weight_momentX (by omega : 2*k ≤ U.card) ht hc f hsmall
  have hd (A : ↥(layer U k)) :
      (∑ B : ↥(layer U k), weightZX U.card k A B * f B) =
        (x - gapZX U.card k) * f A + densityZX U.card k * ∑ B, f B := by
    have hh := congrFun he A
    rw [diagZX,Pi.smul_apply,smul_eq_mul] at hh
    linarith
  by_cases hT : T = ∅
  · subst T
    rw [zero_momentZX,zero_momentZX,card_empty] at h
    rw [zero_momentZX] at hm
    simp only [hd,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at h
    rw [show (layer U k).card = U.card.choose k from card_powersetCard _ _] at h
    have hp : 0 < ((U.card-2).choose (k-2):ℝ) :=
      by exact_mod_cast Nat.choose_pos (by omega : k-2 ≤ U.card-2)
    have hz : densityZX U.card k * U.card.choose k = eigenZX U.card k 0 + gapZX U.card k := by
      rw [densityZX,div_mul_eq_mul_div,div_eq_iff hp.ne',gap_idZX hn hk]
    have hh : x * (∑ B, f B) = 0 := by linarith [congrArg (fun z : ℝ => z * ∑ B, f B) hz]
    exact le_of_eq ((mul_eq_zero.mp hh).resolve_right hm).symm
  have ht' := card_pos.mpr (nonempty_iff_ne_empty.mpr hT)
  have hz := hsmall ∅ (empty_ssubset.mpr (nonempty_iff_ne_empty.mpr hT))
  rw [zero_momentZX] at hz
  simp only [momentZX,hd,hz,mul_zero,add_zero,mul_left_comm (incZX T _),← mul_sum] at h
  have hh := mul_right_cancel₀ hm h
  linarith [eigen_lowerZX hn hk ht' hc]

theorem psdZX {U : Finset ℕ} {k : ℕ} (hn : 3*k ≤ U.card+1) (hk : 2 ≤ k) :
    (systemZX U k).PosSemidef := by
  have h := self_adjZX U k
  apply h.posSemidef_iff_eigenvalues_nonneg.mpr
  intro j
  apply eigenvalue_posZX hn hk _ (h.mulVec_eigenvectorBasis j)
  intro e
  apply h.eigenvectorBasis.orthonormal.ne_zero j
  ext i
  exact congrFun e i

theorem avoid_vanishZX {A B : Finset ℕ} (h : 2 ≤ (A ∩ B).card) :
    ∀ n k, weightZX n k A B = 0 := by
  have he : avoidZX A B = 0 := by
    simp only [avoidZX,disjoint_iff_inter_eq_empty,ite_eq_right_iff]
    intro h₀
    rw [h₀,card_empty] at h
    omega
  have hd : delZX A B = 0 := by
    apply sum_eq_zero
    intro i _
    have hh : ¬Disjoint (A.erase i) B := by
      intro hi
      have h₁ : A ∩ B ⊆ {i} := by
        intro j hj
        rw [mem_singleton]
        by_contra hne
        obtain ⟨ha,hb⟩ := mem_inter.mp hj
        exact disjoint_left.mp hi (mem_erase.mpr ⟨hne,ha⟩) hb
      have h₂ := card_le_card h₁
      rw [card_singleton] at h₂
      omega
    simp [avoidZX,hh]
  intro n k
  simp [weightZX,he,hd]

theorem pair_famZX {U : Finset ℕ} {k : ℕ} {F : Finset (Finset ℕ)}
    (hn : 3*k ≤ U.card+1) (hk : 2 ≤ k) (hu : F ⊆ layer U k)
    (hi : ∀ A ∈ F, ∀ B ∈ F, 2 ≤ (A ∩ B).card) :
    F.card ≤ (U.card-2).choose (k-2) := by
  let X : ↥(layer U k) → ℝ := fun A => if A.val ∈ F then 1 else 0
  have hs : ∑ A, X A = (F.card : ℝ) := by
    dsimp only [X]
    rw [← Finset.sum_subtype (layer U k) (p:=fun a => a ∈ layer U k)
      (fun _ => Iff.rfl) (fun A => if A ∈ F then (1:ℝ) else 0),sum_boole]
    congr 2
    ext A
    simp only [mem_filter]
    exact and_iff_right_of_imp fun h => hu h
  have he (A : ↥(layer U k)) : X A * (systemZX U k).mulVec X A =
      X A * (gapZX U.card k - densityZX U.card k * (F.card:ℝ)) := by
    rw [diagZX,hs]
    by_cases ha : A.val ∈ F
    · have hz : (∑ B : ↥(layer U k), weightZX U.card k A B * X B) = 0 := by
        apply sum_eq_zero
        intro B _
        by_cases hb : B.val ∈ F
        · rw [avoid_vanishZX (hi A ha B hb),zero_mul]
        simp [X,hb]
      rw [hz]; simp [X,ha]
    simp [X,ha]
  have hp := (psdZX hn hk).dotProduct_mulVec_nonneg X
  rw [star_trivial,dotProduct] at hp
  simp only [he,← sum_mul,hs] at hp
  by_cases hz : F.card = 0
  · simp [hz]
  have hf : (0:ℝ) < F.card := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hm := nonneg_of_mul_nonneg_right hp hf
  rw [sub_nonneg,densityZX,div_mul_eq_mul_div,div_le_iff₀ (by
    exact_mod_cast Nat.choose_pos (by omega : k-2 ≤ U.card-2) :
      (0:ℝ) < (U.card-2).choose (k-2))] at hm
  exact_mod_cast (le_of_mul_le_mul_left hm (gap_posZX hn hk))

theorem shifted_pairZX {n k : ℕ} {F : Finset (Finset ℕ)} (hu : uniformFam n k F)
    (hi : meetsFam F) (hs : shiftedF n F) (A : Finset ℕ) (ha : A ∈ omitX F 1)
    (B : Finset ℕ) (hb : B ∈ omitX F 1) : 2 ≤ (A ∩ B).card := by
  obtain ⟨ha,h₁⟩ := mem_filter.mp ha
  obtain ⟨hb,h₂⟩ := mem_filter.mp hb
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp (hi ha hb)
  obtain ⟨hl,hu'⟩ := mem_Icc.mp ((in_layer.mp (hu ha)).1 hx)
  have hx1 : x ≠ 1 := by rintro rfl; exact h₁ hx
  have he := shifted_mem hs ha le_rfl (by omega : 1 < x) hu' hx h₁
  obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp (hi he hb)
  have hy1 : y ≠ 1 := by rintro rfl; exact h₂ hy'
  obtain ⟨hne,hy⟩ := mem_erase.mp ((mem_insert.mp hy).resolve_left hy1)
  have : {y,x} ⊆ A ∩ B :=
    insert_subset (mem_inter.mpr ⟨hy,hy'⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx,hx'⟩))
  simpa [hne] using card_le_card this

def claim_15 : Prop :=
  ∀ n k : ℕ, 0 < k → 3*k ≤ n → ∀ F, uniformFam n k F → meetsFam F → shiftedF n F →
    diversityX n F ≤ binX (n-3 : ℤ) (k-2 : ℤ)

theorem prove_claim_15 : claim_15 := by
  intro n k hk hn F hu hi hs
  have h₁ : 1 ∈ initialN n := mem_Icc.mpr ⟨le_rfl,by omega⟩
  apply (diversity_leX F h₁).trans
  have hr := shifted_pairZX hu hi hs
  by_cases h : k < 2
  · have he : omitX F 1 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro A ha
      have he := hr A ha A ha
      rw [inter_self,(in_layer.mp (hu (mem_filter.mp ha).1)).2] at he
      omega
    simp [he]
  let U := (initialN n).erase 1
  have hc : U.card = n-1 := by unfold U; rw [card_erase_of_mem h₁,initial_card]
  have hu' : omitX F 1 ⊆ layer U k := by
    intro A ha
    obtain ⟨ha,ht⟩ := mem_filter.mp ha
    obtain ⟨he,hc'⟩ := in_layer.mp (hu ha)
    exact in_layer.mpr ⟨fun x hx => mem_erase.mpr ⟨by rintro rfl; exact ht hx,he hx⟩,hc'⟩
  rw [show (n:ℤ)-3 = ((n-3:ℕ):ℤ) by omega,show (k:ℤ)-2 = ((k-2:ℕ):ℤ) by omega, binX_total,
    show n-3=U.card-2 by omega]
  exact pair_famZX (by omega) (by omega) hu' hr

def claim_16 : Prop :=
  ∀ n a b : ℕ, 0 < a → a < n → 0 < b → b < n →
  ∀ F G, uniformFam n a F → uniformFam n b G → crossX F G →
    F.card ≤ (n-1).choose (a-1) ∨ G.card ≤ (n-1).choose (b-1)

theorem refute_claim_16 : ¬claim_16 := by
  intro h
  let F := layer (initialN 3) 2
  have he : crossX F F := by
    intro A ha B hb hd
    obtain ⟨hs,hc⟩ := in_layer.mp ha
    obtain ⟨ht,hc'⟩ := in_layer.mp hb
    have hu := card_le_card (union_subset hs ht)
    rw [card_union_of_disjoint hd,hc,hc',initial_card] at hu
    omega
  have ht := h 3 2 2 (by decide) (by decide) (by decide) (by decide) F F
    (Subset.refl _) (Subset.refl _) he
  norm_num [F,layer,card_powersetCard,initial_card,Nat.choose] at ht

def claim_17 : Prop :=
  ∀ n a b j : ℕ, a+b ≤ n → 1 ≤ j → j ≤ a →
    let F := coreX n a j
    let G := hitX n b j
    uniformFam n a F ∧ uniformFam n b G ∧ crossX F G ∧
      F.card + G.card + (n-j).choose b = n.choose b + (n-j).choose (a-j)

theorem prove_claim_17 : claim_17 := by
  intro n a b j hn _ hj
  refine ⟨filter_subset _ _,filter_subset _ _,?_,extremal_sizeX hn hj⟩
  intro A ha B hb hd
  exact (hit_memX.mp hb).2 (Disjoint.mono_right (core_memX.mp ha).2 hd.symm)

end Audit.A4068
