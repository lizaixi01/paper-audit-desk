import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9840

open Finset
open scoped symmDiff

def initialN (n : ℕ) : Finset ℕ := Icc 1 n

def layer (U : Finset ℕ) (r : ℕ) := powersetCard r U

def uniformFam (n r : ℕ) (F : Finset (Finset ℕ)) : Prop := F ⊆ layer (initialN n) r

def meetsFam (F : Finset (Finset ℕ)) : Prop :=
  ∀ ⦃A⦄, A ∈ F → ∀ ⦃B⦄, B ∈ F → ¬ Disjoint A B

def fullStar (n r x : ℕ) := (layer (initialN n) r).filter fun A => x ∈ A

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

def EKRbound : Prop :=
  ∀ n k : ℕ, 0 < k → 2*k ≤ n → ∀ F, uniformFam n k F → meetsFam F →
    F.card ≤ (n-1).choose (k-1)

theorem prove_EKRbound : EKRbound :=
  fun n k hk hn F hu hi => (prove_previousFact11 n k hk hn F hu hi).2.1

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

def haveX {α : Type} [DecidableEq α] (F : Finset (Finset α)) (x : α) :=
  F.filter fun A => x ∈ A

def omitX {α : Type} [DecidableEq α] (F : Finset (Finset α)) (x : α) :=
  F.filter fun A => x ∉ A

theorem omit_sumX (F : Finset (Finset ℕ)) (i : ℕ) :
    (omitX F i).card + (haveX F i).card = F.card := by
  rw [add_comm];exact card_filter_add_card_filter_not (fun A : Finset ℕ => i ∈ A)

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
    exact_mod_cast prove_EKRbound n k hk hn.le F hu hi
  intro C h
  by_contra! h'
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(C-1))
  have h₁ : 0 < C-1 := by linarith
  rw [div_lt_iff₀ h₁] at hm
  have e := upper_CX C (by omega : 2*(m+2)<2*(m+2)+1) (by omega) (h _ _ (by omega) (by omega))
  push_cast at e
  nlinarith

open scoped Classical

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

-- [REPAIR] Problem 1 is a question. For each fixed n>2k>0 ask for
-- the largest C>1 valid for all intersecting k-families. Give an exact
-- finite minimum over inclusion-maximal families of positive diversity,
-- not a closed formula in n,k. For k=1 every C works, hence no largest.
-- The separate uniform_CX_proof treats the reading with one C for all n,k.
def claim_1 : Prop :=
  ∀ n k : ℕ, 0 < k → 2*k < n →
    (2 ≤ k → ∃ F ∈ saturatedX n k,
      IsGreatest {c : ℝ | 1 < c ∧ degree_boundX n k c} (ratioX n k F)) ∧
    (k = 1 → ∀ c : ℝ, degree_boundX n k c)

theorem prove_claim_1 : claim_1 := by
  intro n k hk hn
  constructor
  · intro hk2
    have hp : 0 < diversityX n (witnessX n k 3) := by
      rw [(witness_divX (n:=n) (k:=k) (u:=3) le_rfl (by omega) (by omega)).1]
      exact Nat.choose_pos (by omega)
    obtain ⟨G,hG,_⟩ := extend_to_satX (k:=k) (by omega) (filter_subset _ _)
      (witness_meetsX (by decide)) hp
    obtain ⟨F,hF,hmin⟩ := exists_min_image (saturatedX n k) (ratioX n k) ⟨G,hG⟩
    have ht := sat_aboveX hn hk hF
    exact ⟨F,hF,⟨ht,(degree_testX hn hk ht.le).mpr hmin⟩,
      fun _ hc => (degree_testX hn hk hc.1.le).mp hc.2 F hF⟩
  rintro rfl c F hu hi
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

end Audit.A9840
