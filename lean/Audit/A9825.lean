import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9825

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

theorem symm_size (A B : Finset ℕ) :
    (A ∆ B).card + 2*(A ∩ B).card = A.card + B.card := by
  have hd : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  rw [Finset.symmDiff_def,card_union_of_disjoint hd]
  have h1 := card_sdiff_add_card_inter A B
  have h2 := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at h2
  omega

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

def specialC (r : ℕ) := Icc 2 (r+1)

def hilton (n r z : ℕ) (X : Finset ℕ) :=
  insert X ((fullStar n r z).filter fun B => ¬Disjoint B X)

def modelH (n r : ℕ) := hilton n r 1 (specialC r)

def ofTypeH (n r : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∃ z ∈ initialN n, ∃ X ∈ layer (initialN n) r, z ∉ X ∧ F = hilton n r z X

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

theorem modelH_type {n r : ℕ} (hn : r+1 ≤ n) : ofTypeH n r (modelH n r) :=
  ⟨1,in_initial.mpr (by omega),specialC r,c_layer hn,c_no_one r,rfl⟩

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

theorem self_move (i : ℕ) (F : Finset (Finset ℕ)) : moveF i i F = F := by
  symm
  apply eq_of_subset_of_card_le _ (moveF_card _ _ _).le
  exact fun _ ha => keep_move ha fun h => h.2 h.1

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

theorem favors_swaps {i j : ℕ} {F : Finset (Finset ℕ)} (h : favors j i F) :
    moveF i j F = swapF i j F := by
  symm
  apply eq_of_subset_of_card_le _ (by rw [moveF_card,swapF_card])
  rw [swapF,image_subset_iff]
  intro A ha
  by_cases hi : i ∈ A
  · by_cases hj : j ∈ A
    · rw [swap_fixed (iff_of_true hi hj)]
      exact keep_move ha fun h => h.2 hj
    have he := moved_in ha i j
    rw [move_formula,ite_eq_left ⟨hi,hj⟩] at he
    rwa [swap_one hi hj]
  by_cases hj : j ∈ A
  · rw [swap_other hi hj]
    have hb := h _ ha hj hi
    rw [swap_one hj hi] at hb
    refine in_move.mpr (.inl ⟨hb,?_⟩)
    have hij : j ≠ i := fun e => hi (e ▸ hj)
    rw [move_formula,ite_eq_left ⟨mem_insert_self _ _,by simp [hij]⟩,
      erase_insert (notMem_mono (erase_subset _ _) hi),insert_erase hj]
    exact ha
  rw [swap_fixed (iff_of_false hi hj)]
  exact keep_move ha fun h => hi h.1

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

def pullOne (G : Finset (Finset ℕ)) (A B : Finset ℕ) := insert B (G.erase A)

theorem pull_move {G : Finset (Finset ℕ)} {A B : Finset ℕ} {i j : ℕ}
    (hg : moveF i j G = G) (ha : A ∈ G) (hb : B ∉ G) (hm : moveS i j B = A) :
    moveF i j (pullOne G A B) = G := by
  apply eq_of_subset_of_card_le
  · rw [move_image,image_subset_iff]
    intro C hc
    have h0 : A ∉ pullOne G A B := by
      simp [pullOne,show A ≠ B from fun e => hb (e ▸ ha)]
    rcases mem_insert.mp hc with rfl|hc
    · rw [pickMove,hm,ite_eq_right h0]
      exact ha
    have hc' := (mem_erase.mp hc).2
    rw [pickMove]
    split
    · exact hc'
    have hh := moved_in hc' i j
    rwa [hg] at hh
  rw [moveF_card,pullOne,card_insert_of_notMem (notMem_mono (erase_subset _ _) hb),
    card_erase_add_one ha]

theorem pull_uniform {n r : ℕ} {G : Finset (Finset ℕ)} {A B : Finset ℕ}
    (hu : uniformFam n r G) (hb : B ∈ layer (initialN n) r) : uniformFam n r (pullOne G A B) :=
  insert_subset hb ((erase_subset _ _).trans hu)

theorem pull_fails {G : Finset (Finset ℕ)} {A B C : Finset ℕ}
    (hc : C ∈ G) (hn : C ≠ A) (hd : Disjoint B C) : ¬meetsFam (pullOne G A B) :=
  fun hm => hm (mem_insert_self _ _) (mem_insert_of_mem (mem_erase.mpr ⟨hn,hc⟩)) hd

def unrestrictedPreimage : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2*r < n → ∀ i ∈ initialN n, ∀ j ∈ initialN n, ∀ F : Finset (Finset ℕ),
    uniformFam n r F → ofTypeH n r (moveF i j F) → ofTypeH n r F

theorem noUnrestrictedPreimage : ¬ unrestrictedPreimage := by
  intro h
  let A : Finset ℕ := {1,2}
  let B : Finset ℕ := {4,2}
  let C : Finset ℕ := {1,3}
  have hA : A ∈ modelH 5 2 := mem_hilton.mpr (.inr
    ⟨in_layer.mpr (by decide +kernel),by decide,by decide +kernel⟩)
  have hB : B ∉ modelH 5 2 := by
    intro hb
    rcases mem_hilton.mp hb with he|he
    · exact (by decide +kernel : B ≠ specialC 2) he
    exact (by decide : 1 ∉ B) he.2.1
  have hC : C ∈ modelH 5 2 := mem_hilton.mpr (.inr
    ⟨in_layer.mpr (by decide +kernel),by decide,by decide +kernel⟩)
  have he := pull_move (modelH_shifted (by decide : 2 ≤ 2) (by decide : 2+1 ≤ 5)
    (by decide : 1 ≤ 1) (by decide : 1 < 4) (by decide)) hA hB (by rw [move_formula];decide +kernel)
  have hu := ((hm_or (modelH_type (by decide : 2+1 ≤ 5))).resolve_right (by decide)).1
  have ht := h 5 2 (by decide) (by decide) 4 (by decide) 1 (by decide) (pullOne _ A B)
    (pull_uniform hu (in_layer.mpr (by decide +kernel))) (by rw [he];exact modelH_type (by decide))
  exact pull_fails (A := A) (B := B) hC (by decide +kernel) (by decide +kernel)
    ((hm_or ht).resolve_right (by decide)).2

theorem pull_all {i j : ℕ} {G : Finset (Finset ℕ)} (h : favors i j G) :
    moveF i j (swapF i j G) = G := by
  have hh : favors j i (swapF i j G) := by
    intro A ha hj hi
    have hA := in_swapF.mp ha
    have hi' : i ∈ swapS i j A := by rw [in_swapS,Equiv.swap_apply_left];exact hj
    have hj' : j ∉ swapS i j A := by rw [in_swapS,Equiv.swap_apply_right];exact hi
    have he := h _ hA hi' hj'
    rw [swapS_twice] at he
    rw [in_swapF,show swapS j i A = swapS i j A by rw [swapS,swapS,Equiv.swap_comm],swapS_twice]
    exact he
  rw [favors_swaps hh,swapF_twice]

def centerCase (n r i j : ℕ) (X : Finset ℕ) (F : Finset (Finset ℕ)) :=
  2 ≤ r ∧ 2*r < n ∧ j ∈ initialN n ∧ i ∈ initialN n ∧ i ≠ j ∧
  X ∈ layer (initialN n) r ∧ j ∉ X ∧ i ∈ X ∧
  uniformFam n r F ∧ meetsFam F ∧ moveF i j F = hilton n r j X ∧ F ≠ hilton n r j X

theorem center_ex : centerCase 7 3 2 1 (specialC 3) (swapF 2 1 (modelH 7 3)) := by
  have hi : 2 ∈ initialN 7 := by decide
  have hj : 1 ∈ initialN 7 := by decide
  have hx := c_layer (by decide : 3+1 ≤ 7)
  obtain ⟨hu,hm⟩ := (hm_or (modelH_type (by decide : 3+1 ≤ 7))).resolve_right (by decide)
  refine ⟨by decide,by decide,hj,hi,by decide,hx,c_no_one _,by decide,
    swap_uniform hi hj hu,swap_meets hm,
    pull_all (favors_hilton (by decide) hi hj hj hx (c_no_one _) (by decide)),?_⟩
  intro he
  have ha : ({2,3,5} : Finset ℕ) ∈ swapF 2 1 (modelH 7 3) :=
    in_swapF.mpr (mem_hilton.mpr (.inr ⟨in_layer.mpr (by decide +kernel),
      by decide +kernel,by decide +kernel⟩))
  rw [he] at ha
  rcases mem_hilton.mp ha with he|h
  · exact (by decide +kernel : ({2,3,5} : Finset ℕ) ≠ specialC 3) he
  exact (by decide : 1 ∉ ({2,3,5} : Finset ℕ)) h.2.1

def articleMove (i j : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.image fun A =>
    let B := if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A
    if B ∈ F then A else B

theorem articleMove_eq : articleMove = moveF := by
  funext i j F
  rw [move_image,articleMove]
  apply congrArg (fun h : Finset ℕ → Finset ℕ => F.image h)
  funext A
  simp only [pickMove, move_formula]

-- [REPAIR] L447: inverse means any preceding intersecting family in the proof of L334 (see L339, L493 and L495).
-- [REPAIR] No ordering of i,j is imposed. Without intersection the unrestricted assertion fails, as also checked above.
def claim_1 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2*r < n → ∀ i ∈ initialN n, ∀ j ∈ initialN n,
    ∀ F : Finset (Finset ℕ), uniformFam n r F → meetsFam F →
    ofTypeH n r (articleMove i j F) → ofTypeH n r F

theorem prove_claim_1 : claim_1 := by
  unfold claim_1
  rw [articleMove_eq]
  exact prove_reading_16

lemma center_form {n r i j : ℕ} {X : Finset ℕ} {F : Finset (Finset ℕ)}
    (h : centerCase n r i j X F) :
    F = hilton n r i (insert j (X.erase i)) := by
  obtain ⟨hr,hn,hj,hi,hne,hx,hjx,hix,hu,hm,he,hf⟩ := h
  have hl := linkedH hr hn hi hj hne hx hjx
  have eq := (pre_linked hne hj hu hm he hl).resolve_left hf
  rwa [swap_hilton hi hj,Equiv.swap_apply_right,swap_one hix hjx] at eq

-- [REPAIR] In Case 4 (L482), i is in X and j is outside. Use the actual transposition X-i+j.
-- [REPAIR] Retain and evaluate the printed X-j+i as well, separately from the isomorphism conclusion.
def claim_2 : Prop :=
  ∀ n r i j : ℕ, ∀ X F, centerCase n r i j X F →
    let written := insert i (X.erase j)
    let corrected := insert j (X.erase i)
    written = X ∧ i ∈ written ∧ F ≠ hilton n r i written ∧
    corrected ∈ layer (initialN n) r ∧ i ∉ corrected ∧
    F = hilton n r i corrected ∧ ofTypeH n r F

theorem prove_claim_2 : claim_2 := by
  intro n r i j X F h
  have he := center_form h
  obtain ⟨_,_,hj,hi,hne,hx,hjx,hix,_⟩ := h
  have ho : insert i (X.erase j) = X := by rw [erase_eq_of_notMem hjx,insert_eq_of_mem hix]
  have hnew := replace_layer hx hix hjx hj
  have hout : i ∉ insert j (X.erase i) := by simp [hne]
  refine ⟨ho,ho.symm ▸ hix,?_,hnew,hout,he,⟨i,hi,_,hnew,hout,he⟩⟩
  intro eq
  have mem : insert j (X.erase i) ∈ F := he.symm ▸ mem_hilton.mpr (.inl rfl)
  rw [eq,ho] at mem
  rcases mem_hilton.mp mem with g|g
  · exact hout (g.symm ▸ hix)
  exact hout g.2.1

def choices (n i j : ℕ) (X Z : Finset ℕ) (v u : ℕ) : Prop :=
  i ∈ Z ∧ j ∉ Z ∧ v ∈ Z.erase i ∧ u ∈ initialN n \ insert j Z ∧
  (Z ∩ X = {i,v} → u ∈ X)

def admissibleW (n r j : ℕ) (X Z : Finset ℕ) (u : ℕ) (W : Finset ℕ) : Prop :=
  W ∈ layer (initialN n) r ∧ j ∈ W ∧ u ∈ W ∧ ¬Disjoint W (X \ Z) ∧
  ¬Disjoint W ((initialN n \ insert j X) \ Z) ∧ Disjoint W Z

lemma forced_common {n r i j u v : ℕ} {X Z W : Finset ℕ}
    (p : choices n i j X Z v u) (w : admissibleW n r j X Z u W) :
    let U' := insert u (Z.erase v)
    let U := insert j (U'.erase i)
    let W' := insert i (W.erase j)
    u ∈ W' ∩ U := by
  have un := (mem_sdiff.mp p.2.2.2.1).2
  have uj : u ≠ j := fun e => un (e.symm ▸ mem_insert_self _ _)
  have ui : u ≠ i := fun e => un (mem_insert_of_mem (e.symm ▸ p.1))
  exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨uj,w.2.2.1⟩),
    mem_insert_of_mem (mem_erase.mpr ⟨ui,mem_insert_self _ _⟩)⟩

-- The useful conclusion U' ∈ G' holds, but U belongs to G' precisely
-- when U' equals the original distinguished set. No W is needed for this.
lemma successor_exact {n r i j u v : ℕ} {X Z : Finset ℕ} {F : Finset (Finset ℕ)}
    (h : centerCase n r i j X F) (hz : Z ∈ F \ hilton n r j X)
    (c : choices n i j X Z v u) :
    let U' := insert u (Z.erase v)
    let U := insert j (U'.erase i)
    U' ∈ F ∧ (U ∈ F ↔ U' = X) := by
  have hf := center_form h
  obtain ⟨_,_,hj,hi,ne,hx,hjx,hix,hu,_⟩ := h
  obtain ⟨iz,jz,hv,hy,cond⟩ := c
  obtain ⟨vi,vz⟩ := mem_erase.mp hv
  obtain ⟨un,uz⟩ := mem_sdiff.mp hy
  rw [mem_insert,not_or] at uz
  let A := insert u (Z.erase v)
  have ha : A ∈ layer (initialN n) r :=
    replace_layer (hu (mem_sdiff.mp hz).1) vz uz.2 un
  have ia : i ∈ A := mem_insert_of_mem (mem_erase.mpr ⟨vi.symm,iz⟩)
  have ja : j ∉ A := by simp [A,Ne.symm uz.1,jz]
  have meet : ¬Disjoint A (insert j (X.erase i)) := by
    obtain ⟨hzf,_⟩ := mem_sdiff.mp hz
    rw [hf,mem_hilton] at hzf
    rcases hzf with he|⟨_,_,hg⟩
    · exact (jz (he.symm ▸ mem_insert_self _ _)).elim
    obtain ⟨t,ht,ht'⟩ := not_disjoint_iff.mp hg
    have htX := mem_erase.mp ((mem_insert.mp ht').resolve_left (fun e => jz (e ▸ ht)))
    by_contra dis
    have vu : t = v := by
      by_contra hn
      exact disjoint_left.mp dis (mem_insert_of_mem (mem_erase.mpr ⟨hn,ht⟩)) ht'
    subst t
    have eq : Z ∩ X = {i,v} := by
      ext a
      rw [mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨p,q⟩
        by_contra! h
        exact disjoint_left.mp dis
          (mem_insert_of_mem (mem_erase.mpr ⟨h.2,p⟩))
          (mem_insert_of_mem (mem_erase.mpr ⟨h.1,q⟩))
      rintro (rfl|rfl)
      · exact ⟨iz,hix⟩
      · exact ⟨vz,htX.2⟩
    have ui : u ≠ i := fun e => uz.2 (e.symm ▸ iz)
    exact disjoint_left.mp dis (mem_insert_self _ _)
      (mem_insert_of_mem (mem_erase.mpr ⟨ui,cond eq⟩))
  change A ∈ F ∧ (insert j (A.erase i) ∈ F ↔ A = X)
  rw [hf]
  refine ⟨mem_hilton.mpr (.inr ⟨ha,ia,meet⟩),?_⟩
  have abs : i ∉ insert j (A.erase i) := by simp [ne]
  rw [mem_hilton,← swap_one ia ja,← swap_one hix hjx]
  rw [(swapS_twice i j).eq_iff,swapS_twice]
  constructor
  · rintro (e|⟨_,h,_⟩)
    · exact e
    rw [swap_one ia ja] at h
    exact (abs h).elim
  exact Or.inl

-- The full assertion at L487-495 is about the existence of W with
-- all these properties, for any admissible choice of the exchange.
def claim_3 : Prop :=
  ∀ n r i j : ℕ, ∀ X F, centerCase n r i j X F →
    ∀ Z ∈ F \ hilton n r j X, ∀ v u, choices n i j X Z v u →
    let U' := insert u (Z.erase v)
    let U := insert j (U'.erase i)
    ∃ W, admissibleW n r j X Z u W ∧ W ∈ hilton n r j X ∧
      let W' := insert i (W.erase j)
      W' ∈ F ∧ Disjoint W' U ∧ U ∉ F ∧ U' ∈ F

lemma newTriple : ({2,3,5} : Finset ℕ) ∈ swapF 2 1 (modelH 7 3) \ modelH 7 3 := by
  refine mem_sdiff.mpr ⟨in_swapF.mpr (mem_hilton.mpr (.inr
    ⟨in_layer.mpr (by decide +kernel),by decide,by decide +kernel⟩)),?_⟩
  intro ha
  rcases mem_hilton.mp ha with he|h
  · exact (by decide +kernel : ({2,3,5} : Finset ℕ) ≠ specialC 3) he
  exact (by decide : 1 ∉ ({2,3,5} : Finset ℕ)) h.2.1

lemma case4_example :
    admissibleW 7 3 1 (specialC 3) {2,3,5} 4 {1,4,6} ∧
    ({1,4,6} : Finset ℕ) ∈ modelH 7 3 ∧
    ({2,4,6} : Finset ℕ) ∈ swapF 2 1 (modelH 7 3) ∧
    ({1,3,4} : Finset ℕ) ∈ swapF 2 1 (modelH 7 3) ∧
    ({2,3,4} : Finset ℕ) ∈ swapF 2 1 (modelH 7 3) := by
  refine ⟨?_,mem_hilton.mpr (.inr ?_),in_swapF.mpr (mem_hilton.mpr (.inr ?_)),
    in_swapF.mpr (mem_hilton.mpr (.inl ?_)),in_swapF.mpr (mem_hilton.mpr (.inr ?_))⟩
  · unfold admissibleW
    decide +kernel
  all_goals decide +kernel

theorem refute_claim_3 : ¬claim_3 := by
  intro h
  have c : choices 7 2 1 (specialC 3) {2,3,5} 5 4 := by
    unfold choices
    decide +kernel
  obtain ⟨W,hw,_,_,hd,_,_⟩ := h _ _ _ _ _ _ center_ex _ newTriple 5 4 c
  have hu := mem_inter.mp (forced_common c hw)
  exact disjoint_left.mp hd hu.1 hu.2

end Audit.A9825
