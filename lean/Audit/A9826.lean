import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9826

open Finset
open scoped symmDiff

def initialN (n : ℕ) : Finset ℕ := Icc 1 n

def layer (U : Finset ℕ) (r : ℕ) := powersetCard r U

def uniformFam (n r : ℕ) (F : Finset (Finset ℕ)) : Prop := F ⊆ layer (initialN n) r

def meetsFam (F : Finset (Finset ℕ)) : Prop :=
  ∀ ⦃A⦄, A ∈ F → ∀ ⦃B⦄, B ∈ F → ¬ Disjoint A B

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

def triangle (n : ℕ) (X : Finset ℕ) :=
  (layer (initialN n) 3).filter fun B => 2 ≤ (B ∩ X).card

def modelK (n : ℕ) := triangle n (initialN 3)

def ofTypeK (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∃ X ∈ layer (initialN n) 3, F = triangle n X

theorem mem_triangle {n : ℕ} {A X : Finset ℕ} :
    A ∈ triangle n X ↔ A ∈ layer (initialN n) 3 ∧ 2 ≤ (A ∩ X).card := mem_filter

theorem tri_meets {n : ℕ} {X : Finset ℕ} (hx : X.card = 3) : meetsFam (triangle n X) := by
  intro A ha B hb hd
  have ha' := (mem_triangle.mp ha).2
  have hb' := (mem_triangle.mp hb).2
  have hh : ((A ∩ X) ∪ (B ∩ X)).card ≤ X.card :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)] at hh
  omega

theorem modelK_type {n : ℕ} (hn : 3 ≤ n) : ofTypeK n (modelK n) :=
  ⟨initialN 3,in_layer.mpr ⟨initial_mono hn,initial_card 3⟩,rfl⟩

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

theorem swap_inter {i j : ℕ} {A X : Finset ℕ} :
    (swapS i j A ∩ swapS i j X).card = (A ∩ X).card := by
  rw [swapS,swapS,← image_inter _ _ (Equiv.swap i j).injective,
    card_image_of_injective _ (Equiv.swap i j).injective]

theorem swap_triangle {n i j : ℕ} (hi : i ∈ initialN n) (hj : j ∈ initialN n)
    (X : Finset ℕ) : swapF i j (triangle n X) = triangle n (swapS i j X) := by
  ext A
  rw [in_swapF,mem_triangle,mem_triangle,swap_layer hi hj,
    ← swap_inter (A := A) (i := i) (j := j) (X := swapS i j X),swapS_twice]

theorem swap_typeK {n i j : ℕ} {F : Finset (Finset ℕ)} (hi : i ∈ initialN n)
    (hj : j ∈ initialN n) (h : ofTypeK n F) : ofTypeK n (swapF i j F) := by
  obtain ⟨X,hx,rfl⟩ := h
  exact ⟨_,(swap_layer hi hj).mpr hx,swap_triangle hi hj X⟩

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

theorem favors_triangle {n i j : ℕ} {X : Finset ℕ}
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hx : X ∈ layer (initialN n) 3)
    (hle : scoreK X i ≤ scoreK X j) : favors i j (triangle n X) := by
  apply favors_from_inactive (n := n) (r := 3) (fun _ h => (mem_triangle.mp h).1)
  intro A ha
  obtain ⟨hi',hj'⟩ := ((activeK hj hi hx).mp ha).1
  simp [scoreK,hi',hj'] at hle

theorem move_triangle {n i j : ℕ} {X : Finset ℕ}
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hx : X ∈ layer (initialN n) 3) :
    moveF i j (triangle n X) =
      if scoreK X i ≤ scoreK X j then triangle n X else triangle n (swapS i j X) := by
  split
  · exact favors_keeps (favors_triangle hi hj hx (by assumption))
  rename_i h
  rw [favors_swaps (favors_triangle hj hi hx (le_of_not_ge h)),swap_triangle hi hj]

theorem modelK_shifted {n : ℕ} (hn : 3 ≤ n) : shiftedF n (modelK n) := by
  intro i j h0 h1 h2
  apply favors_keeps
  apply favors_triangle (in_initial.mpr (by omega)) (in_initial.mpr (by omega))
    (in_layer.mpr ⟨initial_mono hn,initial_card 3⟩)
  simp only [scoreK,in_initial]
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

def largePreimagesK : Prop :=
  ∀ n : ℕ, 2*3 < n → ∀ i ∈ initialN n, ∀ j ∈ initialN n, ∀ F : Finset (Finset ℕ),
    uniformFam n 3 F → ofTypeK n (moveF i j F) → ofTypeK n F

theorem refute_largePreimagesK : ¬ largePreimagesK := by
  intro h
  let A : Finset ℕ := {1,2,5}
  let B : Finset ℕ := {4,2,5}
  let C : Finset ℕ := {1,3,6}
  have hA : A ∈ modelK 7 := mem_triangle.mpr ⟨in_layer.mpr (by decide +kernel),by decide +kernel⟩
  have hB : B ∉ modelK 7 := fun h =>
    (by decide +kernel : ¬2 ≤ (B ∩ initialN 3).card) (mem_triangle.mp h).2
  have hC : C ∈ modelK 7 := mem_triangle.mpr ⟨in_layer.mpr (by decide +kernel),by decide +kernel⟩
  have he := pull_move (modelK_shifted (by decide : 3 ≤ 7) (by decide : 1 ≤ 1)
    (by decide : 1 < 4) (by decide)) hA hB (by rw [move_formula];decide +kernel)
  have hu : uniformFam 7 3 (modelK 7) := fun _ h => (mem_triangle.mp h).1
  have ht := h 7 (by decide) 4 (by decide) 1 (by decide) (pullOne _ A B)
    (pull_uniform hu (in_layer.mpr (by decide +kernel))) (by rw [he];exact modelK_type (by decide))
  have hbad := pull_fails (A := A) (B := B) hC (by decide +kernel) (by decide +kernel)
  apply hbad
  obtain ⟨X,hx,hg⟩ := ht
  rw [hg];exact tri_meets (in_layer.mp hx).2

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

def reading_36 : Prop :=
  ∀ n : ℕ, 2*3 < n → ∀ i ∈ initialN n, ∀ j ∈ initialN n, i ≠ j →
    ∀ X ∈ layer (initialN n) 3, j ∈ X → i ∉ X →
    ∀ F : Finset (Finset ℕ), uniformFam n 3 F → meetsFam F →
    moveF i j F = triangle n X → F ≠ triangle n X →
    F = triangle n (insert i (X.erase j)) ∧
    ∀ k l : ℕ, X = {j,k,l} → ∀ y ∈ initialN n \ X, {i,k,y} ∈ F \ triangle n X →
    ∀ w ∈ ((initialN n \ X).erase i).erase y, ∀ v ∈ ((initialN n \ X).erase i).erase w,
    Disjoint ({j,l,w} : Finset ℕ) {i,k,y} ∧ Disjoint ({j,k,v} : Finset ℕ) {i,l,w} ∧
    {i,l,w} ∈ F ∧ {i,k,v} ∈ F

theorem prove_reading_36 : reading_36 := by
  intro n hn i hi j hj hij X hx hjx hix F hu hm hg he
  have ht := (pre_linked (by omega : i ≠ j) hj hu hm hg (linkedK hn hi hj hx)).resolve_left he
  rw [swap_triangle hi hj,swap_other hix hjx] at ht
  refine ⟨ht,?_⟩
  intro k l hx' y hy hz w hw v hv
  have impossible : ∀ {a b : ℕ}, ({a,b} : Finset ℕ).card = 3 → False := by
    intro a b h
    have hl := card_le_two (a := a) (b := b)
    omega
  have hk := (in_layer.mp hx).2
  have hne : j ≠ k ∧ j ≠ l ∧ k ≠ l := by
    by_cases h1 : j = k
    · simp [hx',h1] at hk;exact (impossible hk).elim
    by_cases h2 : j = l
    · simp [hx',h2] at hk;exact (impossible hk).elim
    by_cases h3 : k = l
    · simp [hx',h3] at hk;exact (impossible hk).elim
    exact ⟨h1,h2,h3⟩
  have hiy : i ≠ y := by
    rintro rfl
    have hh := (in_layer.mp (hu (mem_sdiff.mp hz).1)).2
    simp at hh;exact impossible hh
  have hkl : k ∈ X ∧ l ∈ X := by rw [hx'];simp
  have hmem : ∀ a ∈ X.erase j, ∀ t ∈ (initialN n \ X).erase i, {i,a,t} ∈ F := by
    intro a ha t ht'
    obtain ⟨ht1,ht2⟩ := mem_erase.mp ht'
    obtain ⟨htu,htx⟩ := mem_sdiff.mp ht2
    have hau := (in_layer.mp hx).1 (mem_erase.mp ha).2
    have hia : i ≠ a := fun e => hix (e ▸ (mem_erase.mp ha).2)
    have hat : a ≠ t := fun e => htx (e ▸ (mem_erase.mp ha).2)
    rw [ht]
    apply mem_triangle.mpr
    refine ⟨in_layer.mpr ⟨insert_subset hi (insert_subset hau (singleton_subset_iff.mpr htu)),
      by simp [hia,hat,Ne.symm ht1]⟩,?_⟩
    rw [← card_pair hia]
    exact card_le_card (subset_inter (by simp) (by simp [ha]))
  refine ⟨?_,?_,hmem l (mem_erase.mpr ⟨Ne.symm hne.2.1,hkl.2⟩) w (mem_erase.mp hw).2,
    hmem k (mem_erase.mpr ⟨Ne.symm hne.1,hkl.1⟩) v (mem_erase.mp hv).2⟩ <;>
    simp only [hx',mem_sdiff,mem_erase,mem_insert,mem_singleton,
      disjoint_insert_left,disjoint_singleton_left] at hw hv hy hix ⊢ <;> grind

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

-- [REPAIR] L386: isolate the K-family clause, retaining both directions of different types. The H-family is separate.
def claim_1 : Prop :=
  ∀ n : ℕ, 6 < n → ∀ X ∈ layer (initialN n) 3, ∀ i ∈ initialN n, ∀ j ∈ initialN n,
    ( (i ∈ X ↔ j ∈ X) → articleMove i j (triangle n X) = triangle n X) ∧
    (¬(i ∈ X ↔ j ∈ X) → articleMove i j (triangle n X) = triangle n (swapS i j X))

-- An actual transposition is required only if i is inside and j outside.
lemma forward_K {n i j : ℕ} {X : Finset ℕ}
    (hi : i ∈ initialN n) (hj : j ∈ initialN n) (hx : X ∈ layer (initialN n) 3) :
    articleMove i j (triangle n X) =
    if i ∈ X ∧ j ∉ X then triangle n (swapS i j X) else triangle n X := by
  rw [articleMove_eq,move_triangle hi hj hx]
  by_cases a : i ∈ X <;> by_cases b : j ∈ X <;> simp [scoreK,a,b]

theorem refute_claim_1 : ¬claim_1 := by
  intro h
  have hi : 4 ∈ initialN 7 := by decide
  have hj : 1 ∈ initialN 7 := by decide
  have hx : initialN 3 ∈ layer (initialN 7) 3 := in_layer.mpr ⟨initial_mono (by decide),initial_card 3⟩
  have eq := (h 7 (by decide) _ hx 4 hi 1 hj).2 (by decide)
  rw [forward_K hi hj hx,ite_eq_right (by decide : ¬(4 ∈ initialN 3 ∧ 1 ∉ initialN 3))] at eq
  have he : ({1,2,5} : Finset ℕ) ∈ triangle 7 (initialN 3) :=
    mem_triangle.mpr ⟨in_layer.mpr (by decide +kernel),by decide +kernel⟩
  rw [eq] at he
  exact (by decide +kernel : ¬2 ≤ (({1,2,5} : Finset ℕ) ∩ swapS 4 1 (initialN 3)).card)
    (mem_triangle.mp he).2

-- [REPAIR] L390 means any preceding intersecting family in this proof. Intersection is used at L433 and L437.
-- [REPAIR] No j<i condition. See refute_largePreimagesK above for the reading without intersection.
def claim_2 : Prop :=
  ∀ n : ℕ, 6 < n → ∀ i ∈ initialN n, ∀ j ∈ initialN n,
    ∀ F : Finset (Finset ℕ), uniformFam n 3 F → meetsFam F →
    ofTypeK n (articleMove i j F) → ofTypeK n F

theorem prove_claim_2 : claim_2 := by
  unfold claim_2
  rw [articleMove_eq]
  exact prove_reading_15

-- If an inverse step changes the family in Case 4, it is the preimage
-- (not the image) that has core X-j+i. The printed G equality then fails.
lemma case4_K {n i j : ℕ} {X : Finset ℕ} {F : Finset (Finset ℕ)}
    (hn : 6 < n) (hi : i ∈ initialN n) (hj : j ∈ initialN n)
    (hx : X ∈ layer (initialN n) 3) (jx : j ∈ X) (ix : i ∉ X)
    (hu : uniformFam n 3 F) (hm : meetsFam F)
    (hs : moveF i j F = triangle n X) (ne : F ≠ triangle n X) :
    F = triangle n (insert i (X.erase j)) ∧
    triangle n X ≠ triangle n (insert i (X.erase j)) ∧ ofTypeK n F := by
  have e : i ≠ j := fun h => ix (h.symm ▸ jx)
  have a := (prove_reading_36 n hn i hi j hj e X hx jx ix F hu hm hs ne).1
  have k : ofTypeK n (moveF i j F) := ⟨X,hx,hs⟩
  exact ⟨a,fun eq => ne (a.trans eq.symm),prove_reading_15 n hn i hi j hj F hu hm k⟩

lemma distinct_obstructions {n i j k l y : ℕ} {X : Finset ℕ} {F : Finset (Finset ℕ)}
    (hi : i ∈ initialN n) (ix : i ∉ X) (hu : uniformFam n 3 F)
    (hz : ({i,k,y} : Finset ℕ) ∈ F) :
    i ∈ (initialN n \ X).erase y ∧ ¬Disjoint ({j,l,i} : Finset ℕ) {i,k,y} ∧
    ({i,l,i} : Finset ℕ) ∉ F ∧
    ∀ w v, ¬ Disjoint ({j,k,v} : Finset ℕ) {j,l,w} := by
  have bad (b : ℕ) : ({i,b,i} : Finset ℕ) ∉ F := by
    intro hb
    have a := (in_layer.mp (hu hb)).2
    rw [show ({i,b,i} : Finset ℕ) = {i,b} by ext; simp; tauto] at a
    have t := card_le_two (a := i) (b := b)
    omega
  have iy : i ≠ y := by rintro rfl; exact bad _ hz
  exact ⟨mem_erase.mpr ⟨iy,mem_sdiff.mpr ⟨hi,ix⟩⟩,
    not_disjoint_iff.mpr ⟨i,by simp,by simp⟩,bad l,
    fun w v => not_disjoint_iff.mpr ⟨j,by simp,by simp⟩⟩

def exchangesK18 (G F : Finset (Finset ℕ)) (Y Z : Finset ℕ) (i j k l y : ℕ) : Prop :=
  ∀ w ∈ Y.erase y,
    let W : Finset ℕ := {j,l,w}
    W ∈ G ∧ Disjoint W Z ∧ W ∉ F ∧ ({i,l,w} : Finset ℕ) ∈ F ∧
    ∀ v ∈ Y.erase w,
      let V : Finset ℕ := {j,k,v}
      V ∈ G ∧ Disjoint V W ∧ V ∉ F ∧ ({i,k,v} : Finset ℕ) ∈ F

theorem printed_exchange_obstruction18 {G F : Finset (Finset ℕ)} {Y Z : Finset ℕ}
    {i j k l y : ℕ} (hc : 2 ≤ Y.card) :
    ¬ exchangesK18 G F Y Z i j k l y := by
  intro h
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (Y.erase y).card by
    have := pred_card_le_card_erase (s := Y) (a := y)
    omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (Y.erase w).card by
    have := pred_card_le_card_erase (s := Y) (a := w)
    omega)
  have hd := ((h w hw).2.2.2.2 v hv).2.1
  exact disjoint_left.mp hd (mem_insert_self _ _) (mem_insert_self _ _)

-- [REPAIR] Read the final displayed family in L441 as the union of the new core and all triples meeting it twice.
-- [REPAIR] Keep the printed ranges for w and v including i. Retain G at L441 and V intersect W at L437 literally.
def claim_3 : Prop :=
  ∀ n : ℕ, 2*3 < n → ∀ i ∈ initialN n, ∀ j ∈ initialN n, i ≠ j →
    ∀ X ∈ layer (initialN n) 3, j ∈ X → i ∉ X →
    ∀ F : Finset (Finset ℕ), uniformFam n 3 F → meetsFam F →
    moveF i j F = triangle n X → F ≠ triangle n X →
    let G := triangle n X
    let Y := initialN n \ X
    ∃ (Z : Finset ℕ) (k l y : ℕ),
      let X' : Finset ℕ := {i,k,l}
      Z ∈ F \ G ∧ i ∈ Z ∧ j ∉ Z ∧ X = {j,k,l} ∧
      X ∈ G ∧ X' ∈ G ∧ Z ≠ X' ∧ insert j (Z.erase i) ∈ G ∧ y ∈ Y ∧
      Z = {i,k,y} ∧ exchangesK18 G F Y Z i j k l y ∧
      (∀ u ∈ Y, ({k,l,u} : Finset ℕ) ∈ G ∩ F) ∧
      G = triangle n X' ∧ ofTypeK n F

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have hi : 4 ∈ initialN 7 := by decide
  have hj : 1 ∈ initialN 7 := by decide
  have hx : initialN 3 ∈ layer (initialN 7) 3 := in_layer.mpr ⟨initial_mono (by decide),initial_card 3⟩
  have hu : uniformFam 7 3 (modelK 7) := fun _ h => (mem_triangle.mp h).1
  have hm : meetsFam (modelK 7) := tri_meets (initial_card 3)
  have hp := pull_all (favors_triangle hi hj hx (by decide))
  have hz : ({4,2,5} : Finset ℕ) ∈ swapF 4 1 (modelK 7) \ modelK 7 := by
    apply mem_sdiff.mpr
    refine ⟨in_swapF.mpr (mem_triangle.mpr ⟨in_layer.mpr (by decide +kernel),by decide +kernel⟩),?_⟩
    exact fun h => (by decide +kernel :
      ¬2 ≤ (({4,2,5} : Finset ℕ) ∩ initialN 3).card) (mem_triangle.mp h).2
  have he : swapF 4 1 (modelK 7) ≠ modelK 7 := by
    intro e
    exact (mem_sdiff.mp hz).2 (e ▸ (mem_sdiff.mp hz).1)
  obtain ⟨Z,k,l,y,_,_,_,_,_,_,_,_,_,_,hxy,_⟩ :=
    h 7 (by decide) 4 hi 1 hj (by decide) (initialN 3) hx (by decide) (by decide)
      _ (swap_uniform hi hj hu) (swap_meets hm) hp he
  exact printed_exchange_obstruction18 (by decide +kernel) hxy

end Audit.A9826
