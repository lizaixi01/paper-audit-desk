import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9805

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

theorem pick_inj (i j : ℕ) (F : Finset (Finset ℕ)) :
    Set.InjOn (pickMove i j F) ↑F := by
  rw [← card_image_iff,← move_image,moveF_card]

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

def earlierFact4 : Prop :=
  ∀ n a b : ℕ, ∀ F G, uniformFam n a F → uniformFam n b G → crossX F G →
    ∀ F' G', lexFam n a F' → lexFam n b G' → F'.card = F.card → G'.card = G.card →
    crossX F' G'

theorem prove_earlierFact4 : earlierFact4 := by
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
  exact ⟨L,M,hL,hM,eL,eM,prove_earlierFact4 n a b F G hf hg hx L M hL hM eL eM⟩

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

theorem core_cardX {n a j : ℕ} (hj : j ≤ a) (ha : a ≤ n) :
    (coreX n a j).card = (n-j).choose (a-j) := by
  have e : coreX n a j = traceX (initialN n) a (initialN j) (initialN j) := by
    ext; simp only [core_memX,traceX_mem,in_layer,inter_eq_right]
  rw [e,traceX_card (initial_mono (hj.trans ha)) (Subset.refl _) (by rw [initial_card]; exact hj),
    initial_card,initial_card]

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

def binX (n k : ℤ) : ℕ := if 0 ≤ k ∧ k ≤ n then n.toNat.choose k.toNat else 0

theorem binX_total {u v : ℕ} : binX u v = u.choose v := by
  by_cases h : v ≤ u
  · simp [binX,h]
  · simp [binX,h,Nat.choose_eq_zero_of_lt (not_le.mp h)]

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

theorem shift_div_allX {n k i j : ℕ} {F : Finset (Finset ℕ)}
    (hu : uniformFam n k F) (hi : meetsFam F)
    (hi' : i ∈ initialN n) (hj : j ∈ initialN n) :
    diversityX n F ≤ diversityX n (moveF i j F) + binX ((n : ℤ) - 3) ((k : ℤ) - 2) := by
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
  · have e : binX ((n : ℤ) - 3) ((k : ℤ) - 2) = (n-3).choose (k-2) := by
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

-- The first index in the paper is the destination. The compression
-- lemmas above instead take the source first. Tie the two definitions.
def shiftSet (i j : ℕ) (A : Finset ℕ) :=
  if j ∈ A ∧ i ∉ A then insert i (A.erase j) else A

def shiftFamily (i j : ℕ) (F : Finset (Finset ℕ)) :=
  F.image (shiftSet i j) ∪ F.filter (fun A => shiftSet i j A ∈ F)

theorem paper_shift (i j : ℕ) (F : Finset (Finset ℕ)) :
    shiftFamily i j F = moveF j i F := by
  have e : shiftSet i j = moveS j i := funext fun A => (move_formula j i A).symm
  unfold shiftFamily
  rw [e]
  ext A
  rw [mem_union,mem_image,mem_filter]
  constructor
  · rintro (⟨B,hB,rfl⟩ | h)
    · exact moved_in hB _ _
    · exact in_move.mpr (.inl h)
  intro h
  rcases in_move.mp h with h|h
  · exact .inr h
  · exact .inl h.2

theorem signed_boundaries :
    binX ((4 : ℤ) - 3) ((1 : ℤ) - 2) = 0 ∧
    binX ((2 : ℤ) - 3) ((2 : ℤ) - 2) = 0 ∧
    binX ((3 : ℤ) - 3) ((2 : ℤ) - 2) = 1 := by decide

-- [REPAIR] SAFE_GENERALIZATION: L224 says any i,j. Use the same
-- replacement and union of L76-80 even for i ≥ j. For i = j it is
-- the identity. No n > 2k hypothesis is required here, even though
-- the enclosing Theorem 2 at L199 works in that range. As usual for
-- cardinalities of layers, out-of-range binomial coefficients are zero.
def claim_1 : Prop :=
  ∀ n k : ℕ, ∀ F, uniformFam n k F → meetsFam F → ∀ i ∈ initialN n, ∀ j ∈ initialN n,
    (linkX F j).card ≤ (linkX F i).card →
    (diversityX n F : ℤ) - (diversityX n (shiftFamily i j F) : ℤ)
      ≤ (binX ((n : ℤ) - 3) ((k : ℤ) - 2) : ℤ)

theorem prove_claim_1 : claim_1 := by
  intro n k F hu hi i h₁ j h₂ _
  rw [paper_shift]
  have := shift_div_allX hu hi h₂ h₁
  omega

end Audit.A9805
