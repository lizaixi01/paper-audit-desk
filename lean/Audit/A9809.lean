import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9809

open Finset
open scoped symmDiff

def initialN (n : ℕ) : Finset ℕ := Icc 1 n

def layer (U : Finset ℕ) (r : ℕ) := powersetCard r U

def uniformFam (n r : ℕ) (F : Finset (Finset ℕ)) : Prop := F ⊆ layer (initialN n) r

theorem in_initial {n x : ℕ} : x ∈ initialN n ↔ 1 ≤ x ∧ x ≤ n := mem_Icc

theorem initial_card (n : ℕ) : (initialN n).card = n := by simp [initialN,Nat.card_Icc]

theorem initial_mono {m n : ℕ} (h : m ≤ n) : initialN m ⊆ initialN n :=
  fun _ hu => in_initial.mpr ⟨(in_initial.mp hu).1,(in_initial.mp hu).2.trans h⟩

theorem in_layer {U A : Finset ℕ} {r : ℕ} :
    A ∈ layer U r ↔ A ⊆ U ∧ A.card = r := mem_powersetCard

def countAt (A : Finset ℕ) (t : ℕ) := (A ∩ initialN t).card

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

def binX (n k : ℤ) : ℕ := if 0 ≤ k ∧ k ≤ n then n.toNat.choose k.toNat else 0

theorem binX_total {u v : ℕ} : binX u v = u.choose v := by
  by_cases h : v ≤ u
  · simp [binX,h]
  · simp [binX,h,Nat.choose_eq_zero_of_lt (not_le.mp h)]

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

theorem binX_nonneg {n k : ℤ} (hn : 0 ≤ n) (hk : 0 ≤ k) :
    binX n k = n.toNat.choose k.toNat := by
  rw [← binX_total,Int.toNat_of_nonneg hn,Int.toNat_of_nonneg hk]

theorem nonempty_indicesX {n a b : ℕ} {F G : Finset (Finset ℕ)}
    (hn : a+b ≤ n) (hf : uniformFam n a F) (hg : uniformFam n b G)
    (hx : crossX F G) (hF : F.Nonempty) (hb : 1 ≤ b) (j : ℕ) (_hj : 1 ≤ j)
    (h : let u := binX ((n : ℤ) - (j : ℤ)) ((a : ℤ) - (j : ℤ))
        (a < b ∧ u ≤ F.card) ∨
        (b ≤ a ∧ u ≤ F.card ∧ F.card ≤ binX ((n : ℤ) + (b : ℤ) - 1 - (a : ℤ)) ((b : ℤ) - 1)
          + binX ((n : ℤ) + (b : ℤ) - 2 - (a : ℤ)) ((b : ℤ) - 1)) ∨
        (b ≤ a ∧ binX ((n : ℤ) - (a : ℤ) + (b : ℤ) - 3) ((b : ℤ) - 3)
          + binX ((n : ℤ) - (a : ℤ) + (b : ℤ) - 4) ((b : ℤ) - 3) ≤ F.card ∧ F.card ≤ u)) :
    F.card + G.card + binX ((n : ℤ) - (j : ℤ)) b ≤ n.choose b + binX ((n : ℤ) - (j : ℤ)) ((a : ℤ) - (j : ℤ)) := by
  have hu : binX ((n : ℤ) + (b : ℤ) - 1 - (a : ℤ)) ((b : ℤ) - 1) + binX ((n : ℤ) + (b : ℤ) - 2 - (a : ℤ)) ((b : ℤ) - 1) =
      upperX n a b := by
    rw [binX_nonneg (by omega) (by omega),binX_nonneg (by omega) (by omega)]
    unfold upperX
    congr 2 <;> omega
  dsimp only at h
  rw [hu] at h
  have hfc := card_pos.mpr hF
  by_cases hja : j ≤ a
  · have hE : binX ((n : ℤ) - (j : ℤ)) ((a : ℤ) - (j : ℤ)) = (n-j).choose (a-j) := by
      rw [binX_nonneg (by omega) (by omega)];congr 1 <;> omega
    have hB : binX ((n : ℤ) - (j : ℤ)) b = (n-j).choose b := by
      rw [binX_nonneg (by omega) (by omega)];congr 1; omega
    rw [hE] at h
    rw [hB,hE]
    rcases h with ⟨e,h⟩|⟨e,h,h'⟩|⟨e,h,h'⟩
    · exact point_oneX hn hja hf hg hx e h
    · exact point_twoX hn hja hf hg hx e hb h h'
    by_cases h3 : 3 ≤ b
    · have hlow : lowerX n a b =
          binX ((n : ℤ) - (a : ℤ) + (b : ℤ) - 3) ((b : ℤ) - 3) + binX ((n : ℤ) - (a : ℤ) + (b : ℤ) - 4) ((b : ℤ) - 3) := by
        rw [binX_nonneg (by omega) (by omega),binX_nonneg (by omega) (by omega)]
        unfold lowerX
        congr 2 <;> omega
      exact point_threeX hn hja hf hg hx e h3 h' (hlow.trans_le h)
    exact point_three_smallX hn hja hf hg hx hb (by omega) h' hfc
  have h0 : binX ((n : ℤ) - (j : ℤ)) ((a : ℤ) - (j : ℤ)) = 0 := by
    exact ite_eq_right (by omega : ¬(0 ≤ (a:ℤ)-(j:ℤ) ∧ (a:ℤ)-(j:ℤ) ≤ (n:ℤ)-(j:ℤ)))
  rw [h0] at h ⊢
  have hc : (n-a).choose (a-a) ≤ F.card := by simpa using hfc
  have ht : boundX n a b a F G := by
    rcases h with ⟨e,_⟩|⟨e,_,h'⟩|⟨_,_,h'⟩
    · exact point_oneX hn le_rfl hf hg hx e hc
    · exact point_twoX hn le_rfl hf hg hx e hb hc h'
    omega
  have hb : binX ((n : ℤ) - (j : ℤ)) b ≤ (n-a-1).choose b := by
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

-- Separately, the abstract (L45) discusses non-empty
-- cross-intersecting families. Only F needs to be nonempty, not G.
-- For the usual, nonnegative binomial indices there is no additional
-- premise at all: see index_range_proofX above, covering all three cases.
-- In extending the result beyond those indices, use zero outside the
-- layer range. This avoids inferring anything from truncated subtraction.
def nonemptyVersion : Prop :=
  ∀ n a b : ℕ, a+b ≤ n → ∀ F G, uniformFam n a F → uniformFam n b G → crossX F G → F.Nonempty →
    ∀ j : ℕ, 1 ≤ j →
    let u := binX ((n : ℤ) - (j : ℤ)) ((a : ℤ) - (j : ℤ))
    ((a < b ∧ u ≤ F.card) ∨
      (b ≤ a ∧ u ≤ F.card ∧ F.card ≤ binX ((n : ℤ) + (b : ℤ) - 1 - (a : ℤ)) ((b : ℤ) - 1)
        + binX ((n : ℤ) + (b : ℤ) - 2 - (a : ℤ)) ((b : ℤ) - 1)) ∨
      (b ≤ a ∧ binX ((n : ℤ) - (a : ℤ) + (b : ℤ) - 3) ((b : ℤ) - 3)
        + binX ((n : ℤ) - (a : ℤ) + (b : ℤ) - 4) ((b : ℤ) - 3) ≤ F.card ∧ F.card ≤ u)) →
    F.card + G.card + binX ((n : ℤ) - (j : ℤ)) b ≤ n.choose b + u

theorem nonempty_bound : nonemptyVersion := by
  intro n a b hn F G hf hg hx hF j hj
  by_cases hb : 1 ≤ b
  · exact nonempty_indicesX hn hf hg hx hF hb j hj
  have eb : b = 0 := by omega
  subst b
  have eg : G = ∅ := by
    by_contra h
    obtain ⟨A,ha⟩ := hF
    obtain ⟨B,hB⟩ := nonempty_iff_ne_empty.mpr h
    have eB := card_eq_zero.mp (in_layer.mp (hg hB)).2
    exact hx A ha B hB (by rw [eB]; simp)
  have out : ∀ z : ℤ, binX z (((0 : ℕ) : ℤ) - 1) = 0 := by
    intro z
    simp [binX]
  have single : binX ((n : ℤ) - (j : ℤ)) (0 : ℕ) ≤ 1 := by
    simp [binX]
    split <;> decide
  intro u h
  rw [eg,card_empty,Nat.choose_zero_right]
  rcases h with ⟨lt,_⟩|⟨_,_,ub⟩|⟨_,_,ub⟩
  · omega
  · rw [out,out] at ub
    omega
  · omega

-- In Point 3 take a=b=j=2 and n=5. The size threshold at L139 counts
-- pairs containing {1,2,3} or {1,2,4}. No pair can do so. Both terms
-- also vanish when written with their complementary nonnegative indices.
def pairs5 := layer (initialN 5) 2

theorem actual_lower_count :
    (pairs5.filter fun A => initialN 3 ⊆ A ∨ (initialN 2 ⊆ A ∧ 4 ∈ A)) = ∅ ∧
    binX 2 (-1) = Nat.choose 2 3 ∧ binX 1 (-1) = Nat.choose 1 2 ∧
    binX 2 (-1) + binX 1 (-1) = 0 := by decide

theorem point3_extremal (F G : Finset (Finset ℕ)) (hf : uniformFam 5 2 F)
    (hg : uniformFam 5 2 G) (hx : crossX F G) (c : F.card ≤ 1) :
    F.card + G.card ≤ 10 ∧ (10 ≤ F.card + G.card → F = ∅) := by
  rcases F.eq_empty_or_nonempty with rfl|h
  · have u := card_le_card hg
    rw [layer,card_powersetCard,initial_card] at u
    have n : Nat.choose 5 2 = 10 := by decide
    rw [n] at u
    simp only [card_empty, zero_add]
    exact ⟨u,fun _ => trivial⟩
  have u := nonempty_bound 5 2 2 (by decide) F G hf hg hx h 2 (by decide)
    (Or.inr (Or.inr ⟨le_rfl,by change 0 ≤ F.card; exact Nat.zero_le _,c⟩))
  change F.card + G.card + 3 ≤ 10 + 1 at u
  omega

-- In L189 the first missing pair is {1,2}, t=4, L={3,4}. The proposed
-- exchange removes {3,4} but still leaves {3,5} disjoint from {1,2}.
def bucket5 (B : Finset ℕ) := pairs5.filter fun A => A ∩ initialN 4 = B

theorem failed_exchange :
    ¬crossX ((∅ : Finset (Finset ℕ)) ∪ bucket5 {1,2})
      (pairs5 \ bucket5 {3,4}) := by
  intro h
  exact h {1,2} (by decide) {3,5} (by decide) (by decide)

-- [REPAIR] CONSERVATIVE_NARROWING: interpret out-of-range binomial
-- layer sizes as zero. At the witness this is also the cardinality in
-- L139, as proved in actual_lower_count. L116 and L131 do not require
-- nonempty families. nonempty_bound proves all three cases if F is
-- nonempty as suggested by the abstract. index_range_proofX covers
-- every pair of families on the ordinary nonnegative index domain.
def claim_1 : Prop :=
  ∀ n a b : ℕ, a+b ≤ n → ∀ F G, uniformFam n a F → uniformFam n b G → crossX F G →
    ∀ j : ℕ, 1 ≤ j →
    let u := binX ((n : ℤ) - (j : ℤ)) ((a : ℤ) - (j : ℤ))
    ((a < b ∧ u ≤ F.card) ∨
      (b ≤ a ∧ u ≤ F.card ∧ F.card ≤ binX ((n : ℤ) + (b : ℤ) - 1 - (a : ℤ)) ((b : ℤ) - 1)
        + binX ((n : ℤ) + (b : ℤ) - 2 - (a : ℤ)) ((b : ℤ) - 1)) ∨
      (b ≤ a ∧ binX ((n : ℤ) - (a : ℤ) + (b : ℤ) - 3) ((b : ℤ) - 3)
        + binX ((n : ℤ) - (a : ℤ) + (b : ℤ) - 4) ((b : ℤ) - 3) ≤ F.card ∧ F.card ≤ u)) →
    F.card + G.card + binX ((n : ℤ) - (j : ℤ)) b ≤ n.choose b + u

theorem refute_claim_1 : ¬claim_1 := by
  intro h
  have he := h 5 2 2 (by decide) ∅ (layer (initialN 5) 2)
    (empty_subset _) (Subset.refl _) (by simp [crossX]) 2 (by decide)
    (Or.inr (Or.inr ⟨le_rfl,by decide,by decide⟩))
  rw [card_empty,layer,card_powersetCard,initial_card] at he
  revert he; decide

end Audit.A9809
