import Audit.A4292
import Audit.A4292s46

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5811

open Audit.A4292.Friedman0405020WalkReadback Audit.A4292s46 Finset
open scoped Classical
variable {s m k n d v b : ℕ}

-- A true bit labels opposite directions in the two encodings.
def flip17 (e : Fin s ≃ Fin (d/2)) : Word s k ≃ WordD d k where
  toFun w i := (e (w i).1,!(w i).2)
  invFun w i := (e.symm (w i).1,!(w i).2)
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

def draws17 (e : Fin s ≃ Fin (d/2)) :
    (Fin s → Equiv.Perm (Fin n)) ≃ SymDraw d n :=
  Equiv.arrowCongr e (Equiv.refl _)

theorem flipConstraint17 (e : Fin s ≃ Fin (d/2)) (w : Word s k) (t : Itinerary n k)
    (g : Fin s → Equiv.Perm (Fin n)) :
    follows (flip17 (d:=d) e w) t (draws17 (d:=d) e g) ↔
      ∀ i, g (w i).1 (source w t i) = target w t i := by
  unfold follows
  apply forall_congr'
  intro i
  cases h : (w i).2 <;>
    simp [draws17,flip17,entry,exitPos,source,target,h,Equiv.arrowCongr]

theorem chance17 (e : Fin s ≃ Fin (d/2)) (w : Word s k) (t : Itinerary n k) :
    chance (flip17 (d:=d) e w) t = walkProbability w t := by
  let T := fun j => ↥(satisfying w t j)
  let V := {g : SymDraw d n // follows (flip17 (d:=d) e w) t g}
  let f : (∀ j, T j) → V := fun p =>
    ⟨draws17 (d:=d) e (fun j => (p j).val),(flipConstraint17 e w t _).mpr
      (fun i => (mem_filter.mp (p (w i).1).property).2 i (by simp [stepPositions]))⟩
  let inv : V → (∀ j, T j) := fun z j =>
    ⟨(draws17 (d:=d) e).symm z.val j,mem_filter.mpr ⟨mem_univ _,by
      intro i hi
      have h := (flipConstraint17 e w t ((draws17 (d:=d) e).symm z.val)).mp
        (by rw [Equiv.apply_symm_apply]; exact z.property) i
      rw [(mem_filter.mp hi).2] at h
      exact h⟩⟩
  let eq : V ≃ (∀ j, T j) := {
    toFun := inv
    invFun := f
    left_inv z := Subtype.ext ((draws17 (d:=d) e).apply_symm_apply z.val)
    right_inv p := by
      funext j
      apply Subtype.ext
      exact congrFun ((draws17 (d:=d) e).symm_apply_apply (fun i => (p i).val)) j
  }
  have hh := Fintype.card_congr eq
  unfold V T at hh
  rw [Fintype.card_subtype,Fintype.card_pi] at hh
  simp only [Fintype.card_coe] at hh
  have hd := Fintype.card_congr (draws17 (n:=n) (d:=d) e)
  unfold chance walkProbability
  rw [hh,← hd,prod_div_distrib,Nat.cast_prod]
  simp [Fintype.card_perm]


open Audit.A4292.Friedman0405020LateReadback
abbrev TypedForm17 := Audit.A4292.Friedman0405020WalkReadback.Form

theorem sameShape17 {t : Itinerary n k} {u : Itinerary m k} :
    shape t = shape u ↔ ∀ i j, t i = t j ↔ u i = u j := by
  simp only [shape,funext_iff,eq_iff_iff]

theorem rows17 {α : Type} (t : Itinerary n k) (f : α → Fin (k+1)) (S : Finset α) :
    Nat.card ((fun i => shape t (f i)) '' (S : Set α)) = (S.image (fun i => t (f i))).card := by
  let g := fun v (j : Fin (k+1)) => v = t j
  have h : Set.InjOn g ↑(S.image (fun i => t (f i))) := by
    intro a ha b _ he
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact ((congrFun he (f i)).mp rfl).symm
  rw [← card_image_of_injOn h, image_image]
  change Nat.card ((fun i => shape t (f i)) '' (S : Set α)) =
    (S.image (fun i => shape t (f i))).card
  rw [← coe_image]
  rw [Nat.card_coe_set_eq,Set.ncard_coe_finset]

theorem verts17 (t : Itinerary n k) : vertices (shape t) = visited t := by
  simpa [vertices,visited] using rows17 t id univ

theorem liftShape17 (t : Itinerary v k) (a : Fin v ↪ Fin n) :
    shape (a ∘ t) = shape t :=
  sameShape17.mpr (fun _ _ => a.injective.eq_iff)

theorem surj17 (F : TypedForm17 s v b) (T : FormWalk v b k) (h : F.legal T) :
    Function.Surjective T.1 := by
  obtain ⟨f,_,hf⟩ := h.2.2.1
  exact fun i => ⟨f i,(hf i).1⟩

theorem desc17 (h : v ≤ n) :
    (n.descFactorial v : ℝ) = (n.factorial : ℝ) / (n-v).factorial := by
  apply (eq_div_iff (by positivity : ((n-v).factorial : ℝ) ≠ 0)).mpr
  rw [mul_comm,← Nat.cast_mul,Nat.factorial_mul_descFactorial h]

def add17 (w : Word s k) : Word (s+1) k :=
  fun i => ((w i).1.castSucc,(w i).2)

theorem steps17 (w : Word s k) (j : Fin s) :
    stepPositions (add17 w) j.castSucc = stepPositions w j := by
  ext i
  simp [stepPositions,add17]

theorem last17 (w : Word s k) : stepPositions (add17 w) (Fin.last s) = ∅ := by
  ext i
  simp [stepPositions,add17]

theorem unused17 (w : Word s k) (t : Itinerary n k) :
    walkProbability (add17 w) t = walkProbability w t := by
  have hz : ((n.factorial : ℝ)) ≠ 0 := by positivity
  unfold walkProbability
  rw [Fin.prod_univ_castSucc]
  have he (j : Fin s) : satisfying (add17 w) t (j.castSucc) = satisfying w t j := by
    ext p
    simp only [satisfying,mem_filter]
    rw [steps17]
    rfl
  have hh : satisfying (add17 w) t (Fin.last s) = univ := by
    ext p
    simp [satisfying,last17]
  simp [he,hh,Fintype.card_perm,hz]

theorem extend17 (w : Word s k) (t : Itinerary v k) (a : Fin v ↪ Fin n)
    (hp : 0 < walkProbability w t) : 0 < walkProbability w (a ∘ t) := by
  obtain ⟨p,hp⟩ := (positiveConstraints24 (w,t)).mp hp
  apply (positiveConstraints24 (w,a ∘ t)).mpr
  refine ⟨fun j => (p j).viaEmbedding a,?_⟩
  change walkConstraints24 _ (liftWalk24 (w,t) a)
  intro i
  rw [liftSource24,liftTarget24,Equiv.Perm.viaEmbedding_apply]
  exact congrArg a (hp i)


abbrev Alphabet17 (s d : ℕ) := Fin s ↪ Fin (d/2)

def coded17 (a : Alphabet17 s d) (w : Word s k) : WordD d k :=
  fun i => (a (w i).1,!(w i).2)

theorem codedInj17 (a : Alphabet17 s d) : Function.Injective (coded17 (k:=k) a) := by
  intro w z he
  funext i
  simpa [coded17,Prod.ext_iff] using congrFun he i

def code17 (a : Alphabet17 s d) (x : WalkPair s n k) : WordD d k × Shape k :=
  (coded17 a x.1,shape x.2)

theorem liftCode17 (a : Alphabet17 s d) (x : WalkPair s v k) (e : Fin v ↪ Fin n) :
    code17 a (liftWalk24 x e) = code17 a x := Prod.ext rfl (liftShape17 _ _)

theorem liftPos17 (x : WalkPair s v k) (e : Fin v ↪ Fin n) :
    0 < walkProbability (liftWalk24 x e).1 (liftWalk24 x e).2 ↔
      0 < walkProbability x.1 x.2 := by
  refine ⟨?_,extend17 x.1 x.2 e⟩
  intro h
  obtain ⟨p,hp⟩ := (positiveConstraints24 (liftWalk24 x e)).mp h
  exact restrictPositive24 x e p hp

theorem place17 (a : Alphabet17 s d) (x : WalkPair s v k) (y : WalkPair s n k)
    (ht : Function.Surjective x.2) (h : code17 a y = code17 a x) :
    ∃ e : Fin v ↪ Fin n, liftWalk24 x e = y := by
  have hw : x.1 = y.1 := codedInj17 a (congrArg Prod.fst h.symm)
  have hu := sameShape17.mp (show shape y.2 = shape x.2 from congrArg Prod.snd h)
  choose g hg using ht
  let e : Fin v ↪ Fin n := ⟨y.2 ∘ g, fun i j hij =>
    (hg i).symm.trans (((hu (g i) (g j)).mp hij).trans (hg j))⟩
  exact ⟨e,Prod.ext hw (funext (fun i => (hu _ _).mpr (hg (x.2 i))))⟩

-- A collection and a family represent the same set of codes at this length.
def same17 (a : Alphabet17 s d) (W : Collection s) (V : Family d) (k : ℕ) : Prop :=
  ∀ z : WordD d k × Shape k, V k z.1 z.2 ↔
    ∃ m : ℕ, ∃ x : WalkPair s m k, x ∈ W m k ∧ code17 a x = z

def contains17 (W : Collection s) (a : Alphabet17 s d) (z : WordD d k × Shape k)
    (G : Forms24 s) : Prop :=
  G.2.2.isForm ∧ ∃ T : FormWalk G.1 G.2.1 k, G.2.2.legal T ∧
    G.2.2.trace T ∈ W G.1 k ∧ code17 a (G.2.2.trace T) = z

theorem canonical17 {W : Collection s} (hf : feasibleCollection W)
    (hs : symmetricCollection W) (hi : invariantCollection W)
    (x : WalkPair s n k) (hx : x ∈ W n k) (a : Alphabet17 s d) :
    contains17 W a (code17 a x) ⟨_,_,numberedForm24 x⟩ := by
  obtain ⟨p,hp⟩ := (positiveConstraints24 x).mp (hf n k x hx)
  let c := (numberedForm24 x).trace (numberedWalk24 x)
  let t := naming24 x.2
  have he : liftWalk24 c t = x := liftNumbered24 x
  have hc : 0 < walkProbability c.1 c.2 := (liftPos17 c t).mp (by rw [he]; exact hf n k x hx)
  refine ⟨numberedIsForm24 hp,numberedWalk24 x,numberedLegal24 hp,?_,?_⟩
  · exact (selectedLift24 hs hi c t hc).mp (he.symm ▸ hx)
  · exact (liftCode17 a c t).symm.trans (congrArg (code17 a) he)

theorem recover17 {W : Collection s} {a : Alphabet17 s d} {G : Forms24 s}
    {x : WalkPair s n k} (h : contains17 W a (code17 a x) G) :
    (⟨_,_,numberedForm24 x⟩ : Forms24 s) = G := by
  obtain ⟨hF,T,hT,_,he⟩ := h
  obtain ⟨i,hi⟩ := place17 a _ x (surj17 _ T hT) he.symm
  exact (congrArg (fun z : WalkPair s n k => (⟨_,_,numberedForm24 z⟩ : Forms24 s))
    hi.symm).trans (numberedFormSpecialization24 hF hT i)

theorem sameChoice17 {W : Collection s} (hf : feasibleCollection W)
    (hs : symmetricCollection W) (hi : invariantCollection W) {a : Alphabet17 s d}
    {V : Family d} (h : same17 a W V k) {z : WordD d k × Shape k} (hz : V k z.1 z.2) :
    ∃! G, contains17 W a z G := by
  obtain ⟨m,x,hx,rfl⟩ := (h z).mp hz
  exact ⟨_,canonical17 hf hs hi x hx a,fun _ hG => (recover17 hG).symm⟩

theorem uniqueTrace17 {F : TypedForm17 s v b} (hF : F.isForm) {T U : FormWalk v b k}
    (hT : F.legal T) (hU : F.legal U) (a : Alphabet17 s d)
    (h : code17 a (F.trace T) = code17 a (F.trace U)) : F.trace T = F.trace U := by
  obtain ⟨e,he⟩ := place17 a _ _ (surj17 _ T hT) h.symm
  let I := Function.Embedding.refl (Fin v)
  have hl : liftWalk24 (F.trace T) e = liftWalk24 (F.trace U) I := he
  obtain ⟨hv,_,_,_,hn⟩ := readSpecialization24 hF hT e
  obtain ⟨hu,_,_,_,hm⟩ := readSpecialization24 hF hU I
  have hi : e = I := by
    apply Function.Embedding.ext
    intro i
    exact (hn i).symm.trans ((matchingNaming24 hl hv hu i).trans (hm i))
  rw [hi] at he
  exact he

noncomputable def picked17 (V : Family d) (k : ℕ) : Finset (WordD d k × Shape k) :=
  univ.filter fun z => V k z.1 z.2

theorem pickedMem17 {V : Family d} {z : WordD d k × Shape k} :
    z ∈ picked17 V k ↔ V k z.1 z.2 := by simp [picked17]

theorem grouping17 {α β : Type} [DecidableEq β] (S : Finset α)
    (f : α → β) (g : β → ℝ) :
    (∑ y ∈ S.image f, ((S.filter fun x => f x = y).card : ℝ) * g y) =
      ∑ x ∈ S, g (f x) := by
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to
    (fun i hi => mem_image_of_mem f (show i ∈ S from hi)) (fun x => g (f x)))
  apply sum_congr rfl
  intro y _
  symm
  refine Eq.trans (sum_congr rfl (g:=fun _ => g y) (fun i hi => congrArg g (mem_filter.mp hi).2)) ?_
  simp

theorem count17 {W : Collection s} {a : Alphabet17 s d} {V : Family d}
    (h : same17 a W V k) (f : WordD d k × Shape k → Forms24 s)
    (hh : ∀ z ∈ picked17 V k, ∀ G, contains17 W a z G ↔ f z = G)
    (F : TypedForm17 s v b) (hF : F.isForm) :
    F.classCount W k = ((picked17 V k).filter fun z => f z = ⟨v,b,F⟩).card := by
  unfold Audit.A4292.Friedman0405020WalkReadback.Form.classCount
  apply card_bij (fun x _ => code17 a x)
  · intro x hx
    obtain ⟨ht,hm⟩ := mem_filter.mp hx
    obtain ⟨T,hT,rfl⟩ := mem_image.mp ht
    have hp := pickedMem17.mpr ((h _).mpr ⟨_,_,hm,rfl⟩)
    exact mem_filter.mpr ⟨hp,(hh _ hp _).mp ⟨hF,T,(mem_filter.mp hT).2,hm,rfl⟩⟩
  · intro x hx y hy he
    obtain ⟨T,hT,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    obtain ⟨U,hU,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
    exact uniqueTrace17 hF (mem_filter.mp hT).2 (mem_filter.mp hU).2 a he
  · intro z hz
    obtain ⟨hp,he⟩ := mem_filter.mp hz
    obtain ⟨_,T,hT,hm,ht⟩ := (hh z hp _).mpr he
    exact ⟨_,mem_filter.mpr ⟨mem_image_of_mem F.trace
      (show T ∈ F.legalWalks k from mem_filter.mpr ⟨mem_univ _,hT⟩),hm⟩,ht⟩

theorem processed17 (V : Family d) (k n : ℕ) :
    (∑ G ∈ formsAt V k, (Wcount V k G : ℝ) * Eform G n) =
      ∑ z ∈ picked17 V k, Eform (getForm z.1 z.2) n := by
  have hx := grouping17 (picked17 V k) (fun z => getForm z.1 z.2) (fun G => Eform G n)
  simpa only [Wcount,formsAt,picked17,filter_filter] using hx

-- The first occurrence of vertex x precedes that of vertex y exactly
-- when x < y. Consequently the numerical rank recovers the original Fin.
theorem rankRead17 {F : TypedForm17 s v b} {T : FormWalk v b k} (h : F.legal T)
    (i : Fin (k+1)) : rankV (shape T.1) i = (T.1 i).val := by
  obtain ⟨f,hf,hg⟩ := h.2.2.1
  rw [rankV,← Fin.card_Iio]
  symm
  apply card_bij (fun x _ => f x)
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _,fun l hl he => ?_,fun l he => ?_⟩
    · exact (not_le.mpr hl) ((hg x).2 l (he.trans (hg x).1))
    · exact lt_of_lt_of_le (hf (mem_Iio.mp hx)) ((hg (T.1 i)).2 l he)
  · exact fun _ _ _ _ he => hf.injective he
  · intro j hj
    obtain ⟨hu,hv⟩ := (mem_filter.mp hj).2
    have he : f (T.1 j) = j := by
      exact le_antisymm ((hg (T.1 j)).2 j rfl)
        (le_of_not_gt (fun hlt => hu _ hlt (hg _).1))
    exact ⟨T.1 j,mem_Iio.mpr (hf.lt_iff_lt.mp
      (he.symm ▸ hv _ (hg (T.1 i)).1 : f (T.1 j) < f (T.1 i))),he⟩

def arrow17 (a : Alphabet17 s d) (F : TypedForm17 s v b) (e : Fin b × Bool) : Triple d :=
  ((a (F.orientedLetter e).1,!(F.orientedLetter e).2),
    (F.orientedStart e).val,(F.orientedStart (e.1,!e.2)).val)

theorem stepRead17 (a : Alphabet17 s d) {F : TypedForm17 s v b} {T : FormWalk v b k}
    (h : F.legal T) (i : Fin k) :
    stepF (coded17 a (F.trace T).1) (shape T.1) i = arrow17 a F (T.2 i) := by
  rw [stepF,rankRead17 h,rankRead17 h]
  have he := h.2.1 i
  refine Prod.ext rfl ?_
  apply Prod.ext
  · exact congrArg Fin.val he.1
  · change (T.1 i.succ).val = (F.orientedStart ((T.2 i).1,!(T.2 i).2)).val
    rw [he.2]
    cases ht : (T.2 i).2 <;> simp [Audit.A4292.Friedman0405020WalkReadback.Form.orientedStart]

theorem arrowInj17 (a : Alphabet17 s d) {F : TypedForm17 s v b} (hF : F.isForm) :
    Function.Injective (arrow17 a F) := by
  intro x y h
  simp only [arrow17,Prod.mk.injEq,a.injective.eq_iff,Fin.val_inj] at h
  exact hF.1 (Prod.ext h.2.1 (Prod.ext h.1.1 (by simpa using congrArg Bool.not h.1.2)))

theorem arrowOpp17 (a : Alphabet17 s d) (F : TypedForm17 s v b) (e : Fin b × Bool) :
    opposite (arrow17 a F e) = arrow17 a F (e.1,!e.2) := by
  rcases e with ⟨i,c⟩
  cases c <;> simp [opposite,arrow17,
    Audit.A4292.Friedman0405020WalkReadback.Form.orientedLetter]

theorem unpaired17 (a : Alphabet17 s d) {F : TypedForm17 s v b} (hF : F.isForm)
    (i j : Fin b × Bool) :
    (arrow17 a F j ≠ arrow17 a F i ∧ arrow17 a F j ≠ opposite (arrow17 a F i)) ↔
      j.1 ≠ i.1 := by
  rw [arrowOpp17,Ne,Ne,(arrowInj17 a hF).eq_iff,(arrowInj17 a hF).eq_iff]
  rcases i with ⟨u,p⟩
  rcases j with ⟨v,q⟩
  cases p <;> cases q <;> simp

theorem edgeCount17 (a : Alphabet17 s d) {F : TypedForm17 s v b} (hF : F.isForm)
    {T : FormWalk v b k} (hT : F.legal T) (j : Fin (d/2)) :
    ((getForm (coded17 a (F.trace T).1) (shape T.1)).2.filter
      (fun r => r.1.1 == j)).length =
      (univ.filter fun r => a (F.label r).1 = j).card := by
  obtain ⟨g,hg,hg'⟩ := hT.2.2.2
  have hed (r : Fin b) : (T.2 (g r)).1 = r := congrArg Prod.fst (hg' r).1
  have hp (i : Fin k) :
      (∀ l, l < i → (T.2 l).1 ≠ (T.2 i).1) ↔ g (T.2 i).1 = i := by
    constructor
    · intro hm
      exact le_antisymm ((hg' _).2 i rfl) (le_of_not_gt (fun h => hm _ h (hed _)))
    · intro h l hl he
      exact (not_le.mpr hl) (h ▸ (hg' _).2 l he)
  simp only [getForm,List.filter_map,List.length_map,stepRead17 a hT,unpaired17 a hF,hp]
  rw [← List.toFinset_card_of_nodup (((List.nodup_finRange k).filter _).filter _),
    List.toFinset_filter,List.toFinset_filter]
  symm
  apply card_bij (fun r _ => g r)
  · intro r hr
    have hj := (mem_filter.mp hr).2
    simp [hed]
    change a (F.label (T.2 (g r)).1).1 = j
    rwa [hed]
  · exact fun _ _ _ _ he => hg.injective he
  · intro i hi
    simp only [mem_filter,Function.comp_apply,decide_eq_true_eq,beq_iff_eq] at hi
    exact ⟨(T.2 i).1,mem_filter.mpr ⟨mem_univ _,hi.2⟩,hi.1.2⟩

open Audit.A4292.Friedman0405020TangleReadback

-- Count the pairs (placement, tuple) by placement. A missing
-- placement has weight zero, including when v is larger than n.
theorem embeddings17 (F : TypedForm17 s v b) (hF : F.isForm) (n : ℕ) :
    formExpected F n = (n.descFactorial v : ℝ) *
      ∏ j, ((n-formMultiplicity F j).factorial : ℝ) / n.factorial := by
  let P := Fin s → Equiv.Perm (Fin n)
  let U := fun p : P => LabelInclusion
    (Audit.A4292.Friedman0405020LateReadback.Form.tagged F) (taggedPermutationGraph p)
  let V := fun i : Fin v ↪ Fin n => {p : P // formPermConstraint F p i}
  let (p : P) : Fintype (U p) := Fintype.ofEquiv _ (formInclusionEquiv F hF p).symm
  have hc := Fintype.card_congr (formInclusionsSwap (n:=n) F hF)
  change Fintype.card (Σ p : P, U p) = Fintype.card (Σ i, V i) at hc
  rw [Fintype.card_sigma,Fintype.card_sigma] at hc
  have hu (p : P) :
      inclusionCount (Audit.A4292.Friedman0405020LateReadback.Form.tagged F)
        (taggedPermutationGraph p) = Fintype.card (U p) := Nat.card_eq_fintype_card
  have hv (i : Fin v ↪ Fin n) :
      Fintype.card (V i) = ∏ j, (n-formMultiplicity F j).factorial := by
    rw [← Nat.card_eq_fintype_card]
    exact cardFormSystem F hF i
  have he : formExpected F n = (Fintype.card (Fin v ↪ Fin n) : ℝ) *
      (∏ j, ((n-formMultiplicity F j).factorial : ℝ)) / Fintype.card P := by
    simp only [formExpected,hu,← Nat.cast_sum]
    refine (congrArg (fun z : ℕ => (z : ℝ) / Fintype.card P) hc).trans ?_
    simp only [hv,sum_const,card_univ,smul_eq_mul,Nat.cast_mul,Nat.cast_prod]
  rw [he,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  simp [P,Fintype.card_perm,prod_div_distrib,mul_div_assoc]

theorem expectedCode17 (a : Alphabet17 s d) (F : TypedForm17 s v b)
    (hF : F.isForm) (T : FormWalk v b k) (hT : F.legal T) (n : ℕ) :
    Eform (getForm (coded17 a (F.trace T).1) (shape T.1)) n = formExpected F n := by
  have hv : (getForm (coded17 a (F.trace T).1) (shape T.1)).1 = v := by
    change vertices (shape T.1) = v
    rw [verts17,visited,image_univ_of_surjective (surj17 F T hT),card_univ,Fintype.card_fin]
  rw [Eform,hv,embeddings17 F hF]
  by_cases hn : v ≤ n
  · rw [ite_eq_left hn,desc17 hn]
    congr 1
    rw [← prod_subset (subset_univ (univ.image a)) ?_,prod_image a.injective.injOn]
    · apply prod_congr rfl
      intro j _
      rw [edgeCount17 a hF hT]
      simp [formMultiplicity]
    · intro j _ hj
      rw [edgeCount17 a hF hT]
      have hz : (univ.filter fun r => a (F.label r).1 = j) = ∅ :=
        filter_eq_empty_iff.mpr (fun r _ h => hj (mem_image.mpr ⟨_,mem_univ _,h⟩))
      rw [hz,card_empty,Nat.sub_zero]
      exact div_self (by positivity)
  · rw [ite_eq_right hn,Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hn),Nat.cast_zero,zero_mul]

theorem regroup17 {W : Collection s} (hf : feasibleCollection W)
    (hs : symmetricCollection W) (hi : invariantCollection W) {a : Alphabet17 s d}
    {V : Family d} (h : same17 a W V k) (n : ℕ) :
    (∑' F : Forms24 s, if F.2.2.isForm then
      (F.2.2.classCount W k : ℝ)*formExpected F.2.2 n else 0) =
      ∑ G ∈ formsAt V k, (Wcount V k G : ℝ) * Eform G n := by
  let S := picked17 V k
  let f : WordD d k × Shape k → Forms24 s := fun z =>
    if hz : z ∈ S then (sameChoice17 hf hs hi h (pickedMem17.mp hz)).choose
    else ⟨0,0,⟨Fin.elim0,Fin.elim0,Fin.elim0⟩⟩
  have hp (z) (hz : z ∈ S) : contains17 W a z (f z) := by
    simp only [f,dite_eq_left hz]
    exact (sameChoice17 hf hs hi h (pickedMem17.mp hz)).choose_spec.1
  have hh (z) (hz : z ∈ S) (G) : contains17 W a z G ↔ f z = G := by
    refine ⟨fun hg => ?_,fun he => he ▸ hp z hz⟩
    exact (sameChoice17 hf hs hi h (pickedMem17.mp hz)).unique (hp z hz) hg
  let g := fun G : Forms24 s => formExpected G.2.2 n
  have zero (F : Forms24 s) (hx : F ∉ S.image f) :
      (if F.2.2.isForm then (F.2.2.classCount W k : ℝ)*formExpected F.2.2 n else 0) = 0 := by
    split
    next hF =>
      have he : (S.filter fun z => f z = F) = ∅ :=
        filter_eq_empty_iff.mpr (fun z hz he => hx (mem_image.mpr ⟨z,hz,he⟩))
      rw [count17 h f hh _ hF,he,card_empty,Nat.cast_zero,zero_mul]
    next => rfl
  rw [tsum_eq_sum zero,processed17]
  refine Eq.trans ?_ ((grouping17 S f g).trans ?_)
  · apply sum_congr rfl
    intro F hF
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hF
    have hu := (hp z hz).1
    rw [ite_eq_left hu,count17 h f hh _ hu]
  · apply sum_congr rfl
    intro z hz
    obtain ⟨hF,T,hT,_,hz'⟩ := hp z hz
    have he := expectedCode17 a _ hF T hT n
    change Eform (getForm (code17 a ((f z).2.2.trace T)).1
      (code17 a ((f z).2.2.trace T)).2) n = g (f z) at he
    rw [hz'] at he
    exact he.symm

theorem replay17 {W : Collection s} (hf : feasibleCollection W)
    (hs : symmetricCollection W) (hi : invariantCollection W) {a : Alphabet17 s d}
    {V : Family d} (h : same17 a W V k) (x : WalkPair s n k)
    (hx : V k (coded17 a x.1) (shape x.2)) : x ∈ W n k := by
  obtain ⟨m,y,hy,he⟩ := (h (code17 a x)).mp hx
  obtain ⟨_,T,hT,hz,hc⟩ := canonical17 hf hs hi y hy a
  obtain ⟨e,he'⟩ := place17 a _ x (surj17 _ T hT) (hc.trans he).symm
  rw [← he']
  exact (selectedLift24 hs hi _ e (hf _ _ _ hz)).mpr hz

def sameLaw17 (a : Alphabet17 s d) : Prop :=
  ∀ (k n : ℕ) (w : Word s k) (t : Visits k n), chance (coded17 a w) t = walkProbability w t

theorem left17 {W : Collection s} (hf : feasibleCollection W)
    (hs : symmetricCollection W) (hi : invariantCollection W) {a : Alphabet17 s d}
    {V : Family d} (h : same17 a W V k) (hl : sameLaw17 a) (n : ℕ) :
    loopSum (fun x => x ∈ W n k) = walkSum V k n := by
  have he : walkSum V k n = ∑ x : WordD d k × Visits k n with V k x.1 (shape x.2),
      chance x.1 x.2 := by
    simp only [walkSum,sum_filter,Fintype.sum_prod_type]
  rw [he,loopSum]
  apply sum_bij (fun x _ => (coded17 a x.1,x.2))
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(h _).mpr ⟨_,x,(mem_filter.mp hx).2,rfl⟩⟩
  · intro x _ y _ he
    exact Prod.ext (codedInj17 a (Prod.mk.inj he).1) (Prod.mk.inj he).2
  · rintro ⟨w,t⟩ hw
    have hv : V k w (shape t) := (mem_filter.mp hw).2
    obtain ⟨m,y,_,he⟩ := (h (w,shape t)).mp hv
    have he' : coded17 a y.1 = w := congrArg Prod.fst he
    subst w
    exact ⟨(y.1,t),mem_filter.mpr ⟨mem_univ _,replay17 hf hs hi h _ hv⟩,rfl⟩
  · exact fun x _ => (hl _ _ _ _).symm

theorem transfer17 {W : Collection s} (hf : feasibleCollection W)
    (hs : symmetricCollection W) (hi : invariantCollection W) {a : Alphabet17 s d}
    {V : Family d} (h : same17 a W V k) (hl : sameLaw17 a) (n : ℕ) :
    (loopSum (fun x => x ∈ W n k) = ∑' F : Forms24 s, if F.2.2.isForm then
      (F.2.2.classCount W k : ℝ)*formExpected F.2.2 n else 0) ↔
    walkSum V k n = ∑ G ∈ formsAt V k, (Wcount V k G : ℝ) * Eform G n := by
  rw [left17 hf hs hi h hl,regroup17 hf hs hi h]

def unpack17 (a : Alphabet17 s d) (V : Family d) : Collection s :=
  fun _ k => {x | V k (coded17 a x.1) (shape x.2) ∧ 0 < walkProbability x.1 x.2}

theorem unpackLift17 (a : Alphabet17 s d) (V : Family d) (x : WalkPair s v k)
    (e : Fin v ↪ Fin n) :
    liftWalk24 x e ∈ unpack17 a V n k ↔ x ∈ unpack17 a V v k := by
  change (_ ∧ _) ↔ (_ ∧ _)
  exact and_congr (by rw [show (liftWalk24 x e).2 = e ∘ x.2 from rfl,liftShape17]; rfl)
    (liftPos17 x e)

theorem first17 (H : Audit.A4292.claim_46) : Audit.A4292s46.claim_1 := by
  intro d hd _ V hV k n hk hn
  let a : Alphabet17 (d/2) d := Function.Embedding.refl _
  let W := unpack17 a V
  have hf : feasibleCollection W := fun _ _ _ h => h.2
  have hs : symmetricCollection W := fun _ _ x p h =>
    (unpackLift17 a V x p.toEmbedding).mpr h
  have hi : invariantCollection W := fun _ _ _ h x _ =>
    (unpackLift17 a V x (Fin.castLEEmb h)).symm
  have hl : sameLaw17 a := fun _ _ w t => chance17 (d:=d) (Equiv.refl _) w t
  have hm : same17 a W V k := by
    rintro ⟨u,R⟩
    constructor
    · intro hu
      obtain ⟨m,t,g,rfl,hg⟩ := hV k hk u R hu
      let e := Equiv.refl (Fin (d/2))
      obtain ⟨w,rfl⟩ := (flip17 (d:=d) (k:=k) e).surjective u
      obtain ⟨p,rfl⟩ := (draws17 (d:=d) (n:=m) e).surjective g
      exact ⟨m,(w,t),⟨hu,(positiveConstraints24 (w,t)).mpr
        ⟨p,(flipConstraint17 e w t p).mp hg⟩⟩,rfl⟩
    · rintro ⟨m,x,hx,he⟩
      exact (congrArg (fun z : WordD d k × Shape k => V k z.1 z.2) he).mp hx.1
  exact (transfer17 hf hs hi hm hl n).mp (H _ (by omega) W hf hs hi n k hn hk)

theorem second17 (H : Audit.A4292s46.claim_1) : Audit.A4292.claim_46 := by
  intro s hs W hf hS hi n k hn hk
  let d := 2*(s+1)
  let e : Fin (s+1) ≃ Fin (d/2) := finCongr (by unfold d; omega)
  let a : Alphabet17 s d := ⟨fun i => e i.castSucc,e.injective.comp (Fin.castSucc_injective s)⟩
  let V : Family d := fun k u R => ∃ m : ℕ, ∃ x : WalkPair s m k, x ∈ W m k ∧
    code17 a x = (u,R)
  have hV : validFamily V := by
    rintro j _ w R ⟨m,x,hx,hc⟩
    have hp := hf _ _ _ hx
    rw [← unused17] at hp
    obtain ⟨p,hp⟩ := (positiveConstraints24 (add17 x.1,x.2)).mp hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (coded17 a x.1,shape x.2) = (w,R) from hc)
    exact ⟨m,x.2,draws17 e p,rfl,(flipConstraint17 e _ _ p).mpr hp⟩
  have hl : sameLaw17 a := fun _ _ w t =>
    (chance17 (d:=d) e (add17 w) t).trans (unused17 w t)
  have hm : same17 a W V k := fun _ => Iff.rfl
  exact (transfer17 hf hS hi hm hl n).mpr
    (H d (by unfold d; omega) (even_two_mul _) V hV k n hk hn)

theorem solution : Audit.A4292.claim_46 ↔ Audit.A4292s46.claim_1 :=
  ⟨first17,second17⟩

end Sub.S5811
