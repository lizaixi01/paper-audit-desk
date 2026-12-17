import Audit.A4292
import Audit.A4292s45

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5807

open Audit.A4292.Friedman0405020WalkReadback Audit.A4292s45 Finset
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

theorem sources17 (e : Fin s ≃ Fin (d/2)) (w : Word s k) (t : Itinerary n k) (j : Fin s) :
    inputs (flip17 (d:=d) e w) (shape t) (e j) = prescribed w t j := by
  have hs : {i | (flip17 (d:=d) e w i).1 = e j} = (stepPositions w j : Set (Fin k)) := by
    ext i
    simp [stepPositions,flip17]
  rw [inputs,hs,rows17]
  unfold prescribed
  congr 2
  funext i
  cases h : (w i).2 <;> simp [entry,flip17,source,h]

theorem liftShape17 (t : Itinerary v k) (a : Fin v ↪ Fin n) :
    shape (a ∘ t) = shape t :=
  sameShape17.mpr (fun _ _ => a.injective.eq_iff)

theorem sumLifts17 (t : Itinerary v k) (ht : Function.Surjective t)
    (f : Itinerary n k → ℝ) :
    (∑ u : Itinerary n k with shape u = shape t, f u) = ∑ a : Fin v ↪ Fin n, f (a ∘ t) := by
  symm
  apply sum_bij (fun (a : Fin v ↪ Fin n) _ => a ∘ t)
  · exact fun a _ => mem_filter.mpr ⟨mem_univ _,liftShape17 t a⟩
  · intro a _ b _ h
    apply Function.Embedding.ext
    intro i
    obtain ⟨j,rfl⟩ := ht i
    exact congrFun h j
  · intro u hu
    have h := sameShape17.mp (mem_filter.mp hu).2
    choose g hg using ht
    let a : Fin v ↪ Fin n := ⟨u ∘ g, fun i j hij =>
      (hg i).symm.trans (((h (g i) (g j)).mp hij).trans (hg j))⟩
    exact ⟨a,mem_univ _,funext (fun i => (h _ _).mpr (hg (t i)))⟩
  · exact fun _ _ => rfl

theorem surj17 (F : TypedForm17 s v b) (T : FormWalk v b k) (h : F.legal T) :
    Function.Surjective T.1 := by
  obtain ⟨f,_,hf⟩ := h.2.2.1
  exact fun i => ⟨f i,(hf i).1⟩

open Audit.A4292.Friedman0405020TangleReadback

-- Count the identical pairs of a placement and a permutation tuple,
-- first by the placement, then by the tuple.
theorem expected17 (F : TypedForm17 s v b) (hF : F.isForm) (T : FormWalk v b k)
    (hT : F.legal T) (n : ℕ) :
    (∑ u : Itinerary n k with shape u = shape T.1,
      walkProbability (F.trace T).1 u) = formExpected F n := by
  rw [sumLifts17 T.1 (surj17 F T hT)]
  let P := Fin s → Equiv.Perm (Fin n)
  let U := fun p : P => LabelInclusion
    (Audit.A4292.Friedman0405020LateReadback.Form.tagged F) (taggedPermutationGraph p)
  let V := fun i : Fin v ↪ Fin n => {p : P // formPermConstraint F p i}
  let (p : P) : Fintype (U p) := Fintype.ofEquiv _ (formInclusionEquiv F hF p).symm
  have hc := Fintype.card_congr (formInclusionsSwap (n:=n) F hF)
  change Fintype.card (Σ p : P, U p) = Fintype.card (Σ i, V i) at hc
  rw [Fintype.card_sigma,Fintype.card_sigma] at hc
  have ht (i : Fin v ↪ Fin n) :
      walkProbability (F.trace T).1 (i ∘ T.1) =
        (Fintype.card (V i) : ℝ) / Fintype.card P := by
    refine (probabilityUniform24 (liftWalk24 (F.trace T) i)).trans ?_
    have he := Equiv.subtypeEquivRight (liftConstraints24 F T hT i)
    exact congrArg (fun z : ℕ => (z : ℝ) / Fintype.card P) (Fintype.card_congr he)
  have hu (p : P) :
      inclusionCount (Audit.A4292.Friedman0405020LateReadback.Form.tagged F)
        (taggedPermutationGraph p) = Fintype.card (U p) := Nat.card_eq_fintype_card
  simp only [formExpected,ht,← sum_div,hu,← Nat.cast_sum]
  exact congrArg (fun z : ℕ => (z : ℝ) / Fintype.card P) hc.symm

theorem mult17 (F : TypedForm17 s v b) (hF : F.isForm) (T : FormWalk v b k)
    (hT : F.legal T) (j : Fin s) :
    prescribed (F.trace T).1 T.1 j = formMultiplicity F j := by
  have hs : (stepPositions (F.trace T).1 j).image (source (F.trace T).1 T.1) =
      (univ.filter fun r => (F.label r).1 = j).image F.input := by
    ext a
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨(T.2 i).1,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,
        (edgeStep24 F T hT i).2.1.symm⟩
    · intro h
      obtain ⟨r,hr,rfl⟩ := mem_image.mp h
      obtain ⟨g,_,hg⟩ := hT.2.2.2
      have he : (T.2 (g r)).1 = r := congrArg Prod.fst (hg r).1
      refine mem_image.mpr ⟨g r,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · rw [(edgeStep24 F T hT _).1,he]
        exact (mem_filter.mp hr).2
      · exact (edgeStep24 F T hT _).2.1.trans (congrArg F.input he)
  unfold prescribed formMultiplicity
  rw [hs]
  apply card_image_of_injOn
  intro a ha b hb hab
  exact congrArg Subtype.val (formInput_injective F hF j
    (a₁ := ⟨a,(mem_filter.mp ha).2⟩) (a₂ := ⟨b,(mem_filter.mp hb).2⟩) hab)

def classEq17 (w : Word s k) (t : Itinerary v k) (n : ℕ) : Prop :=
  (∑ u : Itinerary n k with shape u = shape t, walkProbability w u) =
    (n.descFactorial (visited t) : ℝ) *
      ∏ j, ((n-prescribed w t j).factorial : ℝ) / n.factorial

theorem traceEq17 (F : TypedForm17 s v b) (hF : F.isForm) (T : FormWalk v b k)
    (hT : F.legal T) (n : ℕ) :
    classEq17 (F.trace T).1 T.1 n ↔
    formExpected F n = (n.descFactorial v : ℝ) *
      ∏ j, ((n-formMultiplicity F j).factorial : ℝ) / n.factorial := by
  have hv : visited T.1 = v := by
    rw [visited,image_univ_of_surjective (surj17 F T hT),card_univ,Fintype.card_fin]
  simp only [classEq17,expected17 F hF T hT n,hv,mult17 F hF T hT]

theorem desc17 (h : v ≤ n) :
    (n.descFactorial v : ℝ) = (n.factorial : ℝ) / (n-v).factorial := by
  apply (eq_div_iff (by positivity : ((n-v).factorial : ℝ) ≠ 0)).mpr
  rw [mul_comm,← Nat.cast_mul,Nat.factorial_mul_descFactorial h]

theorem spelling17 (e : Fin s ≃ Fin (d/2)) (w : Word s k) (t : Itinerary v k)
    (h : visited t ≤ n) :
    classEq17 w t n ↔
    symChance (flip17 (d:=d) e w) (shape t) n =
      ((n.factorial:ℝ) / (n-vertices (shape t)).factorial) *
        ∏ i : Fin (d/2), (((n-inputs (flip17 e w) (shape t) i).factorial:ℝ) / n.factorial) := by
  simp only [classEq17,symChance,verts17,desc17 h,chance17 e]
  apply iff_of_eq
  congr 2
  apply Fintype.prod_equiv e
  exact fun j => by rw [sources17 e]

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

theorem added17 (w : Word s k) (t : Itinerary v k) (n : ℕ) :
    classEq17 (add17 w) t n ↔ classEq17 w t n := by
  have hz : ((n.factorial : ℝ)) ≠ 0 := by positivity
  unfold classEq17
  rw [Fin.prod_univ_castSucc]
  have he : source (add17 w) t = source w t := rfl
  simp [unused17,prescribed,steps17,last17,hz,he]

theorem extend17 (w : Word s k) (t : Itinerary v k) (a : Fin v ↪ Fin n)
    (hp : 0 < walkProbability w t) : 0 < walkProbability w (a ∘ t) := by
  obtain ⟨p,hp⟩ := (positiveConstraints24 (w,t)).mp hp
  apply (positiveConstraints24 (w,a ∘ t)).mpr
  refine ⟨fun j => (p j).viaEmbedding a,?_⟩
  change walkConstraints24 _ (liftWalk24 (w,t) a)
  intro i
  rw [liftSource24,liftTarget24,Equiv.Perm.viaEmbedding_apply]
  exact congrArg a (hp i)

theorem zero17 (w : Word s 0) (t : Itinerary v 0) (ht : Function.Surjective t)
    (n : ℕ) : classEq17 w t n := by
  have hw (u : Itinerary n 0) : walkProbability w u = 1 := by
    have h (j : Fin s) : satisfying w u j = univ := by
      ext p
      simp [satisfying]
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    simp [walkProbability,h,Fintype.card_perm,hn]
  have he (j : Fin s) : prescribed w t j = 0 := by simp [prescribed,stepPositions]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [classEq17,sumLifts17 t ht]
  have hv : visited t = v := by
    rw [visited,image_univ_of_surjective ht,card_univ,Fintype.card_fin]
  simp [hw,he,hv,hn,Fintype.card_embedding_eq]

theorem unlist17 (H : Audit.A4292s45.claim_1) (hs : 0 < s)
    (w : Word s k) (t : Itinerary v k) (ht : Function.Surjective t)
    (hp : 0 < walkProbability w t) (h : v ≤ n) : classEq17 w t n := by
  rcases k with _ | k
  · exact zero17 w t ht n
  apply (added17 w t n).mp
  let d := 2*(s+1)
  let e : Fin (s+1) ≃ Fin (d/2) := finCongr (by unfold d; omega)
  have hb : visited t ≤ n := by
    rw [visited,image_univ_of_surjective ht,card_univ,Fintype.card_fin]
    exact h
  apply (spelling17 (d:=d) e (add17 w) t hb).mpr
  let a := Fin.castLEEmb h
  have hn : 0 < n := (a (t 0)).pos
  have hq := extend17 (add17 w) t a (by rwa [unused17])
  obtain ⟨p,hp⟩ := (positiveConstraints24 (add17 w,a ∘ t)).mp hq
  have hr := H d (by unfold d; omega) (even_two_mul _) (k+1) n (by omega) hn
    (flip17 e (add17 w)) (a ∘ t) ⟨draws17 e p,(flipConstraint17 e _ _ _).mpr hp⟩
  rw [liftShape17] at hr
  exact hr

theorem origToShape17 (H : Audit.A4292.claim_45) : Audit.A4292s45.claim_1 := by
  intro d hd _ k n _ _ u t hh
  let e := Equiv.refl (Fin (d/2))
  obtain ⟨w,rfl⟩ := (flip17 (k:=k) (d:=d) e).surjective u
  obtain ⟨g,hg⟩ := hh
  obtain ⟨p,rfl⟩ := (draws17 (n:=n) (d:=d) e).surjective g
  let x : WalkPair (d/2) n k := (w,t)
  have hx : walkConstraints24 p x := (flipConstraint17 e _ _ _).mp hg
  let F := numberedForm24 x
  let T := numberedWalk24 x
  have hF : F.isForm := numberedIsForm24 hx
  have hT : F.legal T := numberedLegal24 hx
  let a := naming24 x.2
  have ha := Fintype.card_le_of_injective _ a.injective
  rw [Fintype.card_fin,Fintype.card_fin] at ha
  have hh := (traceEq17 F hF T hT n).mpr (H _ _ _ n (by omega) ha F hF)
  have hv : visited T.1 ≤ n := by
    rw [visited,image_univ_of_surjective (surj17 F T hT),card_univ,Fintype.card_fin]
    exact ha
  have hu := (spelling17 (d:=d) e _ _ hv).mp hh
  have hw : (F.trace T).1 = w := congrArg Prod.fst (liftNumbered24 x)
  have ht : shape t = shape T.1 := by
    have he : a ∘ T.1 = t := congrArg Prod.snd (liftNumbered24 x)
    exact (congrArg shape he.symm).trans (liftShape17 T.1 a)
  rw [hw,← ht] at hu
  exact hu

theorem solution : Audit.A4292.claim_45 ↔ Audit.A4292s45.claim_1 := by
  refine ⟨origToShape17,?_⟩
  intro H s v b n hs hv F hF
  obtain ⟨k,T,hT,hp⟩ := hF.2
  exact (traceEq17 F hF T hT n).mp (unlist17 H hs _ _ (surj17 F T hT) hp hv)

end Sub.S5807
