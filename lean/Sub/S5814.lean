import Audit.A4292
import Audit.A4292s44

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5814

open Audit.A4292.Friedman0405020WalkReadback Audit.A4292s44 Finset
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


theorem reverse17 (e : Fin s ≃ Fin (d/2)) (w : Word s k) (i j : Fin k) :
    flip17 (d:=d) e w j ≠ ((flip17 (d:=d) e w i).1,!(flip17 (d:=d) e w i).2) ↔
      w j ≠ (w i).reverse := by
  apply not_congr
  simp only [flip17,Equiv.coe_fn_mk,Letter.reverse,e.apply_eq_iff_eq,Prod.ext_iff]
  cases h : (w i).2 <;> cases h' : (w j).2 <;> simp

theorem red17 (e : Fin s ≃ Fin (d/2)) (w : Word s k) :
    reduced (flip17 (d:=d) e w) ↔ irreducible w :=
  ⟨fun h i j he => (reverse17 e w i j).mp (h i j he.symm),
    fun h i j he => (reverse17 e w i j).mpr (h i j he.symm)⟩

theorem sl17 (e : Fin s ≃ Fin (d/2)) (w : Word s k) (t : Itinerary n k)
    (hp : possible (flip17 (d:=d) e w) (shape t)) :
    simpleLoop d k (flip17 e w) (shape t) ↔ printedSimpleLoop (w,t) := by
  have same (i j : Fin k) : flip17 (d:=d) e w i = flip17 (d:=d) e w j ↔ w i = w j := by
    simp [flip17,Prod.ext_iff]
  simp only [simpleLoop,printedSimpleLoop,hp,true_and,red17,reverse17,same,shape]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨r,p,hr,hp,hd,hk,hs,hw⟩
    refine ⟨r,p,hr,hp,hd,hk,?_,fun i j => (hs i j).mpr,hw⟩
    intro i j hi hj he
    apply Fin.ext
    simpa only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using (hs i j).mp he
  · rintro ⟨r,p,hr,hp,hd,hk,hin,hmod,hw⟩
    refine ⟨r,p,hr,hp,hd,hk,?_,hw⟩
    intro i j
    refine ⟨?_,hmod i j⟩
    intro he
    have hrk : r ≤ k := hk ▸ Nat.le_mul_of_pos_right r hp
    let cut := fun i : Fin (k+1) => (⟨i.val % r, by have := Nat.mod_lt i.val hr; omega⟩ : Fin (k+1))
    have ht (i : Fin (k+1)) : t (cut i) = t i :=
      hmod _ _ (Nat.mod_mod _ _)
    exact congrArg Fin.val (hin (cut i) (cut j) (Nat.mod_lt _ hr) (Nat.mod_lt _ hr)
      ((ht i).trans (he.trans (ht j).symm)))

theorem stsl17 (e : Fin s ≃ Fin (d/2)) (w : Word s k) (t : Itinerary n k)
    (hp : possible (flip17 (d:=d) e w) (shape t)) :
    stsl d k (flip17 e w) (shape t) ↔ closedSTSL (w,t) := by
  simp only [stsl,closedSTSL,hp,true_and,red17,shape]
  exact and_congr_right (fun _ => and_congr_right (fun _ =>
    ⟨fun h _ _ he => h _ _ he,fun h _ _ he => h he⟩))


open Filter Topology

-- A convergent expansion on all sufficiently large integral arguments
-- has unique coefficients. Start by extracting its constant term.
theorem extract17 (f : ℕ → ℝ)
    (h : ∀ᶠ n : ℕ in atTop, HasSum (fun i => f i / (n:ℝ)^i) 0) : f 0 = 0 := by
  obtain ⟨m,hm,hpos⟩ := (h.and (eventually_gt_atTop 0)).exists
  let F := fun n i : ℕ => f i / (n:ℝ)^i
  let g := fun i : ℕ => if i = 0 then f 0 else 0
  have hl (i : ℕ) : Tendsto (fun n => F n i) atTop (𝓝 (g i)) := by
    by_cases hi : i = 0
    · simp [F,g,hi]
    · have he : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [F,g,hi,zero_pow,div_eq_mul_inv] using (he.pow i).const_mul (f i)
  have hb : ∀ᶠ n in atTop, ∀ i, ‖F n i‖ ≤ ‖F m i‖ := by
    filter_upwards [eventually_ge_atTop m] with n hn i
    simp only [F,norm_div,norm_pow,Real.norm_natCast]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hn) i)
  have hu := tendsto_tsum_of_dominated_convergence hm.summable.norm hl hb
  have hz : Tendsto (fun n => ∑' i, F n i) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    exact h.mono (fun _ hn => hn.tsum_eq.symm)
  exact (hasSum_ite_eq (0:ℕ) (f 0)).tsum_eq.symm.trans (tendsto_nhds_unique hu hz)

theorem unique17 (f : ℕ → ℝ)
    (h : ∀ᶠ n : ℕ in atTop, HasSum (fun i => f i / (n:ℝ)^i) 0) (j : ℕ) : f j = 0 := by
  induction j generalizing f with
  | zero => exact extract17 f h
  | succ j ih =>
    have he := extract17 f h
    apply ih (fun i => f (i+1))
    filter_upwards [h,eventually_gt_atTop 0] with n hn hn0
    have hq := ((hasSum_nat_add_iff' 1).mpr hn).mul_left (n:ℝ)
    have hn' : (n:ℝ) ≠ 0 := by positivity
    have hs (i : ℕ) : (n:ℝ) * (f (i+1) / (n:ℝ)^(i+1)) = f (i+1) / (n:ℝ)^i := by
      rw [pow_succ]
      field_simp
    simpa only [sum_range_one,he,zero_div,sub_zero,mul_zero,hs] using hq

theorem congrChance17 (w : WordD d k) (t : Visits k n) (e : Equiv.Perm (Fin n)) :
    chance w t = chance w (e ∘ t) := by
  let L := Equiv.arrowCongr (Equiv.refl (Fin (d/2))) e.permCongr
  have h (g : SymDraw d n) : follows w t g ↔ follows w (e ∘ t) (L g) := by
    simp [follows,L]
  have hc := Fintype.card_congr (L.subtypeEquiv h)
  rw [Fintype.card_subtype,Fintype.card_subtype] at hc
  rw [chance,chance,hc]

theorem sumCodes17 (w : WordD d k) (t : Visits k n) :
    symChance w (shape t) n = (n.descFactorial (visited t) : ℝ) * chance w t := by
  let z := index24 t
  let e := naming24 t
  have he : e ∘ z = t := funext (namingIndex24 t)
  have hz : Function.Surjective z := fun i => ⟨rep24 t i,indexRep24 t i⟩
  have hshape : shape t = shape z := (congrArg shape he.symm).trans (liftShape17 z e)
  have hv : visited t = (reps24 t).card := by
    unfold visited
    conv => lhs; rw [← he,← image_image,card_image_of_injective _ e.injective,
      image_univ_of_surjective hz,card_univ,Fintype.card_fin]
  have hw (a : Fin (reps24 t).card ↪ Fin n) : chance w (a ∘ z) = chance w t := by
    obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair a e a.injective e.injective
    have hu : p ∘ (a ∘ z) = t := (funext (fun i => hp (z i))).trans he
    exact (congrChance17 w _ p).trans (congrArg (chance w) hu)
  rw [symChance,hshape,sumLifts17 z hz,hv]
  simp [hw,Fintype.card_embedding_eq]

theorem order17 (e : Fin s ≃ Fin (d/2)) (w : Word s k) (t : Itinerary n k) :
    orderW (flip17 (d:=d) e w) (shape t) =
      Audit.A4292.Friedman0405020WalkReadback.order w t := by
  rw [orderW,Audit.A4292.Friedman0405020WalkReadback.order,verts17,edges,forced]
  have h := Fintype.sum_equiv e (prescribed w t)
    (inputs (flip17 (d:=d) e w) (shape t)) (fun j => (sources17 e w t j).symm)
  rw [h]

theorem series17 (e : Fin s ≃ Fin (d/2)) (hs : 0 < s) (hk : 0 < k)
    (w : Word s k) (t : Itinerary (k+1) k) (hf : walkFeasible w t) :
    ∀ᶠ n : ℕ in atTop, HasSum (fun i => coefficient w t i / (n:ℝ)^i)
      (symChance (flip17 (d:=d) e w) (shape t) n *
        (n:ℝ)^(orderW (flip17 (d:=d) e w) (shape t))) := by
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  have hh : shape (Fin.castLE hn ∘ t) = shape t := liftShape17 t (Fin.castLEEmb hn)
  rw [order17,← hh,sumCodes17,chance17 e]
  exact coefficientHasSumEq17 hs hk hn w t hf

theorem extend17 (w : Word s k) (t : Itinerary v k) (a : Fin v ↪ Fin n)
    (hp : 0 < walkProbability w t) : 0 < walkProbability w (a ∘ t) := by
  obtain ⟨p,hp⟩ := (positiveConstraints24 (w,t)).mp hp
  apply (positiveConstraints24 (w,a ∘ t)).mpr
  refine ⟨fun j => (p j).viaEmbedding a,?_⟩
  change walkConstraints24 _ (liftWalk24 (w,t) a)
  intro i
  rw [liftSource24,liftTarget24,Equiv.Perm.viaEmbedding_apply]
  exact congrArg a (hp i)

theorem normal17 (w : Word s k) (t : Itinerary n k) (hf : walkFeasible w t) :
    ∃ u : Itinerary (k+1) k, initialNaming u ∧ walkFeasible w u ∧ shape u = shape t := by
  have hv : (reps24 t).card ≤ k+1 := by
    simpa using card_le_univ (reps24 t)
  let a := Fin.castLEEmb hv
  let z := index24 t
  let u := a ∘ z
  refine ⟨u,?_,?_,(liftShape17 z a).trans (sameShape17.mpr (indexEq24 t))⟩
  · intro i j hj
    change j.val < (index24 t i).val at hj
    let v : Fin (reps24 t).card := ⟨j.val,hj.trans (index24 t i).isLt⟩
    have h := (rep24 t).monotone (show v ≤ index24 t i from le_of_lt hj)
    rw [repIndex24] at h
    refine ⟨rep24 t v,h.trans (firstMinimal24 _ _ _ rfl),?_⟩
    change a (index24 t (rep24 t v)) = j
    rw [indexRep24]
    rfl
  · obtain ⟨p,hp⟩ := hf
    apply (positiveConstraints24 (w,u)).mp
    apply extend17 w z a
    apply restrictPositive24 (w,z) (naming24 t) p
    have he : liftWalk24 (w,z) (naming24 t) = (w,t) :=
      Prod.ext rfl (funext (namingIndex24 t))
    rw [he]
    exact hp

theorem normInj17 {t u : Itinerary (k+1) k} (ht : initialNaming t) (hu : initialNaming u)
    (he : shape t = shape u) : t = u := by
  have h := sameShape17.mp he
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases lt_trichotomy (t i) (u i) with hl|hl|hl
    · obtain ⟨j,hj,hj'⟩ := hu i (t i) hl
      have hne : j ≠ i := by rintro rfl; exact hl.ne hj'.symm
      have hj'' : t j = t i := (ih j (lt_of_le_of_ne hj hne)).trans hj'
      exact (hl.ne (hj'.symm.trans ((h _ _).mp hj''))).elim
    · exact hl
    · obtain ⟨j,hj,hj'⟩ := ht i (u i) hl
      have hne : j ≠ i := by rintro rfl; exact hl.ne hj'.symm
      have hj'' : u j = u i := (ih j (lt_of_le_of_ne hj hne)).symm.trans hj'
      exact (hl.ne (hj'.symm.trans ((h _ _).mpr hj''))).elim

theorem possibleRead17 (e : Fin s ≃ Fin (d/2)) (w : Word s k) (R : Shape k) :
    possible (flip17 (d:=d) e w) R ↔
    ∃ t : Itinerary (k+1) k, initialNaming t ∧ walkFeasible w t ∧ shape t = R := by
  constructor
  · rintro ⟨n,t,g,rfl,hg⟩
    obtain ⟨p,rfl⟩ := (draws17 (d:=d) (n:=n) e).surjective g
    exact normal17 w t ⟨p,(flipConstraint17 e w t p).mp hg⟩
  · rintro ⟨t,_,⟨p,hp⟩,rfl⟩
    exact ⟨_,t,draws17 e p,rfl,(flipConstraint17 e w t p).mpr hp⟩

theorem makePoly17 (d : ℕ) (hd : 4 ≤ d) : ∃ p : PolySeq d, expands p := by
  obtain ⟨p,_,hp⟩ := polynomialExpansionCoefficients17 (d/2)
  refine ⟨p,?_⟩
  intro k hk u R hu
  let e := Equiv.refl (Fin (d/2))
  obtain ⟨w,rfl⟩ := (flip17 (d:=d) (k:=k) e).surjective u
  obtain ⟨t,_,hf,rfl⟩ := (possibleRead17 e w R).mp hu
  have ha (i : ℕ) : atInputs p i (flip17 (d:=d) e w) (shape t) = coefficient w t i := by
    rw [← hp _ _ w t i]
    apply congrArg (fun x => MvPolynomial.eval x (p i))
    funext j
    cases j with
    | none => exact congrArg Nat.cast (verts17 t)
    | some j => exact congrArg Nat.cast (sources17 (d:=d) e w t j)
  simp_rw [ha]
  exact series17 e (by omega) hk w t hf

theorem atCode17 (e : Fin s ≃ Fin (d/2)) (hs : 0 < s) (hk : 0 < k)
    (w : Word s k) (t : Itinerary (k+1) k) (hn : initialNaming t)
    (hf : walkFeasible w t) {p : PolySeq d} (hp : expands p) (i : ℕ) :
    atInputs p i (flip17 e w) (shape t) = coefficient w t i := by
  have hu := hp k hk _ _ ((possibleRead17 e w (shape t)).mpr ⟨t,hn,hf,rfl⟩)
  have hv := series17 (d:=d) e hs hk w t hf
  apply sub_eq_zero.mp
  apply unique17 (fun j => atInputs p j (flip17 e w) (shape t) - coefficient w t j)
  filter_upwards [hu,hv] with n h1 h2
  simpa only [sub_div,sub_self] using h1.sub h2

theorem principal17 (hd : 4 ≤ d) (P : Polynomial ℝ) (f : ℕ → ℝ) :
    principal d P f ↔ dTreePrincipal d f P := by
  have hn : 0 ≤ (d:ℝ)-1 := by
    have : (4:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have he (j : ℕ) : ((d:ℝ)-1)^((j:ℝ)/2) = Real.sqrt ((d:ℝ)-1) ^ j := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hn]
    congr 1
    ring
  simp only [Audit.A4292s44.principal,dTreePrincipal,
    Audit.A4292.Friedman0405020PolynomialReadback.ramanujanPrincipalWitness,he]
  rfl

-- A feasible simple closed walk cannot turn back at its base:
-- for length > 2 that would identify two different intermediate visits.
theorem wrap17 (w : Word s k) (t : Itinerary n k) (hf : walkFeasible w t)
    (ht : closedSTSL (w,t)) (i j : Fin k) (hi : i.val = 0) (hj : j.val + 1 = k) :
    w i ≠ (w j).reverse := by
  intro he
  have hc : t i.castSucc = t j.succ := by
    rw [show i.castSucc = 0 by ext; simp [hi],show j.succ = Fin.last k by ext; simp [hj]]
    exact ht.2.1
  obtain ⟨p,hp⟩ := hf
  have hu := hp i
  have hv := hp j
  have hx : t i.succ = t j.castSucc := by
    cases hb : (w j).2
    · simp only [source,target,he,Letter.reverse,hb,Bool.not_false,ite_true,
        Bool.false_eq_true,ite_false,hc] at hu hv
      exact (p _).injective (hu.trans hv.symm)
    · simp only [source,target,he,Letter.reverse,hb,Bool.not_true,ite_true,
        Bool.false_eq_true,ite_false,hc] at hu hv
      exact hu.symm.trans hv
  by_cases hk : k ≤ 1
  · have hij : i = j := by omega
    exact reverseLetter_ne (w j) (hij ▸ he)
  let u : Fin k := ⟨1,by omega⟩
  have he' : u.castSucc = i.succ := by ext; simp [u,hi]
  have huj : u = j := ht.2.2 (by change t u.castSucc = t j.castSucc; rwa [he'])
  have hb : j.val = i.val + 1 := by rw [← huj,hi]
  exact ht.1 i j hb (by change w j = (w i).reverse; rw [he]; simp [Letter.reverse])

def aligned17 (e : Fin s ≃ Fin (d/2)) (V : Family d) (W : Collection s) : Prop :=
  (∀ (m : ℕ) w R, V m w R → possible w R) ∧
  ∀ (m : ℕ) (w : Word s m) (t : Itinerary (m+1) m), initialNaming t →
    ((w,t) ∈ W (m+1) m ↔ V m (flip17 e w) (shape t)) ∧
    ((w,t) ∈ W (m+1) m → walkFeasible w t)

theorem alignSL17 (e : Fin s ≃ Fin (d/2)) :
    aligned17 e (simpleLoop d) slCollection := by
  refine ⟨fun _ _ _ h => h.1,?_⟩
  intro m w t ht
  refine ⟨⟨?_,?_⟩,fun h => h.1⟩
  · intro h
    exact (sl17 e w t ((possibleRead17 e w _).mpr ⟨t,ht,h.1,rfl⟩)).mpr h.2
  · intro h
    obtain ⟨u,hu,hf,he⟩ := (possibleRead17 e w _).mp h.1
    have h' := normInj17 hu ht he
    exact ⟨h' ▸ hf,(sl17 e w t h.1).mp h⟩

theorem alignST17 (e : Fin s ≃ Fin (d/2)) :
    aligned17 e (stsl d) stslCollection := by
  refine ⟨fun _ _ _ h => h.1,?_⟩
  intro m w t ht
  refine ⟨⟨?_,?_⟩,fun h => h.1⟩
  · intro h
    exact (stsl17 e w t ((possibleRead17 e w _).mpr ⟨t,ht,h.1,rfl⟩)).mpr h.2.1
  · intro h
    obtain ⟨u,hu,hf,he⟩ := (possibleRead17 e w _).mp h.1
    have h' : walkFeasible w t := normInj17 hu ht he ▸ hf
    have hs := (stsl17 e w t h.1).mp h
    exact ⟨h',hs,wrap17 w t h' hs⟩

abbrev ord17 (w : Word s k) (t : Itinerary n k) :=
  Audit.A4292.Friedman0405020WalkReadback.order w t

noncomputable def sheet17 (W : Collection s) (k i : ℕ) :
    Finset (WalkPair s (k+1) k) := univ.filter fun x =>
      x ∈ W (k+1) k ∧ initialNaming x.2 ∧ 0 ≤ ord17 x.1 x.2 ∧ ord17 x.1 x.2 ≤ (i : ℤ)

theorem slice17 {e : Fin s ≃ Fin (d/2)} {V : Family d} {W : Collection s}
    (h : aligned17 e V W) (hs : 0 < s) (hk : 0 < k) {p : PolySeq d} (hp : expands p)
    {i j : ℕ} (hj : j ≤ i) :
    (∑ x ∈ sheet17 W k i with (ord17 x.1 x.2).toNat = j,
      coefficient x.1 x.2 (((i:ℤ) - ord17 x.1 x.2).toNat)) =
    ∑ z : WordD d k × Shape k with V k z.1 z.2 ∧ orderW z.1 z.2 = j,
      atInputs p (i-j) z.1 z.2 := by
  apply sum_bij (fun x _ => (flip17 e x.1,shape x.2))
  · intro x hx
    obtain ⟨hh,hj'⟩ := mem_filter.mp hx
    obtain ⟨hw,hn,h0,_⟩ := (mem_filter.mp hh).2
    refine mem_filter.mpr ⟨mem_univ _,(h.2 k _ _ hn).1.mp hw,?_⟩
    change orderW (flip17 e x.1) (shape x.2) = _
    rw [order17]
    change ord17 x.1 x.2 = _
    omega
  · intro x hx y hy he
    have hu := (mem_filter.mp (mem_filter.mp hx).1).2.2.1
    have hv := (mem_filter.mp (mem_filter.mp hy).1).2.2.1
    exact Prod.ext ((flip17 e).injective (Prod.mk.inj he).1)
      (normInj17 hu hv (Prod.mk.inj he).2)
  · rintro ⟨u,R⟩ hz
    obtain ⟨w,rfl⟩ := (flip17 (d:=d) (k:=k) e).surjective u
    have hh : V k (flip17 e w) R ∧ orderW (flip17 e w) R = j := (mem_filter.mp hz).2
    obtain ⟨t,ht,_,rfl⟩ := (possibleRead17 e _ _).mp (h.1 _ _ _ hh.1)
    have ho : ord17 w t = (j:ℤ) := (order17 e w t).symm.trans hh.2
    refine ⟨(w,t),mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,(h.2 k w t ht).1.mpr hh.1,ht,?_,?_⟩,?_⟩,rfl⟩ <;>
      simp only [ho] <;> omega
  · intro x hx
    obtain ⟨hh,hj'⟩ := mem_filter.mp hx
    obtain ⟨hw,hn,h0,_⟩ := (mem_filter.mp hh).2
    have hc := atCode17 e hs hk x.1 x.2 hn ((h.2 k _ _ hn).2 hw) hp (i-j)
    rw [show ((i:ℤ) - ord17 x.1 x.2).toNat = i-j by omega]
    exact hc.symm

theorem terms17 {e : Fin s ≃ Fin (d/2)} {V : Family d} {W : Collection s}
    (h : aligned17 e V W) (hs : 0 < s) {p : PolySeq d} (hp : expands p)
    (i k : ℕ) (hk : 0 < k) :
    walkCollectionCoefficient W i k = term p V (i+1) i k := by
  let f := fun x : WalkPair s (k+1) k => (ord17 x.1 x.2).toNat
  have hf (x) (hx : x ∈ sheet17 W k i) : f x ∈ range (i+1) := by
    have hb := (mem_filter.mp hx).2.2.2.2
    rw [mem_range]
    unfold f
    omega
  refine (sum_fiberwise_of_maps_to hf
    (fun x => coefficient x.1 x.2 (((i:ℤ) - ord17 x.1 x.2).toNat))).symm.trans ?_
  apply sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  refine (slice17 h hs hk hp hj').trans ?_
  simp only [ite_eq_left hj',sum_filter,Fintype.sum_prod_type]

theorem matchPrincipal17 {e : Fin s ≃ Fin (d/2)} {V : Family d} {W : Collection s}
    (h : aligned17 e V W) (hd : 4 ≤ d) {p : PolySeq d} (hp : expands p)
    (i : ℕ) (P : Polynomial ℝ) :
    Audit.A4292s44.principal d P (term p V (i+1) i) ↔
      dTreePrincipal d (walkCollectionCoefficient W i) P := by
  have he : s = d/2 := by simpa using Fintype.card_congr e
  rw [principal17 hd]
  unfold dTreePrincipal Audit.A4292.Friedman0405020PolynomialReadback.ramanujanPrincipalWitness
  apply exists_congr
  intro C
  apply and_congr_right
  intro _
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  rw [terms17 h (by omega) hp i k hk]

theorem matchPair17 {d s : ℕ} (hd : 4 ≤ d) (he : d = 2*s)
    {p : PolySeq d} (hp : expands p) (i : ℕ) :
    (∃ P : Polynomial ℝ,
      Audit.A4292s44.principal d P (term p (simpleLoop d) (i+1) i) ∧
      Audit.A4292s44.principal d P (term p (stsl d) (i+1) i)) ↔
    ∃ Q : Polynomial ℝ,
      dTreePrincipal (2*s) (walkCollectionCoefficient (s:=s) slCollection i) Q ∧
      dTreePrincipal (2*s) (walkCollectionCoefficient (s:=s) stslCollection i) Q := by
  subst d
  let e : Fin s ≃ Fin (2*s/2) := finCongr (by omega)
  exact exists_congr fun P =>
    and_congr (matchPrincipal17 (alignSL17 (d:=2*s) e) hd hp i P)
      (matchPrincipal17 (alignST17 (d:=2*s) e) hd hp i P)

theorem solution : Audit.A4292.claim_44 ↔ Audit.A4292s44.claim_1 := by
  constructor
  · intro h d hd he p hp i
    obtain ⟨s,hs⟩ := he
    exact (matchPair17 (s:=s) hd (by omega) hp i).mpr (h s (by omega) i)
  · intro h s hs i
    have hd : 4 ≤ 2*s := by omega
    obtain ⟨p,hp⟩ := makePoly17 (2*s) hd
    exact (matchPair17 hd rfl hp i).mp (h _ hd (even_two_mul s) p hp i)

end Sub.S5814
