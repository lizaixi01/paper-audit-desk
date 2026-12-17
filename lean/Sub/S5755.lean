import Audit.A4292
import Audit.A4292s43

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5755

open Audit.A4292.Friedman0405020WalkReadback Audit.A4292s43 Finset
open scoped Classical
variable {s m k n d : ℕ}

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

theorem possible17 (e : Fin s ≃ Fin (d/2)) (w : Word s k) (t : Itinerary n k)
    (h : ¬possible (flip17 (d:=d) e w) (shape t)) : walkProbability w t = 0 := by
  rw [← chance17 e]
  have he : (univ.filter (follows (flip17 (d:=d) e w) t)) = ∅ :=
    filter_eq_empty_iff.mpr (fun z _ hz => h ⟨n,t,z,rfl,hz⟩)
  simp [chance,he]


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

theorem match17 (e : Fin s ≃ Fin (d/2)) (P : Family d) (Q : WalkPair s n k → Prop)
    (h : ∀ w t, possible (flip17 e w) (shape t) → (P k (flip17 e w) (shape t) ↔ Q (w,t))) :
    walkSum P k n = loopSum Q := by
  unfold walkSum loopSum
  rw [sum_filter,Fintype.sum_prod_type]
  symm
  apply Fintype.sum_equiv (flip17 e)
  intro w
  rw [sum_filter]
  apply sum_congr rfl
  intro t _
  rw [chance17 e]
  by_cases hp : possible (flip17 (d:=d) e w) (shape t)
  · simp only [h w t hp]
  · simp [possible17 e w t hp]


-- The original includes one generator, whereas d≥4 only supplies
-- identities for two or more. Recover the missing identity by a finite
-- difference on an auxiliary alphabet of k+1 extra generators.
def recolor17 (e : Fin s ↪ Fin m) (x : WalkPair s n k) : WalkPair m n k :=
  (fun i => (e (x.1 i).1,(x.1 i).2),x.2)

theorem letters17 (e : Fin s ↪ Fin m) (x : WalkPair s n k) :
    (printedSimpleLoop (recolor17 e x) ↔ printedSimpleLoop x) ∧
    (closedSTSL (recolor17 e x) ↔ closedSTSL x) := by
  simp only [printedSimpleLoop,closedSTSL,recolor17,irreducible,Letter.reverse,
    ne_eq,Prod.ext_iff,e.injective.eq_iff,and_self]

theorem probColor17 (e : Fin s ↪ Fin m) (x : WalkPair s n k) :
    walkProbability x.1 x.2 = walkProbability (recolor17 e x).1 (recolor17 e x).2 := by
  apply Fintype.prod_of_injective e e.injective
  · intro j hj
    have hz : stepPositions (recolor17 e x).1 j = ∅ := by
      exact filter_eq_empty_iff.mpr (fun i _ hi => hj ⟨_,hi⟩)
    simp [satisfying,hz,Fintype.card_perm, Nat.factorial_ne_zero]
  · intro j
    have he : stepPositions (recolor17 e x).1 (e j) = stepPositions x.1 j := by
      simp [stepPositions,recolor17]
    unfold satisfying
    rw [he]
    rfl

def uses17 (S : Finset (Fin m)) (x : WalkPair m n k) :=
  ∀ i, (x.1 i).1 ∈ S

def kind17 (b : Bool) (x : WalkPair s n k) : Prop :=
  if b then printedSimpleLoop x else closedSTSL x

noncomputable def total17 (b : Bool) (s n k : ℕ) : ℝ :=
  loopSum (kind17 (s:=s) (n:=n) (k:=k) b)

theorem restrictedSum17 (b : Bool) (n k : ℕ) (S : Finset (Fin m)) :
    total17 b S.card n k =
      ∑ x : WalkPair m n k, if uses17 S x ∧ kind17 b x then walkProbability x.1 x.2 else 0 := by
  let e := (S.orderIsoOfFin rfl).toEquiv
  let a : Fin S.card ↪ Fin m := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  have hi (x : WalkPair S.card n k) : uses17 S (recolor17 a x) := fun i => (e _).property
  have hk (x : WalkPair S.card n k) : kind17 b (recolor17 a x) ↔ kind17 b x := by
    cases b
    · exact (letters17 a x).2
    · exact (letters17 a x).1
  rw [← sum_filter]
  unfold total17 loopSum
  refine sum_bij (fun x _ => recolor17 a x) ?_ ?_ ?_ (fun x _ => probColor17 a x)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,hi x,(hk x).mpr (mem_filter.mp hx).2⟩
  · intro x _ y _ he
    have ee := congrArg Prod.snd he
    refine Prod.ext ?_ ee
    funext i
    have hh := congrFun (congrArg Prod.fst he) i
    have e1 := congrArg Prod.fst hh
    have e2 := congrArg Prod.snd hh
    exact Prod.ext (a.injective e1) e2
  · intro x hx
    obtain ⟨hu,ht⟩ := (mem_filter.mp hx).2
    let y : WalkPair S.card n k :=
      (fun i => (e.symm ⟨(x.1 i).1,hu i⟩,(x.1 i).2),x.2)
    have hy : recolor17 a y = x := by
      refine Prod.ext ?_ rfl
      funext i
      refine Prod.ext ?_ rfl
      exact congrArg Subtype.val (e.apply_symm_apply ⟨_,hu i⟩)
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,(hk y).mp (hy.symm ▸ ht)⟩,hy⟩


theorem diff17 (b : Bool) (n : ℕ) {l : ℕ} (S : Finset (Fin m)) (a : Fin m)
    (hsize : l < S.card) :
    ∑ U ∈ S.powerset, (-1:ℝ)^U.card * total17 b (insert a U).card n l = 0 := by
  simp only [restrictedSum17 b n l (insert a _),mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  let V := univ.image (fun i => (x.1 i).1)
  have hV : V.card ≤ l := card_image_le.trans (by simp)
  obtain ⟨j,hj,hout⟩ := exists_mem_notMem_of_card_lt_card (hV.trans_lt hsize)
  have hne (i) : (x.1 i).1 ≠ j := fun h => hout (mem_image.mpr ⟨i,mem_univ _,h⟩)
  have hiff (U : Finset (Fin m)) :
      uses17 (insert a (insert j U)) x ↔ uses17 (insert a U) x := by
    simp [uses17,hne]
  conv_lhs =>
    arg 1
    rw [← insert_erase hj]
  rw [sum_powerset_insert (notMem_erase j S),← sum_add_distrib]
  apply sum_eq_zero
  intro U hU
  have hu : j ∉ U := fun h => notMem_erase j S (mem_powerset.mp hU h)
  rw [card_insert_of_notMem hu,pow_succ,hiff]
  ring

theorem single17 {k n : ℕ} (hk : 0 < k)
    (h : ∀ s, 2 ≤ s → total17 true s n k = ∑ l ∈ k.divisors, total17 false s n l) :
    total17 true 1 n k = ∑ l ∈ k.divisors, total17 false 1 n l := by
  let a : Fin (k+2) := 0
  let S := univ.erase a
  have ha : a ∉ S := notMem_erase _ _
  have hsize : k < S.card := by simp [S]
  have hsum : ∑ U ∈ S.powerset, (-1:ℝ)^U.card * (total17 true (insert a U).card n k -
      ∑ l ∈ k.divisors, total17 false (insert a U).card n l) = 0 := by
    simp only [mul_sub,sum_sub_distrib,diff17 true n S a hsize,mul_sum]
    rw [sum_comm]
    have he : ∀ l ∈ k.divisors, l < S.card :=
      fun l hl => (Nat.le_of_dvd hk (Nat.mem_divisors.mp hl).1).trans_lt hsize
    rw [sum_eq_zero (fun l hl => diff17 false n S a (he l hl)),sub_zero]
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))] at hsum
  · simpa only [card_empty,pow_zero,one_mul,insert_empty_eq,card_singleton,sub_eq_zero] using hsum
  · intro U hU hn
    have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
    have he : 2 ≤ (insert a U).card := by
      rw [card_insert_of_notMem (show a ∉ U from fun t => ha (mem_powerset.mp hU t))]
      omega
    rw [h _ he,sub_self,mul_zero]


theorem same22 (e : Fin s ≃ Fin (d/2)) (k n : ℕ) :
    (total17 true s n k = ∑ l ∈ k.divisors, total17 false s n l) ↔
    (walkSum (simpleLoop d) k n = ∑ l ∈ k.divisors, walkSum (stsl d) l n) := by
  have h1 : walkSum (simpleLoop d) k n = total17 true s n k :=
    match17 e _ _ (sl17 e)
  have h2 (l : ℕ) : walkSum (stsl d) l n = total17 false s n l :=
    match17 e _ _ (stsl17 e)
  simp only [h1,h2]

theorem solution : Audit.A4292.claim_43 ↔ Audit.A4292s43.claim_1 := by
  constructor
  · intro h d hd _ k n hk hn
    exact (same22 (Equiv.refl _) k n).mp (h (d/2) n k (by omega) hn hk)
  · intro h s n k hs hn hk
    have H (m : ℕ) (hm : 2 ≤ m) :
        total17 true m n k = ∑ l ∈ k.divisors, total17 false m n l := by
      have e := finCongr (show m = 2*m/2 by omega)
      exact (same22 (d:=2*m) e k n).mpr (h _ (by omega) (even_two_mul _) k n hk hn)
    rcases eq_or_lt_of_le (show 1 ≤ s from hs) with he | h'
    · subst s
      exact single17 hk H
    · exact H s h'

end Sub.S5755
