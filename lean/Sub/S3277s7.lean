import Mathlib
import Audit.A3277
import Audit.A3277s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3277s7

open Audit.A3277
open scoped Classical
open Finset

private def dig (M a : ℕ) {n : ℕ} (i : Fin n) : ℤ := ↑(a / M ^ i.val % M)

private theorem reprNat {M : ℕ} (hp : 0 < M) (n : ℕ) (a : ℕ) (ha : a < M^n) :
    radixValue (M : ℤ) n (dig M a) = (a : ℤ) := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at ha
    simp [ha, radixValue]
  | succ n ih =>
    have hd : a / M < M ^ n := by
      rwa [Nat.div_lt_iff_lt_mul hp, ←pow_succ]
    have h : (fun i : Fin n => dig M a i.succ) = dig M (a / M) := by
      funext i
      simp only [dig, Fin.val_succ, Nat.div_div_eq_div_mul, pow_succ']
    rw [radixValue, h, ih _ hd]
    simpa [dig] using congrArg (fun x : ℕ => (x : ℤ)) (Nat.mod_add_div a M)

private theorem represent {M : ℕ} (hp : 0 < M) (n : ℕ) (x : Fin n → ℤ)
    (hx : ∀ i, 0 ≤ x i ∧ x i < M) :
    ∃ a : ℕ, a < M^n ∧ (a : ℤ) = radixValue M n x ∧
      ∀ i : Fin n, dig M a i = x i := by
  induction n with
  | zero => exact ⟨0,by simp,by simp [radixValue],fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a,ha,r,hd⟩ := ih (fun i => x i.succ) (fun i => hx _)
    let b := (x 0).toNat
    have h0 := hx 0
    have hb : b < M := by unfold b; omega
    have hb' : (b : ℤ) = x 0 := Int.toNat_of_nonneg h0.1
    refine ⟨b+M*a,?_,?_,?_⟩
    · rw [pow_succ']
      calc
        _ < M * (a+1) := by rw [mul_add,mul_one]; omega
        _ ≤ _ := Nat.mul_le_mul_left M ha
    · rw [radixValue, Nat.cast_add, Nat.cast_mul, hb', r]
    · intro i
      cases i using Fin.cases with
      | zero => simpa [dig, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb] using hb'
      | succ i =>
        simpa only [dig, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hb, zero_add] using hd i

private def inc (a : ℕ) : ℤ := a
private def pair (p : ℕ × ℕ) : ℤ × ℤ := (inc p.1, inc p.2)
private theorem incInj : Function.Injective inc := Nat.cast_injective
private theorem pairInj : Function.Injective pair :=
  fun _ _ h => Prod.ext (incInj (congrArg Prod.fst h)) (incInj (congrArg Prod.snd h))

private theorem liftVal {M : ℕ} (hp : 0 < M) (n : ℕ) (D : Finset ℤ)
    (s : Set ℕ) (hs : ∀ a, a ∈ s ↔ a < M^n ∧ ∀ i : Fin n, dig M a i ∈ D)
    (bd : ∀ x ∈ D, 0 ≤ x ∧ x < (M : ℤ)) :
    (digitValues M n D : Set ℤ) = inc '' s := by
  ext y
  simp only [digitValues, mem_coe, Set.mem_image, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨a,ha,r,hd⟩ := represent hp n (fun i => (x i).val) (fun i => bd _ (x i).property)
    exact ⟨a,(hs a).mpr ⟨ha,fun i => (hd i).symm ▸ (x i).property⟩,r⟩
  · rintro ⟨a,h,rfl⟩
    obtain ⟨ha,hd⟩ := (hs a).mp h
    exact ⟨fun i => ⟨dig M a i,hd i⟩,reprNat hp _ _ ha⟩

private theorem liftPairs {M : ℕ} (hp : 0 < M) (n : ℕ) (D : Finset (ℤ × ℤ))
    (s : Set (ℕ × ℕ))
    (hs : ∀ a b, (a,b) ∈ s ↔ a < M^n ∧ b < M^n ∧
      ∀ i : Fin n, (dig M a i,dig M b i) ∈ D)
    (bd : ∀ x ∈ D, (0 ≤ x.1 ∧ x.1 < (M : ℤ)) ∧ (0 ≤ x.2 ∧ x.2 < (M : ℤ))) :
    (radixPairs M n D : Set (ℤ × ℤ)) = pair '' s := by
  ext y
  simp only [radixPairs, mem_coe, Set.mem_image, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨a,ha,r,hd⟩ := represent hp n (fun i => (x i).val.1)
      (fun i => (bd _ (x i).property).1)
    obtain ⟨b,hb,t,he⟩ := represent hp n (fun i => (x i).val.2)
      (fun i => (bd _ (x i).property).2)
    refine ⟨(a,b),(hs a b).mpr ⟨ha,hb,fun i => ?_⟩,Prod.ext r t⟩
    rw [hd, he]
    exact (x i).property
  · rintro ⟨⟨a,b⟩,h,rfl⟩
    obtain ⟨ha,hb,hd⟩ := (hs a b).mp h
    exact ⟨fun i => ⟨(dig M a i,dig M b i),hd i⟩,
      Prod.ext (reprNat hp _ _ ha) (reprNat hp _ _ hb)⟩

private theorem pushSum (M : ℤ) (n : ℕ) (R : Finset (ℤ × ℤ)) (k : ℤ) :
    (radixPairs M n R).image (fun p => p.1 + k * p.2) =
    digitValues M n (R.image fun p => p.1 + k * p.2) := by
  let F := fun p : ℤ × ℤ => p.1 + k * p.2
  have he : ∀ m (x y : Fin m → ℤ),
      F (radixValue M m x,radixValue M m y) =
      radixValue M m (fun i => F (x i,y i)) := by
    intro m
    induction m with
    | zero => simp [F,radixValue]
    | succ m ih =>
      intro x y
      have eq := ih (fun i => x i.succ) (fun i => y i.succ)
      dsimp only [F] at *
      rw [radixValue,radixValue,radixValue,←eq]
      ring
  change (radixPairs M n R).image F = digitValues M n (R.image F)
  ext z
  simp only [radixPairs,digitValues,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨fun i => ⟨F (x i).val,mem_image_of_mem _ (x i).property⟩,
      (he _ (fun i => (x i).val.1) (fun i => (x i).val.2)).symm⟩
  · rintro ⟨y,rfl⟩
    have hr : ∀ i, ∃ p : R, F p.val = (y i).val := by
      intro i
      obtain ⟨p,h,r⟩ := mem_image.mp (y i).property
      exact ⟨⟨p,h⟩,r⟩
    choose x hx using hr
    refine ⟨_,⟨x,rfl⟩,?_⟩
    rw [he]
    exact congrArg (radixValue M n) (funext hx)

private theorem counted {M : ℕ} (hp : 0 < M) (n : ℕ) (D : Finset ℤ)
    (bd : ∀ x ∈ D, 0 ≤ x ∧ x < (M : ℤ)) :
    (digitValues M n D).card = D.card^n := by
  have inj : Function.Injective (fun x : Fin n → D => radixValue M n (fun i => (x i).val)) := by
    intro x y h
    obtain ⟨a,_,ra,ha⟩ := represent hp n (fun i => (x i).val) (fun i => bd _ (x i).property)
    obtain ⟨b,_,rb,hb⟩ := represent hp n (fun i => (y i).val) (fun i => bd _ (y i).property)
    have ab : a = b := incInj (ra.trans (h.trans rb.symm))
    subst b
    funext i
    exact Subtype.ext ((ha i).symm.trans (hb i))
  rw [digitValues,card_image_of_injective _ inj]
  simp

open Audit.A3277s7
variable {M : ℕ}

private theorem sameA (n : ℕ) (hm : 8 < M) :
    (digitValues M n {0,2,3,4} : Set ℤ) = inc '' constructionA n M := by
  apply liftVal (by omega)
  · intro a
    simp only [constructionA, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_insert,mem_singleton,dig,digitBase,Fin.forall_iff]
    norm_cast
  · intro x hx
    simp at hx
    omega

private theorem sameB (n : ℕ) (hm : 8 < M) :
    (digitValues M n {0,1,2,3} : Set ℤ) = inc '' constructionB n M := by
  apply liftVal (by omega)
  · intro a
    simp only [constructionB, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_insert,mem_singleton,dig,digitBase,Fin.forall_iff]
    norm_cast
  · intro x hx
    simp at hx
    omega

private theorem sameC (n : ℕ) (hm : 8 < M) :
    (digitValues M n {2,3,4,5} : Set ℤ) = inc '' constructionC n M := by
  apply liftVal (by omega)
  · intro a
    simp only [constructionC, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_insert,mem_singleton,dig,digitBase,Fin.forall_iff]
    norm_cast
  · intro x hx
    simp at hx
    omega

private theorem sameD (n : ℕ) (hm : 8 < M) :
    (digitValues M n {4,5,6,8} : Set ℤ) = inc '' constructionD n M := by
  apply liftVal (by omega)
  · intro a
    simp only [constructionD, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_insert,mem_singleton,dig,digitBase,Fin.forall_iff]
    norm_cast
  · intro x hx
    simp at hx
    omega

private theorem sameG (n : ℕ) (hm : 8 < M) :
    (radixPairs M n secondDigitRelation : Set (ℤ × ℤ)) =
      pair '' constructionG n M := by
  apply liftPairs (by omega)
  · intro a b
    simp only [constructionG, secondDigitRelation, Set.mem_setOf_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, mem_insert,mem_singleton,dig,digitBase,Fin.forall_iff, Prod.mk.injEq]
    norm_cast
  · intro x hx
    simp only [secondDigitRelation,mem_insert,mem_singleton] at hx
    rcases hx with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> dsimp <;> omega

private theorem sumC (n : ℕ) (hm : 8 < M) :
    (fun p : ℕ × ℕ => p.1 + p.2) '' constructionG n M = constructionC n M := by
  apply Set.image_injective.mpr incInj
  have eq : secondDigitRelation.image (fun p => p.1 + p.2) = {2,3,4,5} := by decide
  have hc := pushSum M n secondDigitRelation 1
  simp only [one_mul,eq] at hc
  rw [←sameC n hm, ←hc, coe_image,sameG n hm,Set.image_image,Set.image_image]
  congr 1

private theorem sumD (n : ℕ) (hm : 8 < M) :
    (fun p : ℕ × ℕ => p.1 + 2*p.2) '' constructionG n M = constructionD n M := by
  apply Set.image_injective.mpr incInj
  have eq : secondDigitRelation.image (fun p => p.1 + 2*p.2) = {4,5,6,8} := by decide
  have hc := pushSum M n secondDigitRelation 2
  rw [eq] at hc
  rw [←sameD n hm, ←hc, coe_image,sameG n hm,Set.image_image,Set.image_image]
  congr 1

private theorem subG (n : ℕ) :
    radixPairs M n secondDigitRelation ⊆
      (digitValues M n {0,2,3,4}).product (digitValues M n {0,1,2,3}) := by
  have bd : ∀ p ∈ secondDigitRelation, p.1 ∈ ({0,2,3,4} : Finset ℤ) ∧
      p.2 ∈ ({0,1,2,3} : Finset ℤ) := by decide
  intro p hp
  obtain ⟨x,_,rfl⟩ := mem_image.mp hp
  exact mem_product.mpr
    ⟨mem_image.mpr ⟨fun i => ⟨(x i).val.1, (bd _ (x i).property).1⟩,mem_univ _,rfl⟩,
      mem_image.mpr ⟨fun i => ⟨(x i).val.2,(bd _ (x i).property).2⟩,mem_univ _,rfl⟩⟩

private theorem sameDiff (n : ℕ) (hm : 8 < M) :
    (((fun p : ℕ × ℕ => (p.1 : ℤ) - p.2) '' constructionG n M).ncard : ℝ) =
      ((4^n : ℕ) : ℝ) ^ (Real.log 8 / Real.log 4) ↔
    ((radixPairs M n secondDigitRelation).image (fun p => p.1-p.2)).card = 8 ^ n := by
  have hr : ((4^n : ℕ) : ℝ) ^ (Real.log 8 / Real.log 4) = (8:ℝ)^n := by
    push_cast
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4),mul_comm,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4)]
    exact congrArg (fun a : ℝ => a^n) (Real.rpow_logb (b := 4) (x := 8)
      (by norm_num) (by norm_num) (by norm_num))
  rw [hr,←Set.ncard_coe_finset,coe_image,sameG n hm,Set.image_image]
  dsimp only [pair,inc]
  norm_cast

private theorem sizeA (n : ℕ) (hm : 8 < M) :
    (digitValues M n {0,2,3,4}).card = 4^n := by
  rw [counted (by omega : 0 < M) n _ (by intro x hx; simp at hx; omega)]
  rfl

private theorem sizeB (n : ℕ) (hm : 8 < M) :
    (digitValues M n {0,1,2,3}).card = 4^n := by
  rw [counted (by omega : 0 < M) n _ (by intro x hx; simp at hx; omega)]
  rfl

private theorem sizeC (n : ℕ) (hm : 8 < M) :
    (digitValues M n {2,3,4,5}).card = 4^n := by
  rw [counted (by omega : 0 < M) n _ (by intro x hx; simp at hx; omega)]
  rfl

private theorem sizeD (n : ℕ) (hm : 8 < M) :
    (digitValues M n {4,5,6,8}).card = 4^n := by
  rw [counted (by omega : 0 < M) n _ (by intro x hx; simp at hx; omega)]
  rfl

private theorem basecase :
    ((radixPairs M 0 secondDigitRelation).image (fun p => p.1-p.2)).card = 8 ^ 0 := by
  simp [radixPairs,radixValue,image_image]

private theorem first (h : Audit.A3277.claim_7) : Audit.A3277s7.claim_1 := by
  intro n M hm
  simp only
  refine ⟨?_,?_,?_,?_,(sumC n hm).subset,(sumD n hm).subset, (sameDiff n hm).mpr ?_⟩
  · rw [← Set.ncard_image_of_injective _ incInj,← sameA n hm,Set.ncard_coe_finset,sizeA n hm]
  · rw [← Set.ncard_image_of_injective _ incInj,← sameB n hm,Set.ncard_coe_finset,sizeB n hm]
  · rw [← Set.ncard_image_of_injective _ incInj,← sameC n hm,Set.ncard_coe_finset,sizeC n hm]
  · rw [← Set.ncard_image_of_injective _ incInj,← sameD n hm,Set.ncard_coe_finset,sizeD n hm]
  · rcases n.eq_zero_or_pos with rfl|hn
    · exact basecase
    exact (h n M hn (by omega)).2.2.2.2.2

private theorem later (h : Audit.A3277s7.claim_1) : Audit.A3277.claim_7 := by
  intro n m _ hp
  lift m to ℕ using (by omega)
  have hm : 8 < m := by omega
  refine ⟨subG n, sizeA n hm, sizeB n hm, ?_, ?_, (sameDiff n hm).mp (h n m hm).2.2.2.2.2.2⟩
  · have hc := pushSum m n secondDigitRelation 1
    simp only [one_mul] at hc
    have hs : secondDigitRelation.image (fun p => p.1 + p.2) = {2,3,4,5} := by decide
    rw [hc,hs]
    exact sizeC n hm
  · have hs : secondDigitRelation.image (fun p => p.1 + 2*p.2) = {4,5,6,8} := by decide
    rw [pushSum m n secondDigitRelation 2, hs]
    exact sizeD n hm

theorem solution : Audit.A3277.claim_7 ↔ Audit.A3277s7.claim_1 := ⟨first,later⟩

end Sub.S3277s7
