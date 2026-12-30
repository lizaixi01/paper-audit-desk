import Mathlib
import Audit.A3277
import Audit.A3277s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3277s6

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
    (s : Finset ℕ) (hs : ∀ a, a ∈ s ↔ a < M^n ∧ ∀ i : Fin n, dig M a i ∈ D)
    (bd : ∀ x ∈ D, 0 ≤ x ∧ x < (M : ℤ)) :
    digitValues M n D = s.image inc := by
  ext y
  simp only [digitValues, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨a,ha,r,hd⟩ := represent hp n (fun i => (x i).val) (fun i => bd _ (x i).property)
    exact ⟨a,(hs a).mpr ⟨ha,fun i => (hd i).symm ▸ (x i).property⟩,r⟩
  · rintro ⟨a,h,rfl⟩
    obtain ⟨ha,hd⟩ := (hs a).mp h
    exact ⟨fun i => ⟨dig M a i,hd i⟩,reprNat hp _ _ ha⟩

private theorem liftPairs {M : ℕ} (hp : 0 < M) (n : ℕ) (D : Finset (ℤ × ℤ))
    (s : Finset (ℕ × ℕ))
    (hs : ∀ a b, (a,b) ∈ s ↔ a < M^n ∧ b < M^n ∧
      ∀ i : Fin n, (dig M a i,dig M b i) ∈ D)
    (bd : ∀ x ∈ D, (0 ≤ x.1 ∧ x.1 < (M : ℤ)) ∧ (0 ≤ x.2 ∧ x.2 < (M : ℤ))) :
    radixPairs M n D = s.image pair := by
  ext y
  simp only [radixPairs, mem_image, mem_univ, true_and]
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

open Audit.A3277s6
variable {M : ℕ}

private theorem sameA (n : ℕ) (hm : 7 ≤ M) :
    digitValues M n {0,1,3} = (allowedA M n).image inc := by
  apply liftVal (by omega)
  · intro a
    simp only [allowedA,mem_filter,mem_range,mem_insert,mem_singleton,dig,digit]
    norm_cast
  · intro x hx
    simp at hx
    omega

private theorem sameC (n : ℕ) (hm : 7 ≤ M) :
    digitValues M n {1,3,4} = (allowedC M n).image inc := by
  apply liftVal (by omega)
  · intro a
    simp only [allowedC,mem_filter,mem_range,mem_insert,mem_singleton,dig,digit]
    norm_cast
  · intro x hx
    simp at hx
    omega

private theorem memR (a b : ℤ) : (a,b) ∈ firstDigitRelation ↔
    a ∈ ({0,1,3} : Finset ℤ) ∧ b ∈ ({0,1,3} : Finset ℤ) ∧ a ≠ b := by
  simp [firstDigitRelation]
  omega

private theorem sameG (n : ℕ) (hm : 7 ≤ M) :
    radixPairs M n firstDigitRelation = (constructedG M n).image pair := by
  apply liftPairs (by omega)
  · intro a b
    have prod (s t : Finset ℕ) : (a,b) ∈ s.product t ↔ a ∈ s ∧ b ∈ t := mem_product
    simp only [constructedG, allowedB,allowedA,mem_filter,prod,mem_range,
      memR,forall_and,mem_insert,mem_singleton,dig,digit]
    norm_cast
    tauto
  · rintro ⟨a,b⟩ hx
    rw [memR] at hx
    simp at hx
    dsimp
    omega

private theorem sameSum (n : ℕ) (hm : 7 ≤ M) :
    ((radixPairs M n firstDigitRelation).image fun p => p.1+p.2) =
      (sumSet M n).image inc := by
  rw [sameG n hm,sumSet,image_image,image_image]
  congr 1


private theorem sameDiff (n : ℕ) (hm : 7 ≤ M) :
    ((radixPairs M n firstDigitRelation).image fun p => p.1-p.2) =
      differences M n := by
  rw [sameG n hm, differences, image_image]
  rfl

private theorem sumC (n : ℕ) (hm : 7 ≤ M) : sumSet M n = allowedC M n := by
  apply image_injective incInj
  rw [← sameSum n hm,←sameC n hm]
  have eq : firstDigitRelation.image (fun p => p.1 + p.2) = {1,3,4} := by decide
  simpa only [one_mul,eq] using pushSum M n firstDigitRelation 1

private theorem subG (n : ℕ) (hm : 7 ≤ M) :
    radixPairs M n firstDigitRelation ⊆
      (digitValues M n {0,1,3}).product (digitValues M n {0,1,3}) := by
  rw [sameG n hm, sameA n hm]
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  have hp' := mem_product.mp (mem_filter.mp hp).1
  exact mem_product.mpr ⟨mem_image_of_mem inc hp'.1,mem_image_of_mem inc hp'.2⟩

private theorem equivData (n : ℕ) (hm : 7 ≤ M) :
    (let A := digitValues M n {0,1,3}
     let G := radixPairs M n firstDigitRelation
     G ⊆ A.product A ∧ A.card = 3^n ∧
      (G.image fun ab => ab.1+ab.2).card = 3^n ∧
      (G.image fun ab => ab.1-ab.2).card = 6^n ∧ G.card = 6^n) ↔
    ((allowedA M n).card = 3^n ∧ (sumSet M n).card = 3^n ∧
      (differences M n).card = 6^n ∧ (constructedG M n).card = 6^n) := by
  dsimp only
  rw [and_iff_right (subG n hm),sameSum n hm,sameDiff n hm,sameA n hm,sameG n hm,
    card_image_of_injective _ incInj,card_image_of_injective _ incInj,
    card_image_of_injective _ pairInj]

theorem solution : Audit.A3277.claim_6 ↔ Audit.A3277s6.claim_1 := by
  constructor
  · intro h n M hn hm
    obtain ⟨a,b,c,d⟩ := (equivData n hm).mp (h n M hn (by omega))
    exact ⟨rfl,a.le,a.le,b.le,a,a,b,sumC n hm,d,c⟩
  · intro h n M hn hm
    lift M to ℕ using (by omega)
    have hM : 7 ≤ M := by omega
    obtain ⟨_,_,_,_,a,_,b,_,d,c⟩ := h n M hn hM
    exact (equivData n hM).mpr ⟨a,b,c,d⟩

end Sub.S3277s6
