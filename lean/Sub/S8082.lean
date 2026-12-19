import Mathlib
import Audit.A4405

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8082

open Audit.A4405 Finset
open scoped Classical
variable {n : ℕ}
abbrev F := ZMod 3
abbrev Weight (n : ℕ) := CubeV n → CubeV n → F

theorem opposite {x y : CubeV n} (h : CubeAdj x y) :
    onesCount x % 2 ≠ onesCount y % 2 := by
  obtain ⟨i,eq⟩ := card_eq_one.mp h
  have ne : x i≠y i := (mem_filter.mp (show i∈univ.filter (fun j => x j≠y j)
    by rw [eq];simp)).2
  have same (j) (hj : j∈univ.erase i) : x j=y j := by
    by_contra e
    have mem : j∈univ.filter (fun j => x j≠y j) := mem_filter.mpr ⟨mem_univ _,e⟩
    rw [eq,mem_singleton] at mem
    exact (mem_erase.mp hj).1 mem
  have tails : (∑ j∈univ.erase i, if x j then 1 else 0 : ℕ) =
      ∑ j∈univ.erase i, if y j then 1 else 0 :=
    sum_congr rfl fun j hj => by rw [same j hj]
  unfold onesCount
  rw [card_filter,card_filter,←add_sum_erase _ _ (mem_univ i),
    ←add_sum_erase _ (fun j => if y j then 1 else 0) (mem_univ i),tails]
  cases a : x i <;> cases b : y i <;> simp [a,b] at ne ⊢ <;> omega

def put (a : Bool) (x : CubeV n) : CubeV (n+1) := Fin.cons a x
def rest (x : CubeV (n+1)) : CubeV n := fun i => x i.succ

theorem expand (x : CubeV (n+1)) : ∃ a y, x=put a y :=
  ⟨x 0,rest x,by funext i;cases i using Fin.cases <;> simp [put,rest]⟩

theorem putEq (a b : Bool) (x y : CubeV n) : put a x=put b y ↔ a=b ∧ x=y :=
  by
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    change e (a,x)=e (b,y) ↔ _
    rw [e.injective.eq_iff,Prod.mk.injEq]

theorem stepAdj (a b : Bool) (x y : CubeV n) :
    CubeAdj (put a x) (put b y) ↔ if a=b then CubeAdj x y else x=y := by
  unfold CubeAdj
  rw [card_filter,Fin.sum_univ_succ]
  simp only [put,Fin.cons_zero,Fin.cons_succ,←card_filter]
  by_cases h : a=b
  · simp [h]
  · simp [h]
    exact ⟨fun e => funext fun i => @e i, fun e i => congrFun e i⟩

-- A signed weighted adjacency matrix for the entire cube. Doubling
-- adds a matching between the halves. Opposite diagonal blocks cancel
-- the off-diagonal terms in the square.
def grow (M : Weight n) (c : F) : Weight (n+1) := fun x y =>
  if x 0 then
    if y 0 then M (rest x) (rest y) else if rest x=rest y then 1 else 0
  else if y 0 then (if rest x=rest y then c else 0) else -M (rest x) (rest y)

theorem growEntry (M : Weight n) (c : F) (a b : Bool) (x y : CubeV n) :
    grow M c (put a x) (put b y) =
    if a then (if b then M x y else if x=y then 1 else 0)
    else (if b then (if x=y then c else 0) else -M x y) := by
  have e (d) (u : CubeV n) : rest (put d u) = u := by funext i;simp [put,rest]
  rw [grow,e,e]
  simp [put]

theorem cubeSum (f : CubeV (n+1) → F) :
    ∑ z, f z = (∑ z, f (put true z)) + ∑ z, f (put false z) := by
  rw [←(Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,
    Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

theorem growSupport {M : Weight n} {c : F} (pc : c ≠ 0)
    (h : ∀ x y, M x y ≠ 0 ↔ CubeAdj x y) :
    ∀ x y, grow M c x y ≠ 0 ↔ CubeAdj x y := by
  intro x y
  obtain ⟨a,x,rfl⟩ := expand x
  obtain ⟨b,y,rfl⟩ := expand y
  rw [growEntry,stepAdj]
  cases a <;> cases b <;> simp [h,pc]

def Squared (M : Weight n) (d : F) :=
  ∀ x y, (∑ z, M x z*M z y)=if x=y then d else 0

theorem growSquare {M : Weight n} {d : F} (h : Squared M d) (c : F) :
    Squared (grow M c) (d+c) := by
  intro x y
  obtain ⟨a,x,rfl⟩ := expand x
  obtain ⟨b,y,rfl⟩ := expand y
  rw [cubeSum]
  simp_rw [putEq,growEntry]
  cases a <;> cases b <;>
    simp [ite_mul,mul_ite,h x y] <;>
    (try split_ifs) <;> ring

theorem chooseSign (d : F) : ∃ c : F, c≠0 ∧ d+c≠0 := by
  by_cases e : d+1=0
  · refine ⟨-1,by decide,?_⟩
    rw [eq_neg_of_add_eq_zero_left e]
    decide
  · exact ⟨1,one_ne_zero,e⟩

theorem build (n : ℕ) : ∃ (M : Weight n) (d : F),
    (∀ x y, M x y ≠ 0 ↔ CubeAdj x y) ∧ Squared M d ∧ (1 ≤ n → d≠0) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ => 0,0,fun x y => by simp [CubeAdj],by intro x y;simp,by omega⟩
  | succ n ih =>
    obtain ⟨M,d,support,sq,_⟩ := ih
    obtain ⟨c,pc,pd⟩ := chooseSign d
    exact ⟨grow M c,d+c,growSupport pc support,growSquare sq c,fun _ => pd⟩

theorem restrictDot {M : Weight n} {d : F} (h : ∀ x y, M x y≠0 ↔ CubeAdj x y)
    (hd : Squared M d) (x y : CubeV n) (P : CubeV n → Prop)
    [Fintype {z // P z}] (part : ∀ z, CubeAdj x z → P z) :
    (∑ z : {z // P z}, M x z.val*M z.val y)=if x=y then d else 0 := by
  let D := univ.filter P
  rw [←sum_subtype D (show ∀ z, z∈D ↔ P z by simp [D])
    (fun z => M x z * M z y)]
  refine (sum_subset (subset_univ D) ?_).trans (hd x y)
  intro z _ off
  have zero : M x z=0 := by
    by_contra ne
    exact off (mem_filter.mpr ⟨mem_univ _,part z ((h _ _).mp ne)⟩)
  rw [zero,zero_mul]

theorem prove_claim_1 : Audit.A4405.claim_1 := by
  intro n hn
  obtain ⟨M,d,support,sq,good⟩ := build n
  have pos := good hn
  let A : Matrix (EvenV n) (OddV n) F := Matrix.of (fun x y => M x.val y.val)
  let B : Matrix (OddV n) (EvenV n) F := Matrix.of (fun y x => M y.val x.val * d⁻¹)
  refine ⟨A,fun x y => support _ _,B,?_,?_,?_⟩
  · intro y x
    have sym : CubeAdj y.val x.val ↔ CubeAdj x.val y.val := by
      unfold CubeAdj
      rw [filter_congr (s:=univ)
        (show ∀ i∈univ, y.val i≠x.val i ↔ x.val i≠y.val i from fun _ _ => ne_comm)]
    change M y.val x.val * d⁻¹ ≠ 0 ↔ _
    rw [←sym,←support]
    exact ⟨fun h e => h (by rw [e,zero_mul]),fun h => mul_ne_zero h (inv_ne_zero pos)⟩
  · ext x y
    rw [Matrix.mul_apply,Matrix.one_apply]
    change (∑ z : OddV n, M x.val z.val * (M z.val y.val * d⁻¹)) = _
    simp_rw [←mul_assoc]
    rw [←sum_mul,restrictDot support sq _ _ (fun z => onesCount z % 2=1)
      (fun z e => by have := opposite e;have := x.property;omega)]
    by_cases e : x.val=y.val
    · simp [Subtype.ext e,mul_inv_cancel₀ pos]
    · simp [e,show x≠y from fun h => e (congrArg Subtype.val h)]
  · ext x y
    rw [Matrix.mul_apply,Matrix.one_apply]
    change (∑ z : EvenV n, M x.val z.val*d⁻¹*M z.val y.val) = _
    simp_rw [mul_right_comm _ d⁻¹]
    rw [←sum_mul,restrictDot support sq _ _ (fun z => onesCount z % 2=0)
      (fun z e => by have := opposite e;have := x.property;omega)]
    by_cases e : x.val=y.val
    · simp [Subtype.ext e,mul_inv_cancel₀ pos]
    · simp [e,show x≠y from fun h => e (congrArg Subtype.val h)]

end Sub.S8082
