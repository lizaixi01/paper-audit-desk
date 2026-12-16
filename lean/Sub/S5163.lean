import Audit.A4405
import Audit.A4405s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5163

open Audit.A4405 Audit.A4405s1

def diffs {n : ℕ} (x y : CubeV n) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ y i).card

theorem weight_by_bits {n : ℕ} (x : CubeV n) :
    onesCount x = ∑ i, if x i then 1 else 0 := by
  simp [onesCount]

theorem diff_by_bits {n : ℕ} (x y : CubeV n) :
    diffs x y = ∑ i, if x i ≠ y i then 1 else 0 := by
  simp only [diffs,Finset.sum_boole,Nat.cast_id]

theorem weight_plus {n : ℕ} (x y : CubeV n) :
    onesCount x + onesCount y =
      diffs x y + 2 * ∑ i, if x i = true ∧ y i = true then 1 else 0 := by
  rw [weight_by_bits,weight_by_bits,diff_by_bits,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : x i <;> cases k : y i <;> decide

def extendBy {d : ℕ} (x : Prefix d) (b : Bool) : CubeV (d+1) :=
  Fin.snoc (α:=fun _ => Bool) x b

def stem {d : ℕ} (x : CubeV (d+1)) : Prefix d :=
  Fin.init (α:=fun _ => Bool) x

theorem stem_extend {d : ℕ} (x : Prefix d) (b : Bool) :
    stem (extendBy x b) = x := Fin.init_snoc _ _

theorem extend_stem {d : ℕ} (x : CubeV (d+1)) :
    extendBy (stem x) (x (Fin.last _)) = x := Fin.snoc_init_self _

theorem step_weight {d : ℕ} (x : CubeV (d+1)) :
    onesCount x = onesCount (stem x) + if x (Fin.last d) then 1 else 0 := by
  rw [weight_by_bits,weight_by_bits,Fin.sum_univ_castSucc]
  rfl

theorem step_diff {d : ℕ} (x y : CubeV (d+1)) :
    diffs x y = diffs (stem x) (stem y) + if x (Fin.last d) ≠ y (Fin.last d) then 1 else 0 := by
  rw [diff_by_bits,diff_by_bits,Fin.sum_univ_castSucc]
  rfl

def fillBit {d : ℕ} (r : ℕ) (x : Prefix d) : Bool := decide (onesCount x % 2 ≠ r)

theorem fill_parity {d r : ℕ} (hr : r < 2) (x : Prefix d) :
    onesCount (extendBy x (fillBit r x)) % 2 = r := by
  rw [step_weight,stem_extend]
  have q : extendBy x (fillBit r x) (Fin.last d) = fillBit r x := Fin.snoc_last _ _
  rw [q]
  simp only [fillBit,decide_eq_true_eq]
  split <;> omega

def fill {d : ℕ} (r : ℕ) (hr : r < 2) :
    Prefix d ≃ {x : CubeV (d+1) // onesCount x % 2 = r} where
  toFun x := ⟨extendBy x (fillBit r x),fill_parity hr x⟩
  invFun x := stem x.val
  left_inv x := stem_extend x _
  right_inv x := by
    apply Subtype.ext
    change extendBy (stem x.val) (fillBit r (stem x.val)) = x.val
    have a := x.property
    rw [step_weight] at a
    have q : fillBit r (stem x.val) = x.val (Fin.last d) := by
      unfold fillBit
      cases e : x.val (Fin.last d) <;> rw [e] at a <;> simp at a ⊢ <;> omega
    rw [q,extend_stem]

theorem via_stem {d : ℕ} (x : EvenV (d+1)) (y : OddV (d+1)) :
    CubeAdj x.val y.val ↔ linked (stem x.val) (stem y.val) := by
  change diffs x.val y.val = 1 ↔ diffs (stem x.val) (stem y.val) ≤ 1
  have a := weight_plus x.val y.val
  have b := x.property
  have c := y.property
  have t := step_diff x.val y.val
  split at t <;> omega

theorem link_swap {d : ℕ} (x y : Prefix d) : linked x y ↔ linked y x := by
  unfold linked
  simp only [ne_comm (a:=x _) (b:=y _)]

theorem via_fill {d : ℕ} (x y : Prefix d) :
    CubeAdj (fill 0 (by decide) x).val (fill 1 (by decide) y).val ↔ linked x y := by
  rw [via_stem]
  change linked (stem (extendBy x _)) (stem (extendBy y _)) ↔ linked x y
  rw [stem_extend,stem_extend]

theorem carry_one {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq K] (e : K ≃ I) (f : L ≃ J)
    {A : Matrix I J (ZMod 3)} {B : Matrix J I (ZMod 3)} (h : A * B = 1) :
    A.submatrix e f * B.submatrix f e = 1 := by
  rw [Matrix.submatrix_mul_equiv A B e f e, h, Matrix.submatrix_one_equiv]

theorem solution : Audit.A4405.claim_1 ↔ Audit.A4405s1.claim_1 := by
  constructor
  · intro h d
    obtain ⟨A,p,B,q,u,v⟩ := h (d+1) (by omega)
    let e : Prefix d ≃ EvenV (d+1) := fill 0 (by decide)
    let f : Prefix d ≃ OddV (d+1) := fill 1 (by decide)
    refine ⟨A.submatrix e f,B.submatrix f e,carry_one e f u,carry_one f e v,?_,?_⟩
    · intro x y
      exact (p (e x) (f y)).trans (via_fill x y)
    intro y x
    exact (q (f y) (e x)).trans ((via_fill x y).trans (link_swap x y))
  intro h n hn
  cases n with
  | zero => omega
  | succ d =>
    obtain ⟨A,B,u,v,p,q⟩ := h d
    let e : Prefix d ≃ EvenV (d+1) := fill 0 (by decide)
    let f : Prefix d ≃ OddV (d+1) := fill 1 (by decide)
    refine ⟨A.submatrix e.symm f.symm,?_,B.submatrix f.symm e.symm,?_,
      carry_one e.symm f.symm u,carry_one f.symm e.symm v⟩
    · intro x y
      exact (p (e.symm x) (f.symm y)).trans (via_stem x y).symm
    intro y x
    exact (q (f.symm y) (e.symm x)).trans
      ((link_swap _ _).trans (via_stem x y).symm)

end Sub.S5163
