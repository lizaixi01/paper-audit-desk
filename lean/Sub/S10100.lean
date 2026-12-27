import Audit.A9839
import Audit.A9839s2
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10100

open Finset Audit.A9839 Audit.A9839s2
open scoped Classical

variable {V W : Type} [Fintype V] [Fintype W]

noncomputable def words (e : V ≃ W) : (V → Bool) ≃ Finset W where
  toFun a := univ.filter (fun w => a (e.symm w) = true)
  invFun s := fun v => decide (e v ∈ s)
  left_inv a := by
    funext v
    simp
  right_inv s := by
    ext w
    simp

theorem wordsAt (e : V ≃ W) (a : V → Bool) (x : V) :
    e x ∈ words e a ↔ a x = true := by
  simp [words]

theorem sizeWord (e : V ≃ W) (a : V → Bool) : wtN a = (words e a).card := by
  unfold wtN
  have eq : (words e a).card = ∑ w : W, if w ∈ words e a then 1 else 0 := by
    simp only [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,Nat.cast_id]
  rw [eq]
  apply Fintype.sum_equiv e
  intro x
  simp only [wordsAt]
  cases a x <;> simp

theorem linkPoly (G : SimpleGraph V) (R : W → W → Bool) (e : V ≃ W)
    (adj : ∀ x y, G.Adj x y ↔ R (e x) (e y) = true) (z : ℝ) :
    poly G z = weight R z := by
  have stableIff (a : V → Bool) : Stable G a ↔ stable R (words e a) := by
    constructor
    · intro h x hx y hy
      obtain ⟨u,rfl⟩ := e.surjective x
      obtain ⟨v,rfl⟩ := e.surjective y
      have k : R (e u) (e v) ≠ true := fun eq =>
        h u v ((adj u v).mpr eq) ((wordsAt e a u).mp hx) ((wordsAt e a v).mp hy)
      simpa using k
    · intro h u v huv hu hv
      have eq := h (e u) ((wordsAt e a u).mpr hu) (e v) ((wordsAt e a v).mpr hv)
      rw [(adj u v).mp huv] at eq
      contradiction
  unfold poly weight setsOf
  rw [Finset.sum_filter]
  have powset : (univ : Finset W).powerset = univ := by ext; simp
  rw [powset]
  apply Fintype.sum_equiv (words e)
  intro a
  simp only [sizeWord e a,stableIff a]

def side (d : ℕ) : (Fin d ⊕ Fin d) ≃ Bool × Fin d where
  toFun := Sum.elim (fun i => (false,i)) (fun i => (true,i))
  invFun x := if x.1 then Sum.inr x.2 else Sum.inl x.2
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro ⟨b,i⟩; cases b <;> rfl

theorem polyCopies (d t : ℕ) (z : ℝ) :
    poly (Audit.A9839.copies t (completeB d)) z = weight (Audit.A9839s2.copies t d) z := by
  apply linkPoly _ _ (Equiv.prodCongr (Equiv.refl _) (side d))
  rintro ⟨i,x⟩ ⟨j,y⟩
  change (i = j ∧ (completeB d).Adj x y) ↔ decide (i = j ∧ (side d x).1 ≠ (side d y).1) = true
  cases x <;> cases y <;> simp [completeB,crossG,side]

theorem polySingle (d : ℕ) (z : ℝ) :
    poly (completeB d) z = weight (Audit.A9839s2.copies 1 d) z := by
  let e : (Fin d ⊕ Fin d) ≃ Fin 1 × Bool × Fin d :=
    (side d).trans (Equiv.uniqueProd (Bool × Fin d) (Fin 1)).symm
  apply linkPoly _ _ e
  intro x y
  change (completeB d).Adj x y ↔ decide ((default : Fin 1) = default ∧
    (side d x).1 ≠ (side d y).1) = true
  cases x <;> cases y <;> simp [completeB,crossG,side]

theorem forOne (G : SimpleGraph V) : poly G 1 = (nIS G : ℝ) := by
  simp only [poly,nIS,one_pow,Finset.sum_boole]

theorem cardSets (R : W → W → Bool) : weight R 1 = ((setsOf R).card : ℝ) := by
  simp [weight]

theorem regCopies (t d : ℕ) : Reg (Audit.A9839.copies t (completeB d)) d := by
  rintro ⟨i,x⟩
  unfold deg
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Fintype.sum_sum_type]
    cases x <;> simp [Audit.A9839.copies,completeB,crossG]
  · intro j _ hn
    simp [Audit.A9839.copies, Ne.symm hn]
  · simp

theorem bipCopies (t d : ℕ) :
    Bip (Audit.A9839.copies t (completeB d)) (copySide t (lr _ _)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ ⟨_,h⟩
  cases x <;> cases y <;> simp [copySide,lr] <;> exact h.elim

theorem noVerts (G : SimpleGraph V) [IsEmpty V] (z : ℝ) : poly G z = 1 := by
  have st (a : V → Bool) : Stable G a := fun u => isEmptyElim u
  simp [poly, st, wtN]

theorem realPow (t d : ℕ) (hd : 0 < d) (x : ℝ) :
    x^t = x^(((2:ℝ)*d*t)/(2*d)) := by
  rw [mul_div_cancel_left₀ _ (by positivity : (2:ℝ)*d ≠ 0), Real.rpow_natCast]

theorem allForms (h : Audit.A9839s2.claim_1) (d t : ℕ) : equalityForms d t := by
  have card : Fintype.card (Fin t × (Fin d ⊕ Fin d)) = 2*d*t := by
    simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    ring
  have pw (z : ℝ) (hz : 0 ≤ z) :
      poly (Audit.A9839.copies t (completeB d)) z = (2*(1+z)^d-1)^t := by
    rcases d.eq_zero_or_pos with rfl|hd
    · rw [noVerts]; norm_num
    · rw [polyCopies]
      exact (h t d hd).2 z hz
  have b (z : ℝ) (hz : 0 ≤ z) : poly (completeB d) z = 2*(1+z)^d-1 := by
    rcases d.eq_zero_or_pos with rfl|hd
    · rw [noVerts]; norm_num
    · rw [polySingle]
      simpa only [pow_one] using (h 1 d hd).2 z hz
  have base : (nIS (completeB d) : ℝ) = (2:ℝ)^(d+1)-1 := by
    rw [← forOne,b 1 zero_le_one,pow_succ]
    norm_num
    ring
  have total : (nIS (Audit.A9839.copies t (completeB d)) : ℝ) = ((2:ℝ)^(d+1)-1)^t := by
    rw [← forOne,pw 1 zero_le_one,← b 1 zero_le_one,forOne,base]
  refine ⟨regCopies t d,bipCopies t d,card,⟨t,card⟩,?_,?_,total,fun hd => total.trans (realPow t d hd _)⟩
  · intro z hz
    exact ⟨(pw z hz).trans (congrArg (fun x : ℝ => x^t) (b z hz)).symm,pw z hz,
      fun hd => (pw z hz).trans (realPow t d hd _)⟩
  · rw [base,total]

theorem solution : Audit.A9839.claim_2 ↔ Audit.A9839s2.claim_1 := by
  constructor
  · intro h t d hd
    obtain ⟨_,_,_,_,ph,_,nums,_⟩ := h.1 d t
    refine ⟨?_,fun z hz => (polyCopies d t z).symm.trans (ph z hz).2.1⟩
    have hcast : ((setsOf (Audit.A9839s2.copies t d)).card : ℝ) =
        ((2:ℝ)^(d+1)-1)^t := by
      rw [← cardSets,← polyCopies,forOne,nums]
    have pos : 1 ≤ (2:ℕ)^(d+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast (show ((setsOf (Audit.A9839s2.copies t d)).card : ℝ) =
        (((2:ℕ)^(d+1)-1)^t : ℕ) by rw [Nat.cast_pow,Nat.cast_sub pos]; simpa using hcast)
  · intro h
    refine ⟨allForms h,?_⟩
    rintro N d ⟨t,rfl⟩
    exact ⟨t,rfl,allForms h d t⟩

end Sub.S10100
