import Mathlib
import Audit.A4416

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8036

open Audit.A4416 Finset TSMColor
open scoped Classical
variable {A I : Type*} [Fintype A] [Fintype I] {E : A → I → Prop} {col : A → I → TSMColor}

-- arXiv:0905.4100v1, Theorem 5, source lines 1234-1244, quantifies
-- over every positive epsilon and prints ALG/OPT - epsilon >= alpha.
-- The proof at lines 1581-1591 instead uses ALG/OPT + epsilon >= alpha.
-- This refutation concerns only the displayed minus sign.
-- The family below satisfies even the original OPT = Omega(n) hypothesis:
-- on the complete bipartite graph every realization has OPT exactly n.
-- The diagonal and a cyclic shift form a maximum alternating two-flow,
-- as required for the unit-type case at lines 1260-1293.
variable {n : ℕ}

def cyclic (a i : Fin n) : TSMColor :=
  if i=a then blue else if i=finRotate n a then red else uncolored

theorem diff (hn : 2 ≤ n) (a : Fin n) : finRotate n a ≠ a := by
  have : NeZero n := ⟨by omega⟩
  intro h
  rw [finRotate_apply] at h
  have z : (1 : Fin n)=0 := add_left_cancel (a:=a) (by simpa using h)
  have v := congrArg Fin.val z
  simp [Nat.mod_eq_of_lt (by omega : 1<n)] at v


theorem isBlue (a i : Fin n) : cyclic a i=blue ↔ i=a := by
  unfold cyclic
  split_ifs <;> simp_all

theorem isRed (hn : 2 ≤ n) (a i : Fin n) : cyclic a i=red ↔ i=finRotate n a := by
  unfold cyclic
  by_cases e : i=a
  · subst i
    rw [ite_eq_left rfl]
    exact iff_of_false (by decide) (diff hn a).symm
  rw [ite_eq_right e]
  split <;> simp_all

theorem adColor (hn : 2 ≤ n) (a : Fin n) :
    tsmBlueAd cyclic a=1 ∧ tsmRedAd cyclic a=1 := by
  unfold tsmBlueAd tsmRedAd
  constructor
  · refine card_eq_one.mpr ⟨a,?_⟩
    ext i;simp [isBlue]
  · refine card_eq_one.mpr ⟨finRotate n a,?_⟩
    ext i;simp [isRed hn]

theorem impColor (hn : 2 ≤ n) (i : Fin n) :
    tsmBlueImp cyclic i=1 ∧ tsmRedImp cyclic i=1 := by
  unfold tsmBlueImp tsmRedImp
  constructor
  · refine card_eq_one.mpr ⟨i,?_⟩
    ext a;simp [isBlue];exact eq_comm
  · refine card_eq_one.mpr ⟨(finRotate n).symm i,?_⟩
    ext a
    simp only [mem_filter,mem_univ,true_and,mem_singleton,isRed hn,Equiv.eq_symm_apply]
    exact eq_comm

theorem twoFlow (hn : 2 ≤ n) :
    TSMIsMaximumColoring (fun (_ _ : Fin n) => True) cyclic := by
  have right (a : Fin n) :
      (univ.filter (fun i => TSMSupport cyclic a i)).card = 2 := by
    have eq : univ.filter (fun i => TSMSupport cyclic a i) = {a,finRotate n a} := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      unfold TSMSupport cyclic;split_ifs <;> simp_all
    rw [eq,card_pair (diff hn a).symm]
  have left (i : Fin n) :
      (univ.filter (fun a => TSMSupport cyclic a i)).card = 2 := by
    have eq : univ.filter (fun a => TSMSupport cyclic a i) = {i,(finRotate n).symm i} := by
      ext a
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,
        Equiv.eq_symm_apply]
      unfold TSMSupport cyclic
      split_ifs <;> simp_all [eq_comm]
    have ne : i≠(finRotate n).symm i :=
      fun h => diff hn i ((Equiv.eq_symm_apply (finRotate n)).mp h)
    rw [eq,card_pair ne]
  have count (F : Fin n → Fin n → Prop) :
      tsmFlowCard F = ∑ a, (univ.filter (fun i => F a i)).card := by
    unfold tsmFlowCard
    rw [card_filter,Fintype.sum_prod_type]
    simp_rw [card_filter]
  refine ⟨⟨?_,?_,?_,?_⟩,⟨fun _ _ _ => trivial,fun a => (right a).le,
    fun i => (left i).le⟩,?_⟩
  · intro i
    exact Or.inr (Or.inr (impColor hn i))
  · intro a
    exact Or.inr (Or.inr (Or.inr (Or.inl (adColor hn a))))
  · intro a ha;unfold TSMBlueBlue at ha;have := adColor hn a;omega
  · intro a ha;unfold TSMBlueBlue at ha;have := adColor hn a;omega
  · intro F feas
    rw [count,count]
    apply sum_le_sum
    intro a _
    exact (feas.2.1 a).trans_eq (right a).symm

omit [Fintype I] in
theorem runBound [DecidableEq A] [DecidableEq I] (col : A → I → TSMColor)
    (L : List I) (used : Finset A) (c : I → ℕ) (k : ℕ) :
    (tsmRunAux col used c k L).2 ≤ k+L.length := by
  induction L generalizing used c k with
  | nil => simp [tsmRunAux]
  | cons i L ih =>
    rw [tsmRunAux,List.length_cons]
    split
    next => exact (ih _ _ k).trans (by omega)
    next a =>
      split
      next => exact (ih _ _ k).trans (by omega)
      next => exact (ih _ _ (k+1)).trans (by omega)

theorem completeOpt [DecidableRel (fun (_ _ : Fin n) => True)] (s : Fin n → Fin n) :
    optSize (fun (_ _ : Fin n) => True) (List.ofFn s)=n := by
  let L := List.ofFn s
  have len : L.length=n := List.length_ofFn
  let u := fun t : Fin L.length => some (Fin.cast len t)
  have realized : RealizationMatching (fun (_ _ : Fin n) => True) L u := by
    refine ⟨fun _ _ _ => trivial,?_⟩
    intro x y a hx hy
    have eq : Fin.cast len x = Fin.cast len y := Option.some.inj (hx.trans hy.symm)
    exact (finCongr len).injective eq
  apply le_antisymm
  · apply Finset.sup_le
    intro g _
    unfold realizationScore
    split
    next => exact (card_filter_le _ _).trans (by simp)
    next => exact Nat.zero_le _
  · unfold optSize
    apply le_trans _ (Finset.le_sup (mem_univ u))
    unfold realizationScore
    rw [ite_eq_left realized]
    simp [u,L]

theorem alphaGap : 2/3 < tsmAlpha := by
  have e : 271/100 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  unfold tsmAlpha
  have pos : 0 < 4/3 - 2/(3*Real.exp 1) := by
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    linarith
  rw [lt_div_iff₀ pos]
  field_simp
  nlinarith

-- Taking epsilon = 1/3 forces an impossible ratio strictly above 1.
theorem neverGood (hn : 2 ≤ n) (γ : ℝ) :
    tsmGoodProb (fun (_ _ : Fin n) => True) cyclic (1/3) γ = 0 := by
  have allOpt [DecidableRel (fun (_ _ : Fin n) => True)]
      {m : ℕ} (h : m=n) (s : Fin m → Fin n) :
      optSize (fun (_ _ : Fin n) => True) (List.ofFn s)=n := by
    subst m;exact completeOpt s
  unfold tsmGoodProb
  apply sum_eq_zero
  intro s _
  split
  next h =>
    have alg : tsmAlgSize cyclic (List.ofFn s) ≤ n := by
      unfold tsmAlgSize
      apply le_trans (@runBound _ _ _ (fun _ _ => Classical.propDecidable _)
        (fun _ _ => Classical.propDecidable _) _ _ _ _ _)
      simp
    have ratio := h.2
    erw [@allOpt (fun _ _ => Classical.propDecidable _) _ (Fintype.card_fin n) s] at ratio
    have pn : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
    have ub := (div_le_one pn).mpr (Nat.cast_le.mpr alg)
    linarith [alphaGap]
  next => exact mul_zero _

theorem refute_claim_3 : ¬ Audit.A4416.claim_3 := by
  intro claim
  obtain ⟨c,pc,γ,_,N,hN,h⟩ := claim.1 (1/3) (by norm_num)
  let n := N+1
  have hn : 2 ≤ n := by unfold n;omega
  have pn : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have le := h n (by unfold n;omega) (Fintype.card_fin n) _ _ (twoFlow hn)
  rw [neverGood hn γ] at le
  linarith [Real.exp_lt_one_iff.mpr (show -c*n<0 from mul_neg_of_neg_of_pos (neg_lt_zero.mpr pc) pn)]

end Sub.S8036
