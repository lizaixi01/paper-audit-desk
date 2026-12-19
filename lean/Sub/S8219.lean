import Mathlib
import Audit.A7304

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8219

open Audit.A7304 Finset
open scoped Classical
variable {ι : Type} {t p : ι → ℝ} {μ ν : ℝ} {i j k : ι}

theorem posTest (nn : obligNonneg t p) (gp : obligGenPos t p) (j : ι) : 0 < t j := by
  apply (nn.1 j).lt_of_ne
  intro h
  exact gp.2.2.2.2.2 j j (by unfold obligSigma;linarith)

theorem posSize (nn : obligNonneg t p) (gp : obligGenPos t p) (j : ι) :
    0 < obligSigma t p j := add_pos_of_pos_of_nonneg (posTest nn gp j) (nn.2 _)

theorem majorLe (nn : obligNonneg t p) (j : ι) : obligM t p j ≤ obligSigma t p j :=
  max_le (le_add_of_nonneg_right (nn.2 j)) (le_add_of_nonneg_left (nn.1 j))

theorem minorLe (par : obligParam μ ν) (imb : obligImbalanced μ t p j) :
    min (t j) (p j) ≤ obligM t p j/μ :=
  (le_div_iff₀ (zero_lt_one.trans par.1)).mpr (by rw [mul_comm];exact imb)

-- Use the red-arc definition p_k ≥ ν t_k.
theorem prove_claim_3 : Audit.A7304.claim_3 := by
  intro α _ _ t p nn _ μ ν par j k red
  have m : 0 ≤ obligM t p j := (nn.1 k).trans red.2.1
  calc
    obligSigma t p j = obligM t p j + min (t j) (p j) := (max_add_min _ _).symm
    _ ≤ (1+1/μ)*obligM t p j := by
      rw [add_mul,one_mul,one_div,inv_mul_eq_div]
      exact add_le_add le_rfl (minorLe par red.1)
    _ ≤ (ν + ν^2)*obligM t p j := mul_le_mul_of_nonneg_right par.2.2.2.2 m
    _ = ν*obligM t p j+ν*(ν*obligM t p j) := by ring
    _ ≤ obligSigma t p k := add_le_add red.2.2.1
      ((mul_le_mul_of_nonneg_left red.2.2.1 par.2.1.le).trans red.2.2.2)

theorem prove_claim_5 : Audit.A7304.claim_5 := by
  intro α _ _ t p _ _ μ ν par k _ i j a ri rj imb lo hi
  exact ⟨imb,ri.2.1.trans lo,(mul_le_mul_of_nonneg_left hi par.2.1.le).trans rj.2.2.1,ri.2.2.2⟩

theorem incoming [Fintype ι] :
    j∈obligNin μ ν t p k ↔ obligRed μ ν t p j k := by simp [obligNin]

theorem predecessor [Fintype ι] :
    j∈obligP μ ν t p k ↔ t j<t k ∧ ∃ a, obligRed μ ν t p a k ∧ obligRed μ ν t p a j := by
  simp [obligP,incoming]

theorem prove_claim_6 : Audit.A7304.claim_6 := by
  intro α _ _ t p _ _ μ ν par k _ r hr
  obtain ⟨ord,a,ak,_⟩ := predecessor.mp hr
  constructor
  · intro j jk i _ ir le
    have one := incoming.mp jk
    have two := incoming.mp ir
    exact incoming.mpr ⟨one.1,ord.le.trans one.2.1,
      (mul_le_mul_of_nonneg_left le par.2.1.le).trans two.2.2.1,two.2.2.2⟩
  · intro x hx
    rcases le_total (obligM t p x) (obligM t p a) with le|le
    · exact ⟨a,incoming.mpr ak,le⟩
    have red := incoming.mp hx
    exact ⟨x,incoming.mpr ⟨red.1,ak.2.1.trans le,red.2.2.1.trans ord.le,ak.2.2.2⟩,le_rfl⟩

-- Unfold the two operation chains. If i is tested first, it either
-- completes before the second test or both tests precede the shorter
-- processing operation.
theorem pairCost (gp : obligGenPos t p) (lt : t i<t j) :
    obligD t p i j =
      if p i < t j then t i+p i else t i+t j+min (p i) (p j) := by
  have ne : i ≠ j := by intro h;subst j;exact lt.false
  have pi : p i ≠ t j := (gp.2.2.2.1 j i).symm
  have pp : p i ≠ p j := fun e => ne (gp.2.1 _ _ e)
  rcases pi.lt_or_gt with l|l
  · simp [obligD,obligDelayOne,obligPairOrder,obligChain,obligMerge,lt.le,lt.not_ge,l,l.le,l.not_ge,
      obligSumBefore,obligOpDur]
  rcases pp.lt_or_gt with a|a
  · simp [obligD,obligDelayOne,obligPairOrder,obligChain,obligMerge,lt.le,lt.not_ge,l.not_gt,l.le,l.not_ge,
      a.le,a.not_ge,obligSumBefore,obligOpDur]
    ring
  · simp [obligD,obligDelayOne,obligPairOrder,obligChain,obligMerge,lt.le,lt.not_ge,l.not_gt,l.le,l.not_ge,
      a.le,a.not_ge,obligSumBefore,obligOpDur]
    ring

theorem firstCost (nn : obligNonneg t p) (gp : obligGenPos t p) (lt : t i<t j) :
    obligD t p i j ≤ obligSigma t p i+min (t j) (p j) ∧
    obligD t p i j ≤ obligSigma t p j+min (t i) (p i) := by
  have aux {a b c d : ℝ} (h : a ≤ b+c) (k : a ≤ b+d) : a ≤ b+min c d := by
    rw [←min_add_add_left];exact le_min h k
  rw [pairCost gp lt]
  unfold obligSigma
  split
  · rename_i l
    exact ⟨le_add_of_nonneg_right (le_min (nn.1 j) (nn.2 j)),
      aux (by linarith [nn.2 j]) (by linarith [nn.2 j])⟩
  · rename_i l
    have u := min_le_left (p i) (p j)
    have v := min_le_right (p i) (p j)
    constructor <;> apply aux <;> linarith

-- A single delay bound handles both orientations and all three
-- subsequent estimates.
theorem pairLe (nn : obligNonneg t p) (gp : obligGenPos t p) (ne : i ≠ j) :
    obligD t p i j ≤ obligSigma t p i+min (t j) (p j) := by
  rcases (show t i ≠ t j from fun e => ne (gp.1 _ _ e)).lt_or_gt with lt|lt
  · exact (firstCost nn gp lt).1
  · simpa only [obligD,add_comm (obligDelayOne t p j i)] using (firstCost nn gp lt).2

theorem ratio (nn : obligNonneg t p) (gp : obligGenPos t p) (ne : i ≠ j)
    {C : ℝ} (hc : 0<C) (left : min (t j) (p j)*C ≤ obligSigma t p i)
    (right : min (t i) (p i)*C ≤ obligSigma t p j) :
    obligRho t p i j ≤ 1+1/C := by
  unfold obligRho
  have pos : 0 < obligDStar t p i j := lt_min (posSize nn gp _) (posSize nn gp _)
  rw [div_le_iff₀ pos,add_mul,one_mul,one_div,inv_mul_eq_div]
  unfold obligDStar
  rcases le_total (obligSigma t p i) (obligSigma t p j) with le|le
  · rw [min_eq_left le]
    exact (pairLe nn gp ne).trans (add_le_add le_rfl ((le_div_iff₀ hc).mpr left))
  · rw [min_eq_right le]
    rw [show obligD t p i j = obligD t p j i by unfold obligD;exact add_comm _ _]
    exact (pairLe nn gp ne.symm).trans (add_le_add le_rfl ((le_div_iff₀ hc).mpr right))

theorem bluePenalty (nn : obligNonneg t p) (par : obligParam μ ν)
    (ri : obligRed μ ν t p i k) (rj : obligRed μ ν t p j k) :
    min (t j) (p j)*(μ*ν) ≤ obligSigma t p i := by
  rw [show min (t j) (p j)*(μ*ν)=ν*(μ*min (t j) (p j)) by ring]
  exact (mul_le_mul_of_nonneg_left rj.1 par.2.1.le).trans
    (rj.2.2.1.trans (ri.2.1.trans (majorLe nn _)))

theorem prove_claim_7 : Audit.A7304.claim_7 := by
  intro α _ _ t p nn gp μ ν par k i j ne ri rj
  exact ⟨le_min (ri.2.1.trans (majorLe nn _)) (rj.2.1.trans (majorLe nn _)),
    ratio nn gp ne (mul_pos (zero_lt_one.trans par.1) par.2.1)
      (bluePenalty nn par ri rj) (bluePenalty nn par rj ri)⟩

theorem greenSize (par : obligParam μ ν)
    (ri : obligRed μ ν t p i j) (rk : obligRed μ ν t p i k) :
    (ν+ν^2)*t k ≤ obligSigma t p j := by
  have le := (mul_le_mul_of_nonneg_left rk.2.1 par.2.1.le).trans ri.2.2.1
  rw [show (ν+ν^2)*t k=ν*t k+ν*(ν*t k) by ring]
  exact add_le_add le ((mul_le_mul_of_nonneg_left le par.2.1.le).trans ri.2.2.2)

theorem prove_claim_8 : Audit.A7304.claim_8 := by
  intro α _ _ t p nn gp μ ν par k j mem
  obtain ⟨lt,i,rk,rj⟩ := predecessor.mp mem
  have ne : j ≠ k := by intro e;subst k;exact lt.false
  have pos := add_pos_of_pos_of_nonneg par.2.1 (sq_nonneg ν)
  have a := greenSize par rj rk
  have b := greenSize par rk rk
  exact ⟨le_min a b,ratio nn gp ne pos
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) pos.le).trans (by rw [mul_comm];exact a))
    ((mul_le_mul_of_nonneg_right ((min_le_left _ _).trans lt.le) pos.le).trans
      (by rw [mul_comm];exact b))⟩

-- Having both an incoming and an outgoing red arc forces a
-- processing-heavy job. Its processing component is its major size.
theorem heavy {a : ι} (nn : obligNonneg t p) (gp : obligGenPos t p)
    (par : obligParam μ ν) (out : obligRed μ ν t p i k)
    (inc : obligRed μ ν t p a i) : obligM t p i = p i := by
  apply max_eq_right
  by_contra! lt
  have le := out.1
  unfold obligImbalanced obligM at le
  rw [min_eq_right lt.le,max_eq_left lt.le] at le
  have m := (div_lt_iff₀ par.2.1).mp par.2.2.2.1
  have high := mul_lt_mul_of_pos_right m (posTest nn gp i)
  rw [one_mul,mul_assoc] at high
  exact high.not_ge ((mul_le_mul_of_nonneg_left inc.2.2.2 (zero_lt_one.trans par.1).le).trans le)

theorem specialPenalty {a : ι} (nn : obligNonneg t p) (gp : obligGenPos t p)
    (par : obligParam μ ν) (ri : obligRed μ ν t p i k) (rj : obligRed μ ν t p j k)
    (ai : obligRed μ ν t p a i) (aj : obligRed μ ν t p a j) :
    min (t j) (p j)*(ν*(μ+1)) ≤ obligSigma t p i := by
  let b := min (t j) (p j)
  have low : ν*b ≤ t i :=
    (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans aj.2.1) par.2.1.le).trans ai.2.2.1
  have big : ν*(μ*b) ≤ p i := by
    rw [←heavy nn gp par ri ai]
    exact (mul_le_mul_of_nonneg_left rj.1 par.2.1.le).trans (rj.2.2.1.trans ri.2.1)
  rw [show min (t j) (p j)*(ν*(μ+1))=ν*b+ν*(μ*b) by unfold b;ring]
  exact add_le_add low big

theorem prove_claim_9 : Audit.A7304.claim_9 := by
  intro α _ _ t p nn gp μ ν par k i j s spec
  obtain ⟨ne,ri,rj,⟨a,ai,aj⟩,floor,_,_,_,ds,_,split⟩ := spec
  have pos := mul_pos par.2.1 (add_pos (zero_lt_one.trans par.1) zero_lt_one)
  have bound := ratio nn gp ne pos (specialPenalty nn gp par ri rj ai aj)
    (specialPenalty nn gp par rj ri aj ai)
  have dspos := (posTest nn gp k).trans_le (floor.trans ds)
  have dpos : 0 < obligDStar t p i j := lt_min (posSize nn gp _) (posSize nn gp _)
  have eq : s.dB/s.dsB=obligRho t p i j :=
    (div_eq_div_iff dspos.ne' dpos.ne').mpr (split.trans (mul_comm _ _))
  exact ⟨floor.trans ds,eq.trans_le bound⟩

end Sub.S8219
