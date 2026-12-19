import Mathlib
import Audit.A7304

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8393

open Audit.A7304 Finset
open scoped Classical
variable {ι : Type} {t p : ι → ℝ} {μ ν : ℝ} {i j k : ι}

-- arXiv 2406.16734v1, Corollary 3.2.
-- Certificates for the negative half-line, followed by monotonicity
-- of the equation obtained on dividing by the fourth power.
lemma negativePoly {x : ℝ} (hx : x ≤ 0) : obligPoly x < 0 := by
  by_cases h : x ≤ -(2/3)
  · let y := -x-2/3
    have hy : 0 ≤ y := by unfold y;linarith
    have e : -obligPoly x = y^5 + 22/3*y^4 + 37/9*y^3 + 125/27*y^2 +
        32/81*y + 26/243 := by unfold obligPoly y;ring
    rw [← neg_pos,e]
    positivity
  · let y := -3*x/2
    let z := 1-y
    have hy : 0 ≤ y := by unfold y;linarith
    have hz : 0 < z := by unfold z y;linarith
    have e : -obligPoly x = 2/243 * (13*y^5 + 33*y^4*z + 252*y^3*z^2 +
        540*y^2*z^3 + 567*y*z^4 + 243*z^5) := by unfold obligPoly z y;ring
    rw [← neg_pos,e]
    positivity

lemma rootEquation {x : ℝ} (hx : 0 < x) (he : obligPoly x = 0) :
    x = 4 + 11/x + 13/x^2 + 8/x^3 + 2/x^4 := by
  unfold obligPoly at he
  field_simp
  linarith

lemma rootOrder {x y : ℝ} (hx : obligPoly x = 0) (hy : obligPoly y = 0) : y ≤ x := by
  have px : 0 < x := lt_of_not_ge (fun h => (negativePoly h).ne hx)
  have py : 0 < y := lt_of_not_ge (fun h => (negativePoly h).ne hy)
  by_contra! h
  apply h.not_ge
  calc
    _ = 4 + 11/y + 13/y^2 + 8/y^3 + 2/y^4 := rootEquation py hy
    _ ≤ 4 + 11/x + 13/x^2 + 8/x^3 + 2/x^4 := by gcongr
    _ = x := (rootEquation px hx).symm

lemma realRoot : ∃ u ∈ Set.Icc (6:ℝ) 6.1628, obligPoly u = 0 := by
  have hc : Continuous obligPoly := by unfold obligPoly; fun_prop
  exact intermediate_value_Icc (by norm_num : (6:ℝ) ≤ 6.1628) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (obligPoly 6) (obligPoly 6.1628) by
      norm_num [obligPoly])

noncomputable def costA (u v : ℝ) := 2/v + 2/(u*v)
noncomputable def costB (v : ℝ) := v + v^2

lemma balance {u : ℝ} (hu : 6 ≤ u) (he : obligPoly u = 0) (v : ℝ)
    (hv : v = u/(u+1)) : (1-v)*costA u v + 1 = v * costB v := by
  have hp : 0 < u := by linarith
  rw [hv]
  unfold costA costB
  field_simp
  unfold obligPoly at he
  linarith

lemma lowerThird {u v m z : ℝ} (h : (1-v)*costA u v + 1 = v * costB v)
    (hv : 0 < v) (hl : v < 1) (hmu : m ≤ u) (hzv : z ≤ v)
    (hm : 0 < m) (hz : 0 < z) :
    1+v ≤ (4/z+4/(m*z)+z+z^2+1)/(2/z+2/(m*z)+z+z^2) := by
  have pu : 0 < u := hm.trans_le hmu
  have ha : costA u v ≤ costA m z := by unfold costA; gcongr
  have hb : costB z ≤ costB v := by unfold costB; gcongr
  have e : (1-v)*costA m z + 1 ≥ v*costB z := by
    linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hl.le),
      mul_le_mul_of_nonneg_left hb hv.le]
  apply (le_div_iff₀ (by positivity)).mpr
  unfold costA costB at e
  rw [show 4/z = 2*(2/z) by ring, show 4/(m*z) = 2*(2/(m*z)) by ring]
  linarith

lemma optimalLower {u v : ℝ} (hu : 6 ≤ u) (he : obligPoly u = 0)
    (hv : v = u/(u+1)) (hp : 0 < v) (hl : v < 1)
    (m z : ℝ) (param : obligParam m z) : 1+v ≤ obligRhoBound m z := by
  obtain ⟨hm,hz,_,_,_⟩ := param
  have pm : 0 < m := by linarith
  unfold obligRhoBound obligMaxList
  simp only [List.foldr_cons,List.foldr_nil,le_max_iff]
  by_cases hmu : u ≤ m
  · have h : 1+v ≤ (2*m+1)/(m+1) := by
      rw [hv]
      field_simp
      linarith
    tauto
  by_cases hvz : v ≤ z
  · have h : 1+v ≤ 1+z := by linarith
    tauto
  have h := lowerThird (balance hu he v hv) hp hl (not_le.mp hmu).le (not_le.mp hvz).le pm hz
  exact Or.inr (Or.inr (Or.inl h))

lemma admissible {u v : ℝ} (hu : 6 ≤ u) (hv : v = u/(u+1)) :
    6/7 ≤ v ∧ obligParam u v := by
  have pu : 0 < u := by linarith
  have pv : 0 < v := hv.symm ▸ (by positivity : 0 < u/(u+1))
  have vlow : 6/7 ≤ v := by rw [hv,le_div_iff₀ (by positivity)]; linarith
  have vhigh : v < 1 := by rw [hv,div_lt_iff₀ (by positivity)]; linarith
  refine ⟨vlow, by linarith,pv,vhigh,?_,?_⟩
  · rw [div_lt_iff₀ pv]
    nlinarith
  · have h : 1/u ≤ 1/(6:ℝ) := one_div_le_one_div_of_le (by norm_num) hu
    nlinarith

lemma optimalUpper {u v : ℝ} (hu : 6 ≤ u) (he : obligPoly u = 0)
    (hv : v = u/(u+1)) (vl : 6/7 ≤ v) (param : obligParam u v) :
    obligRhoBound u v ≤ 1+v := by
  obtain ⟨_,pv,vh,_,hp⟩ := param
  have pu : 0 < u := by linarith
  have invu : 1/u ≤ 1/(6:ℝ) := one_div_le_one_div_of_le (by norm_num) hu
  have vsq : 36/49 ≤ v^2 := by nlinarith
  unfold obligRhoBound obligMaxList
  simp only [List.foldr_cons,List.foldr_nil,max_le_iff]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,le_rfl,by positivity⟩
  · rw [show 2/u = 2*(1/u) by ring]
    apply le_trans _ (show (3:ℝ)/2 ≤ 1+v by linarith)
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  · have h : 1/(2+v) ≤ 1/(2:ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  · have b := balance hu he v hv
    unfold costA costB at b
    rw [show 4/v = 2*(2/v) by ring, show 4/(u*v) = 2*(2/(u*v)) by ring]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  · have h : costA u v ≤ 49/18 := by
      calc
        _ ≤ 2/(6/7:ℝ) + 2/(6*(6/7)) := by unfold costA; gcongr
        _ = _ := by norm_num
    have hu1 : 1/(u+1) ≤ 1/(7:ℝ) := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hz : (1-v)*costA u v + 1/(u+1) ≤ v^2 := by
      linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr vh.le)]
    unfold costA at hz
    rw [mul_comm v u,show 4/v = 2*(2/v) by ring, show 4/(u*v) = 2*(2/(u*v)) by ring]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  · rw [show 5/u = 5*(1/u) by ring,show 2/u = 2*(1/u) by ring]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [mul_le_mul_of_nonneg_right vl (show 0 ≤ 1/u by positivity)]
  · rw [add_le_add_iff_left,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left vsq pv.le]
  · rw [hv,div_mul_cancel₀ _ (show u+1 ≠ 0 by positivity),← hv]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have e := (eq_div_iff (show u+1 ≠ 0 by positivity)).mp hv
    linarith

theorem prove_claim_2 : Audit.A7304.claim_2 := by
  obtain ⟨u,⟨hu,hU⟩,he⟩ := realRoot
  let v := u/(u+1)
  have hv : v = u/(u+1) := rfl
  have pu : 0 < u := by linarith
  obtain ⟨vl,hp⟩ := admissible hu hv
  have lower := optimalLower hu he hv hp.2.1 hp.2.2.1
  have eq := le_antisymm (optimalUpper hu he hv vl hp) (lower u v hp)
  refine ⟨u,v,he,fun x hx => le_antisymm (rootOrder he hx) (rootOrder hx he),
    hv,hp,?_,?_,?_⟩
  · rw [eq]
    exact lower
  · rw [eq,hv,add_comm (1:ℝ) u]
    field_simp
    ring
  · rw [eq,hv]
    rw [show (1.86039:ℝ) = 1 + 0.86039 by norm_num, add_le_add_iff_left,
      div_le_iff₀ (by positivity)]
    linarith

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

lemma redNe (nn : obligNonneg t p) (gp : obligGenPos t p)
    (par : obligParam μ ν) (red : obligRed μ ν t p j k) : j ≠ k := by
  intro h
  subst k
  have hv := par.2.1
  have hm := zero_lt_one.trans par.1
  have hmaj : 0 < obligM t p j := (posTest nn gp j).trans_le (le_max_left _ _)
  have e : ν * obligM t p j ≤ min (t j) (p j) := by
    apply le_min red.2.2.1
    unfold obligM
    rcases le_total (p j) (t j) with u | u
    · rw [max_eq_left u]
      exact red.2.2.2
    · rw [max_eq_right u]
      exact mul_le_of_le_one_left (nn.2 _) par.2.2.1.le
  have lt : 1 < μ*ν := (div_lt_iff₀ hv).mp par.2.2.2.1
  have hmul := (mul_le_mul_of_nonneg_left e hm.le).trans red.1
  linarith [mul_lt_mul_of_pos_right lt hmaj]

-- The single incoming red arc estimate also holds for any particular
-- red arc, whether or not other red arcs enter k.
theorem prove_claim_11 : Audit.A7304.claim_11 := by
  intro α _ _ t p nn gp u v par k j red _
  have pu := zero_lt_one.trans par.1
  have pv := par.2.1
  let M := obligM t p j
  let A := v + v^2
  let B := 1 + 1/u
  have pm : 0 ≤ M := (nn.1 k).trans red.2.1
  have pa : 0 < A := by unfold A; positivity
  have pb : 0 < B := by unfold B; positivity
  have left : obligSigma t p j ≤ B*M := by
    calc
      _ = M + min (t j) (p j) := (max_add_min _ _).symm
      _ ≤ B*M := by
        unfold B
        rw [add_mul,one_mul,one_div,inv_mul_eq_div]
        exact add_le_add le_rfl (minorLe par red.1)
  have right : A*M ≤ obligSigma t p k := by
    calc
      _ = v*M + v*(v*M) := by unfold A;ring
      _ ≤ _ := add_le_add red.2.2.1
        ((mul_le_mul_of_nonneg_left red.2.2.1 pv.le).trans red.2.2.2)
  have sizes : obligSigma t p j ≤ obligSigma t p k :=
    left.trans ((mul_le_mul_of_nonneg_right par.2.2.2.2 pm).trans right)
  have twice : obligD t p j k ≤ 2*obligSigma t p j := by
    apply (pairLe nn gp (redNe nn gp par red)).trans
    have e := ((min_le_left (t k) (p k)).trans red.2.1).trans (majorLe nn j)
    linarith
  have cross : A * obligSigma t p j ≤ B * obligSigma t p k := by
    apply (mul_le_mul_of_nonneg_left left pa.le).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left right pb.le
  rw [obligDStar,min_eq_left sizes]
  have e : (v + v^2 + 2 + 2/u) / (v + v^2 + 1 + 1/u) = (A+2*B)/(A+B) := by
    unfold A B
    ring
  rw [e, div_le_div_iff₀ (add_pos (posSize nn gp k) (posSize nn gp j)) (add_pos pa pb)]
  linarith [mul_le_mul_of_nonneg_right twice (add_pos pa pb).le]

end Sub.S8393
