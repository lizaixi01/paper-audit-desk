import Mathlib
import Audit.A8778

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10958

open Audit.A8778 Finset
noncomputable def lowC (n k : ℕ) := (univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ k)
noncomputable def volC (n k : ℕ) := (lowC n k).card
abbrev CubeC (n : ℕ) := Fin n → ZMod 2
def zeroC {n : ℕ} (S : Finset (CubeC n)) (k : ℕ) (u : CubeC n → ZMod 2) : Prop :=
  ∀ I : Finset (Fin n), I.card ≤ k → ∑ x ∈ S, u x * ∏ i ∈ I, x i = 0

theorem growthC (n k : ℕ) : volC n (k+1) ≤ (n+1) * volC n k := by
  let f (p : Option (Fin n) × Finset (Fin n)) : Finset (Fin n) :=
    p.1.elim p.2 (fun j => insert j p.2)
  have cover : lowC n (k+1) ⊆ (univ ×ˢ lowC n k).image f := by
    intro S hS
    have le := (mem_filter.mp hS).2
    apply mem_image.mpr
    by_cases h : S.card ≤ k
    · exact ⟨(none, S), mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩, rfl⟩
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by omega)
    refine ⟨(some i, S.erase i), mem_product.mpr ⟨mem_univ _, ?_⟩, insert_erase hi⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    change (S.erase i).card ≤ k
    rw [card_erase_of_mem hi]
    omega
  unfold volC
  exact (card_le_card cover).trans (card_image_le.trans (by simp))

theorem fullC (n : ℕ) : volC n n = 2^n := by
  have full : lowC n n = univ := by
    ext S
    have bound : S.card ≤ n := by simpa using card_le_univ S
    simp [lowC, bound]
  rw [volC, full]
  simp

theorem unitC (n : ℕ) : volC n 0 = 1 := by
  have empty : lowC n 0 = {∅} := by
    ext S
    simp [lowC]
  rw [volC, empty, card_singleton]

noncomputable def momentsC {n : ℕ} (S : Finset (CubeC n)) (k : ℕ) :
    (↥S → ZMod 2) →ₗ[ZMod 2] (↥(lowC n k) → ZMod 2) :=
  Matrix.vecMulLinear (Matrix.of fun (x : ↥S) (I : ↥(lowC n k)) => ∏ i ∈ I.val, x.val i)

noncomputable def extendC {n : ℕ} (S : Finset (CubeC n)) (u : ↥S → ZMod 2) :
    CubeC n → ZMod 2 := Function.extend Subtype.val u 0

theorem extendC_apply {n : ℕ} {S : Finset (CubeC n)} (u : ↥S → ZMod 2) (x : ↥S) :
    extendC S u x.val = u x := Subtype.val_injective.extend_apply u 0 x

theorem extendZeroC {n k : ℕ} {S : Finset (CubeC n)} {u : ↥S → ZMod 2}
    (hu : u ∈ LinearMap.ker (momentsC S k)) : zeroC S k (extendC S u) := by
  intro I hI
  rw [← Finset.sum_coe_sort]
  simp only [extendC_apply]
  exact congrFun (LinearMap.mem_ker.mp hu) ⟨I, mem_filter.mpr ⟨mem_univ _, hI⟩⟩

theorem rankC {n k : ℕ} (S : Finset (CubeC n)) :
    S.card ≤ volC n k + Module.finrank (ZMod 2) (LinearMap.ker (momentsC S k)) := by
  have h := (momentsC S k).finrank_range_add_finrank_ker
  have b := (LinearMap.range (momentsC S k)).finrank_le
  rw [Module.finrank_pi, Fintype.card_coe] at h b
  unfold volC
  omega

theorem pickC {n k : ℕ} (S : Finset (CubeC n)) (h : volC n k < S.card) :
    ∃ u, zeroC S k u ∧ ∃ a ∈ S, u a ≠ 0 := by
  have dim := rankC (k := k) S
  have : Nontrivial (LinearMap.ker (momentsC S k)) :=
    (Module.finrank_pos_iff (R := ZMod 2)).mp (by omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : LinearMap.ker (momentsC S k))
  refine ⟨extendC S u.val, extendZeroC u.property, ?_⟩
  by_contra! h0
  apply hu
  apply Subtype.ext
  funext x
  exact (extendC_apply u.val x).symm.trans (h0 x.val x.property)

theorem pairC {n k : ℕ} (S : Finset (CubeC n)) (h : 2 * volC n k < S.card) :
    ∃ u v, zeroC S k u ∧ zeroC S k v ∧ (∑ x ∈ S, u x * v x) ≠ 0 := by
  let W := LinearMap.ker (momentsC S k)
  let e := dotProductEquiv (ZMod 2) ↥S
  by_contra! bad
  have le : W.map e.toLinearMap ≤ W.dualAnnihilator := by
    rintro _ ⟨u, hu, rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro v hv
    have he := bad _ _ (extendZeroC hu) (extendZeroC hv)
    rw [← Finset.sum_coe_sort] at he
    simp only [extendC_apply] at he
    exact he
  have b := Submodule.finrank_mono le
  rw [← (e.submoduleMap W).finrank_eq] at b
  have eq := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Module.finrank_pi, Fintype.card_coe] at eq
  have dim : S.card ≤ volC n k + Module.finrank (ZMod 2) W := rankC S
  omega

theorem deltaC {n k l : ℕ} (h : n ≤ 2*k+l)
    (A B : Finset (CubeC n)) (a : CubeC n) {u v w : CubeC n → ZMod 2}
    (hu : zeroC A k u) (hv : zeroC A k v) (hw : zeroC B l w) :
    (∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ B,
      if x + y + z = a then u x * v y * w z else 0) = 0 := by
  let F (s I J K : Finset (Fin n)) :=
    ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ B,
      (u x * ∏ i ∈ I, x i) * (v y * ∏ i ∈ J, y i) * (w z * ∏ i ∈ K, z i) *
        ∏ i ∈ s, (1 - a i + x i + y i + z i)
  have aux (s I J K : Finset (Fin n)) (bound : s.card + I.card + J.card + K.card ≤ 2*k+l)
      (dI : Disjoint s I) (dJ : Disjoint s J) (dK : Disjoint s K) : F s I J K = 0 := by
    induction s using Finset.induction_on generalizing I J K with
    | empty =>
      simp only [F, prod_empty, mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
      have cut : I.card ≤ k ∨ J.card ≤ k ∨ K.card ≤ l := by omega
      rcases cut with hi | hj | hk
      · simp [hu I hi]
      · simp [hv J hj]
      · simp [hw K hk]
    | insert i s hi ih =>
      obtain ⟨hI, dI'⟩ := disjoint_insert_left.mp dI
      obtain ⟨hJ, dJ'⟩ := disjoint_insert_left.mp dJ
      obtain ⟨hK, dK'⟩ := disjoint_insert_left.mp dK
      rw [card_insert_of_notMem hi] at bound
      have step : F (insert i s) I J K =
          (1 - a i) * F s I J K + F s (insert i I) J K +
            F s I (insert i J) K + F s I J (insert i K) := by
        simp only [F, Finset.mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
        rw [prod_insert hi, prod_insert hI, prod_insert hJ, prod_insert hK]
        ring
      rw [step, ih I J K (by omega) dI' dJ' dK',
        ih (insert i I) J K (by rw [card_insert_of_notMem hI]; omega)
          (disjoint_insert_right.mpr ⟨hi,dI'⟩) dJ' dK',
        ih I (insert i J) K (by rw [card_insert_of_notMem hJ]; omega)
          dI' (disjoint_insert_right.mpr ⟨hi,dJ'⟩) dK',
        ih I J (insert i K) (by rw [card_insert_of_notMem hK]; omega)
          dI' dJ' (disjoint_insert_right.mpr ⟨hi,dK'⟩)]
      simp
  have base := aux univ ∅ ∅ ∅ (by simpa using h) (by simp) (by simp) (by simp)
  refine Eq.trans ?_ base
  unfold F
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  simp only [prod_empty, mul_one]
  have bit : ∀ t x y z : ZMod 2, 1-t+x+y+z = if x+y+z=t then 1 else 0 := by decide
  by_cases he : x + y + z = a
  · have hp : ∏ i, (1 - a i + x i + y i + z i) = 1 := by
      apply prod_eq_one
      intro i _
      rw [bit, ite_eq_left (show x i + y i + z i = a i from congrFun he i)]
    rw [ite_eq_left he, hp, mul_one]
  · have hp : ∏ i, (1 - a i + x i + y i + z i) = 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp he
      apply prod_eq_zero (mem_univ i)
      rw [bit, ite_eq_right (show x i + y i + z i ≠ a i from hi)]
    rw [ite_eq_right he, hp, mul_zero]

theorem gammaC {p : ℝ} (hp : 1/4 ≤ p) (hq : p ≤ 1/2) :
    Real.binEntropy p + Real.binEntropy (1-2*p) ≤ Real.log 4 * gammaConst := by
  let f : ℝ → ℝ := fun x => 1/2 * (binEntropy (1/2-x) + binEntropy (2*x))
  have conv (x : ℝ) : binEntropy x = Real.binEntropy x / Real.log 2 := by
    unfold binEntropy Real.binEntropy Real.logb
    rw [Real.log_inv, Real.log_inv]
    ring
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have bound (x : ℝ) : binEntropy x ≤ 1 := by
    rw [conv, div_le_iff₀ lp, one_mul]
    exact Real.binEntropy_le_log_two
  have inside (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) (1/4)) : f x ≤ gammaConst := by
    unfold gammaConst
    apply le_csSup _ (show ∃ y : ℝ, 0 < y ∧ y < 1/4 ∧
      f x = 1/2 * (binEntropy (1/2-y) + binEntropy (2*y)) from ⟨x,hx.1,hx.2,rfl⟩)
    refine ⟨1, ?_⟩
    rintro z ⟨y, _, _, rfl⟩
    linarith [bound (1/2-y), bound (2*y)]
  have ct : Continuous f := by
    unfold f
    simp_rw [conv]
    fun_prop
  have hx : (1/2-p) ∈ closure (Set.Ioo (0:ℝ) (1/4)) := by
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1/4)]
    constructor <;> linarith
  have r := le_on_closure (f := f) (g := fun _ => gammaConst) inside
    ct.continuousOn continuousOn_const hx
  unfold f at r
  rw [sub_sub_cancel, show 2*(1/2-p) = 1-2*p by ring, conv, conv, ← add_div] at r
  rw [show Real.log 4 = 2 * Real.log 2 by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num]
  have z : (Real.binEntropy p + Real.binEntropy (1-2*p)) / Real.log 2 ≤
      2 * gammaConst := by linarith only [r]
  linarith only [(div_le_iff₀ lp).mp z]

theorem volBoundC (n k : ℕ) (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1/2)
    (hk : (k:ℝ) ≤ p*n ∨ p = 1/2) :
    (volC n k : ℝ) ≤ Real.exp (Real.binEntropy p * n) := by
  rcases hp.eq_or_lt with he | hpos
  · subst p
    have hzero : (k:ℝ) = 0 := by rcases hk with h|h <;> linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hz : k = 0 := by exact_mod_cast hzero
    have e : lowC n 0 = {∅} := by ext; simp [lowC]
    simp [hz, volC, e]
  have hpos' : 0 < 1-p := by linarith
  let w (S : Finset (Fin n)) : ℝ := p^S.card * (1-p)^(n-S.card)
  have tot : ∑ S, w S = 1 := by
    unfold w
    rw [Fin.sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]
  have low (S : Finset (Fin n)) (hs : S ∈ lowC n k) :
      Real.exp (-(Real.binEntropy p * n)) ≤ w S := by
    have hc : S.card ≤ n := by simpa using Finset.card_le_univ S
    have no : 0 < w S := by unfold w; positivity
    rw [← Real.log_le_log_iff (Real.exp_pos _) no, Real.log_exp]
    unfold w Real.binEntropy
    rw [Real.log_inv, Real.log_inv, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Nat.cast_sub hc]
    have slope : 0 ≤ ((p*n) - (S.card:ℝ)) * (Real.log (1-p) - Real.log p) := by
      rcases hk with h|h
      · have sk : (S.card:ℝ) ≤ k := by exact_mod_cast (mem_filter.mp hs).2
        exact mul_nonneg (sub_nonneg.mpr (sk.trans h))
          (sub_nonneg.mpr (Real.log_le_log hpos (by linarith)))
      · rw [show 1-p = p by linarith, sub_self, mul_zero]
    linarith only [slope]
  have mul : (volC n k : ℝ) * Real.exp (-(Real.binEntropy p * n)) ≤ 1 := by
    calc
      _ = ∑ _S ∈ lowC n k, Real.exp (-(Real.binEntropy p * n)) := by
        rw [sum_const, nsmul_eq_mul, volC]
      _ ≤ ∑ S ∈ lowC n k, w S := sum_le_sum low
      _ ≤ ∑ S, w S := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
        intro S _ _
        unfold w
        positivity)
      _ = 1 := tot
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul] at mul
  exact mul

theorem entC {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    (volC n d : ℝ) * volC n (n - 2*d) ≤ Real.rpow 4 (gammaConst * n) := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have pick : ∃ p : ℝ, 1/4 ≤ p ∧ p ≤ 1/2 ∧
      ((d:ℝ) ≤ p*n ∨ p = 1/2) ∧
      (((n - 2*d : ℕ):ℝ) ≤ (1-2*p)*n ∨ 1-2*p = 1/2) := by
    by_cases hd : n ≤ 2*d
    · exact ⟨1/2, by norm_num, le_rfl, Or.inr rfl,
        Or.inl (by rw [Nat.sub_eq_zero_of_le hd]; norm_num)⟩
    have lt : (2:ℝ)*d < n := by exact_mod_cast Nat.lt_of_not_le hd
    by_cases sm : (d:ℝ) ≤ 1/4*n
    · exact ⟨1/4, le_rfl, by norm_num, Or.inl sm, Or.inr (by norm_num)⟩
    refine ⟨d/(n:ℝ), (le_div_iff₀ pn).mpr (by linarith),
      (div_le_iff₀ pn).mpr (by linarith), Or.inl ?_, Or.inl ?_⟩
    · rw [div_mul_cancel₀ _ pn.ne']
    · rw [Nat.cast_sub (by omega : 2*d ≤ n)]
      push_cast
      rw [sub_mul, mul_assoc, div_mul_cancel₀ _ pn.ne', one_mul]
  obtain ⟨p,hp,hq,r,s⟩ := pick
  have a := volBoundC n d p (by linarith) hq r
  have b := volBoundC n (n - 2*d) (1-2*p) (by linarith) (by linarith) s
  refine (mul_le_mul a b (by positivity) (by positivity)).trans ?_
  change _ ≤ (4:ℝ)^(gammaConst * n)
  rw [← Real.exp_add, ← add_mul, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 4),
    ← mul_assoc, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (gammaC hp hq) pn.le

theorem attainedC : ∃ x : ℝ, 0 < x ∧ x < 1/4 ∧
    gammaConst = 1/2 * (binEntropy (1/2-x) + binEntropy (2*x)) := by
  let f : ℝ → ℝ := fun x => 1/2 * (binEntropy (1/2-x) + binEntropy (2*x))
  have conv (x : ℝ) : binEntropy x = Real.binEntropy x / Real.log 2 := by
    unfold binEntropy Real.binEntropy Real.logb
    rw [Real.log_inv, Real.log_inv]
    ring
  have ct : Continuous f := by
    unfold f
    simp_rw [conv]
    fun_prop
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have comp : 52 * Real.log 2 < 33 * Real.log 3 := by
    have h := Real.log_lt_log (by positivity : (0:ℝ) < 2^52)
      (by norm_num : (2:ℝ)^52 < 3^33)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    exact h
  have half : Real.binEntropy (1/2) = Real.log 2 :=
    Real.binEntropy_eq_log_two.mpr (by norm_num)
  have third : Real.binEntropy (1/3) = Real.log 3 - 2/3*Real.log 2 := by
    unfold Real.binEntropy
    rw [Real.log_inv, Real.log_inv, show (1:ℝ)-1/3 = 2/3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one]
    ring
  have quarter : Real.binEntropy (1/4) = 2*Real.log 2 - 3/4*Real.log 3 := by
    unfold Real.binEntropy
    rw [Real.log_inv, Real.log_inv, show (1:ℝ)-1/4 = 3/4 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, show Real.log 4 = 2*Real.log 2 by
        rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num]
    ring
  have h0 : f 0 < f (1/6) := by
    unfold f
    rw [sub_zero, mul_zero, show (1:ℝ)/2-1/6 = 1/3 by norm_num,
      show (2:ℝ)*(1/6) = 1/3 by norm_num, conv, conv, conv, half, Real.binEntropy_zero, third]
    field_simp
    linarith only [lp,comp]
  have h1 : f (1/4) < f (1/6) := by
    unfold f
    rw [show (1:ℝ)/2-1/4 = 1/4 by norm_num, show (2:ℝ)*(1/4) = 1/2 by norm_num,
      show (1:ℝ)/2-1/6 = 1/3 by norm_num, show (2:ℝ)*(1/6) = 1/3 by norm_num,
      conv, conv, conv, quarter, half, third]
    field_simp
    linarith only [comp]
  have mid : (1:ℝ)/6 ∈ Set.Icc (0:ℝ) (1/4) := by constructor <;> norm_num
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_, mid⟩ ct.continuousOn
  have lo : 0 < x := hx.1.lt_of_ne (fun h =>
    (h0.trans_le (hm mid)).ne (congrArg f h))
  have hi : x < 1/4 := hx.2.lt_of_ne (fun h =>
    (h1.trans_le (hm mid)).ne (congrArg f h.symm))
  refine ⟨x, lo, hi, ?_⟩
  unfold gammaConst
  apply IsGreatest.csSup_eq
  refine ⟨⟨x,lo,hi,rfl⟩,?_⟩
  rintro z ⟨y,hy,hy',rfl⟩
  exact hm (show y ∈ Set.Icc (0:ℝ) (1/4) from ⟨hy.le, hy'.le⟩)

abbrev QuartC (n : ℕ) := Fin n → ZMod 4

def loC {n : ℕ} (x : QuartC n) : CubeC n := fun i => ((x i).val : ZMod 2)
def hiC {n : ℕ} (x : QuartC n) : CubeC n := fun i => (((x i).val / 2 : ℕ) : ZMod 2)

def partC {n : ℕ} (A : Finset (QuartC n)) (a : CubeC n) : Finset (CubeC n) :=
  (A.filter fun x => loC x = a).image hiC

theorem partsC {n : ℕ} (A : Finset (QuartC n)) :
    A.card = ∑ a, (partC A a).card := by
  rw [card_eq_sum_card_fiberwise (f := loC) (s := A) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun a _ => (card_image_iff.mpr ?_).symm
  intro x hx y hy h
  have eq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  funext i
  have single : ∀ p q : ZMod 4, (p.val : ZMod 2) = q.val →
      ((p.val/2:ℕ):ZMod 2) = ((q.val/2:ℕ):ZMod 2) → p = q := by decide
  exact single (x i) (y i) (congrFun eq i) (congrFun h i)

theorem cancelC {n : ℕ} {A : Finset (QuartC n)} (h : ProgFree A)
    {x y z : QuartC n} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (e : x+y = 2*z) : x = y := by
  by_contra ne
  rw [two_mul] at e
  have xz : x ≠ z := by
    rintro rfl
    exact ne (add_left_cancel e).symm
  have yz : y ≠ z := by
    rintro rfl
    exact ne (add_right_cancel e)
  exact h x hx y hy z hz ne xz yz (by rw [two_mul,e])

theorem richC {n : ℕ} {A : Finset (QuartC n)} (h : ProgFree A) (k : ℕ) :
    (univ.filter fun a => 2 * volC n k < (partC A a).card).card ≤ volC n (n-2*k) := by
  let B := univ.filter fun a => 2 * volC n k < (partC A a).card
  by_contra! fail
  obtain ⟨w,hw,a,ha,wa⟩ := pickC B fail
  obtain ⟨u,v,hu,hv,pair⟩ := pairC (partC A a) (mem_filter.mp ha).2
  have diag (x) (hx : x ∈ partC A a) (y) (hy : y ∈ partC A a) (z) (hz : z ∈ B) :
      x + y + z = a ↔ x = y ∧ z = a := by
    have twice (p : CubeC n) : p+p = 0 := by
      funext i
      exact (show ∀ q : ZMod 2, q+q=0 by decide) (p i)
    refine ⟨fun e => ?_,by rintro ⟨rfl,rfl⟩; rw [twice,zero_add]⟩
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hx
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hy
    have nz : (partC A z).Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (mem_filter.mp hz).2)
    obtain ⟨_,v'⟩ := nz
    obtain ⟨Z,hZ,_⟩ := mem_image.mp v'
    obtain ⟨xm,xa⟩ := mem_filter.mp hX
    obtain ⟨ym,ya⟩ := mem_filter.mp hY
    obtain ⟨zm,za⟩ := mem_filter.mp hZ
    have eq : X + Y = 2 * Z := by
      funext i
      have step : ∀ p q t : ZMod 4, (p.val : ZMod 2) = q.val →
          ((p.val/2:ℕ):ZMod 2) + ((q.val/2:ℕ):ZMod 2) + t.val = p.val →
          p + q = 2*t := by decide
      rw [← za,← xa] at e
      exact step _ _ _ (congrFun (xa.trans ya.symm) i) (congrFun e i)
    obtain rfl := cancelC h xm ym zm eq
    rw [twice,zero_add] at e
    exact ⟨rfl,e⟩
  have q := deltaC (by omega) (partC A a) B a hu hv hw
  have z : (∑ x ∈ partC A a, ∑ y ∈ partC A a, ∑ t ∈ B,
        if x + y + t = a then u x * v y * w t else 0) = (∑ x ∈ partC A a, u x * v x) * w a := by
    rw [sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_eq_single_of_mem x hx]
    · rw [sum_eq_single_of_mem a ha]
      · simp [diag x hx x hx a ha]
      · intro t ht ne; simp [diag x hx x hx t ht,ne]
    · intro y hy ne
      exact sum_eq_zero fun t ht => by simp [diag x hx y hy t ht, Ne.symm ne]
  exact mul_ne_zero pair wa (z.symm.trans q)

theorem coarseC (n : ℕ) (hn : 1 ≤ n) (A : Finset (Fin n → ZMod 4)) (h : ProgFree A) :
    (A.card : ℝ) ≤ 2 * ((n : ℝ) + 1)^2 * Real.rpow 4 (gammaConst * (n : ℝ)) := by
  let f := fun a : CubeC n => (partC A a).card
  let Rich := fun k => univ.filter fun a => 2 * volC n k < f a
  have hc : Fintype.card (CubeC n) = 2^n := by simp [CubeC,ZMod.card]
  have base (a) : f a ≤ 2 + ∑ k ∈ range n,
      (if a ∈ Rich k then 2 * volC n (k+1) else 0) := by
    have endp : f a ≤ 2 * volC n n := by
      rw [fullC,← hc]
      exact (card_le_univ (partC A a)).trans (by omega)
    by_cases small : f a ≤ 2
    · exact small.trans (Nat.le_add_right _ _)
    have ex : ∃ k, f a ≤ 2 * volC n k := ⟨n,endp⟩
    have e := Nat.find_spec ex
    have ub := Nat.find_min' ex endp
    generalize he : Nat.find ex = k at e ub
    cases k with
    | zero => simp only [unitC,mul_one] at e; contradiction
    | succ k =>
      have hv : a ∈ Rich k := by
        refine mem_filter.mpr ⟨mem_univ _,lt_of_not_ge ?_⟩
        intro contra
        have := Nat.find_min' ex contra
        omega
      apply le_trans e
      apply le_trans _ (Nat.le_add_left _ _)
      simpa only [hv,ite_true] using single_le_sum (s := range n)
        (f := fun k => if a ∈ Rich k then 2 * volC n (k+1) else 0)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (show k < n by omega))
  have total := sum_le_sum (s := univ) (fun a _ => base a)
  have cnt (k : ℕ) : (∑ a : CubeC n, if a ∈ Rich k then 2 * volC n (k+1) else 0) =
      (Rich k).card * (2 * volC n (k+1)) := by rw [← sum_filter]; simp
  rw [sum_add_distrib, sum_const, card_univ,hc,smul_eq_mul,sum_comm] at total
  simp_rw [cnt] at total
  change (∑ a, (partC A a).card) ≤ _ at total
  rw [← partsC] at total
  have r : (A.card:ℝ) ≤ (2:ℝ)^n * 2 +
      ∑ k ∈ range n, ((Rich k).card:ℝ) * (2 * (volC n (k+1):ℝ)) := by exact_mod_cast total
  let M := Real.rpow 4 (gammaConst * (n : ℝ))
  have start : (2:ℝ)^n ≤ M := by
    have t := entC hn 0
    simpa [unitC,fullC,M] using t
  have bound : (∑ k ∈ range n, ((Rich k).card:ℝ) * (2 * (volC n (k+1):ℝ))) ≤
      (n:ℝ) * (2 * (n+1) * M) := by
    calc
      _ ≤ ∑ _ ∈ range n, 2 * ((n:ℝ)+1) * M := by
        refine sum_le_sum fun k _ => ?_
        have u : ((Rich k).card:ℝ) ≤ (volC n (n-2*k) : ℝ) := by exact_mod_cast richC h k
        have v : (volC n (k+1) : ℝ) ≤ (n+1:ℝ) * volC n k := by exact_mod_cast growthC n k
        calc
          _ ≤ (volC n (n-2*k) : ℝ) * (2 * ((n+1:ℝ)*volC n k)) :=
            mul_le_mul u (by linarith) (by positivity) (by positivity)
          _ = 2 * ((n:ℝ)+1) * ((volC n k : ℝ) * volC n (n-2*k)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (entC hn k) (by positivity)
      _ = _ := by simp
  have pos : 0 ≤ M := le_trans (by positivity) start
  change (A.card:ℝ) ≤ 2 * ((n:ℝ)+1)^2 * M
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) pos]

theorem amplifyC (H : ∀ (n : ℕ), 1 ≤ n → ∀ A : Finset (Fin n → ZMod 4), ProgFree A →
    (A.card : ℝ) ≤ 2 * ((n : ℝ) + 1)^2 * Real.rpow 4 (gammaConst * (n : ℝ))) :
    claim_1 := by
  intro n hn A hA
  let R := (4 : ℝ) ^ (gammaConst * (n : ℝ))
  change (A.card : ℝ) ≤ R
  by_contra! h
  have hr : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  have ha : 0 < (A.card : ℝ) := hr.trans h
  let r := R / (A.card : ℝ)
  have hp : 0 ≤ r := (div_pos hr ha).le
  have hl : r < 1 := (div_lt_one ha).mpr h
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hp hl).const_mul
    (2 * ((n : ℝ) + 1)^2)
  rw [mul_zero] at lim
  obtain ⟨k, hk, hk'⟩ := ((Filter.eventually_ge_atTop (1 : ℕ)).and
    (lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
  let e : Fin n × Fin k ≃ Fin (n * k) := finProdFinEquiv
  let pack : (Fin k → A) → Fin (n * k) → ZMod 4 :=
    fun u j => (u (e.symm j).2).val (e.symm j).1
  have coord (u : Fin k → A) (i : Fin n) (j : Fin k) :
      pack u (e (i,j)) = (u j).val i := by simp [pack]
  have inj : Function.Injective pack := by
    intro u v huv
    funext j
    apply Subtype.ext
    funext i
    simpa only [coord] using congrFun huv (e (i,j))
  have free : ProgFree (univ.image pack) := by
    intro x hx y hy z hz hxy _ _ he
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hy
    obtain ⟨w, _, rfl⟩ := mem_image.mp hz
    apply hxy
    apply congrArg pack
    funext j
    apply Subtype.ext
    refine cancelC hA (u j).property (v j).property (w j).property ?_
    funext i
    rw [two_mul] at he ⊢
    simpa only [Pi.add_apply, coord] using congrFun he (e (i,j))
  have bound := H (n*k) (Nat.mul_pos hn hk) _ free
  rw [card_image_of_injective _ inj, card_univ, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_mul] at bound
  change (A.card : ℝ)^k ≤ 2 * ((n:ℝ)*k + 1)^2 * (4:ℝ)^(gammaConst * ((n:ℝ)*k)) at bound
  rw [← mul_assoc gammaConst, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4)] at bound
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hscale : (n:ℝ)*k + 1 ≤ ((n:ℝ)+1)*k := by linarith
  have hsmall : 1 ≤ 2 * ((n:ℝ)*k + 1)^2 * r^k := by
    unfold r
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos ha k), one_mul]
    exact bound
  apply not_lt_of_ge (hsmall.trans ?_) hk'
  calc
    _ ≤ 2 * (((n:ℝ)+1)*k)^2 * r^k := by gcongr
    _ = 2 * ((n:ℝ)+1)^2 * ((k:ℝ)^2 * r^k) := by ring

-- [REPAIR] PROOF_COMPLETION: A three-factor moment argument over the Boolean cube yields the rich-fiber bound. We sum over integer degree thresholds instead of the integral, then use tensor powers to remove the polynomial factor. The supremum in the definition is the value of the maximum in L141–142. Continuity also bounds the endpoint values.
theorem prove_claim_1 : claim_1 := amplifyC coarseC

end Sub.S10958
