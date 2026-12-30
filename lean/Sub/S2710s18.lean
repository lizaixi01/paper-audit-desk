import Mathlib
import Audit.A2710
import Audit.A2710s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2710s18

open Audit.A2710 Audit.A2710s18

variable {n : ℕ}

theorem sameU18 (P : UData n) (ε : ℝ) :
    Uu P ε = quantityU P.a P.b P.τ ε := by
  unfold Uu
  rw [max_assoc (Us P + Ut P) (2 * ε)]
  rfl

theorem samePlan18 (P : UData n) (η : ℝ) (u v : UVec n) :
    UB P η u v = sinkhornPlan P.cost η u v := by
  funext i j
  unfold UB sinkhornPlan
  rw [neg_div]

theorem sameState18 (P : UData n) (η : ℝ) (k : ℕ) :
    Uiter P η k = sinkhornState P.a P.b P.cost P.τ η k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Uiter, sinkhornState, ih]
    unfold Unext
    simp only [samePlan18]
    rfl

theorem sameX18 (P : UData n) (η : ℝ) (k : ℕ) :
    UX P η k = sinkhornPlanAt P.a P.b P.cost P.τ η k := by
  unfold UX sinkhornPlanAt
  rw [sameState18, samePlan18]

theorem mass18 (hn : 2 ≤ n) (a : UVec n) (ha : ∀ i, 0 < a i) :
    0 < totalMass a := by
  let i : Fin n := ⟨0, by omega⟩
  exact (ha i).trans_le (Finset.single_le_sum (fun j _ => (ha j).le) (Finset.mem_univ i))

theorem etaPos18 (P : UData n) (ε : ℝ) (he : 0 < ε) : 0 < ε / Uu P ε := by
  apply div_pos he
  exact lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 2) he)
    ((le_max_right _ _).trans (le_max_left _ _))

theorem logN18 (P : UData n) : (1 : ℝ) / 2 ≤ Real.log n := by
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast P.size
  have hn' : (0 : ℝ) < n := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hn')
  rw [Real.log_inv] at h
  have h' : (n : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hn
  linarith

theorem norm18 (P : UData n) (x : UVec n) (i : Fin n) : |x i| ≤ Unorm P x :=
  Finset.le_sup' (fun j => |x j|) (Finset.mem_univ i)

theorem cost18 (P : UData n) (i j : Fin n) : P.cost i j ≤ UC P := by
  exact (le_abs_self _).trans ((norm18 P (P.cost i) j).trans
    ((le_abs_self _).trans (norm18 P (fun k => Unorm P (P.cost k)) i)))

theorem rPos18 (P : UData n) (e : ℝ) : 0 < Ur P e := by
  have hn := P.size
  let i : Fin n := ⟨0, by omega⟩
  unfold Ur
  exact add_pos_of_nonneg_of_pos
    ((abs_nonneg _).trans ((norm18 P (fun j => Real.log (P.a j)) i).trans (le_max_left _ _)))
    ((show 0 < Real.log n by linarith [logN18 P]).trans_le (le_max_left _ _))

noncomputable def K18 (e : ℝ) (c v : UVec n) :=
  ∑ i, Real.exp ((v i - c i) / e)

noncomputable def q18 (P : UData n) (e : ℝ) := P.τ / (e + P.τ)

noncomputable def D18 (P : UData n) (e a : ℝ) (c v : UVec n) :=
  (Real.log a - Real.log (K18 e c v)) * (e * P.τ / (e + P.τ))

noncomputable def op18 (P : UData n) (e : ℝ) (w : UVec n × UVec n) : UVec n × UVec n :=
  (fun i => D18 P e (P.a i) (P.cost i) w.2,
   fun j => D18 P e (P.b j) (fun i => P.cost i j) w.1)

theorem kPos18 (P : UData n) (e : ℝ) (c v : UVec n) : 0 < K18 e c v := by
  have hn := P.size
  let i : Fin n := ⟨0, by omega⟩
  exact (Real.exp_pos ((v i - c i) / e)).trans_le
    (Finset.single_le_sum (fun j _ => (Real.exp_pos ((v j - c j) / e)).le)
      (Finset.mem_univ i))

theorem logK18 (P : UData n) {e : ℝ} (he : 0 < e) (c v w : UVec n) {d : ℝ}
    (h : ∀ i, v i - w i ≤ d) :
    Real.log (K18 e c v) - Real.log (K18 e c w) ≤ d / e := by
  have hl : K18 e c v ≤ Real.exp (d / e) * K18 e c w := by
    unfold K18
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Real.exp_add, ← add_div]
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ he.le
    linarith only [h i]
  have h' := Real.log_le_log (kPos18 P e c v) hl
  rw [Real.log_mul (Real.exp_ne_zero _) (kPos18 P e c w).ne', Real.log_exp] at h'
  linarith

theorem dLip18 (P : UData n) {e : ℝ} (he : 0 < e) (a : ℝ) (c v w : UVec n) :
    dist (D18 P e a c v) (D18 P e a c w) ≤ q18 P e * dist v w := by
  have ht := P.pt
  have hd (i : Fin n) : |v i - w i| ≤ dist v w := by
    rw [← Real.dist_eq]
    exact (dist_pi_le_iff (show 0 ≤ dist v w from dist_nonneg)).mp (le_refl (dist v w)) i
  have h1 := logK18 P he c v w (fun i => (abs_le.mp (hd i)).2)
  have h2 := logK18 P he c w v (d := dist v w)
    (fun i => by linarith only [(abs_le.mp (hd i)).1])
  rw [Real.dist_eq]
  unfold D18
  rw [← sub_mul, abs_mul, abs_of_pos (show 0 < e * P.τ / (e + P.τ) by positivity)]
  have hb : |(Real.log a - Real.log (K18 e c v)) -
      (Real.log a - Real.log (K18 e c w))| ≤ dist v w / e := by
    rw [abs_le]
    constructor <;> linarith
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ e * P.τ / (e + P.τ))).trans_eq ?_
  unfold q18
  field_simp

theorem dZero18 (P : UData n) {e : ℝ} (he : 0 < e) (a : ℝ) (c : UVec n)
    (ha : |Real.log a| ≤ max (Unorm P (fun i => Real.log (P.a i)))
      (Unorm P (fun j => Real.log (P.b j))))
    (hc : ∀ i, 0 ≤ c i) (hc' : ∀ i, c i ≤ UC P) :
    dist 0 (D18 P e a c 0) ≤ Ur P e * (e * P.τ / (e + P.τ)) := by
  have hn := P.size
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hu : K18 e c 0 ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hc i)) he.le
      _ = _ := by simp
  have hl : (n : ℝ) * Real.exp (-(UC P / e)) ≤ K18 e c 0 := by
    calc
      _ = ∑ _i : Fin n, Real.exp (-(UC P / e)) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        apply Real.exp_le_exp.mpr
        rw [← neg_div]
        apply div_le_div_of_nonneg_right _ he.le
        change -UC P ≤ 0 - c i
        linarith only [hc' i]
  have hl' := Real.log_le_log (mul_pos hn' (Real.exp_pos _)) hl
  rw [Real.log_mul hn'.ne' (Real.exp_ne_zero _), Real.log_exp] at hl'
  have hk : |Real.log (K18 e c 0)| ≤ max (Real.log n) (UC P / e - Real.log n) := by
    rw [abs_le]
    exact ⟨by linarith [le_max_right (Real.log n) (UC P / e - Real.log n)],
      (Real.log_le_log (kPos18 P e c 0) hu).trans (le_max_left _ _)⟩
  have ht := P.pt
  rw [Real.dist_eq, zero_sub, abs_neg]
  unfold D18
  rw [abs_mul, abs_of_pos (show 0 < e * P.τ / (e + P.τ) by positivity)]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add ha hk)) (by positivity)

theorem opLip18 (P : UData n) {e : ℝ} (he : 0 < e) (x y : UVec n × UVec n) :
    dist (op18 P e x) (op18 P e y) ≤ q18 P e * dist x y := by
  have ht := P.pt
  have hq : 0 ≤ q18 P e := by unfold q18; positivity
  simp only [Prod.dist_eq]
  apply max_le
  · apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    exact (dLip18 P he (P.a i) (P.cost i) x.2 y.2).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hq)
  · apply (dist_pi_le_iff (by positivity)).mpr
    intro j
    exact (dLip18 P he (P.b j) (fun i => P.cost i j) x.1 y.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hq)

theorem fixed18 (P : UData n) {e : ℝ} (he : 0 < e) :
    ∃ z, op18 P e z = z ∧ dist 0 z ≤ P.τ * Ur P e := by
  have ht := P.pt
  have hr := rPos18 P e
  have hq : 0 < q18 P e := by unfold q18; positivity
  let L : NNReal := ⟨q18 P e, hq.le⟩
  have hcon : ContractingWith L (op18 P e) := by
    constructor
    · change P.τ / (e + P.τ) < 1
      exact (div_lt_one (by positivity)).mpr (by linarith)
    · exact LipschitzWith.of_dist_le_mul (opLip18 P he)
  let z := ContractingWith.fixedPoint (op18 P e) hcon
  have hz : op18 P e z = z := ContractingWith.fixedPoint_isFixedPt hcon
  refine ⟨z, hz, ?_⟩
  have h0 : dist 0 (op18 P e 0) ≤ Ur P e * (e * P.τ / (e + P.τ)) := by
    rw [Prod.dist_eq]
    apply max_le
    · apply (dist_pi_le_iff (by positivity)).mpr
      intro i
      exact dZero18 P he (P.a i) (P.cost i)
        ((norm18 P (fun k => Real.log (P.a k)) i).trans (le_max_left _ _))
        (P.pc i) (cost18 P i)
    · apply (dist_pi_le_iff (by positivity)).mpr
      intro j
      exact dZero18 P he (P.b j) (fun i => P.cost i j)
        ((norm18 P (fun k => Real.log (P.b k)) j).trans (le_max_right _ _))
        (fun i => P.pc i j) (fun i => cost18 P i j)
  have hh := opLip18 P he 0 z
  rw [hz] at hh
  have h := (dist_triangle 0 (op18 P e 0) z).trans (add_le_add h0 hh)
  unfold q18 at h
  field_simp at h
  first
  | linarith only [h]
  | apply le_of_mul_le_mul_left _ he; linarith only [h]

theorem rowFac18 (P : UData n) (e : ℝ) (u v : UVec n) (i : Fin n) :
    Urows (UB P e u v) i = Real.exp (u i / e) * K18 e (P.cost i) v := by
  unfold Urows K18 UB
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem colFac18 (P : UData n) (e : ℝ) (u v : UVec n) (j : Fin n) :
    Ucols (UB P e u v) j = Real.exp (v j / e) * K18 e (fun i => P.cost i j) u := by
  unfold Ucols K18 UB
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem next18 (P : UData n) (e : ℝ) (k : ℕ) (w : UVec n × UVec n) :
    Unext P e k w = if k % 2 = 0 then ((op18 P e w).1, w.2) else (w.1, (op18 P e w).2) := by
  unfold Unext
  dsimp only
  split
  · refine Prod.ext ?_ rfl
    funext i
    dsimp only [op18, D18]
    rw [rowFac18, Real.log_mul (Real.exp_ne_zero _) (kPos18 P _ _ _).ne', Real.log_exp]
    ring
  · refine Prod.ext rfl ?_
    funext j
    dsimp only [op18, D18]
    rw [colFac18, Real.log_mul (Real.exp_ne_zero _) (kPos18 P _ _ _).ne', Real.log_exp]
    ring

set_option maxHeartbeats 1500000 in
theorem decay18 (P : UData n) {e : ℝ} (he : 0 < e) (z : UVec n × UVec n)
    (hz : op18 P e z = z) (h0 : dist 0 z ≤ P.τ * Ur P e) (k : ℕ) :
    dist (Uiter P e k) z ≤ Real.exp (-((k : ℝ) - 1) * (e / (e + P.τ))) * (P.τ * Ur P e) := by
  have ht := P.pt
  have hr := rPos18 P e
  let d : ℝ → ℝ := fun x => Real.exp (-x * (e / (e + P.τ))) * (P.τ * Ur P e)
  have hd (x : ℝ) : 0 < d x := by unfold d; positivity
  have hm (x y : ℝ) (h : x ≤ y) : d y ≤ d x := by
    apply mul_le_mul_of_nonneg_right _ (mul_pos ht hr).le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (by positivity))
  have hq (x : ℝ) : q18 P e * d x ≤ d (x+1) := by
    have ha : q18 P e ≤ Real.exp (-(e / (e + P.τ))) := by
      apply le_trans _ (Real.add_one_le_exp _)
      unfold q18
      field_simp
      <;> linarith
    refine (mul_le_mul_of_nonneg_right ha (hd x).le).trans_eq ?_
    unfold d
    rw [← mul_assoc, ← Real.exp_add]
    congr 2 <;> ring
  have hi (l : ℕ) : dist (Uiter P e l) z ≤ d ((l : ℝ)-1) ∧
      (if l % 2 = 0 then dist (Uiter P e l).2 z.2 else dist (Uiter P e l).1 z.1) ≤ d l := by
    induction l with
    | zero =>
      have h : dist (0 : UVec n × UVec n) z ≤ d 0 := by simpa [d] using h0
      simp only [Uiter, Nat.cast_zero, Nat.zero_mod, if_true]
      refine ⟨h.trans (hm _ _ (by norm_num)), ?_⟩
      rw [Prod.dist_eq] at h
      exact (max_le_iff.mp h).2
    | succ l ih =>
      have h1 : dist (op18 P e (Uiter P e l)).1 z.1 ≤ q18 P e * dist (Uiter P e l).2 z.2 := by
        have h := congrArg Prod.fst hz
        apply (dist_pi_le_iff (by unfold q18; positivity)).mpr
        intro i
        rw [← show (op18 P e z).1 i = z.1 i from congrFun h i]
        exact dLip18 P he (P.a i) (P.cost i) _ _
      have h2 : dist (op18 P e (Uiter P e l)).2 z.2 ≤ q18 P e * dist (Uiter P e l).1 z.1 := by
        have h := congrArg Prod.snd hz
        apply (dist_pi_le_iff (by unfold q18; positivity)).mpr
        intro j
        rw [← show (op18 P e z).2 j = z.2 j from congrFun h j]
        exact dLip18 P he (P.b j) (fun i => P.cost i j) _ _
      have h := ih.2
      have hq0 : 0 ≤ q18 P e := by unfold q18; positivity
      have hl : d ((l : ℝ)+1) ≤ d l := hm _ _ (by linarith)
      rw [Uiter, next18, Nat.cast_succ, add_sub_cancel_right]
      by_cases hb : l % 2 = 0
      · rw [if_pos hb] at h
        have hh := h1.trans ((mul_le_mul_of_nonneg_left h hq0).trans (hq l))
        rw [if_pos hb, if_neg (show (l+1) % 2 ≠ 0 by omega), Prod.dist_eq]
        exact ⟨max_le (hh.trans hl) h, hh⟩
      · rw [if_neg hb] at h
        have hh := h2.trans ((mul_le_mul_of_nonneg_left h hq0).trans (hq l))
        rw [if_neg hb, if_pos (show (l+1) % 2 = 0 by omega), Prod.dist_eq]
        exact ⟨max_le h (hh.trans hl), hh⟩
  exact (hi k).1

set_option maxHeartbeats 1500000 in
theorem rate18 (P : UData n) {ε e : ℝ} (hε : 0 < ε) (he : 0 < e)
    (heta : e = ε / Uu P ε) (k : ℕ) (hk : 1 + Uk P ε ≤ k) (z : UVec n × UVec n)
    (hz : op18 P e z = z) (h0 : dist 0 z ≤ P.τ * Ur P e) :
    dist (Uiter P e k) z ≤ e^2 / (8 * (P.τ + 1)) := by
  have ht := P.pt
  have hr := rPos18 P e
  have hu : 0 < Uu P ε := lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ) < 2) hε)
    ((le_max_right _ _).trans (le_max_left _ _))
  have h1 : Uu P ε / ε = 1 / e := by rw [heta]; field_simp
  have h2 : P.τ * Uu P ε / ε + 1 = (e + P.τ) / e := by rw [heta]; field_simp <;> ring
  unfold Uk at hk
  dsimp only at hk
  rw [← heta, h2, h1] at hk
  let L := Real.log (8*e*Ur P e) + Real.log (P.τ * (P.τ+1)) + 3*Real.log (1/e)
  have hl : L ≤ ((k : ℝ) - 1) * (e / (e + P.τ)) := by
    have h : (e + P.τ) / e * L ≤ (k : ℝ) - 1 := by dsimp [L]; linarith only [hk]
    apply le_trans _ (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ e / (e + P.τ)))
    exact le_of_eq (by field_simp)
  refine (decay18 P he z hz h0 k).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (show -((k : ℝ) - 1) * (e / (e + P.τ)) ≤ -L by linarith only [hl])) (mul_pos ht hr).le)
  apply le_of_eq
  unfold L
  rw [Real.exp_neg, Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
    Real.exp_log (by positivity), show (3:ℝ) * Real.log (1/e) =
      ((3:ℕ) : ℝ) * Real.log (1/e) by norm_num, Real.exp_nat_mul,
    Real.exp_log (by positivity)]
  field_simp

noncomputable def m18 (X : UPlan n) := ∑ i, Urows X i
noncomputable def mk18 (X Z : UPlan n) := ∑ i, UK (X i) (Z i)
noncomputable def G18 (P : UData n) (e : ℝ) := uotG P.a P.b P.cost P.τ e
def pos18 (X : UPlan n) := ∀ i j, 0 < X i j

theorem cols18 (X : UPlan n) : ∑ j, Ucols X j = m18 X := Finset.sum_comm
theorem mp18 (P : UData n) : 0 < UMass P :=
  add_pos (mass18 P.size P.a P.pa) (mass18 P.size P.b P.pb)
theorem nn18 {X : UPlan n} (h : pos18 X) : Uok X := fun i j => (h i j).le
theorem rn18 {X : UPlan n} (h : Uok X) (i : Fin n) : 0 ≤ Urows X i :=
  Finset.sum_nonneg fun j _ => h i j
theorem cn18 {X : UPlan n} (h : Uok X) (j : Fin n) : 0 ≤ Ucols X j :=
  Finset.sum_nonneg fun i _ => h i j
theorem rp18 {X : UPlan n} (h : pos18 X) (i : Fin n) : 0 < Urows X i :=
  (h i i).trans_le (Finset.single_le_sum (fun j _ => (h i j).le) (Finset.mem_univ i))
theorem cp18 {X : UPlan n} (h : pos18 X) (j : Fin n) : 0 < Ucols X j :=
  (h j j).trans_le (Finset.single_le_sum (fun i _ => (h i j).le) (Finset.mem_univ j))
theorem mn18 {X : UPlan n} (h : Uok X) : 0 ≤ m18 X := Finset.sum_nonneg fun i _ => rn18 h i
theorem pb18 (P : UData n) (e : ℝ) (u v : UVec n) : pos18 (UB P e u v) :=
  fun _ _ => mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _)

theorem kl18 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ Ukl x y := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa [Ukl] using hy.le
  have hl := Real.log_le_sub_one_of_pos (div_pos hy h)
  rw [Real.log_div hy.ne' h.ne'] at hl
  have hm := mul_le_mul_of_nonneg_right hl h.le
  rw [mul_comm (Real.log y - Real.log x), sub_mul, div_mul_cancel₀ y h.ne', one_mul] at hm
  unfold Ukl
  rw [Real.log_div h.ne' hy.ne', ← neg_sub (Real.log y) (Real.log x), mul_neg]
  linarith only [hm]

theorem vk18 {x y : UVec n} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 < y i) : 0 ≤ UK x y :=
  Finset.sum_nonneg fun i _ => kl18 (hx i) (hy i)

theorem vkZero18 {x : UVec n} (hx : ∀ i, 0 < x i) : UK x x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  simp [Ukl, div_self (hx i).ne']

theorem fn18 (P : UData n) {X : UPlan n} (hx : Uok X) : 0 ≤ Uf P X :=
  add_nonneg (add_nonneg
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (P.pc i j) (hx i j))
    (mul_nonneg P.pt.le (vk18 (rn18 hx) P.pa)))
    (mul_nonneg P.pt.le (vk18 (cn18 hx) P.pb))

theorem gf18 (P : UData n) (e : ℝ) (X : UPlan n) :
    G18 P e X = Uf P X - e * entropyH X := by
  change Ucost P X - e * entropyH X + P.τ * UK (Urows X) P.a +
    P.τ * UK (Ucols X) P.b = _
  unfold Uf
  ring

theorem logDif18 (x : ℝ) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    x * Real.log (x/y) = x * Real.log (x/z) + x * (Real.log z - Real.log y) := by
  by_cases h : x = 0
  · simp [h]
  rw [Real.log_div h hy.ne', Real.log_div h hz.ne']
  ring

theorem ukDecomp18 {t : ℝ} (x a z u : UVec n) (ha : ∀ i, 0 < a i)
    (hz : ∀ i, 0 < z i) (h : ∀ i, t * (Real.log (z i) - Real.log (a i)) = -u i) :
    t * UK x a = t * UK x z - (∑ i, x i * u i) + t * ((∑ i, a i) - ∑ i, z i) := by
  unfold UK
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold Ukl
  rw [logDif18 (x i) (ha i) (hz i)]
  linear_combination x i * h i

theorem logB18 (P : UData n) {e : ℝ} (he : 0 < e) (u v : UVec n) (i j : Fin n) :
    Real.log (UB P e u v i j) = (u i + v j - P.cost i j) / e := by
  unfold UB
  rw [← Real.exp_add, ← Real.exp_add, Real.log_exp]
  ring

set_option maxHeartbeats 1000000 in
theorem mkDecomp18 (P : UData n) {e : ℝ} (he : 0 < e) (u v : UVec n) (X : UPlan n) :
    Ucost P X - e * entropyH X =
      e * mk18 X (UB P e u v) - e * m18 (UB P e u v) +
        (∑ i, Urows X i * u i) + ∑ j, Ucols X j * v j := by
  have hcol : (∑ j, Ucols X j * v j) = ∑ i, ∑ j, X i j * v j := by
    unfold Ucols
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  rw [hcol]
  unfold Ucost entropyH mk18 UK m18 Urows
  rw [mul_neg, sub_neg_eq_add]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h := logDif18 (X i j) (show (0:ℝ) < 1 from one_pos) (pb18 P e u v i j)
  rw [div_one, Real.log_one, sub_zero, logB18 P he] at h
  unfold Ukl
  rw [mul_sub (X i j) (Real.log (X i j)) 1, h]
  field_simp
  <;> ring

theorem balance18 (P : UData n) {e : ℝ} (he : 0 < e) (a x : ℝ) (c v : UVec n)
    (h : D18 P e a c v = x) :
    P.τ * (Real.log (Real.exp (x / e) * K18 e c v) - Real.log a) = -x := by
  rw [Real.log_mul (Real.exp_ne_zero _) (kPos18 P e c v).ne', Real.log_exp]
  have ht := P.pt
  unfold D18 at h
  field_simp at h ⊢
  linarith only [h]

set_option maxHeartbeats 1000000 in
theorem formula18 (P : UData n) {e : ℝ} (he : 0 < e) (z : UVec n × UVec n)
    (hz : op18 P e z = z) (X : UPlan n) :
    G18 P e X = P.τ * UMass P - (e + 2 * P.τ) * m18 (UB P e z.1 z.2) +
      e * mk18 X (UB P e z.1 z.2) +
      P.τ * UK (Urows X) (Urows (UB P e z.1 z.2)) +
      P.τ * UK (Ucols X) (Ucols (UB P e z.1 z.2)) := by
  let Z := UB P e z.1 z.2
  have hr (i : Fin n) : P.τ * (Real.log (Urows Z i) - Real.log (P.a i)) = -z.1 i := by
    unfold Z
    rw [rowFac18]
    exact balance18 P he _ _ _ _ (congrFun (congrArg Prod.fst hz) i)
  have hc (j : Fin n) : P.τ * (Real.log (Ucols Z j) - Real.log (P.b j)) = -z.2 j := by
    unfold Z
    rw [colFac18]
    exact balance18 P he _ _ _ _ (congrFun (congrArg Prod.snd hz) j)
  have hp : pos18 Z := pb18 P e z.1 z.2
  change Ucost P X - e * entropyH X + P.τ * UK (Urows X) P.a +
    P.τ * UK (Ucols X) P.b = _
  rw [mkDecomp18 P he z.1 z.2, ukDecomp18 (Urows X) P.a _ z.1 P.pa (rp18 hp) hr,
    ukDecomp18 (Ucols X) P.b _ z.2 P.pb (cp18 hp) hc, cols18 Z]
  unfold UMass
  dsimp only [Z]
  unfold m18
  ring

theorem zero18 (Z : UPlan n) (hp : pos18 Z) : mk18 Z Z = 0 :=
  Finset.sum_eq_zero fun i _ => vkZero18 (hp i)

theorem optimal18 (P : UData n) {e : ℝ} (he : 0 < e) (z : UVec n × UVec n)
    (hz : op18 P e z = z) :
    G18 P e (UB P e z.1 z.2) = P.τ * UMass P - (e + 2 * P.τ) * m18 (UB P e z.1 z.2) ∧
    ∀ X, Uok X → G18 P e (UB P e z.1 z.2) ≤ G18 P e X := by
  have hp := pb18 P e z.1 z.2
  have hf := formula18 P he z hz (UB P e z.1 z.2)
  rw [zero18 _ hp, vkZero18 (rp18 hp), vkZero18 (cp18 hp)] at hf
  simp only [mul_zero, add_zero] at hf
  refine ⟨hf, ?_⟩
  intro X hx
  rw [hf, formula18 P he z hz X]
  have h1 : 0 ≤ mk18 X (UB P e z.1 z.2) :=
    Finset.sum_nonneg fun i _ => vk18 (hx i) (hp i)
  exact le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (mul_nonneg he.le h1))
      (mul_nonneg P.pt.le (vk18 (rn18 hx) (rp18 hp))))
    (mul_nonneg P.pt.le (vk18 (cn18 hx) (cp18 hp)))

set_option maxHeartbeats 1000000 in
theorem entUpper18 (P : UData n) (X : UPlan n) (hx : Uok X) :
    entropyH X ≤ 2 * Real.log n * m18 X + 1 := by
  have h := P.size
  have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let c : ℝ := 1 / ((n:ℝ) * n)
  have hc : 0 < c := by unfold c; positivity
  have hl : Real.log c = -(2 * Real.log n) := by
    unfold c
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_mul hn.ne' hn.ne']
    ring
  have ho : (∑ _i : Fin n, ∑ _j : Fin n, c) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold c
    field_simp
  unfold entropyH m18 Urows
  conv_rhs => rhs; rw [← ho]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hk := kl18 (hx i j) hc
  unfold Ukl at hk
  rcases (hx i j).eq_or_lt with hz | hp
  · simpa [← hz] using hc.le
  rw [Real.log_div hp.ne' hc.ne', hl] at hk
  linarith only [hk]

theorem scaleK18 {s : ℝ} (hs : 0 < s) (x a : UVec n) (ha : ∀ i, 0 < a i) :
    UK (fun i => s * x i) a = s * UK x a + (s * Real.log s) * (∑ i, x i) +
      (1-s) * ∑ i, a i := by
  unfold UK
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold Ukl
  by_cases h : x i / a i = 0
  · have hx := (div_eq_zero_iff.mp h).resolve_right (ha i).ne'
    rw [hx]
    ring
  rw [mul_div_assoc, Real.log_mul hs.ne' h]
  ring

set_option maxHeartbeats 1000000 in
theorem scaleF18 (P : UData n) (Y : UPlan n) {s : ℝ} (hs : 0 < s) :
    Uf P (fun i j => s * Y i j) = s * Uf P Y + P.τ *
      ((1-s) * UMass P + 2 * s * Real.log s * m18 Y) := by
  have hcost : Ucost P (fun i j => s * Y i j) = s * Ucost P Y := by
    unfold Ucost
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hr : Urows (fun i j => s * Y i j) = fun i => s * Urows Y i := by
    funext i
    simp only [Urows, Finset.mul_sum]
  have hc : Ucols (fun i j => s * Y i j) = fun j => s * Ucols Y j := by
    funext j
    simp only [Ucols, Finset.mul_sum]
  unfold Uf
  rw [hcost, hr, hc, scaleK18 hs _ P.a P.pa, scaleK18 hs _ P.b P.pb, cols18]
  unfold m18 UMass
  ring

theorem yMass18 (P : UData n) (Y : UPlan n) (hy : Umin (Uf P) Y) :
    m18 Y ≤ UMass P / 2 := by
  apply le_of_not_gt
  intro h
  have ht := P.pt
  have hp := mp18 P
  have hm : 0 < m18 Y := by linarith
  let s := UMass P / (2 * m18 Y)
  have hs : 0 < s := by unfold s; positivity
  have hl : s < 1 := (div_lt_one (by positivity : 0 < 2 * m18 Y)).mpr (by linarith)
  have he : 2*s*m18 Y = UMass P := by unfold s; field_simp
  have hh := hy.2 (fun i j => s * Y i j) (fun i j => mul_nonneg hs.le (hy.1 i j))
  rw [scaleF18 P Y hs, mul_right_comm (2*s) (Real.log s), he] at hh
  have h1 := mul_le_mul_of_nonneg_right hl.le (fn18 P hy.1)
  have h2 := mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hs hl.ne) hp) ht
  linarith only [hh, h1, h2]

theorem entLower18 (P : UData n) (Y : UPlan n) (hy : Umin (Uf P) Y) :
    UMass P / 2 * (1 - Real.log (UMass P / 2)) - 1 ≤ entropyH Y := by
  let a := UMass P / 2
  have ha : 0 < a := half_pos (mp18 P)
  have hm : m18 Y ≤ a := yMass18 P Y hy
  have hl : m18 Y * (1 - Real.log a) ≤ entropyH Y := by
    unfold entropyH m18 Urows
    simp only [Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have h1 : Y i j ≤ Urows Y i :=
      Finset.single_le_sum (fun k _ => hy.1 i k) (Finset.mem_univ j)
    have h2 : Urows Y i ≤ m18 Y :=
      Finset.single_le_sum (fun k _ => rn18 hy.1 k) (Finset.mem_univ i)
    rcases (hy.1 i j).eq_or_lt with h | h
    · simp [← h]
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_log h (h1.trans (h2.trans hm))) h.le
    linarith only [hh]
  apply le_trans _ hl
  change a * (1 - Real.log a) - 1 ≤ _
  rcases le_total 0 (1 - Real.log a) with h | h
  · have hh := kl18 ha.le one_pos
    rw [Ukl, div_one] at hh
    exact le_trans (by linarith only [hh] : a * (1 - Real.log a) - 1 ≤ 0)
      (mul_nonneg (mn18 hy.1) h)
  · linarith only [mul_le_mul_of_nonpos_right hm h]

theorem etaBounds18 (P : UData n) {ε e : ℝ} (hε : 0 < ε) (he : 0 < e) (heta : e = ε / Uu P ε) :
    e * (Us P + Ut P) ≤ ε ∧ e ≤ 1/2 ∧
    4 * e * Real.log n ≤ P.τ ∧ 4 * e * UMass P * Real.log n ≤ P.τ := by
  have ht := P.pt
  have hu : 0 < Uu P ε := lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ) < 2) hε)
    ((le_max_right _ _).trans (le_max_left _ _))
  have heq := (div_eq_iff hu.ne').mp heta.symm
  have hb (x : ℝ) (h : x ≤ Uu P ε) : e * x ≤ ε :=
    (mul_le_mul_of_nonneg_left h he.le).trans_eq heq.symm
  refine ⟨hb _ ((le_max_left _ _).trans (le_max_left _ _)), ?_, ?_, ?_⟩
  · have h := hb (2*ε) ((le_max_right _ _).trans (le_max_left _ _))
    apply le_of_mul_le_mul_right _ hε
    linarith only [h]
  · have h := hb (4*ε*Real.log n/P.τ) ((le_max_left _ _).trans (le_max_right _ _))
    rw [← mul_div_assoc, div_le_iff₀ ht] at h
    apply le_of_mul_le_mul_right _ hε
    linarith only [h]
  · have h := hb (4*ε*UMass P*Real.log n/P.τ) ((le_max_right _ _).trans (le_max_right _ _))
    rw [← mul_div_assoc, div_le_iff₀ ht] at h
    apply le_of_mul_le_mul_right _ hε
    linarith only [h]

theorem stPos18 (P : UData n) : 0 < Us P + Ut P := by
  have h := logN18 P
  have hl : 0 < Real.log n := by linarith
  have hp := mp18 P
  have hk := kl18 (half_pos hp).le one_pos
  rw [Ukl, div_one] at hk
  have h1 : 0 < 1 / (4 * Real.log n) := by positivity
  unfold Us Ut
  linarith only [h1, hl, hk, hp, mul_pos hp hl]

set_option maxHeartbeats 1000000 in
theorem zMass18 (P : UData n) {e : ℝ} (he : 0 < e)
    (h1 : 4 * e * Real.log n ≤ P.τ) (h2 : 4 * e * UMass P * Real.log n ≤ P.τ)
    (Z : UPlan n) (hp : pos18 Z)
    (hg : G18 P e Z = P.τ * UMass P - (e + 2 * P.τ) * m18 Z) :
    m18 Z ≤ UMass P / 2 + 1/4 := by
  have ht := P.pt
  rw [gf18] at hg
  have hh := mul_le_mul_of_nonneg_left (entUpper18 P Z (nn18 hp)) he.le
  have hn := fn18 P (nn18 hp)
  have hl := logN18 P
  apply le_of_mul_le_mul_left _ ht
  rcases le_total (m18 Z) 1 with h | h
  · have hv := mul_nonneg he.le (mul_nonneg
      (by linarith only [hl] : 0 ≤ 2 * Real.log n - 1) (sub_nonneg.mpr h))
    linarith only [hg, hh, hn, hv, h1]
  · have hv := mul_le_mul_of_nonneg_left h he.le
    have ha := mul_le_mul_of_nonneg_right h1 (mn18 (nn18 hp))
    have hm : m18 Z ≤ UMass P := by
      apply le_of_mul_le_mul_left _ ht
      linarith only [hg, hh, hn, hv, ha, mul_pos ht (lt_of_lt_of_le zero_lt_one h)]
    have hb := mul_le_mul_of_nonneg_right hm
      (mul_nonneg he.le (by linarith only [hl] : 0 ≤ Real.log n))
    linarith only [hg, hh, hn, hv, hb, h2]

def close18 (d x z : ℝ) := x ≤ Real.exp d * z ∧ z ≤ Real.exp d * x

theorem sumClose18 {d : ℝ} {x z : UVec n} (h : ∀ i, close18 d (x i) (z i)) :
    close18 d (∑ i, x i) (∑ i, z i) := by
  unfold close18
  rw [Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (h i).1, Finset.sum_le_sum fun i _ => (h i).2⟩

theorem logClose18 {d x z : ℝ} (hx : 0 < x) (hz : 0 < z) (h : close18 d x z) :
    Real.log (x/z) ≤ d := by
  have hl := Real.log_le_log hx h.1
  rw [Real.log_mul (Real.exp_ne_zero _) hz.ne', Real.log_exp] at hl
  rw [Real.log_div hx.ne' hz.ne']
  linarith only [hl]

theorem subClose18 {d x z : ℝ} (hx : 0 < x) (hz : 0 < z) (h : close18 d x z) :
    x - z ≤ d * x := by
  have hk := kl18 hx.le hz
  unfold Ukl at hk
  linarith only [hk, mul_le_mul_of_nonneg_left (logClose18 hx hz h) hx.le]

theorem klClose18 {d x z : ℝ} (hd : d ≤ 1) (hx : 0 < x) (hz : 0 < z)
    (h : close18 d x z) : Ukl x z ≤ d * z := by
  unfold Ukl
  rcases le_total x z with h' | h'
  · have hl := Real.log_le_log hx h'
    rw [Real.log_div hx.ne' hz.ne']
    linarith only [mul_le_mul_of_nonneg_left hl hx.le, subClose18 hz hx ⟨h.2, h.1⟩]
  · have hl := mul_le_mul_of_nonneg_left (logClose18 hx hz h) hx.le
    linarith only [hl, mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr h')]

theorem vkClose18 {d : ℝ} {x z : UVec n} (hd : d ≤ 1)
    (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i) (h : ∀ i, close18 d (x i) (z i)) :
    UK x z ≤ d * ∑ i, z i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => klClose18 hd (hx i) (hz i) (h i)

theorem closePlan18 (P : UData n) {e : ℝ} (he : 0 < e) (w z : UVec n × UVec n)
    (h : dist w z ≤ e^2 / (8 * (P.τ + 1))) (i j : Fin n) :
    close18 (e / (4 * (P.τ+1))) (UB P e w.1 w.2 i j) (UB P e z.1 z.2 i j) := by
  have ht := P.pt
  rw [Prod.dist_eq, max_le_iff] at h
  have hu := (dist_pi_le_iff (by positivity : 0 ≤ e^2 / (8 * (P.τ + 1)))).mp h.1 i
  have hv := (dist_pi_le_iff (by positivity : 0 ≤ e^2 / (8 * (P.τ + 1)))).mp h.2 j
  rw [Real.dist_eq, abs_le] at hu hv
  have hq : e / (4 * (P.τ+1)) = (2 * (e^2 / (8 * (P.τ+1)))) / e := by
    field_simp
    <;> ring
  have hw := pb18 P e w.1 w.2 i j
  have hz := pb18 P e z.1 z.2 i j
  unfold close18
  rw [hq]
  constructor
  · apply (Real.log_le_log_iff hw (mul_pos (Real.exp_pos _) hz)).mp
    rw [Real.log_mul (Real.exp_ne_zero _) hz.ne', Real.log_exp, logB18 P he,
      logB18 P he, ← add_div]
    apply div_le_div_of_nonneg_right _ he.le
    linarith only [hu.2, hv.2]
  · apply (Real.log_le_log_iff hz (mul_pos (Real.exp_pos _) hw)).mp
    rw [Real.log_mul (Real.exp_ne_zero _) hw.ne', Real.log_exp, logB18 P he,
      logB18 P he, ← add_div]
    apply div_le_div_of_nonneg_right _ he.le
    linarith only [hu.1, hv.1]

theorem dBounds18 (P : UData n) {e : ℝ} (he : 0 < e) (he' : e ≤ 1/2)
    (ha : 4 * e * UMass P * Real.log n ≤ P.τ) :
    let d := e / (4 * (P.τ+1))
    d ≤ 1/8 ∧ d * UMass P ≤ 1/8 ∧ (e + 2 * P.τ) * d ≤ e := by
  have ht := P.pt
  have hm := mp18 P
  dsimp only
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [ha, ht, mul_le_mul_of_nonneg_left (logN18 P) (mul_pos he hm).le]
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith

theorem xMass18 {X Z : UPlan n} (hx : pos18 X) (hz : pos18 Z) {d M : ℝ}
    (hd : d ≤ 1/8) (hm : d * M ≤ 1/8) (hmz : m18 Z ≤ M/2 + 1/4)
    (hc : ∀ i j, close18 d (X i j) (Z i j)) : m18 X ≤ M/2 + 1/2 := by
  have h : m18 X - m18 Z ≤ d * m18 X := by
    unfold m18
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => subClose18 (rp18 hx i) (rp18 hz i) (sumClose18 (hc i))
  apply le_of_mul_le_mul_left _ (by linarith only [hd] : 0 < 1-d)
  linarith only [h, hmz, hd, hm]

set_option maxHeartbeats 1000000 in
theorem gap18 (P : UData n) {e : ℝ} (he : 0 < e) (z : UVec n × UVec n)
    (hz : op18 P e z = z) (X : UPlan n) (hx : pos18 X) {d : ℝ}
    (hd : d ≤ 1/8) (hb : (e + 2 * P.τ) * d ≤ e)
    (hmz : m18 (UB P e z.1 z.2) ≤ UMass P/2 + 1/4)
    (hc : ∀ i j, close18 d (X i j) (UB P e z.1 z.2 i j)) :
    G18 P e X - G18 P e (UB P e z.1 z.2) ≤ e * Us P := by
  let Z := UB P e z.1 z.2
  have hp : pos18 Z := pb18 P e z.1 z.2
  have ht := P.pt
  have hd1 : d ≤ 1 := by linarith
  have h1 : mk18 X Z ≤ d * m18 Z := by
    unfold m18
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => vkClose18 hd1 (hx i) (hp i) (hc i)
  have h2 : UK (Urows X) (Urows Z) ≤ d * m18 Z :=
    vkClose18 hd1 (rp18 hx) (rp18 hp) (fun i => sumClose18 (hc i))
  have h3 : UK (Ucols X) (Ucols Z) ≤ d * m18 Z := by
    rw [← cols18]
    exact vkClose18 hd1 (cp18 hx) (cp18 hp) (fun j => sumClose18 (fun i => hc i j))
  have hs : m18 Z ≤ Us P := by
    have hl : 0 < Real.log n := by linarith [logN18 P]
    unfold Us
    change m18 Z ≤ _ at hmz
    linarith only [hmz, show 0 < 1 / (4 * Real.log n) by positivity]
  rw [formula18 P he z hz X, (optimal18 P he z hz).1]
  dsimp only [Z] at h1 h2 h3 hs
  linarith only [mul_le_mul_of_nonneg_left h1 he.le, mul_le_mul_of_nonneg_left h2 ht.le,
    mul_le_mul_of_nonneg_left h3 ht.le, mul_le_mul_of_nonneg_right hb (mn18 (nn18 (pb18 P e z.1 z.2))),
    mul_le_mul_of_nonneg_left hs he.le]

set_option maxHeartbeats 2000000 in
theorem solution : Audit.A2710.claim_18 ↔ Audit.A2710s18.claim_1 := by
  constructor
  · intro H m hm a b C τ ε η k Z Y ha hb _ _ ht hc he hp hz hy hg hf heta hle hdiff hent hgap
    let P : UData m := ⟨a, b, C, τ, hm, ha, hb, hc, ht⟩
    have hη : η = ε / Uu P ε := by rw [sameU18]; exact heta
    by_cases hk : 1 + Uk P ε ≤ (k : ℝ)
    · have h := H m P ε he k hk Y ⟨hy, hf⟩
      rw [← hη, sameX18] at h
      exact h
    · constructor
      · exact hdiff.trans (add_le_add hgap (mul_le_mul_of_nonneg_left hent hp.le))
      · rw [← mul_add]
        exact (le_div_iff₀ (stPos18 P)).mp hle
  · intro H m P ε he k hk Y hy
    let η := ε / Uu P ε
    have hp : 0 < η := etaPos18 P ε he
    obtain ⟨hs, he', h1, h2⟩ := etaBounds18 P he hp rfl
    obtain ⟨z, hz, h0⟩ := fixed18 P hp
    let Z := UB P η z.1 z.2
    let X := UX P η k
    have hZ : pos18 Z := pb18 P η z.1 z.2
    have hX : pos18 X := pb18 P η _ _
    have hg := optimal18 P hp z hz
    have hmz := zMass18 P hp h1 h2 Z hZ hg.1
    let d := η / (4 * (P.τ + 1))
    have hcl : ∀ i j, close18 d (X i j) (Z i j) :=
      closePlan18 P hp (Uiter P η k) z (rate18 P he hp rfl k hk z hz h0)
    obtain ⟨hd, hdm, hde⟩ := dBounds18 P hp he' h2
    have hmx := xMass18 hX hZ hd hdm hmz hcl
    have hgap : G18 P η X - G18 P η Z ≤ η * Us P :=
      gap18 P hp z hz X hX hd hde hmz hcl
    have hent : entropyH X - entropyH Y ≤ Ut P := by
      have hl : 0 < Real.log m := by linarith [logN18 P]
      unfold Ut
      linarith only [entUpper18 P X (nn18 hX), entLower18 P Y hy,
        mul_le_mul_of_nonneg_left hmx hl.le]
    have hdiff : Uf P X - Uf P Y ≤ G18 P η X - G18 P η Z +
        η * (entropyH X - entropyH Y) := by
      have hgy : G18 P η Z ≤ G18 P η Y := hg.2 Y hy.1
      rw [gf18 P η Y] at hgy
      rw [gf18 P η X]
      linarith only [hgy]
    have hx : X = sinkhornPlanAt P.a P.b P.cost P.τ η k := sameX18 P η k
    rw [hx] at hdiff hent hgap
    have hh := H m P.size P.a P.b P.cost P.τ ε η k Z Y P.pa P.pb
      (mass18 P.size P.a P.pa) (mass18 P.size P.b P.pb) P.pt P.pc he
      hp (nn18 hZ) hy.1 hg.2 hy.2 (by unfold η; rw [sameU18])
      ((le_div_iff₀ (stPos18 P)).mpr hs) hdiff hent hgap
    rw [sameX18]
    exact hh

end Sub.S2710s18
