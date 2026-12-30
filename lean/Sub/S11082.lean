import Mathlib
import Audit.A8731

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11082

open Audit.A8731 Finset Filter Topology
open scoped Classical

noncomputable def kxP {n : ℕ} (A : Finset (Fin 1 → ℝ))
    (z : Fin n → (Fin n → A) → (Fin 1 → ℝ)) (t : Fin n) (x : Fin n → A) (a : A) : ℝ :=
  exp2StepProb A 1 (exp2CumLoss z x t) a.val

noncomputable def kxDrop (l z : ℝ) : ℝ := 2 * (Real.exp (-l) - Real.exp (-(l+z)))

theorem kxSDrop (l : ℝ) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    Real.exp (-l) * z ≤ kxDrop l z := by
  have h : Real.exp z * z ≤ 2 * (Real.exp z - 1) := by
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp z) (show 0 ≤ 2-z by linarith)
    linarith only [he, mul_nonneg hz (sub_nonneg.mpr hz')]
  have hl : Real.exp (-l) = Real.exp (-(l+z)) * Real.exp z := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [kxDrop, hl]
  linarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos (-(l+z))).le]

theorem kxSProb {A : Finset (Fin 1 → ℝ)} (h0 : 0 ∈ A)
    (l a : Fin 1 → ℝ) (ha : a 0 = 1) :
    exp2StepProb A 1 l a ≤ Real.exp (-(l 0)) := by
  have hden : 1 ≤ ∑ b ∈ A, Real.exp (-1 * dot b l) := by
    have h := Finset.single_le_sum (f := fun b => Real.exp (-1 * dot b l))
      (fun _ _ => (Real.exp_pos _).le) h0
    simpa only [show dot 0 l = 0 by simp [dot], mul_zero, Real.exp_zero] using h
  refine (div_le_self (Real.exp_pos _).le hden).trans ?_
  simp [dot, ha]

theorem kxSingle {n : ℕ} {A : Finset (Fin 1 → ℝ)} (h0 : 0 ∈ A)
    (hA : ∀ a ∈ A, IsBinaryVec a)
    {z : Fin n → (Fin n → A) → (Fin 1 → ℝ)} (hz : IsAdversary z)
    (t : Fin n) (x : Fin n → A) :
    ∑ a : A, kxP A z t x a * dot a.val (z t x) ≤
      kxDrop (exp2CumLoss z x t 0) (z t x 0) := by
  obtain ⟨hz0,hz1⟩ := hz.2 t x 0
  refine le_trans ?_ (kxSDrop _ hz0 hz1)
  by_cases hex : ∃ a : A, a.val 0 = 1
  · obtain ⟨a,ha⟩ := hex
    rw [Finset.sum_eq_single a]
    · have hdot : dot a.val (z t x) = z t x 0 := by simp [dot, ha]
      rw [hdot]
      exact mul_le_mul_of_nonneg_right (kxSProb h0 _ _ ha) hz0
    · intro b _ hne
      have hb : b.val 0 = 0 := by
        apply (hA _ b.property 0).resolve_right
        intro hb
        refine hne (Subtype.ext (funext fun i => ?_))
        fin_cases i
        exact hb.trans ha.symm
      simp [dot, hb]
    · simp
  · rw [Finset.sum_eq_zero]
    · exact mul_nonneg (Real.exp_pos _).le hz0
    intro a _
    have ha := (hA _ a.property 0).resolve_right (fun h => hex ⟨a,h⟩)
    simp [dot,ha]

theorem kxTel {n : ℕ} {A : Finset (Fin 1 → ℝ)}
    (z : Fin n → (Fin n → A) → (Fin 1 → ℝ)) (x : Fin n → A) :
    (∑ t : Fin n, kxDrop (exp2CumLoss z x t 0) (z t x 0)) ≤ 2 := by
  let I (k : ℕ) := univ.filter (fun s : Fin n => s.val < k)
  let L (k : ℕ) := ∑ s ∈ I k, z s x 0
  let f (k : ℕ) := 2 * Real.exp (-(L k))
  have hL (t : Fin n) : L (t.val+1) = L t.val + z t x 0 := by
    have hs : I (t.val+1) = insert t (I t.val) := by
      ext i
      simp only [I, mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff]
      omega
    unfold L
    rw [hs, sum_insert (by simp [I]), add_comm]
  calc
    _ = ∑ t : Fin n, (f t.val - f (t.val+1)) := by
      apply sum_congr rfl
      intro t _
      change 2 * (Real.exp (-(L t.val)) - Real.exp (-(L t.val + z t x 0))) = _
      simp only [f, hL, mul_sub]
    _ = ∑ k ∈ range n, (f k - f (k+1)) :=
      Fin.sum_univ_eq_sum_range (fun k => f k - f (k+1)) n
    _ = f 0 - f n := sum_range_sub' f n
    _ ≤ 2 := by
      have hf : f 0 = 2 := by simp [f, L, I]
      rw [hf]
      exact sub_le_self _ (mul_nonneg (by norm_num) (Real.exp_pos _).le)


theorem kxNorm {n : ℕ} {A : Finset (Fin 1 → ℝ)} (hA : A.Nonempty)
    (z : Fin n → (Fin n → A) → (Fin 1 → ℝ)) (t : Fin n) (x : Fin n → A) :
    ∑ a : A, kxP A z t x a = 1 := by
  let r (a : Fin 1 → ℝ) := Real.exp (-(1:ℝ) * dot a (exp2CumLoss z x t))
  change (∑ a : A, r a.val / ∑ b ∈ A, r b) = 1
  rw [← sum_div, sum_coe_sort A r, div_self]
  exact (sum_pos (fun _ _ => Real.exp_pos _) hA).ne'

-- Prefix marginalization below adapts our own argument from issue 11054 to any normalized nonanticipating kernel.
def kaCSwap {n : ℕ} {B : Type} (t : Fin n) :
    ((Fin n → B) × B) ≃ ((Fin n → B) × B) :=
  Function.Involutive.toPerm (fun y : (Fin n → B) × B =>
    (Function.update y.1 t y.2, y.1 t)) (by
      intro y
      simp)

noncomputable def kaCWeight {d n : ℕ} {A : Finset (Fin d → ℝ)}
    (p : Fin n → (Fin n → A) → A → ℝ) (c : A) (k : ℕ) (x : Fin n → A) : ℝ :=
  ∏ s : Fin n, if s.val < k then p s x (x s) else if x s = c then 1 else 0

theorem kaCPrefix {n : ℕ} {B : Type} (x : Fin n → B) (t : Fin n) (a : B) :
    SamePrefix t.val x (Function.update x t a) := by
  intro s hs
  exact (Function.update_of_ne (show s ≠ t from Fin.ne_of_val_ne hs.ne) _ _).symm

theorem kaCWeightSwap {d n : ℕ} {A : Finset (Fin d → ℝ)}
    (p : Fin n → (Fin n → A) → A → ℝ)
    (hp : ∀ (t : Fin n) x y, SamePrefix t.val x y → p t x = p t y)
    (c : A)
    (t : Fin n) (x : Fin n → A) (a : A) :
    kaCWeight p c (t.val + 1) x * (if a = c then 1 else 0) =
      kaCWeight p c t.val (Function.update x t a) *
        p t (Function.update x t a) (x t) := by
  unfold kaCWeight
  rw [← prod_erase_mul _ _ (mem_univ t), ← prod_erase_mul _ (fun s =>
    if s.val < t.val then p s (Function.update x t a) (Function.update x t a s)
    else if Function.update x t a s = c then 1 else 0) (mem_univ t)]
  simp only [Nat.lt_succ_self, ite_true, lt_self_iff_false, ite_false, Function.update_self,
    ← hp t _ _ (kaCPrefix x t a)]
  rw [mul_right_comm]
  congr 2
  apply prod_congr rfl
  intro s hs
  have hne := (mem_erase.mp hs).1
  have hne' : s.val ≠ t.val := fun he => hne (Fin.ext he)
  rw [Function.update_of_ne hne]
  by_cases hlt : s.val < t.val
  · rw [ite_eq_left hlt, ite_eq_left (by omega : s.val < t.val + 1)]
    rw [hp s x (Function.update x t a)
      (fun j hj => kaCPrefix x t a j (lt_trans hj hlt))]
  · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬s.val < t.val + 1)]

theorem kaCStep {d n : ℕ} {A : Finset (Fin d → ℝ)}
    (p : Fin n → (Fin n → A) → A → ℝ)
    (hp : ∀ (t : Fin n) x y, SamePrefix t.val x y → p t x = p t y)
    (c : A)
    (t : Fin n) (f : (Fin n → A) → ℝ) :
    ∑ x, kaCWeight p c (t.val + 1) x * f x =
      ∑ x, kaCWeight p c t.val x *
        ∑ a : A, p t x a * f (Function.update x t a) := by
  let L := fun y : (Fin n → A) × A =>
    kaCWeight p c (t.val + 1) y.1 * (if y.2 = c then 1 else 0) * f y.1
  let R := fun y : (Fin n → A) × A =>
    kaCWeight p c t.val y.1 * (p t y.1 y.2 * f (Function.update y.1 t y.2))
  have he : ∑ y, L y = ∑ y, R y := by
    refine Fintype.sum_equiv (kaCSwap t) L R ?_
    rintro ⟨x, a⟩
    change _ = R (Function.update x t a, x t)
    simp only [L, R, kaCWeightSwap p hp, Function.update_idem, Function.update_eq_self, mul_assoc]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simpa [L, R, mul_sum, ite_mul] using he

theorem kaCTower {d n : ℕ} {A : Finset (Fin d → ℝ)}
    (p : Fin n → (Fin n → A) → A → ℝ)
    (hp : ∀ (t : Fin n) x y, SamePrefix t.val x y → p t x = p t y)
    (hn : ∀ t x, ∑ a, p t x a = 1) (c : A)
    (k : ℕ) (hk : k ≤ n) (f : (Fin n → A) → ℝ)
    (hf : ∀ x y, SamePrefix k x y → f x = f y) :
    expVal p f = ∑ x, kaCWeight p c k x * f x := by
  induction hk using Nat.decreasingInduction with
  | self =>
    simp [expVal, kaCWeight, trajProb]
  | of_succ k hk ih =>
    let t : Fin n := ⟨k, hk⟩
    rw [ih (fun x y h => hf x y (fun j hj => h j (by omega)))]
    rw [kaCStep p hp c t f]
    apply sum_congr rfl
    intro x _
    simp_rw [← hf x _ (kaCPrefix x t _)]
    rw [← sum_mul, hn, one_mul]

theorem kaCCond {d n : ℕ} {A : Finset (Fin d → ℝ)}
    (p : Fin n → (Fin n → A) → A → ℝ)
    (hp : ∀ (t : Fin n) x y, SamePrefix t.val x y → p t x = p t y)
    (hn : ∀ t x, ∑ a, p t x a = 1) (hA : A.Nonempty)
    (t : Fin n) (f : (Fin n → A) → ℝ) (hf : ∀ x y, SamePrefix (t.val + 1) x y → f x = f y) :
    expVal p f = expVal p (fun x => ∑ a : A, p t x a * f (Function.update x t a)) := by
  let c : A := ⟨hA.choose, hA.choose_spec⟩
  rw [kaCTower p hp hn c _ t.isLt f hf, kaCStep p hp c t f]
  symm
  apply kaCTower p hp hn c t.val t.isLt.le
  intro x y hxy
  rw [hp t x y hxy]
  apply sum_congr rfl
  intro a _
  congr 1
  apply hf
  intro j hj
  by_cases h : j = t
  · simp [h]
  have hj' : j.val ≠ t.val := fun he => h (Fin.ext he)
  rw [Function.update_of_ne h, Function.update_of_ne h, hxy j (by omega)]

theorem kaExpOne {d n : ℕ} {A : Finset (Fin d → ℝ)}
    (p : Fin n → (Fin n → A) → A → ℝ)
    (hp : ∀ (t : Fin n) x y, SamePrefix t.val x y → p t x = p t y)
    (hn : ∀ t x, ∑ a, p t x a = 1) (hA : A.Nonempty) :
    (∑ traj : Fin n → A, trajProb p traj) = 1 := by
  let c : A := ⟨hA.choose, hA.choose_spec⟩
  have he := kaCTower p hp hn c 0 (Nat.zero_le n) (fun _ => 1) (fun _ _ _ => rfl)
  simp only [expVal, mul_one] at he
  rw [he, sum_eq_single (fun _ => c)]
  · simp [kaCWeight]
  · intro x _ hx
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    apply prod_eq_zero (mem_univ j)
    simp [show x j ≠ c from hj]
  · simp


theorem kxBound {n : ℕ} {A : Finset (Fin 1 → ℝ)} (hA : A.Nonempty)
    (hb : ∀ a ∈ A, IsBinaryVec a)
    {z : Fin n → (Fin n → A) → (Fin 1 → ℝ)} (hz : IsAdversary z) :
    exp2Regret A hA 1 z ≤ 2 := by
  let p := kxP A z
  have hp : ∀ (t : Fin n) (x y : Fin n → A), SamePrefix t.val x y → p t x = p t y := by
    intro t x y h
    have he : exp2CumLoss z x t = exp2CumLoss z y t := by
      ext i
      apply sum_congr rfl
      intro s hs
      rw [hz.1 s x y (fun j hj => h j (lt_trans hj (mem_filter.mp hs).2))]
    funext a
    unfold p kxP
    rw [he]
  have hn := kxNorm hA z
  have htotal : (∑ x, trajProb p x) = 1 := kaExpOne p hp hn hA
  have hpos (x : Fin n → A) : 0 ≤ trajProb p x := by
    unfold trajProb p kxP exp2StepProb
    positivity
  let pay := fun t (x : Fin n → A) => dot (x t).val (z t x)
  let gain := fun a => ∑ x, trajProb p x * ∑ t, dot a (z t x)
  change expVal p (fun x => ∑ t, pay t x) - A.inf' hA gain ≤ 2
  by_cases h0 : (0 : Fin 1 → ℝ) ∈ A
  · have hcomp : 0 ≤ A.inf' hA gain := by
      apply le_inf'
      intro a ha
      apply sum_nonneg
      intro x _
      apply mul_nonneg (hpos x)
      apply sum_nonneg
      intro t _
      apply sum_nonneg
      intro i _
      rcases hb a ha i with h | h <;> rw [h] <;> simp [(hz.2 t x i).1]
    let drop := fun t (x : Fin n → A) => kxDrop (exp2CumLoss z x t 0) (z t x 0)
    have he (t : Fin n) : expVal p (pay t) ≤ expVal p (drop t) := by
      have hpre : ∀ x y, SamePrefix (t.val+1) x y → pay t x = pay t y := by
        intro x y hxy
        unfold pay
        rw [hxy t (by omega), hz.1 t x y (fun i hi => hxy i (by omega))]
      rw [kaCCond p hp hn hA t (pay t) hpre]
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hpos x)
      have hh (a : A) : pay t (Function.update x t a) = dot a.val (z t x) := by
        unfold pay
        rw [Function.update_self, ← hz.1 t _ _ (kaCPrefix x t a)]
      simp only [hh]
      exact kxSingle h0 hb hz t x
    have hpay : expVal p (fun x => ∑ t, pay t x) ≤ 2 := by
      calc
        _ = ∑ t, expVal p (pay t) := by simp only [expVal,mul_sum]; rw [sum_comm]
        _ ≤ ∑ t, expVal p (drop t) := sum_le_sum (fun t _ => he t)
        _ = ∑ x, trajProb p x * ∑ t, drop t x := by simp only [expVal,mul_sum]; rw [sum_comm]
        _ ≤ ∑ x, trajProb p x * 2 :=
          sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (kxTel z x) (hpos x))
        _ = 2 := by rw [← sum_mul,htotal,one_mul]
    linarith
  · have h1 (a) (ha : a ∈ A) : a = 1 := by
      funext i
      rcases hb a ha i with h|h
      · exfalso
        apply h0
        have he : a = 0 := by
          ext j
          rw [Subsingleton.elim j i]
          exact h
        rwa [← he]
      exact h
    rw [sub_le_comm]
    apply le_inf'
    intro a ha
    have he : expVal p (fun x => ∑ t, pay t x) = gain a := by
      unfold expVal gain
      apply sum_congr rfl
      intro x _
      congr 1
      apply sum_congr rfl
      intro t _
      unfold pay
      rw [h1 _ (x t).property, h1 _ ha]
    rw [he]
    linarith

-- [REPAIR] L267 and L622: the frozen rate range is positive, which weakens the universal claim. Rate one is permitted even if zero or other rates are included.
-- [REPAIR] L306 has an extra transpose on the loss in the denominator. Use the scalar dot product bᵀ z, which in dimension one is multiplication. The cumulative weights are the iteration from the uniform start L282.
-- [REPAIR] L95-97: under fixed policies all past distributions and losses are recursively determined by earlier actions. Conditional on any additional adversary randomness the uniform bound is unchanged.
-- [REPAIR] L267 states n ≥ d. We test that literal range at positive d=1 and even n=90000. This does not challenge the construction for d divisible by four at L599 or the asymptotic lower bound.
-- [REPAIR] L85 restricts actions to a common size. The negative result covers even the larger domain of arbitrary binary sets. In particular it covers every nonempty set of a fixed size.
-- [REPAIR] L267-268 quantify over rates and use a supremum. We take rate one and prove two is an upper bound for every nonanticipating adversary, strictly below the displayed lower bound three.
theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  obtain ⟨A,hA,hb,hlo⟩ := h 1 90000 le_rfl (by norm_num)
  have he : Real.sqrt 90000 = 300 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  have hu := hlo 1 one_pos 2 (fun z hz => kxBound hA hb hz)
  norm_num [Real.one_rpow,he] at hu

end Sub.S11082
