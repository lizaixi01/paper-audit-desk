import Mathlib
import Audit.A8731

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11102

open Audit.A8731 Finset
open scoped Classical

theorem lhGainPoint (L h : ℝ) (hL : 0 < L) (hh : 0 ≤ h ∧ h ≤ 1) :
    L * h ≤ h + (41 / 16) * L - 39 / 16 + 2 * (-Real.log L) := by
  have hs := Real.sq_sqrt hL.le
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hL)
  rw [Real.log_sqrt hL.le] at hl
  rcases le_total L 1 with h₁ | h₁
  · linarith only [hs, hl, mul_le_mul_of_nonneg_right h₁ hh.1,
      sq_nonneg (41 * Real.sqrt L - 32)]
  · linarith only [hs, hl, mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 hh.2),
      sq_nonneg (25 * Real.sqrt L - 32)]

theorem lhGain {α : Type*} [Fintype α] (p L h : α → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hL : ∀ i, 0 < L i) (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1)
    (h0 : ∑ i, p i = 1) (h1 : ∑ i, p i * L i = 1) :
    (∑ i, p i * L i * h i) ≤ (∑ i, p i * h i) + 1 / 8 +
      2 * ∑ i, p i * (-Real.log (L i)) := by
  calc
    _ ≤ ∑ i, (p i * h i + (41 / 16) * (p i * L i) - (39 / 16) * p i +
        2 * (p i * (-Real.log (L i)))) := by
      refine Finset.sum_le_sum fun i _ => ?_
      convert mul_le_mul_of_nonneg_left (lhGainPoint (L i) (h i) (hL i) (hh i)) (hp i)
        using 1 <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h0, h1]
      ring

theorem lhLogPair (x : ℝ) (hx : |x| ≤ 1 / 4) :
    (-Real.log (1 + x) + -Real.log (1 - x)) / 2 ≤ (8 / 15) * x ^ 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  have hsq : x ^ 2 ≤ 1 / 16 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 hu)]
  have hpos : 0 < 1 - x ^ 2 := by linarith
  have hg := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv, show 1 - x ^ 2 = (1 + x) * (1 - x) by ring,
    Real.log_mul (by linarith : 1 + x ≠ 0) (by linarith : 1 - x ≠ 0)] at hg
  have hb : (1 - x ^ 2)⁻¹ - 1 ≤ (16 / 15) * x ^ 2 := by
    rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hsq)]
  rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring] at hb
  linarith

theorem lhLogBound (x : ℝ) (hx : |x| ≤ 1 / 4) :
    -Real.log (1 + x) ≤ -x + (2 / 3) * x ^ 2 := by
  let f := fun t : ℝ => Real.log (1 + t * x) - t * x + (2 / 3) * (t * x) ^ 2
  let g := fun t : ℝ => t * x ^ 2 * (1 + 4 * (t * x)) / (3 * (1 + t * x))
  have htx (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : -(1 / 4) ≤ t * x := by
    linarith only [ht.2, mul_le_mul_of_nonneg_left (abs_le.mp hx).1 ht.1]
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt f (g t) t := by
    have hp : 0 < 1 + t * x := by linarith [htx t ht]
    have ht' := (hasDerivAt_id' t).mul_const x
    convert ((((ht'.const_add 1).log hp.ne').sub ht').add
      ((ht'.fun_pow 2).const_mul (2 / 3))) using 1
    dsimp [g]
    norm_num
    field_simp
    ring
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
  have ht' := htx t (Set.Ioo_subset_Icc_self ht)
  have hg : 0 ≤ g t := div_nonneg
    (mul_nonneg (mul_nonneg ht.1.le (sq_nonneg x)) (by linarith)) (by linarith)
  rw [he] at hg
  simp [f] at hg
  linarith

noncomputable def lhP {d : ℕ} (p : Fin d → ℝ) (z : Fin d → Bool) : ℝ :=
  ∏ i, if z i then p i else 1 - p i

noncomputable def lhB (b : Bool) : ℝ := if b then 1 else 0

noncomputable def lhSign (b : Bool) : ℝ := 1 - 2 * lhB b

noncomputable def lhX {d : ℕ} (S : Finset (Fin d)) (e : ℝ) (z : Fin d → Bool) : ℝ :=
  2 * e / S.card * ∑ i ∈ S, lhSign (z i)

theorem lhPnn {d : ℕ} (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (z : Fin d → Bool) : 0 ≤ lhP p z := by
  exact Finset.prod_nonneg fun i _ => by
    split
    · exact (hp i).1
    · exact sub_nonneg.mpr (hp i).2

theorem lhPWeighted {d : ℕ} (p : Fin d → ℝ) (f : Fin d → Bool → ℝ) :
    ∑ z, lhP p z * (∏ i, f i (z i)) =
      ∏ i, (p i * f i true + (1 - p i) * f i false) := by
  have h := Fintype.prod_sum (κ := fun _ : Fin d => Bool)
    (fun i b => (if b then p i else 1 - p i) * f i b)
  simpa only [lhP, Fintype.sum_bool, Finset.prod_mul_distrib, ite_true,
    Bool.false_eq_true, ite_false] using h.symm

theorem lhPMass {d : ℕ} (p : Fin d → ℝ) : ∑ z, lhP p z = 1 := by
  simpa using lhPWeighted p (fun _ _ => 1)

theorem lhPBit {d : ℕ} (p : Fin d → ℝ) (i : Fin d) :
    ∑ z, lhP p z * lhB (z i) = p i := by
  have h := lhPWeighted p (fun j b => if j = i then lhB b else 1)
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h, Finset.prod_eq_single i]
  · simp [lhB]
  · intro j _ hj
    simp [hj]
  · simp

theorem lhPCross {d : ℕ} (p : Fin d → ℝ) (i j : Fin d) (hi : p i = 1 / 2) :
    ∑ z, lhP p z * (lhSign (z i) * lhSign (z j)) = if j = i then 1 else 0 := by
  by_cases hji : j = i
  · subst j
    have hsq (b : Bool) : lhSign b * lhSign b = 1 := by
      cases b <;> norm_num [lhSign, lhB]
    simp [hsq, lhPMass]
  · have h := lhPWeighted p (fun k b =>
      (if k = i then lhSign b else 1) * (if k = j then lhSign b else 1))
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
    rw [h, ite_eq_right hji]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    norm_num [Ne.symm hji, hi, lhSign, lhB]

theorem lhXBound {d : ℕ} (S : Finset (Fin d)) (e : ℝ) (he : 0 < e)
    (he' : e ≤ 1 / 8) (z : Fin d → Bool) : |lhX S e z| ≤ 1 / 4 := by
  have hsign (b : Bool) : |lhSign b| = 1 := by cases b <;> norm_num [lhSign, lhB]
  have hs : |∑ i ∈ S, lhSign (z i)| ≤ (S.card : ℝ) := by
    simpa [hsign] using Finset.abs_sum_le_sum_abs (fun i => lhSign (z i)) S
  have hn : 0 ≤ 2 * e / (S.card : ℝ) := by positivity
  rw [lhX, abs_mul, abs_of_nonneg hn]
  refine (mul_le_mul_of_nonneg_left hs hn).trans ?_
  rcases eq_or_ne (S.card : ℝ) 0 with h | h
  · norm_num [h]
  · rw [div_mul_cancel₀ _ h]
    linarith

theorem lhXMean {d : ℕ} (p : Fin d → ℝ) (S : Finset (Fin d)) (e : ℝ)
    (hf : ∀ i ∈ S, p i = 1 / 2) : ∑ z, lhP p z * lhX S e z = 0 := by
  have hsign (i : Fin d) (hi : i ∈ S) : ∑ z, lhP p z * lhSign (z i) = 0 := by
    simp only [lhSign, mul_sub, mul_one, mul_left_comm (lhP p _) 2,
      Finset.sum_sub_distrib, ← Finset.mul_sum, lhPBit, lhPMass, hf i hi]
    norm_num
  unfold lhX
  simp only [mul_left_comm (lhP p _) (2 * e / S.card), ← Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i hi => by rw [← Finset.mul_sum, hsign i hi, mul_zero]

theorem lhXSecond {d : ℕ} (p : Fin d → ℝ) (S : Finset (Fin d)) (e : ℝ)
    (hf : ∀ i ∈ S, p i = 1 / 2) (hs : S.Nonempty) :
    ∑ z, lhP p z * (lhX S e z) ^ 2 = 4 * e ^ 2 / S.card := by
  have hsum : ∑ z, lhP p z * (∑ i ∈ S, lhSign (z i)) ^ 2 = (S.card : ℝ) := by
    simp only [sq, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _i ∈ S, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_comm]
        simp [lhPCross p i _ (hf i hi), hi]
      _ = _ := by simp
  simp only [lhX, mul_pow, mul_left_comm (lhP p _) ((2 * e / S.card) ^ 2),
    ← Finset.mul_sum, hsum]
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hs
  field_simp
  ring

theorem lhCost {d : ℕ} (p : Fin d → ℝ) (S : Finset (Fin d)) (e : ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hf : ∀ i ∈ S, p i = 1 / 2)
    (he : 0 < e) (he' : e ≤ 1 / 8) (hs : S.Nonempty) :
    ∑ z, lhP p z * (-Real.log (1 + lhX S e z)) ≤ (8 / 3) * e ^ 2 / S.card := by
  calc
    _ ≤ ∑ z, (-(lhP p z * lhX S e z) + (2 / 3) * (lhP p z * (lhX S e z) ^ 2)) := by
      refine Finset.sum_le_sum fun z _ => ?_
      convert mul_le_mul_of_nonneg_left
        (lhLogBound _ (lhXBound S e he he' z)) (lhPnn p hp z) using 1
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
        lhXMean p S e hf, lhXSecond p S e hf hs]
      ring

theorem lhTilt {d : ℕ} (p : Fin d → ℝ) (j : Fin d) (e : ℝ) (hp : p j = 1 / 2)
    (z : Fin d → Bool) :
    lhP (Function.update p j (1 / 2 - e)) z = lhP p z * (1 + 2 * e * lhSign (z j)) := by
  let f (i : Fin d) := if i = j then 1 + 2 * e * lhSign (z i) else 1
  have hf : (∏ i, f i) = 1 + 2 * e * lhSign (z j) := by
    simp [f, Finset.prod_ite_eq']
  rw [← hf, lhP, lhP, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · subst i
    cases hz : z j <;> simp [f, hp, hz, lhSign, lhB] <;> ring
  · simp [f, hij]

noncomputable def lhWeight {d : ℕ} (p u : Fin d → ℝ) (g : ℝ → ℝ)
    (z : Fin d → Bool) : ℝ :=
  lhP p z * g (∑ i, u i * lhB (z i))

theorem lhFlipSum {d : ℕ} (p u : Fin d → ℝ) (g : ℝ → ℝ) (j : Fin d)
    (hp : p j = 1 / 2) (hu : u j = 0) :
    ∑ z, lhWeight p u g z * lhSign (z j) = 0 := by
  let F (z : Fin d → Bool) (i : Fin d) := if i = j then !(z i) else z i
  have hf : Function.Involutive F := by
    intro z
    funext i
    by_cases hi : i = j <;> simp [F, hi]
  have hw (z : Fin d → Bool) : lhWeight p u g (F z) = lhWeight p u g z := by
    have hP : lhP p (F z) = lhP p z := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = j
      · subst i
        cases hz : z j <;> norm_num [hp, F, hz]
      · simp [F, hi]
    have hsum : ∑ i, u i * lhB (F z i) = ∑ i, u i * lhB (z i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = j <;> simp [F, hi, hu]
    rw [lhWeight, lhWeight, hP, hsum]
  have h : (∑ z, lhWeight p u g z * lhSign (z j)) =
      ∑ z, -(lhWeight p u g z * lhSign (z j)) := by
    refine Fintype.sum_equiv (hf.toPerm F) _ _ fun z => ?_
    change _ = -(lhWeight p u g (F z) * lhSign (F z j))
    rw [hw]
    cases hz : z j <;> simp [F, hz, lhSign, lhB] <;> ring
  rw [Finset.sum_neg_distrib] at h
  linarith

theorem lhSwapSum {d : ℕ} (p u : Fin d → ℝ) (g : ℝ → ℝ) (i j : Fin d)
    (hp : p i = p j) (hu : u i = u j) :
    ∑ z, lhWeight p u g z * lhSign (z i) =
      ∑ z, lhWeight p u g z * lhSign (z j) := by
  let σ := Equiv.swap i j
  let F (z : Fin d → Bool) := fun k => z (σ k)
  have hf : Function.Involutive F := by
    intro z
    funext k
    simp [F, σ]
  have hinv (v : Fin d → ℝ) (hv : v i = v j) (k : Fin d) : v (σ k) = v k := by
    by_cases hki : k = i
    · simp [σ, hki, hv]
    by_cases hkj : k = j
    · simp [σ, hkj, hv]
    rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  refine Fintype.sum_equiv (hf.toPerm F) _ _ fun z => ?_
  change _ = lhWeight p u g (F z) * lhSign (F z j)
  have hP : lhP p z = lhP p (F z) := by
    refine Fintype.prod_equiv σ _ _ fun k => ?_
    rw [hinv p hp k]
    simp [F, σ]
  have hsum : ∑ k, u k * lhB (z k) = ∑ k, u k * lhB (F z k) := by
    refine Fintype.sum_equiv σ _ _ fun k => ?_
    rw [hinv u hu k]
    simp [F, σ]
  rw [lhWeight, lhWeight, hP, hsum, show F z j = z i by simp [F, σ]]

theorem lhMarginal {d : ℕ} (p : Fin d → ℝ) (j : Fin d) (e : ℝ) (S : Finset (Fin d))
    (hp : p j = 1/2) (hs : ∀ i ∈ S, p i = 1/2) (u : Fin d → ℝ)
    (hu : u j = 0 ∨ (j ∈ S ∧ ∀ i ∈ S, u i = u j)) (g : ℝ → ℝ) :
    (∑ z, lhP (Function.update p j (1/2-e)) z * g (∑ i, u i * lhB (z i))) =
      ∑ z, lhP p z * (if u j = 0 then 1 else 1 + lhX S e z) *
        g (∑ i, u i * lhB (z i)) := by
  let w := lhWeight p u g
  let D (z : Fin d → Bool) := if u j = 0 then (0 : ℝ) else lhX S e z
  have hmean : ∑ z, w z * D z = 2 * e * ∑ z, w z * lhSign (z j) := by
    by_cases hj : u j = 0
    · simp [D, hj, w, lhFlipSum p u g j hp hj]
    obtain ⟨hjS, hU⟩ := hu.resolve_left hj
    have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨j, hjS⟩).ne'
    calc
      _ = (2 * e / S.card) * ∑ z, ∑ i ∈ S, w z * lhSign (z i) := by
        simp only [D, hj, ite_false, lhX, ← Finset.mul_sum, mul_left_comm (w _)
          (2 * e / (S.card : ℝ))]
      _ = (2 * e / S.card) * ∑ _i ∈ S, ∑ z, w z * lhSign (z j) := by
        rw [Finset.sum_comm]
        exact congrArg _ (Finset.sum_congr rfl fun i hi =>
          lhSwapSum p u g i j ((hs i hi).trans hp.symm) (hU i hi))
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hc]
  calc
    _ = ∑ z, (w z + 2 * e * (w z * lhSign (z j))) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [lhTilt p j e hp]
      dsimp [w, lhWeight]
      ring
    _ = ∑ z, (w z + w z * D z) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hmean]
    _ = _ := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hj : u j = 0 <;> simp [D, w, lhWeight, hj]
      ring

theorem lhSnocEq {n : ℕ} {α : Type} (t : Fin (n+1))
    (x y : Fin n → α) (a b : α)
    (h : ∀ i : Fin n, i.castSucc < t → x i = y i) :
    ∀ i < t, (Fin.snoc x a : Fin (n+1) → α) i = (Fin.snoc y b : Fin (n+1) → α) i := by
  intro i hi
  cases i using Fin.lastCases with
  | last => exact False.elim ((not_lt_of_ge (Fin.le_last t)) hi)
  | cast j => simpa only [Fin.snoc_castSucc] using h j hi

theorem lhSplit {n : ℕ} {α : Type} [Fintype α]
    (k : Fin (n+1) → (Fin (n+1) → α) → α → ℝ)
    (hk : ∀ t x y, (∀ i < t, x i = y i) → k t x = k t y)
    (b : α) (f : (Fin (n+1) → α) → ℝ) :
    (∑ x, (∏ i, k i x (x i)) * f x) =
      ∑ y : Fin n → α, (∏ i : Fin n, k i.castSucc (Fin.snoc y b) (y i)) *
        ∑ a, k (Fin.last n) (Fin.snoc y b) a * f (Fin.snoc y a) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => α)),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h (i : Fin (n+1)) : k i (Fin.snoc y a) = k i (Fin.snoc y b) :=
    hk i _ _ (lhSnocEq i y y a b (fun _ _ => rfl))
  simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    h, mul_assoc]

theorem lhDrop {n : ℕ} {α : Type} [Fintype α]
    (k : Fin (n+1) → (Fin (n+1) → α) → α → ℝ)
    (hk : ∀ t x y, (∀ i < t, x i = y i) → k t x = k t y)
    (hn : ∀ t x, ∑ a, k t x a = 1)
    (b : α) (f : (Fin (n+1) → α) → ℝ)
    (hf : ∀ (y : Fin n → α) (a : α), f (Fin.snoc y a) = f (Fin.snoc y b)) :
    (∑ x, (∏ i, k i x (x i)) * f x) =
      ∑ y : Fin n → α, (∏ i : Fin n, k i.castSucc (Fin.snoc y b) (y i)) * f (Fin.snoc y b) := by
  rw [lhSplit k hk b f]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [hf y]
  rw [← Finset.sum_mul, hn, one_mul]

theorem lhMass {n : ℕ} {α : Type} [Fintype α] [Nonempty α]
    (k : Fin n → (Fin n → α) → α → ℝ)
    (hk : ∀ t x y, (∀ i < t, x i = y i) → k t x = k t y)
    (hn : ∀ t x, ∑ a, k t x a = 1) :
    (∑ x : Fin n → α, ∏ t, k t x (x t)) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨b⟩ := ‹Nonempty α›
    have h := lhDrop k hk hn b (fun _ => 1) (fun _ _ => rfl)
    simp only [mul_one] at h
    rw [h]
    apply ih (fun i y => k i.castSucc (Fin.snoc y b))
    · intro t x y hxy
      exact hk _ _ _ (lhSnocEq _ x y b b (fun i hi => hxy i (Fin.castSucc_lt_castSucc_iff.mp hi)))
    · exact fun t y => hn _ _

theorem lhStep {n : ℕ} {α : Type} [Fintype α] [Nonempty α]
    (k : Fin n → (Fin n → α) → α → ℝ)
    (hk : ∀ t x y, (∀ i < t, x i = y i) → k t x = k t y)
    (hn : ∀ t x, ∑ a, k t x a = 1)
    (t : Fin n) (g : (Fin n → α) → α → ℝ)
    (hg : ∀ x y, (∀ i < t, x i = y i) → g x = g y) :
    (∑ x, (∏ i, k i x (x i)) * g x (x t)) =
      ∑ x, (∏ i, k i x (x i)) * ∑ a, k t x a * g x a := by
  induction n with
  | zero => exact Fin.elim0 t
  | succ n ih =>
    obtain ⟨b⟩ := ‹Nonempty α›
    have hkg (y : Fin n → α) (a : α) :
        (∑ z, k t (Fin.snoc y a) z * g (Fin.snoc y a) z) =
          ∑ z, k t (Fin.snoc y b) z * g (Fin.snoc y b) z := by
      have he := lhSnocEq t y y a b (fun _ _ => rfl)
      rw [hk t _ _ he, hg _ _ he]
    rw [lhDrop k hk hn b (fun x => ∑ a, k t x a * g x a) hkg]
    cases t using Fin.lastCases with
    | last =>
      rw [lhSplit k hk b (fun x => g x (x (Fin.last n)))]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.snoc_last, hg _ _ (lhSnocEq _ y y a b (fun _ _ => rfl))]
    | cast j =>
      have hf (y : Fin n → α) (a : α) :
          g (Fin.snoc y a) ((Fin.snoc y a : Fin (n+1) → α) j.castSucc) =
          g (Fin.snoc y b) ((Fin.snoc y b : Fin (n+1) → α) j.castSucc) := by
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc,
          hg _ _ (lhSnocEq _ y y a b (fun _ _ => rfl))]
      rw [lhDrop k hk hn b (fun x => g x (x j.castSucc)) hf]
      simp only [Fin.snoc_castSucc]
      refine ih (fun i y => k i.castSucc (Fin.snoc y b)) ?_ (fun _ _ => hn _ _)
        j (fun y => g (Fin.snoc y b)) ?_
      · intro i x y hxy
        exact hk _ _ _ (lhSnocEq _ x y b b (fun l hl => hxy l (Fin.castSucc_lt_castSucc_iff.mp hl)))
      · intro x y hxy
        exact hg _ _ (lhSnocEq _ x y b b (fun l hl => hxy l (Fin.castSucc_lt_castSucc_iff.mp hl)))

theorem lhRowSplit {n : ℕ} {α β : Type} [Fintype α] (P : Fin (n+1) → α → ℝ)
    (v : Fin (n+1) → α → β) (g : (Fin (n+1) → β) → ℝ) :
    (∑ x : Fin (n+1) → α, (∏ i, P i (x i)) * g (fun i => v i (x i))) =
      ∑ y : Fin n → α, (∏ i : Fin n, P i.castSucc (y i)) *
        ∑ a, P (Fin.last n) a *
          g (Fin.snoc (fun i : Fin n => v i.castSucc (y i)) (v (Fin.last n) a)) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => α)),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hv : (fun i => v i ((Fin.snoc y a : Fin (n+1) → α) i)) =
      Fin.snoc (fun i : Fin n => v i.castSucc (y i)) (v (Fin.last n) a) := by
    funext i
    cases i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
  simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, hv, mul_assoc]

theorem lhRows {n : ℕ} {α β : Type} [Fintype α] (P Q : Fin n → α → ℝ)
    (v : Fin n → α → β)
    (h : ∀ i (g : β → ℝ), (∑ a, P i a * g (v i a)) = ∑ a, Q i a * g (v i a))
    (g : (Fin n → β) → ℝ) :
    (∑ x : Fin n → α, (∏ i, P i (x i)) * g (fun i => v i (x i))) =
      ∑ x : Fin n → α, (∏ i, Q i (x i)) * g (fun i => v i (x i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lhRowSplit, lhRowSplit]
    have hh (z : Fin n → β) := h (Fin.last n) (fun b => g (Fin.snoc z b))
    simp_rw [hh]
    exact ih (fun i => P i.castSucc) (fun i => Q i.castSucc)
      (fun i => v i.castSucc) (fun i => h i.castSucc)
      (fun z => ∑ a, Q (Fin.last n) a * g (Fin.snoc z (v (Fin.last n) a)))

noncomputable def lhAdv {d n : ℕ} (p : Fin d → ℝ) (z : Fin n → Fin d → Bool) : ℝ :=
  ∏ t, lhP p (z t)

noncomputable def lhPath {d n : ℕ} {A : Finset (Fin d → ℝ)} (s : BanditStrategy A n)
    (p : Fin d → ℝ) (x : (Fin n → A) × (Fin n → Fin d → Bool)) : ℝ :=
  banditJointProb s (lhAdv p) x.1 x.2

noncomputable def lhObs {d n : ℕ} {A : Finset (Fin d → ℝ)} (j : Fin d) (e : ℝ)
    (S : Finset (Fin d)) (x : (Fin n → A) × (Fin n → Fin d → Bool)) : ℝ :=
  ∏ t, if (x.1 t).val j = 0 then 1 else 1 + lhX S e (x.2 t)

structure LhDesign (d r f k : ℕ) (A : Finset (Fin d → ℝ)) where
  sel : A → Fin r → Fin k
  opt : (Fin r → Fin k) → A
  cell : Fin r → Fin k → Fin d
  mask : Fin r → Fin k → Finset (Fin d)
  fill : ∀ u, sel (opt u) = u
  one : ∀ a : A, ∀ i j, a.val (cell i j) = if sel a i = j then 1 else 0
  inj : ∀ i j i' j', cell i j = cell i' j' → i = i' ∧ j = j'
  size : ∀ i j, (mask i j).card = f + 1
  self : ∀ i j, cell i j ∈ mask i j
  clean : ∀ i j i' j', cell i' j' ∈ mask i j → i = i'
  full : ∀ a : A, ∀ i j, sel a i = j → ∀ l ∈ mask i j, a.val l = 1

noncomputable def lhEnv {d r f k : ℕ} {A : Finset (Fin d → ℝ)}
    (D : LhDesign d r f k A) (e : ℝ) (u : Fin r → Fin k) (T : Finset (Fin r)) (j : Fin d) : ℝ :=
  if j ∈ T.image (fun i => D.cell i (u i)) then 1/2 - e else 1/2


theorem lhDesign {d r f k : ℕ} (hk : 2 ≤ k) (hd : r * k + f ≤ d) :
    ∃ A : Finset (Fin d → ℝ), IsCombinatorialSet (r+f) A ∧ Nonempty (LhDesign d r f k A) := by
  classical
  obtain ⟨e⟩ : Nonempty (((Fin r × Fin k) ⊕ Fin f) ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hd)
  let cell := fun (i : Fin r) (j : Fin k) => e (.inl (i,j))
  let extra := fun l : Fin f => e (.inr l)
  let fixed := Finset.univ.image extra
  have ce (i i' : Fin r) (j j' : Fin k) : cell i j = cell i' j' ↔ i = i' ∧ j = j' := by
    simp [cell, e.injective.eq_iff]
  have cf (i : Fin r) (j : Fin k) : cell i j ∉ fixed := by
    simp [fixed, extra, cell, e.injective.eq_iff]
  have nf : fixed.card = f := by
    have hinj : Function.Injective extra := fun _ _ h => Sum.inr.inj (e.injective h)
    simp [fixed, Finset.card_image_of_injective _ hinj]
  let chosen := fun u : Fin r → Fin k => Finset.univ.image (fun i => cell i (u i))
  let support := fun u : Fin r → Fin k => chosen u ∪ fixed
  let value := fun (u : Fin r → Fin k) (l : Fin d) => if l ∈ support u then (1 : ℝ) else 0
  have ns (u : Fin r → Fin k) : (support u).card = r + f := by
    have hinj : Function.Injective (fun i => cell i (u i)) :=
      fun i i' h => ((ce i i' _ _).mp h).1
    have hdis : Disjoint (chosen u) fixed := by
      apply Finset.disjoint_left.mpr
      intro l hl
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
      exact cf _ _
    rw [show support u = chosen u ∪ fixed from rfl, Finset.card_union_of_disjoint hdis, nf]
    simp [chosen, Finset.card_image_of_injective _ hinj]
  have atCell (u : Fin r → Fin k) (i : Fin r) (j : Fin k) :
      value u (cell i j) = if u i = j then 1 else 0 := by
    simp [value, support, chosen, cf, ce]
  have vi : Function.Injective value := by
    intro u v h
    funext i
    have he := congrFun h (cell i (v i))
    simpa [atCell] using he
  let A := Finset.univ.image value
  let opt := fun u : Fin r → Fin k => (⟨value u, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : A)
  have pre (a : A) : ∃ u, value u = a.val := by
    obtain ⟨u, _, h⟩ := Finset.mem_image.mp a.property
    exact ⟨u, h⟩
  choose sel hs using pre
  refine ⟨A, ⟨?_, ?_⟩, ⟨⟨sel, opt, cell, fun i j => insert (cell i j) fixed,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · exact ⟨_, (opt (fun _ => ⟨0, by omega⟩)).property⟩
  · intro a ha
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
    constructor
    · intro i
      simp only [value]
      split <;> simp
    · simp [value, ns]
  · intro u
    exact vi (hs (opt u))
  · intro a i j
    rw [← hs a, atCell]
  · intro i j i' j'
    exact (ce i i' j j').mp
  · intro i j
    rw [Finset.card_insert_of_notMem (cf i j), nf]
  · intro i j
    exact Finset.mem_insert_self _ _
  · intro i j i' j' h
    rcases Finset.mem_insert.mp h with h | h
    · exact ((ce i' i j' j).mp h).1.symm
    · exact (cf i' j' h).elim
  · intro a i j hij l hl
    rw [← hs a]
    rcases Finset.mem_insert.mp hl with rfl | h
    · simp [atCell, hij]
    · exact ite_eq_left (Finset.mem_union_right _ h)

theorem lhEnvFair {d r f k : ℕ} {A : Finset (Fin d → ℝ)}
    (D : LhDesign d r f k A) (e : ℝ) (u : Fin r → Fin k) (i : Fin r) (j : Fin k) :
    ∀ m ∈ D.mask i j, lhEnv D e u (univ.erase i) m = 1/2 := by
  intro m hm
  apply ite_eq_right
  intro h
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp h
  exact (Finset.mem_erase.mp hl).1 (D.clean i j l (u l) hm).symm

theorem lhEnvUpdate {d r f k : ℕ} {A : Finset (Fin d → ℝ)}
    (D : LhDesign d r f k A) (e : ℝ) (u : Fin r → Fin k) (i : Fin r) (j : Fin k) :
    Function.update (lhEnv D e u (univ.erase i)) (D.cell i j) (1/2-e) =
    lhEnv D e (Function.update u i j) univ := by
  have he : univ.image (fun l => D.cell l (Function.update u i j l)) =
      insert (D.cell i j) ((univ.erase i).image (fun l => D.cell l (u l))) := by
    calc
      _ = (insert i (univ.erase i)).image (fun l => D.cell l (Function.update u i j l)) := by
        rw [Finset.insert_erase (Finset.mem_univ i)]
      _ = _ := by
        rw [Finset.image_insert, Function.update_self]
        congr 1
        exact Finset.image_congr fun l hl => by simp [(Finset.mem_erase.mp hl).1]
  funext m
  by_cases hm : m = D.cell i j
  · subst m
    simp [lhEnv, he]
  · simp [lhEnv, he, hm]

theorem lhEnvLoss {d r f k : ℕ} {A : Finset (Fin d → ℝ)}
    (D : LhDesign d r f k A) (hA : IsCombinatorialSet (r+f) A) (e : ℝ)
    (u : Fin r → Fin k) (a : A) :
    (∑ z, lhP (lhEnv D e u univ) z * dot a.val (boolVec z)) =
      ((r:ℝ)+f)/2 - e * ∑ i, (if D.sel a i = u i then (1:ℝ) else 0) := by
  let p := lhEnv D e u univ
  let coord := fun i => D.cell i (u i)
  have hi : Function.Injective coord := fun i j h => (D.inj i (u i) j (u j) h).1
  have hc : (∑ l, if l ∈ univ.image coord then a.val l else 0) =
      ∑ i, (if D.sel a i = u i then (1:ℝ) else 0) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_image hi.injOn]
    simp only [coord, D.one]
  calc
    _ = ∑ l, a.val l * p l := by
      simp only [dot, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      change (∑ z, lhP p z * (a.val l * lhB (z l))) = _
      simp only [mul_left_comm (lhP p _) (a.val l), ← Finset.mul_sum, lhPBit]
    _ = ∑ l, (a.val l / 2 - e * (if l ∈ univ.image coord then a.val l else 0)) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      change a.val l * (if l ∈ univ.image coord then 1/2 - e else 1/2) = _
      split <;> ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, hc,
        (hA.2 a.val a.property).2, Nat.cast_add]

theorem lhUniformSum {r k : ℕ} (i : Fin r) (F : (Fin r → Fin k) → ℝ) :
    (∑ u, ∑ j, F (Function.update u i j)) = (k:ℝ) * ∑ u, F u := by
  let swap := fun x : (Fin r → Fin k) × Fin k => (Function.update x.1 i x.2, x.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨u, j⟩
    simp [swap]
  let E : ((Fin r → Fin k) × Fin k) ≃ ((Fin r → Fin k) × Fin k) :=
    ⟨swap, swap, inv, inv⟩
  have he (u : Fin r → Fin k) (j : Fin k) : (E (u,j)).1 = Function.update u i j := rfl
  simpa [Fintype.sum_prod_type, he, ← Finset.mul_sum] using E.sum_comp (fun x => F x.1)

theorem lhPathNN {d n : ℕ} {A : Finset (Fin d → ℝ)} (s : BanditStrategy A n)
    (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (x) : 0 ≤ lhPath s p x := by
  unfold lhPath banditJointProb lhAdv
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => lhPnn p hp _)
    (Finset.prod_nonneg fun _ _ => s.prob_nonneg _ _ _)

noncomputable def lhPathHist {d n : ℕ} {A : Finset (Fin d → ℝ)} (t : Fin n)
    (x : Fin n → A × (Fin d → Bool)) (i : Fin t.val) : A × ℝ :=
  let j : Fin n := ⟨i.val, lt_trans i.isLt t.isLt⟩
  ((x j).1, dot (x j).1.val (boolVec (x j).2))

noncomputable def lhPathK {d n : ℕ} {A : Finset (Fin d → ℝ)} (s : BanditStrategy A n)
    (p : Fin d → ℝ) (t : Fin n) (x : Fin n → A × (Fin d → Bool))
    (q : A × (Fin d → Bool)) : ℝ :=
  lhP p q.2 * s.prob t (lhPathHist t x) q.1

theorem lhPathPast {d n : ℕ} {A : Finset (Fin d → ℝ)} (s : BanditStrategy A n)
    (p : Fin d → ℝ) (t : Fin n) (x y : Fin n → A × (Fin d → Bool))
    (h : ∀ i < t, x i = y i) : lhPathK s p t x = lhPathK s p t y := by
  have he : lhPathHist t x = lhPathHist t y := by
    funext i
    unfold lhPathHist
    dsimp only
    rw [h ⟨i.val, lt_trans i.isLt t.isLt⟩ i.isLt]
  funext q
  rw [lhPathK, lhPathK, he]

theorem lhPathNorm {d n : ℕ} {A : Finset (Fin d → ℝ)} (s : BanditStrategy A n)
    (p : Fin d → ℝ) (t : Fin n) (x : Fin n → A × (Fin d → Bool)) :
    ∑ q, lhPathK s p t x q = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [lhPathK, ← Finset.sum_mul, lhPMass, one_mul, s.prob_sum_one]

theorem lhPathFact {d n : ℕ} {A : Finset (Fin d → ℝ)} (s : BanditStrategy A n)
    (p : Fin d → ℝ) (x : Fin n → A × (Fin d → Bool)) :
    lhPath s p (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => A) (fun _ => Fin d → Bool) x) =
      ∏ i, lhPathK s p i x (x i) := by
  simp only [lhPathK, Finset.prod_mul_distrib]
  rfl

theorem lhPathMass {d n : ℕ} {A : Finset (Fin d → ℝ)} (s : BanditStrategy A n)
    (hA : A.Nonempty) (p : Fin d → ℝ) : ∑ x, lhPath s p x = 1 := by
  let _ : Nonempty A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => A) (fun _ => Fin d → Bool))]
  simp only [lhPathFact]
  exact lhMass (lhPathK s p) (lhPathPast s p) (lhPathNorm s p)

theorem lhPathStep {d n : ℕ} {A : Finset (Fin d → ℝ)} (s : BanditStrategy A n)
    (hA : A.Nonempty) (p : Fin d → ℝ) (t : Fin n) (g : A → (Fin d → Bool) → ℝ) :
    (∑ x, lhPath s p x * g (x.1 t) (x.2 t)) =
      ∑ x, lhPath s p x * ∑ z, lhP p z * g (x.1 t) z := by
  let _ : Nonempty A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => A) (fun _ => Fin d → Bool)
  rw [← Equiv.sum_comp e, ← Equiv.sum_comp e]
  simp only [e, lhPathFact]
  have h₁ := lhStep (lhPathK s p) (lhPathPast s p) (lhPathNorm s p) t
    (fun _ q => g q.1 q.2) (fun _ _ _ => rfl)
  have h₂ := lhStep (lhPathK s p) (lhPathPast s p) (lhPathNorm s p) t
    (fun _ q => ∑ z, lhP p z * g q.1 z) (fun _ _ _ => rfl)
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [lhPathK]
  rw [← Finset.sum_mul, ← Finset.sum_mul, lhPMass, one_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem lhAdvMass {d n : ℕ} (p : Fin d → ℝ) : (∑ z : Fin n → Fin d → Bool, lhAdv p z) = 1 := by
  exact lhMass (n := n) (fun _ _ => lhP p) (fun _ _ _ _ => rfl) (fun _ _ => lhPMass p)

theorem lhAdvStep {d n : ℕ} (p : Fin d → ℝ) (t : Fin n) (g : (Fin d → Bool) → ℝ) :
    (∑ z, lhAdv p z * g (z t)) = ∑ b, lhP p b * g b := by
  refine (lhStep (fun _ _ => lhP p) (fun _ _ _ _ => rfl) (fun _ _ => lhPMass p)
    t (fun _ => g) (fun _ _ _ => rfl)).trans ?_
  rw [← Finset.sum_mul]
  exact congrArg (fun x => x * ∑ b, lhP p b * g b) (lhAdvMass (n := n) p) |>.trans (one_mul _)

theorem lhChange {d n : ℕ} {A : Finset (Fin d → ℝ)} (s : BanditStrategy A n)
    (p : Fin d → ℝ) (j : Fin d) (e : ℝ) (S : Finset (Fin d)) (hp : p j = 1/2)
    (hs : ∀ i ∈ S, p i = 1/2) (hu : ∀ u : A, u.val j = 0 ∨ (j ∈ S ∧ ∀ i ∈ S, u.val i = u.val j))
    (g : (Fin n → A) → ℝ) :
    (∑ x, lhPath s (Function.update p j (1/2-e)) x * g x.1) =
      ∑ x, lhPath s p x * lhObs j e S x * g x.1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  refine congrArg (fun r => r * g a) ?_
  let f (w : Fin n → ℝ) := ∏ t : Fin n, s.prob t
    (fun k : Fin t.val =>
      let i : Fin n := ⟨k.val, lt_trans k.isLt t.isLt⟩
      (a i, w i)) (a t)
  have h := lhRows (fun _ : Fin n => lhP (Function.update p j (1/2-e)))
    (fun t z => lhP p z * (if (a t).val j = 0 then 1 else 1 + lhX S e z))
    (fun t z => dot (a t).val (boolVec z))
    (fun t q => lhMarginal p j e S hp hs (a t).val (hu (a t)) q) f
  refine h.trans (Finset.sum_congr rfl fun z _ => ?_)
  rw [Finset.prod_mul_distrib, mul_right_comm]
  rfl

theorem lhGroups {m d : ℕ} (hm : 1 ≤ m) (hd : 2*m ≤ d) :
    ∃ r f k : ℕ, 1 ≤ r ∧ 2 ≤ k ∧ r + f = m ∧ r * k + f ≤ d ∧
      d ≤ (k + 2) * (f + 1) ∧
      (2 * m ≤ 5 * r ∧ 3 ≤ k ∨ m = 1 ∨ m = 3 ∧ 4 ≤ k) := by
  by_cases h : m = 1
  · subst m
    exact ⟨1,0,d,le_rfl,hd,by omega,by simp,by simp, Or.inr (Or.inl rfl)⟩
  let r := m / 2
  let f := m - r
  let k := (d - f) / r
  have hr : 1 ≤ r := by unfold r; omega
  have hfr : r ≤ f := by unfold f r; omega
  have hm' : r + f = m := by unfold f r; omega
  have hft : f ≤ r+1 := by unfold f r; omega
  have hk : 3 ≤ k := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  refine ⟨r,f,k,hr,by omega,hm',?_,?_,?_⟩
  · have := Nat.mul_div_le (d - f) r
    unfold k
    omega
  · have a : d-f < (k+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self k)
    have b := Nat.mul_le_mul_left (k+2) (show r ≤ f+1 by omega)
    rw [Nat.add_mul] at a b
    omega
  · by_cases hs : m = 3
    · exact Or.inr (Or.inr ⟨hs, (Nat.le_div_iff_mul_le hr).mpr (by unfold f r; omega)⟩)
    · exact Or.inl ⟨by unfold r; omega,hk⟩

theorem lhScale {m d n r f k : ℕ} (hm : 1 ≤ m) (hd : 2*m ≤ d) (hn : d ≤ n)
    (hr : 1 ≤ r) (hk : 2 ≤ k) (hdf : d ≤ (k + 2) * (f + 1))
    (hw : 2 * m ≤ 5 * r ∧ 3 ≤ k ∨ m = 1 ∨ m = 3 ∧ 4 ≤ k)
    (e : ℝ) (he : e = Real.sqrt ((d:ℝ) / n) / 8) :
    0 < e ∧ e ≤ 1/8 ∧
    (0.02:ℝ) * m * Real.sqrt ((d:ℝ) * n) ≤
      e * n * r * (1 - (1 / (k:ℝ) + 1/8 + 2 * (8/3 * e^2 / ((f:ℝ)+1)) * n / k)) := by
  have dp : 0 < d := by omega
  have np : 0 < n := by omega
  have hp : (0:ℝ) < n := by positivity
  have kp : (0:ℝ) < k := by positivity
  have ep : 0 < e := by rw [he]; positivity
  have el : e ≤ 1/8 := by
    rw [he]
    gcongr
    exact Real.sqrt_le_one.mpr ((div_le_one hp).mpr (by exact_mod_cast hn))
  have es : e ^ 2 * n = (d:ℝ) / 64 := by
    rw [he,div_pow, Real.sq_sqrt (by positivity : 0 ≤ (d:ℝ) / n)]
    field_simp
    ring
  have eg : Real.sqrt ((d:ℝ) * n) = 8 * (e*n) := by
    rw [← Real.sqrt_sq (show 0 ≤ 8*(e*n:ℝ) by positivity)]
    congr 1
    linear_combination -64*(n:ℝ) * es
  have hj : (d:ℝ) ≤ ((k:ℝ)+2) * ((f:ℝ)+1) := by exact_mod_cast hdf
  have hq : 2 * (8/3 * e^2 / ((f:ℝ)+1)) * n / k ≤ ((k:ℝ)+2)/(12*k) := by
    field_simp
    linarith
  have hc : 0.16 * (m:ℝ) ≤ r * (1 - (1 / (k:ℝ) + 1/8 + ((k:ℝ)+2)/(12*k))) := by
    have hreal : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
    rcases hw with ⟨h1,h2⟩|h1|⟨h1,h2⟩
    · have h3 : 2*(m:ℝ) ≤ 5*r := by exact_mod_cast h1
      have h4 : (3:ℝ) ≤ k := by exact_mod_cast h2
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right h3 kp.le]
    · subst m
      have h4 : (2:ℝ) ≤ k := by exact_mod_cast hk
      push_cast
      field_simp
      nlinarith
    · subst m
      have h4 : (4:ℝ) ≤ k := by exact_mod_cast h2
      push_cast
      field_simp
      nlinarith
  refine ⟨ep,el,?_⟩
  rw [eg]
  calc
    _ = e * n * (0.16 * m) := by ring
    _ ≤ e * n * (r * (1 - (1 / (k:ℝ) + 1/8 + ((k:ℝ)+2)/(12*k)))) := by gcongr
    _ ≤ _ := by rw [← mul_assoc]; gcongr
noncomputable def lhHit {d r f k n : ℕ} {A : Finset (Fin d → ℝ)}
    (D : LhDesign d r f k A) (i : Fin r) (j : Fin k) (a : Fin n → A) : ℝ :=
  (∑ t, if D.sel (a t) i = j then (1:ℝ) else 0) / n

noncomputable def lhRate {d r f k n : ℕ} {A : Finset (Fin d → ℝ)}
    (D : LhDesign d r f k A) (s : BanditStrategy A n) (p : Fin d → ℝ)
    (i : Fin r) (j : Fin k) : ℝ :=
  ∑ x, lhPath s p x * lhHit D i j x.1

theorem lhRateSum {d r f k n : ℕ} {A : Finset (Fin d → ℝ)}
    (D : LhDesign d r f k A) (s : BanditStrategy A n) (hA : A.Nonempty) (hn : 0 < n)
    (p : Fin d → ℝ) (i : Fin r) : ∑ j, lhRate D s p i j = 1 := by
  have nn : (n:ℝ) ≠ 0 := by positivity
  unfold lhRate lhHit
  rw [sum_comm]
  simp_rw [← mul_sum, ← sum_div]
  apply Eq.trans _ (lhPathMass s hA p)
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp [nn]

theorem lhRateBound {d r f k n : ℕ} {A : Finset (Fin d → ℝ)}
    (D : LhDesign d r f k A) (s : BanditStrategy A n) (hA : A.Nonempty) (hn : 0 < n)
    (e : ℝ) (he : 0 < e) (he' : e ≤ 1/8) (u : Fin r → Fin k) (i : Fin r) (j : Fin k) :
    let p := lhEnv D e u (univ.erase i)
    lhRate D s (lhEnv D e (Function.update u i j) univ) i j ≤
      lhRate D s p i j + 1/8 + 2 * (8/3 * e^2 / ((f:ℝ)+1)) * n * lhRate D s p i j := by
  intro p
  let S := D.mask i j
  let c := D.cell i j
  have hj : c ∈ S := D.self i j
  have hp : ∀ l, 0 ≤ p l ∧ p l ≤ 1 := by
    intro l
    unfold p lhEnv
    split <;> constructor <;> linarith
  have hf : ∀ l ∈ S, p l = 1/2 := lhEnvFair D e u i j
  have hu : ∀ a : A, a.val c = 0 ∨ (c ∈ S ∧ ∀ l ∈ S, a.val l = a.val c) := by
    intro a
    rw [show a.val c = _ from D.one a i j]
    split
    · exact Or.inr ⟨hj,D.full a i j (by assumption)⟩
    · exact Or.inl rfl
  let L := fun x : (Fin n → A) × (Fin n → Fin d → Bool) => lhObs c e S x
  have hpos (a : A) (z : Fin d → Bool) :
      0 < (if a.val c = 0 then 1 else 1 + lhX S e z) := by
    split
    · norm_num
    · linarith [(abs_le.mp (lhXBound S e he he' z)).1]
  have hL : ∀ x, 0 < L x := by intro x; exact prod_pos fun t _ => hpos _ _
  have norm : ∑ x, lhPath s p x * L x = 1 := by
    simpa only [mul_one, lhPathMass s hA] using
      (lhChange s p c e S (hf c hj) hf hu (fun _ => 1)).symm
  have np : (0:ℝ) < n := by positivity
  have hh (x : (Fin n → A) × (Fin n → Fin d → Bool)) :
      0 ≤ lhHit D i j x.1 ∧ lhHit D i j x.1 ≤ 1 := by
    unfold lhHit
    constructor
    · positivity
    · apply (div_le_one np).mpr
      simpa using sum_le_sum (s := univ) (fun t (_ : t ∈ univ) =>
        show (if D.sel (x.1 t) i = j then (1:ℝ) else 0) ≤ 1 by split <;> norm_num)
  have G := lhGain (lhPath s p) L (fun x => lhHit D i j x.1)
    (lhPathNN s p hp) hL hh (lhPathMass s hA p) norm
  have eq : lhRate D s (lhEnv D e (Function.update u i j) univ) i j =
      ∑ x, lhPath s p x * L x * lhHit D i j x.1 := by
    rw [← lhEnvUpdate D e u i j]
    exact lhChange s p c e S (hf c hj) hf hu (lhHit D i j)
  rw [eq]
  let B : ℝ := 8/3 * e^2 / ((f:ℝ)+1)
  let loss := fun (a : A) (z : Fin d → Bool) =>
    -Real.log (if a.val c = 0 then 1 else 1 + lhX S e z)
  have hloss (a : A) : ∑ z, lhP p z * loss a z ≤
      B * (if D.sel a i = j then 1 else 0) := by
    have one := D.one a i j
    change a.val c = _ at one
    by_cases h : D.sel a i = j
    · have aux := lhCost p S e hp hf he he' ⟨c,hj⟩
      simpa [loss,one,h,B,show S.card = f+1 from D.size i j] using aux
    · simp [loss,one,h]
  have add (x : (Fin n → A) × (Fin n → Fin d → Bool)) :
      -Real.log (L x) = ∑ t, loss (x.1 t) (x.2 t) := by
    unfold L lhObs
    rw [Real.log_prod (fun _ _ => (hpos _ _).ne'),← sum_neg_distrib]
  have hkl : (∑ x, lhPath s p x * (-Real.log (L x))) ≤ B * n * lhRate D s p i j := by
    simp_rw [add, mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ t, ∑ x, lhPath s p x * (B * (if D.sel (x.1 t) i = j then 1 else 0)) := by
        refine sum_le_sum fun t _ => ?_
        rw [lhPathStep s hA p t loss]
        exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hloss _) (lhPathNN s p hp _)
      _ = _ := by
        unfold lhRate lhHit
        rw [sum_comm,mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_sum,← mul_sum]
        field_simp
  refine G.trans ?_
  change lhRate D s p i j + 1/8 + _ ≤ lhRate D s p i j + 1/8 + 2 * B * n * _
  linarith only [hkl]


theorem lhAverage {d r f k n : ℕ} {A : Finset (Fin d → ℝ)}
    (D : LhDesign d r f k A) (s : BanditStrategy A n) (hA : A.Nonempty)
    (hn : 0 < n) (hk : 2 ≤ k) (e : ℝ) (he : 0 < e) (he' : e ≤ 1/8) :
    ∃ u : Fin r → Fin k, (∑ i, lhRate D s (lhEnv D e u univ) i (u i)) ≤
      r * (1 / (k:ℝ) + 1/8 + 2 * (8/3 * e^2 / ((f:ℝ)+1)) * n / k) := by
  let B : ℝ := 2 * (8/3 * e^2 / ((f:ℝ)+1)) * n
  let C : ℝ := 1 / (k:ℝ) + 1/8 + B / k
  let H := fun (i : Fin r) (u : Fin r → Fin k) => lhRate D s (lhEnv D e u univ) i (u i)
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hj (i : Fin r) (u : Fin r → Fin k) :
      (∑ j, H i (Function.update u i j)) ≤ k * C := by
    let p := lhEnv D e u (univ.erase i)
    calc
      _ ≤ ∑ j, (lhRate D s p i j + 1/8 + B * lhRate D s p i j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [H, Function.update_self]
        exact lhRateBound D s hA hn e he he' u i j
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          lhRateSum D s hA hn p i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        unfold C
        field_simp
  have hu (i : Fin r) : (∑ u, H i u) ≤ ∑ _u : Fin r → Fin k, C := by
    apply le_of_mul_le_mul_left _ kp
    rw [← lhUniformSum i (H i), Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => hj i u
  have hall : (∑ u, ∑ i, H i u) ≤ ∑ _u : Fin r → Fin k, (r:ℝ) * C := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _i : Fin r, ∑ _u : Fin r → Fin k, C := Finset.sum_le_sum fun i _ => hu i
      _ = _ := by rw [Finset.sum_comm]; simp
  have hne : (Finset.univ : Finset (Fin r → Fin k)).Nonempty :=
    ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
  by_contra! h
  exact (not_lt_of_ge hall) (Finset.sum_lt_sum_of_nonempty hne fun u _ => h u)

theorem lhRegret {d r f k n : ℕ} {A : Finset (Fin d → ℝ)}
    (D : LhDesign d r f k A) (s : BanditStrategy A n) (hA : IsCombinatorialSet (r+f) A)
    (hn : 0 < n) (e : ℝ) (u : Fin r → Fin k) :
    e * n * ((r:ℝ) - ∑ i, lhRate D s (lhEnv D e u univ) i (u i)) ≤
      banditRegret hA.1 s (lhAdv (lhEnv D e u univ)) := by
  let p := lhEnv D e u univ
  let c := ((r:ℝ) + f) / 2
  let loss := fun (a : A) (b : Fin d → Bool) => dot a.val (boolVec b)
  have hfix (t : Fin n) :
      (∑ z, lhAdv p z * loss (D.opt u) (z t)) = c - e * r := by
    rw [lhAdvStep p t (loss (D.opt u))]
    simpa [D.fill] using lhEnvLoss D hA e u (D.opt u)
  have hbest :
      A.inf' hA.1 (fun b => ∑ z : Fin n → Fin d → Bool,
        lhAdv p z * ∑ t, dot b (boolVec (z t))) ≤ n * (c - e * r) := by
    refine (Finset.inf'_le _ (D.opt u).property).trans_eq ?_
    change (∑ z : Fin n → Fin d → Bool, lhAdv p z * ∑ t, loss (D.opt u) (z t)) = _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hfix, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpath (a : Fin n → A) :
      (∑ t, ∑ b, lhP p b * loss (a t) b) =
        n * c - e * n * ∑ i, lhHit D i (u i) a := by
    have nn : (n:ℝ) ≠ 0 := by positivity
    simp only [p, loss, lhEnvLoss D hA e u, c, lhHit]
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_sum, sum_comm, ← sum_div]
    field_simp
  have hplay :
      (∑ z : Fin n → Fin d → Bool, ∑ a : Fin n → A,
        banditJointProb s (lhAdv p) a z * ∑ t, dot (a t).val (boolVec (z t))) =
        n * c - e * n * ∑ i, lhRate D s p i (u i) := by
    calc
      _ = ∑ x, lhPath s p x * ∑ t, loss (x.1 t) (x.2 t) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        rfl
      _ = ∑ t : Fin n, ∑ x, lhPath s p x * ∑ b, lhP p b * loss (x.1 t) b := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        simpa only [mul_sum] using lhPathStep s hA.1 p t loss
      _ = ∑ x, lhPath s p x * (n * c - e * n * ∑ i, lhHit D i (u i) x.1) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_sum, hpath]
      _ = _ := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, lhPathMass s hA.1 p, one_mul,
          mul_left_comm (lhPath s p _) (e * n), ← mul_sum]
        unfold lhRate
        rw [sum_comm (f := fun i x => lhPath s p x * lhHit D i (u i) x.1)]
        simp only [← mul_sum]
  unfold banditRegret
  rw [hplay]
  refine le_trans ?_ (sub_le_sub_left hbest _)
  exact le_of_eq (by unfold p; ring)

-- [REPAIR] The frozen statement uses the positive action weight m of the paper
-- (d/m appears in its proof). The zero-weight extension is immediate as well.
theorem lhZeroWeight (d n : ℕ) :
    ∃ (A : Finset (Fin d → ℝ)) (hA : A.Nonempty),
      IsCombinatorialSet 0 A ∧ ∀ s : BanditStrategy A n,
      ∃ p : (Fin n → Fin d → Bool) → ℝ, (∀ z, 0 ≤ p z) ∧
        (∑ z, p z = 1) ∧ (0:ℝ) ≤ banditRegret hA s p := by
  refine ⟨{0},singleton_nonempty _,by simp [IsCombinatorialSet,IsBinaryVec],?_⟩
  intro s
  refine ⟨lhAdv (fun _ => 0),fun z => prod_nonneg fun _ _ =>
    lhPnn _ (by simp) _,lhAdvMass _,?_⟩
  have hz (a : (↥({0} : Finset (Fin d → ℝ)))) : a.val = 0 := mem_singleton.mp a.property
  simp [banditRegret,hz,dot]

-- [REPAIR] A law on binary loss sequences suffices even for a supremum
-- over deterministic adversaries. Some fixed sequence gives at least
-- the same gap against the best fixed action in expectation, hence
-- also against the best action for that sequence. Previous distributions
-- are recoverable recursively from the past actions and observed sums.
theorem lhFixed {d n : ℕ} {A : Finset (Fin d → ℝ)} (s : BanditStrategy A n)
    (hA : A.Nonempty) (p : (Fin n → Fin d → Bool) → ℝ)
    (hp : ∀ z, 0 ≤ p z) (h1 : ∑ z, p z = 1) :
    ∃ z : Fin n → Fin d → Bool, banditRegret hA s p ≤
      (∑ a, banditJointProb s (fun _ => 1) a z * ∑ t, dot (a t).val (boolVec (z t))) -
        A.inf' hA (fun b => ∑ t, dot b (boolVec (z t))) := by
  let M := fun z : Fin n → Fin d → Bool =>
    ∑ a, banditJointProb s (fun _ => 1) a z * ∑ t, dot (a t).val (boolVec (z t))
  let B := fun (z : Fin n → Fin d → Bool) (b : Fin d → ℝ) =>
    ∑ t, dot b (boolVec (z t))
  obtain ⟨b,hb,eq⟩ := exists_mem_eq_inf' hA (fun b => ∑ z, p z * B z b)
  have avg : banditRegret hA s p = ∑ z, p z * (M z - B z b) := by
    unfold banditRegret
    rw [eq]
    simp only [M, banditJointProb,one_mul,mul_sub,mul_sum,sum_sub_distrib,mul_assoc]
  let C := banditRegret hA s p
  by_contra! h
  have hs (z) : M z - B z b < C :=
    lt_of_le_of_lt (sub_le_sub_left (inf'_le (B z) hb) _) (h z)
  have hn : ∃ z, 0 < p z := by
    by_contra! ht
    have h0 := sum_nonpos (s := univ) (fun z _ => ht z)
    linarith
  obtain ⟨z,hz⟩ := hn
  have hlt : (∑ z, p z * (M z - B z b)) < ∑ z, p z * C :=
    sum_lt_sum (fun z _ => mul_le_mul_of_nonneg_left (hs z).le (hp z))
      ⟨z,mem_univ _,mul_lt_mul_of_pos_left (hs z) hz⟩
  rw [← sum_mul,h1,one_mul,← avg] at hlt
  exact lt_irrefl C hlt

theorem prove_claim_7 : Audit.A8731.claim_7 := by
  intro d m n hm hd hn
  obtain ⟨r,f,k,hr,hk,hm',hsize,hdf,hw⟩ := lhGroups hm hd
  obtain ⟨A,hA,⟨D⟩⟩ := lhDesign hk hsize
  refine ⟨A,hA.1,hm' ▸ hA,?_⟩
  intro s
  have np : 0 < n := by omega
  let e := Real.sqrt ((d:ℝ) / n) / 8
  obtain ⟨he,hsmall,hsc⟩ := lhScale hm hd hn hr hk hdf hw e rfl
  obtain ⟨u,hu⟩ := lhAverage D s hA.1 np hk e he hsmall
  let p := lhEnv D e u univ
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := by
    intro i
    unfold p lhEnv
    split <;> constructor <;> linarith
  refine ⟨lhAdv p, fun z => prod_nonneg fun _ _ => lhPnn p hp _, lhAdvMass p, ?_⟩
  refine hsc.trans (le_trans ?_ (lhRegret D s hA np e u))
  rw [mul_assoc (e*n) (r:ℝ), mul_sub (r:ℝ), mul_one]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hu _) (by positivity)

end Sub.S11102
