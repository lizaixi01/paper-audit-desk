import Mathlib
import Audit.A9029

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10647

/-
约定与边界
uniformEhrhartPoly 直接采用论文式 (1.1) 在均匀拟阵情形的显式和，
没有另设抽象的格点计数语义。fallingChoosePoly 是下降阶乘除以 d!。
原文的 3 ≤ k ≤ n/2 用整数条件 3 ≤ k ∧ 2*k ≤ n 表示，避免有理除法。
逐系数比较是对每个 m : ℕ 比较两个 ℚ 系数。
在这些条件和求和范围内，n−1、n−k、k−j 的自然数减法均不截断，
秩为二的一侧也一样。范围外定义仍有值，命题对此不作断言。

证明中用形式幂级数的指数记录秩，原多项式的次数 m 固定。
先证两个因子分别非负、对称且在中点前单调，再比较卷积中选出的两项。
-/

open PowerSeries

def hill (d : ℕ) (f : PowerSeries ℚ) : Prop :=
  (∀ i, 0 ≤ coeff i f) ∧
  (∀ i, d < i → coeff i f = 0) ∧
  (∀ i j, i + j = d → coeff i f = coeff j f) ∧
  (∀ i, 2 * i < d → coeff i f ≤ coeff (i+1) f)

lemma hill_le {d : ℕ} {f : PowerSeries ℚ} (hf : hill d f)
    (i j : ℕ) (h : i ≤ j) (hj : i+j ≤ d) : coeff i f ≤ coeff j f := by
  have step : ∀ t, i ≤ t → 2*t ≤ d → coeff i f ≤ coeff t f := by
    intro t hit
    induction t, hit using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ t _ ih =>
      intro ht
      exact (ih (by omega)).trans (hf.2.2.2 t (by omega))
  by_cases hmid : 2*j ≤ d
  · exact step j h hmid
  · rw [hf.2.2.1 j (d-j) (by omega)]
    exact step _ (by omega) (by omega)

lemma hill_add {d : ℕ} {f g : PowerSeries ℚ} (hf : hill d f) (hg : hill d g) :
    hill d (f + g) := by
  unfold hill
  simp only [map_add]
  exact ⟨fun i => add_nonneg (hf.1 i) (hg.1 i),
    fun i hi => by rw [hf.2.1 i hi, hg.2.1 i hi, add_zero],
    fun i j h => by rw [hf.2.2.1 i j h, hg.2.2.1 i j h],
    fun i h => add_le_add (hf.2.2.2 i h) (hg.2.2.2 i h)⟩

lemma hill_one : hill 0 1 := by
  unfold hill
  simp only [coeff_one]
  refine ⟨fun i => by split <;> norm_num, fun i hi => by simp [show i ≠ 0 by omega],
    fun i j h => by rw [show i = j by omega], fun i h => by omega⟩

lemma hill_zero (d : ℕ) : hill d 0 := by simp [hill]

-- 两个因子都可用同一个微分算子递推。
noncomputable def turn (p q r : ℚ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  C p * f + X * (C r * f) + C q * ((1-X) * (X * derivative f))

lemma turn_zero (p q r : ℚ) (f : PowerSeries ℚ) :
    coeff 0 (turn p q r f) = p * coeff 0 f := by
  simp [turn, sub_mul]

lemma turn_succ (p q r : ℚ) (f : PowerSeries ℚ) (i : ℕ) :
    coeff (i+1) (turn p q r f) =
      (p + q*(i+1)) * coeff (i+1) f + (r - q*i) * coeff i f := by
  have hd : coeff i (X * derivative f) = (i : ℚ) * coeff i f := by
    cases i with
    | zero => simp [coeff_zero_X_mul]
    | succ i => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]
  simp only [turn, sub_mul, one_mul, map_add, map_sub, coeff_C_mul,
    coeff_succ_X_mul, coeff_derivative, hd]
  ring

lemma hill_turn {d : ℕ} {f : PowerSeries ℚ} (hf : hill d f)
    (p q r : ℚ) (hr : r = p + q*d) (hp : 0 ≤ p) (hq : 0 ≤ r+q) :
    hill (d+1) (turn p q r f) := by
  have pos : ∀ i : ℕ, i ≤ d+1 → 0 ≤ p + q*i := by
    intro i hi
    have hi' : (i : ℚ) ≤ d+1 := by exact_mod_cast hi
    rcases le_total 0 q with h | h
    · exact add_nonneg hp (mul_nonneg h (by positivity))
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hi')]
  have pos' : ∀ i : ℕ, i ≤ d → 0 ≤ r - q*i := by
    intro i hi
    have h := pos (d-i) (by omega)
    rw [Nat.cast_sub hi] at h
    linarith
  have symm : ∀ i j, i+j = d+1 → coeff i (turn p q r f) = coeff j (turn p q r f) := by
    have edge : coeff 0 (turn p q r f) = coeff (d+1) (turn p q r f) := by
      rw [turn_zero, turn_succ, hf.2.1 (d+1) (by omega), hf.2.2.1 0 d (by omega), hr]
      ring
    rintro (_|i) (_|j) h
    · omega
    · rw [show j = d by omega]
      exact edge
    · rw [show i = d by omega]
      exact edge.symm
    · have hd : d = i+j+1 := by omega
      rw [turn_succ, turn_succ, hf.2.2.1 (i+1) j (by omega), hf.2.2.1 i (j+1) (by omega), hr, hd]
      push_cast
      ring
  refine ⟨?_, ?_, symm, ?_⟩
  · rintro (_|i)
    · rw [turn_zero]
      exact mul_nonneg hp (hf.1 _)
    · rw [turn_succ]
      by_cases hi : i ≤ d
      · have h := pos (i+1) (by omega)
        rw [Nat.cast_add, Nat.cast_one] at h
        exact add_nonneg (mul_nonneg h (hf.1 _)) (mul_nonneg (pos' i hi) (hf.1 _))
      · rw [hf.2.1 i (by omega), hf.2.1 (i+1) (by omega)]
        simp
  · rintro (_|i) hi
    · omega
    · rw [turn_succ, hf.2.1 i (by omega), hf.2.1 (i+1) (by omega)]
      simp
  · intro t ht
    by_cases he : 2*t = d
    · exact (symm t (t+1) (by omega)).le
    cases t with
    | zero =>
      rw [turn_zero, turn_succ]
      have h01 := hf.2.2.2 0 (by omega)
      have h1 := pos 1 (by omega)
      norm_num at h1
      simp only [Nat.cast_zero, zero_add, mul_zero, sub_zero]
      nlinarith [mul_nonneg h1 (sub_nonneg.mpr h01), mul_nonneg hq (hf.1 0)]
    | succ i =>
      rw [turn_succ, turn_succ]
      have ha := pos (i+1+1) (by omega)
      push_cast at ha ⊢
      have hb := pos' i (by omega)
      linarith [mul_nonneg ha (sub_nonneg.mpr (hf.2.2.2 (i+1) (by omega))),
        mul_nonneg hb (sub_nonneg.mpr (hf.2.2.2 i (by omega)))]

-- 幂序列的分子给出欧拉数，零次幂序列在零处也取一。
noncomputable def moments (m : ℕ) : PowerSeries ℚ := PowerSeries.mk (fun i => (i : ℚ)^m)

noncomputable def eul (m : ℕ) : PowerSeries ℚ := (1-X)^(m+1) * moments m

lemma moments_next (m : ℕ) : moments (m+1) = X * derivative (moments m) := by
  ext i
  cases i with
  | zero => rw [coeff_zero_X_mul, moments, coeff_mk]; simp
  | succ i =>
    rw [coeff_succ_X_mul, coeff_derivative]
    simp only [moments, coeff_mk, Nat.cast_succ, pow_succ]

lemma eul_zero : eul 0 = 1 := by
  ext i
  cases i with
  | zero => simp only [eul, zero_add, pow_one, sub_mul, one_mul, map_sub, coeff_zero_X_mul, moments, coeff_mk, pow_zero, sub_zero, coeff_one, ite_true]
  | succ i =>
    simp only [eul, zero_add, pow_one, sub_mul, one_mul, map_sub,
      coeff_succ_X_mul, moments, coeff_mk, pow_zero, sub_self, coeff_one, Nat.succ_ne_zero, ite_false]

lemma eul_next (m : ℕ) : eul (m+1) = turn 0 1 (m+1) (eul m) := by
  unfold turn eul
  rw [moments_next, Derivation.leibniz, Derivation.leibniz_pow]
  simp only [map_zero, map_one, map_add, map_natCast, map_sub, derivative_one, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_succ]
  rw [pow_succ _ (m+1), pow_succ _ m]
  ring

lemma eul_one : eul 1 = X := by
  rw [eul_next 0, eul_zero]
  simp [turn]

lemma hill_eul (m : ℕ) : hill (m+1+1) (eul (m+1)) := by
  induction m with
  | zero =>
    rw [eul_one]
    simp only [hill, coeff_X]
    refine ⟨fun i => by split <;> norm_num, fun i hi => by simp [show i ≠ 1 by omega],
      fun i j h => by simp only [show i = 1 ↔ j = 1 by omega], ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    norm_num
  | succ m ih =>
    rw [eul_next]
    apply hill_turn ih
    · push_cast
      ring
    · exact le_rfl
    · positivity

lemma eul_low (m : ℕ) : coeff 0 (eul (m+1)) = 0 := by
  rw [eul_next, turn_zero, zero_mul]

-- 固定求和指标 j，先去掉分母，令 d 为 n−1。
noncomputable def rise (d j : ℕ) (a : ℚ) : Polynomial ℚ :=
  ∏ i ∈ Finset.range d, (Polynomial.X * Polynomial.C a + Polynomial.C ((i : ℚ) + 1 - j))

lemma rise_next (d j : ℕ) (a : ℚ) :
    rise (d+1) j a = (Polynomial.C a * Polynomial.X + Polynomial.C ((d : ℚ)+1-j)) *
      rise d j a := by
  rw [rise, Finset.prod_range_succ, rise, mul_comm, mul_comm Polynomial.X]

lemma rise_shift (d j : ℕ) :
    rise (d+1) (j+1) 1 = (Polynomial.X - Polynomial.C (j : ℚ)) * rise d j 1 := by
  unfold rise
  rw [Finset.prod_range_succ', mul_comm]
  simp only [Nat.cast_succ, map_one, mul_one, add_sub_add_right_eq_sub,
    Nat.cast_zero, zero_add, show ∀ x : ℚ, 1 - (x+1) = -x by intro x; ring,
    map_neg]
  rw [sub_eq_add_neg]

lemma rise_scale (d j m : ℕ) (a : ℚ) :
    (rise d j a).coeff m = (rise d j 1).coeff m * a^m := by
  induction d generalizing m with
  | zero =>
    simp only [rise, Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one]
    split
    · subst m
      simp
    · simp
  | succ d ih =>
    rw [rise_next, rise_next d j 1, add_mul, add_mul, mul_assoc, mul_assoc]
    cases m with
    | zero =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
        mul_zero, zero_add]
      rw [ih]
      ring
    | succ m =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      rw [ih, ih (m+1), pow_succ]
      ring

noncomputable def piece (d j : ℕ) : Polynomial ℚ :=
  Polynomial.C ((-1 : ℚ)^j * ((d+1).choose j : ℚ)) * rise d j 1

noncomputable def rowB (d m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun j => (piece d j).coeff m)

lemma piece_left (d : ℕ) : piece (d+1) 0 =
    (Polynomial.C ((d : ℚ)+1) + Polynomial.X) * piece d 0 := by
  simp [piece, rise_next, add_comm]

lemma piece_step (d j : ℕ) :
    piece (d+1) (j+1) =
    (Polynomial.C ((d : ℚ)+1-(j+1)) + Polynomial.X) * piece d (j+1) +
    (Polynomial.C (j : ℚ) - Polynomial.X) * piece d j := by
  unfold piece
  rw [Nat.choose_succ_succ, Nat.cast_add, mul_add, map_add, add_mul, add_comm]
  congr 1
  · rw [rise_next, Nat.cast_succ, map_one, one_mul]
    ring
  · rw [rise_shift, pow_succ, mul_assoc, map_mul, map_mul, map_neg, map_one, map_mul]
    ring

lemma rowB_zero (m : ℕ) :
    rowB 0 m = if m = 0 then 1-X else 0 := by
  ext i
  rcases i with _|_|i
  · rw [rowB, coeff_mk]
    by_cases h : m = 0 <;> simp [piece, rise, Polynomial.coeff_one, h]
  · rw [rowB, coeff_mk]
    by_cases h : m = 0
    · subst m
      simp [piece, rise, coeff_one, coeff_X]
    · simp [piece, rise, Polynomial.coeff_one, h]
  · rw [rowB, coeff_mk]
    have hz : Nat.choose (0+1) (i+1+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    by_cases h : m = 0 <;> simp [piece, hz, h, coeff_one, coeff_X]

lemma rowB_next (d m : ℕ) :
    rowB (d+1) m = turn (d+1) (-1) 0 (rowB d m) +
      (1-X) * (if m = 0 then 0 else rowB d (m-1)) := by
  ext i
  cases i with
  | zero =>
    rw [map_add, turn_zero, sub_mul, one_mul, map_sub, coeff_zero_X_mul]
    cases m <;>
      simp only [rowB, coeff_mk, piece_left, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul, ite_true, Nat.succ_ne_zero, ite_false,
        Nat.add_sub_cancel, map_zero] <;> ring
  | succ i =>
    rw [map_add, turn_succ, sub_mul (1 : PowerSeries ℚ) X, one_mul, map_sub, coeff_succ_X_mul]
    cases m <;>
      simp only [rowB, coeff_mk, piece_step, add_mul, sub_mul, Polynomial.coeff_add,
        Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
        Polynomial.coeff_X_mul, ite_true, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
        map_zero] <;> ring

-- 从交错和中提出公因子，余下的系数即加权拉数。
lemma turn_factor (d m : ℕ) (w : PowerSeries ℚ) :
    turn (d+1) (-1) 0 ((1-X)^(m+1) * w) =
    (1-X)^(m+1) * turn (d+1) (-1) (m+1) w := by
  unfold turn
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [map_zero, map_neg, map_one, map_add, map_natCast, map_sub, derivative_one,
    derivative_X, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_succ]
  rw [pow_succ _ m]
  ring

lemma rowB_factor (d m : ℕ) :
    ∃ w : PowerSeries ℚ, rowB d m = (1-X)^(m+1) * w ∧ hill (d-m) w ∧ (d < m → w = 0) := by
  induction d generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨1, by simp [rowB_zero], hill_one, by omega⟩
    | succ m => exact ⟨0, by simp [rowB_zero], hill_zero _, fun _ => rfl⟩
  | succ d ih =>
    obtain ⟨w, hw, gw, zw⟩ := ih m
    let v := turn (d+1) (-1) (m+1) w
    have zv : d < m → v = 0 := by
      intro h
      simp [v, zw h, turn]
    have gv : hill (d+1-m) v := by
      by_cases h : d < m
      · rw [zv h]
        exact hill_zero _
      · rw [show d+1-m = d-m+1 by omega]
        apply hill_turn gw
        · rw [Nat.cast_sub (by omega : m ≤ d)]
          ring
        · positivity
        · linarith [(by positivity : (0 : ℚ) ≤ m)]
    rw [rowB_next, hw, turn_factor]
    cases m with
    | zero =>
      refine ⟨v, ?_, gv, by omega⟩
      simp [v]
    | succ m =>
      obtain ⟨u, hu, gu, zu⟩ := ih m
      rw [show d-m = d+1-(m+1) by omega] at gu
      refine ⟨v + u, ?_, hill_add gv gu, ?_⟩
      · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, hu, v]
        rw [pow_succ _ (m+1)]
        ring
      · intro h
        rw [zv (by omega), zu (by omega), add_zero]

-- 倒转下降阶乘的因子顺序，所有自然数减法都在各自的界内。
lemma falling_rise (d k j : ℕ) (hk : k ≤ d+1) (hj : j ≤ k) :
    Audit.A9029.fallingChoosePoly
      ((Polynomial.X + Polynomial.C (1 : ℚ)) * Polynomial.C ((k-j : ℕ) : ℚ) +
      Polynomial.C ((d+1-k : ℕ) : ℚ) - Polynomial.C (1 : ℚ)) d =
    rise d j ((k-j : ℕ) : ℚ) * Polynomial.C (d.factorial : ℚ)⁻¹ := by
  unfold Audit.A9029.fallingChoosePoly rise
  rw [Polynomial.div_C, ← Finset.prod_range_reflect]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro i hi
  replace hi := Finset.mem_range.mp hi
  rw [Nat.cast_sub (by omega : i ≤ d-1), Nat.cast_sub (by omega : 1 ≤ d),
    Nat.cast_sub hk, Nat.cast_sub hj]
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, map_sub]
  ring

lemma conv_coeff (f g : PowerSeries ℚ) (k : ℕ) :
    coeff k (f * g) = ∑ i ∈ Finset.range (k+1), coeff i f * coeff (k-i) g := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j g) k

lemma uniform_coeff (d k m : ℕ) (hk : k ≤ d+1) :
    (Audit.A9029.uniformEhrhartPoly k (d+1)).coeff m =
      coeff k (rowB d m * moments m) * (d.factorial : ℚ)⁻¹ := by
  unfold Audit.A9029.uniformEhrhartPoly
  rw [← Polynomial.lcoeff_apply, map_sum, conv_coeff, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hj' : j ≤ k := by simpa using Finset.mem_range.mp hj
  rw [Polynomial.lcoeff_apply, Nat.add_sub_cancel, falling_rise d k j hk hj',
    Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, rise_scale]
  simp only [rowB, moments, coeff_mk, piece, Polynomial.coeff_C_mul]
  ring

lemma factor_coeff (d m : ℕ) :
    ∃ w : PowerSeries ℚ, hill (d-m) w ∧ (d < m → w = 0) ∧
      ∀ k : ℕ, k ≤ d+1 → (Audit.A9029.uniformEhrhartPoly k (d+1)).coeff m =
      coeff k (w * eul m) * (d.factorial : ℚ)⁻¹ := by
  obtain ⟨w, hw, gw, zw⟩ := rowB_factor d m
  refine ⟨w, gw, zw, fun k hk => ?_⟩
  rw [uniform_coeff d k m hk, hw, eul, mul_comm _ w, mul_assoc]

lemma conv_two {f g : PowerSeries ℚ} (h : coeff 0 g = 0) :
    coeff 2 (f*g) = coeff 0 f * coeff 2 g + coeff 1 f * coeff 1 g := by
  rw [conv_coeff]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    show 2-1 = (1 : ℕ) by decide, Nat.sub_self, h, mul_zero, add_zero]

lemma conv_lower {f g : PowerSeries ℚ} {d e : ℕ} (hf : hill d f) (hg : hill e g)
    (k i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) (hne : i ≠ j) :
    coeff i f * coeff (k-i) g + coeff j f * coeff (k-j) g ≤ coeff k (f*g) := by
  rw [conv_coeff]
  let s : Finset ℕ := {i, j}
  have hs : s ⊆ Finset.range (k+1) := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  have lower := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun t => coeff t f * coeff (k-t) g) hs
    (fun t _ _ => mul_nonneg (hf.1 t) (hg.1 _))
  rw [show s = {i, j} from rfl, Finset.sum_pair hne] at lower
  exact lower

-- 在秩为二时只剩两项。根据 k 与 m 的相对位置，分别沿两个因子比较。
lemma conv_compare {d k m : ℕ} (hk : 3 ≤ k) (hn : 2*k ≤ d+1)
    {w a : PowerSeries ℚ} (hw : hill (d-m) w) (ha : hill (m+1) a)
    (ha0 : coeff 0 a = 0) : coeff 2 (w*a) ≤ coeff k (w*a) := by
  rw [conv_two ha0]
  rcases lt_trichotomy k m with h | h | h
  · apply le_trans _ (conv_lower hw ha k 0 1 (by omega) (by omega) (by omega))
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hill_le ha 2 (k-0) (by omega) (by omega)) (hw.1 0))
      (mul_le_mul_of_nonneg_left (hill_le ha 1 (k-1) (by omega) (by omega)) (hw.1 1))
  · apply le_trans _ (conv_lower hw ha k 0 1 (by omega) (by omega) (by omega))
    have h01 := hill_le hw 0 1 (by omega) (by omega)
    have h12 := hill_le ha 1 2 (by omega) (by omega)
    have h1 := hill_le ha 1 (k-0) (by omega) (by omega)
    have h2 := hill_le ha 2 (k-1) (by omega) (by omega)
    linarith [mul_nonneg (sub_nonneg.mpr h01) (sub_nonneg.mpr h12),
      mul_le_mul_of_nonneg_left h1 (hw.1 0), mul_le_mul_of_nonneg_left h2 (hw.1 1)]
  · apply le_trans _ (conv_lower hw ha k (k-2) (k-1) (by omega) (by omega) (by omega))
    rw [show k-(k-2) = 2 by omega, show k-(k-1) = 1 by omega]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (hill_le hw 0 (k-2) (by omega) (by omega)) (ha.1 2))
      (mul_le_mul_of_nonneg_right (hill_le hw 1 (k-1) (by omega) (by omega)) (ha.1 1))

theorem prove_claim_1 : Audit.A9029.claim_1 := by
  intro n k m hk hn
  cases n with
  | zero => omega
  | succ d =>
    obtain ⟨w, hw, zw, eq⟩ := factor_coeff d m
    rw [eq 2 (by omega), eq k (by omega)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    cases m with
    | zero =>
      rw [eul_zero, mul_one]
      exact hill_le hw 2 k (by omega) (by omega)
    | succ m =>
      exact conv_compare hk hn hw (hill_eul m) (eul_low m)

end Sub.S10647
