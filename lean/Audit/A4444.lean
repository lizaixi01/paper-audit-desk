import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4444

def InBin (a h : ℕ) : Prop := 2 ^ a ≤ h ∧ h < 2 ^ (a + 1)

-- 一维字符串用 Fin n → α 表示，下标从零开始。
def IsPeriod {α : Type} {n : ℕ} (S : Fin n → α) (p : ℕ) : Prop :=
  0 < p ∧ ∀ (i : ℕ) (hi : i + p < n), S ⟨i, by omega⟩ = S ⟨i + p, hi⟩

def Square1D {α : Type} {u : ℕ} (U : Fin u → α) : Fin (2 * u) → α :=
  fun i =>
    if h : i.val < u then U ⟨i.val, h⟩
    else U ⟨i.val - u, by have h1 := i.isLt; omega⟩

def ProperPrefix {α : Type} {a b : ℕ} (X : Fin a → α) (Y : Fin b → α) : Prop :=
  ∃ hab : a < b, ∀ i : Fin a, Y ⟨i.val, by omega⟩ = X i

def IsPrimitiveWord {α : Type} {u : ℕ} (U : Fin u → α) : Prop :=
  ∀ (d k : ℕ) (hd : 0 < d), 1 < k → u = d * k →
    ∀ (V : Fin d → α), ¬ (∀ i : Fin u, U i = V ⟨i.val % d, Nat.mod_lt i.val hd⟩)

-- Lemma 1：Fine–Wilf 周期性引理的弱形式。
def claim_1 : Prop :=
  ∀ (α : Type) (n p q : ℕ) (S : Fin n → α),
    IsPeriod S p → IsPeriod S q → p + q ≤ n → IsPeriod S (Nat.gcd p q)

-- Lemma 2：Three Squares Lemma；U² 是 V² 的真前缀，V² 是 W² 的真前缀。
def claim_2 : Prop :=
  ∀ (α : Type) (u v w : ℕ) (U : Fin u → α) (V : Fin v → α) (W : Fin w → α),
    IsPrimitiveWord U →
    ProperPrefix (Square1D U) (Square1D V) →
    ProperPrefix (Square1D V) (Square1D W) →
    u + v ≤ w

-- 一维片段及其最小周期。
def SlicePeriod {α : Type} {n : ℕ} (S : Fin n → α) (s l p : ℕ) : Prop :=
  0 < p ∧ ∀ (i : ℕ) (hi : i + p < l),
    ∃ (hs : s + l ≤ n),
      S ⟨s + i, by omega⟩ = S ⟨s + i + p, by omega⟩

def IsRun1 {α : Type} {n : ℕ} (S : Fin n → α) (s l p : ℕ) : Prop :=
  SlicePeriod S s l p ∧
    (∀ q, SlicePeriod S s l q → p ≤ q) ∧
    2 * p ≤ l ∧
    (s = 0 ∨ ¬ SlicePeriod S (s - 1) (l + 1) p) ∧
    (s + l = n ∨ ¬ SlicePeriod S s (l + 1) p)

noncomputable def rho {α : Type} {n : ℕ} (S : Fin n → α) : ℕ := by
  classical
  exact (Finset.univ : Finset (Fin n × Fin n × Fin n)).sum
    (fun x => if IsRun1 S x.1.val (x.2.2.val + 1) (x.2.1.val + 1)
      then (x.2.2.val + 1) - 2 * (x.2.1.val + 1) + 1 else 0)

-- Lemma 4：rho(S) 是所有 runs 的 (|R| - 2*per(R) + 1) 之和，为 O(n log n)。
def claim_4 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (α : Type) (S : Fin n → α),
      (rho S : ℝ) ≤ C * ((n : ℝ) * Real.log (n : ℝ))

-- 二维数组用 Fin m → Fin n → α 表示。
def HPeriodSlice {α : Type} {m n : ℕ} (A : Fin m → Fin n → α)
    (i j r c p : ℕ) : Prop :=
  ∃ (hi : i + r ≤ m) (hj : j + c ≤ n),
    0 < p ∧ ∀ (x : Fin r) (y : ℕ) (hy : y + p < c),
      A ⟨i + x.val, by omega⟩ ⟨j + y, by omega⟩ =
        A ⟨i + x.val, by omega⟩ ⟨j + y + p, by omega⟩

def VPeriodSlice {α : Type} {m n : ℕ} (A : Fin m → Fin n → α)
    (i j r c q : ℕ) : Prop :=
  ∃ (hi : i + r ≤ m) (hj : j + c ≤ n),
    0 < q ∧ ∀ (x : ℕ) (hx : x + q < r) (y : Fin c),
      A ⟨i + x, by omega⟩ ⟨j + y.val, by omega⟩ =
        A ⟨i + x + q, by omega⟩ ⟨j + y.val, by omega⟩

def HLeastSlice {α : Type} {m n : ℕ} (A : Fin m → Fin n → α)
    (i j r c p : ℕ) : Prop :=
  HPeriodSlice A i j r c p ∧ ∀ q, HPeriodSlice A i j r c q → p ≤ q

def VLeastSlice {α : Type} {m n : ℕ} (A : Fin m → Fin n → α)
    (i j r c q : ℕ) : Prop :=
  VPeriodSlice A i j r c q ∧ ∀ p, VPeriodSlice A i j r c p → q ≤ p

def IsHRunWith {α : Type} {m n : ℕ} (A : Fin m → Fin n → α)
    (i j r c p : ℕ) : Prop :=
  0 < r ∧ 0 < c ∧ HLeastSlice A i j r c p ∧ 2 * p ≤ c ∧
  (j = 0 ∨ ¬ HPeriodSlice A i (j - 1) r (c + 1) p) ∧
  (j + c = n ∨ ¬ HPeriodSlice A i j r (c + 1) p)

def IsHRunAt {α : Type} {m n : ℕ} (A : Fin m → Fin n → α)
    (i j r c : ℕ) : Prop :=
  ∃ p, IsHRunWith A i j r c p

def Is2DRunWith {α : Type} {m n : ℕ} (A : Fin m → Fin n → α)
    (i j r c p q : ℕ) : Prop :=
  0 < r ∧ 0 < c ∧ HLeastSlice A i j r c p ∧ VLeastSlice A i j r c q ∧
  2 * p ≤ c ∧ 2 * q ≤ r ∧
  (i = 0 ∨ ¬ VPeriodSlice A (i - 1) j (r + 1) c q) ∧
  (i + r = m ∨ ¬ VPeriodSlice A i j (r + 1) c q) ∧
  (j = 0 ∨ ¬ HPeriodSlice A i (j - 1) r (c + 1) p) ∧
  (j + c = n ∨ ¬ HPeriodSlice A i j r (c + 1) p)

def Is2DRunAt {α : Type} {m n : ℕ} (A : Fin m → Fin n → α)
    (i j r c : ℕ) : Prop :=
  ∃ p q, Is2DRunWith A i j r c p q

-- Lemma 3：每个 2D-run 可由等高 2^k 的同周期水平 run 锚定在左上角或左下角。
def claim_3 : Prop :=
  ∀ (α : Type) (m n : ℕ) (A : Fin m → Fin n → α)
    (k i j r c p q : ℕ),
    Is2DRunWith A i j r c p q → InBin k r →
    ∃ (i' j' c' : ℕ),
      IsHRunWith A i' j' (2 ^ k) c' p ∧
      j' = j ∧ (i' = i ∨ i' + 2 ^ k = i + r) ∧ c ≤ c'

noncomputable def RunCount {α : Type} (m n : ℕ) (A : Fin m → Fin n → α) : ℕ :=
  Nat.card {x : Fin m × Fin n × Fin m × Fin n //
    Is2DRunAt A x.1.val x.2.1.val (x.2.2.1.val + 1) (x.2.2.2.val + 1)}

-- Theorem 2：n×n 数组中带位置的 2D-runs 数量为 O(n² log² n)。
def claim_5 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (α : Type) (A : Fin n → Fin n → α),
      (RunCount n n A : ℝ) ≤ C * ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)

-- 二维幂 W^{cr,cc} 在 A 中以 (i,j) 为左上角出现。
def IsPowerAt {α : Type} {m n : ℕ} (A : Fin m → Fin n → α)
    {h w : ℕ} (W : Fin h → Fin w → α) (i j cr cc : ℕ) : Prop :=
  ∃ (hh : 0 < h) (hw : 0 < w),
  ∃ (hr : i + cr * h ≤ m) (hc : j + cc * w ≤ n),
    ∀ (r c : ℕ) (hrr : r < cr * h) (hcc : c < cc * w),
      A ⟨i + r, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrr i) hr⟩
        ⟨j + c, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hcc j) hc⟩ =
        W ⟨r % h, Nat.mod_lt r hh⟩ ⟨c % w, Nat.mod_lt c hw⟩

-- 二维本原数组：不能写成非平凡的 B^{u,v}。
def IsPrimitive2D {α : Type} {h w : ℕ} (W : Fin h → Fin w → α) : Prop :=
  0 < h ∧ 0 < w ∧
  ∀ (dh dw : ℕ) (_hdh : 0 < dh) (_hdw : 0 < dw)
    (B : Fin dh → Fin dw → α) (u v : ℕ), 0 < u → 0 < v →
    h = u * dh → w = v * dw →
    IsPowerAt W B 0 0 u v → u = 1 ∧ v = 1

def ShareNamedCorner (t l ht wd t' l' ht' wd' : ℕ) : Prop :=
  (t = t' ∧ l = l') ∨
  (t = t' ∧ l + wd = l' + wd') ∨
  (t + ht = t' + ht' ∧ l = l') ∨
  (t + ht = t' + ht' ∧ l + wd = l' + wd')

-- Lemma 5：(a,b)-数组 W,W' 本原且不同，同向共角的 W^{2,3} 迫使宽相等，W^{3,2} 迫使高相等。
def claim_6 : Prop :=
  ∀ (α : Type) (m n a b : ℕ) (A : Fin m → Fin n → α)
    (h w h' w' : ℕ) (W : Fin h → Fin w → α) (W' : Fin h' → Fin w' → α),
    InBin a h → InBin a h' → InBin b w → InBin b w' →
    IsPrimitive2D W → IsPrimitive2D W' → ¬ HEq W W' →
    (∀ t l t' l' : ℕ,
      IsPowerAt A W t l 2 3 →
      IsPowerAt A W' t' l' 2 3 →
      ShareNamedCorner t l (2 * h) (3 * w) t' l' (2 * h') (3 * w') →
      w = w') ∧
    (∀ t l t' l' : ℕ,
      IsPowerAt A W t l 3 2 →
      IsPowerAt A W' t' l' 3 2 →
      ShareNamedCorner t l (3 * h) (2 * w) t' l' (3 * h') (2 * w') →
      h = h')

-- Corollary 5：去掉本原前提后，两个不同的 (a,b)-数组同向共角出现 3×3 次幂时不可能都本原。
def claim_7 : Prop :=
  ∀ (α : Type) (m n a b : ℕ) (A : Fin m → Fin n → α)
    (h w h' w' : ℕ) (W : Fin h → Fin w → α) (W' : Fin h' → Fin w' → α),
    InBin a h → InBin a h' → InBin b w → InBin b w' → ¬ HEq W W' →
    (∀ t l t' l' : ℕ,
      IsPowerAt A W t l 3 3 →
      IsPowerAt A W' t' l' 3 3 →
      ShareNamedCorner t l (3 * h) (3 * w) t' l' (3 * h') (3 * w') →
      ¬ (IsPrimitive2D W ∧ IsPrimitive2D W'))

-- 四元组 (起点行, 起点列, 半高减一, 半宽减一) 的有限编码。
abbrev qRow {m n : ℕ} (x : Fin m × Fin n × Fin m × Fin n) : ℕ := x.1.val
abbrev qCol {m n : ℕ} (x : Fin m × Fin n × Fin m × Fin n) : ℕ := x.2.1.val
abbrev qHalfH {m n : ℕ} (x : Fin m × Fin n × Fin m × Fin n) : ℕ := x.2.2.1.val + 1
abbrev qHalfW {m n : ℕ} (x : Fin m × Fin n × Fin m × Fin n) : ℕ := x.2.2.2.val + 1

def Earlier {m n : ℕ} (x y : Fin m × Fin n × Fin m × Fin n) : Prop :=
  qRow x < qRow y ∨ (qRow x = qRow y ∧ qCol x ≤ qCol y)

-- A 中的定位四元组 (i,j,h,w)，对应 2h×2w 的 W^{2,2}。
def QuarticAt {α : Type} {m n : ℕ} (A : Fin m → Fin n → α)
    (x : Fin m × Fin n × Fin m × Fin n) : Prop :=
  ∃ (hi : qRow x + 2 * qHalfH x ≤ m) (hj : qCol x + 2 * qHalfW x ≤ n),
    ∀ (r c : ℕ) (hrr : r < 2 * qHalfH x) (hcc : c < 2 * qHalfW x),
      A ⟨qRow x + r, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrr (qRow x)) hi⟩
        ⟨qCol x + c, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hcc (qCol x)) hj⟩ =
        A ⟨qRow x + r % qHalfH x, by
            have hm : r % qHalfH x < qHalfH x := Nat.mod_lt r (Nat.succ_pos x.2.2.1.val); omega⟩
          ⟨qCol x + c % qHalfW x, by
            have hm : c % qHalfW x < qHalfW x := Nat.mod_lt c (Nat.succ_pos x.2.2.2.val); omega⟩

def SameBlockContent {α : Type} {m n : ℕ} (A : Fin m → Fin n → α)
    (x y : Fin m × Fin n × Fin m × Fin n) : Prop :=
  ∃ (hx1 : qRow x + 2 * qHalfH x ≤ m) (hx2 : qCol x + 2 * qHalfW x ≤ n)
    (hy1 : qRow y + 2 * qHalfH y ≤ m) (hy2 : qCol y + 2 * qHalfW y ≤ n)
    (hH : qHalfH x = qHalfH y) (hW : qHalfW x = qHalfW y),
    ∀ (r c : ℕ) (hrr : r < 2 * qHalfH x) (hcc : c < 2 * qHalfW x),
      A ⟨qRow x + r, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrr (qRow x)) hx1⟩
        ⟨qCol x + c, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hcc (qCol x)) hx2⟩ =
        A ⟨qRow y + r, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by rw [← hH]; exact hrr) (qRow y)) hy1⟩
          ⟨qCol y + c, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by rw [← hW]; exact hcc) (qCol y)) hy2⟩

def QuarticFirst {α : Type} {m n : ℕ} (A : Fin m → Fin n → α)
    (x : Fin m × Fin n × Fin m × Fin n) : Prop :=
  QuarticAt A x ∧ ∀ y, QuarticAt A y → SameBlockContent A x y → Earlier x y

noncomputable def QuarticCount {α : Type} (n : ℕ) (A : Fin n → Fin n → α) : ℕ :=
  Nat.card {x : Fin n × Fin n × Fin n × Fin n // QuarticFirst A x}

-- Lemma 6：thin quartic 是 primitive W 的 W^{2u,2v}，其中 u=1<v 或 v=1<u。
def ThinAt {α : Type} {m n : ℕ} (A : Fin m → Fin n → α)
    (x : Fin m × Fin n × Fin m × Fin n) : Prop :=
  ∃ (rh rw : ℕ) (_hrh : 0 < rh) (_hrw : 0 < rw)
    (W : Fin rh → Fin rw → α) (u v : ℕ),
    IsPrimitive2D W ∧ 0 < u ∧ 0 < v ∧
    (u = 1 ∨ v = 1) ∧ (1 < u ∨ 1 < v) ∧
    qHalfH x = u * rh ∧ qHalfW x = v * rw ∧
    IsPowerAt A W (qRow x) (qCol x) (2 * u) (2 * v)

def ThinFirst {α : Type} {m n : ℕ} (A : Fin m → Fin n → α)
    (x : Fin m × Fin n × Fin m × Fin n) : Prop :=
  ThinAt A x ∧ ∀ y, ThinAt A y → SameBlockContent A x y → Earlier x y

noncomputable def ThinCount {α : Type} (n : ℕ) (A : Fin n → Fin n → α) : ℕ :=
  Nat.card {x : Fin n × Fin n × Fin n × Fin n // ThinFirst A x}

-- Lemma 6 的命题：互异 thin quartics 总数为 O(n² log² n)。
def claim_8 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (α : Type) (A : Fin n → Fin n → α),
      (ThinCount n A : ℝ) ≤ C * ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)

-- Theorem 6：互异（不要求本原根的）quartics 总数为 O(n² log² n)。
def claim_9 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (α : Type) (A : Fin n → Fin n → α),
      (QuarticCount n A : ℝ) ≤ C * ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)

end Audit.A4444
