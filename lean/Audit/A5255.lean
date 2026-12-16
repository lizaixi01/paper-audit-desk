import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5255

open Set Filter Topology
open scoped ENNReal

abbrev U := ↥unitInterval
abbrev Op := U → U → U

def Assoc (T : Op) : Prop := ∀ x y z, T (T x y) z = T x (T y z)

structure BasicN (T : Op) : Prop where
  comm : ∀ x y, T x y = T y x
  mono : ∀ x, Monotone (T x)
  one : ∀ x, T x 1 = x

structure NormT (T : Op) : Prop extends BasicN T where
  assoc : Assoc T

theorem uLow (x : U) : 0 ≤ x := x.property.1
theorem uHigh (x : U) : x ≤ 1 := x.property.2

theorem BasicN.oneLeft {T : Op} (h : BasicN T) (x : U) : T 1 x = x := by
  rw [h.comm, h.one]

theorem BasicN.first {T : Op} (h : BasicN T) (x y : U) : T x y ≤ x :=
  (h.mono x (uHigh y)).trans_eq (h.one x)

theorem BasicN.second {T : Op} (h : BasicN T) (x y : U) : T x y ≤ y := by
  rw [h.comm]
  exact h.first _ _

theorem BasicN.zero {T : Op} (h : BasicN T) (x : U) : T 0 x = 0 :=
  le_antisymm (h.first _ _) (uLow _)

theorem BasicN.left {T : Op} (h : BasicN T) {x y : U} (hxy : x ≤ y) (z : U) :
    T x z ≤ T y z := by
  rw [h.comm x z, h.comm y z]
  exact h.mono _ hxy

theorem BasicN.extendAssoc {T : Op} (h : BasicN T)
    (a : ∀ x y z, x < 1 → y < 1 → z < 1 → T (T x y) z = T x (T y z)) : Assoc T := by
  intro x y z
  rcases (uHigh x).eq_or_lt with rfl | hx
  · rw [h.oneLeft, h.oneLeft]
  rcases (uHigh y).eq_or_lt with rfl | hy
  · rw [h.one, h.oneLeft]
  rcases (uHigh z).eq_or_lt with rfl | hz
  · rw [h.one, h.one]
  exact a x y z hx hy hz

def powerT (T : Op) (x : U) : ℕ → U
  | 0 => 1
  | n + 1 => T (powerT T x n) x

def ArchT (T : Op) : Prop := ∀ x y : U, 0 < x → x < 1 → 0 < y → y < 1 →
    ∃ n : ℕ, 0 < n ∧ powerT T x n < y

def StrictT (T : Op) : Prop := ∀ x : U, 0 < x → StrictMono (T x)

def Below (T : Op) : Prop := ∀ x y : U, 0 < x → x < 1 → 0 < y → y < 1 →
    T x y < min x y

theorem archBelow {T : Op} (h : NormT T) (a : ArchT T) : Below T := by
  have aux (x y : U) (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1) :
      T x y < x := by
    apply lt_of_le_of_ne (h.first _ _)
    intro he
    obtain ⟨n, _, hn⟩ := a y x hy hy' hx hx'
    have e (k) : T x (powerT T y k) = x := by
      induction k with
      | zero => exact h.one x
      | succ k ih => rw [powerT, ← h.assoc, ih, he]
    exact (not_le.mpr hn) ((e n).symm.le.trans (h.second _ _))
  intro x y hx hx' hy hy'
  refine lt_min (aux x y hx hx' hy hy') ?_
  rw [h.comm]
  exact aux y x hy hy' hx hx'

theorem strictBelow {T : Op} (h : BasicN T) (s : StrictT T) : Below T := by
  intro x y hx hx' hy hy'
  refine lt_min ((s x hx hy').trans_eq (h.one _)) ?_
  rw [h.comm]
  exact (s y hy hx').trans_eq (h.one _)

noncomputable def rankN (n : ℕ) (x : U) : ℕ := ⌊(n : ℝ) * x.val⌋₊

theorem rankN_le (n : ℕ) (x : U) : rankN n x ≤ n := by
  have h := Nat.floor_mono (mul_le_mul_of_nonneg_left x.property.2 (Nat.cast_nonneg n))
  simpa [rankN] using h

theorem rankN_lt {n : ℕ} (hn : 0 < n) {x : U} (hx : x < 1) : rankN n x < n := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (Nat.floor_lt (mul_nonneg h.le x.property.1)).mpr
  simpa using mul_lt_mul_of_pos_left (show x.val < 1 from hx) h

noncomputable def tick (n k : ℕ) : U :=
  ⟨min ((k : ℝ) / n) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩

theorem val_tick {n k : ℕ} (hk : k ≤ n) : (tick n k).val = (k : ℝ) / n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst n
    simp [tick]
  apply min_eq_left
  apply (div_le_iff₀ (show 0 < (n : ℝ) by positivity)).mpr
  simpa using (show (k : ℝ) ≤ n by exact_mod_cast hk)

def Grid (n : ℕ) (x : U) : Prop := ∃ k : ℕ, k ≤ n ∧ x.val = (k : ℝ) / n

noncomputable def dn (n : ℕ) (x : U) : U := tick n (rankN n x)

theorem val_dn (n : ℕ) (x : U) : (dn n x).val = (rankN n x : ℝ) / n :=
  val_tick (rankN_le n x)

theorem dn_grid (n : ℕ) (x : U) : Grid n (dn n x) :=
  ⟨rankN n x, rankN_le n x, val_dn n x⟩

theorem dn_mono (n : ℕ) : Monotone (dn n) := by
  intro x y h
  have h' : rankN n x ≤ rankN n y :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (show x.val ≤ y.val from h) (Nat.cast_nonneg n))
  change (dn n x).val ≤ (dn n y).val
  rw [val_dn, val_dn]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h') (Nat.cast_nonneg _)

theorem dn_le {n : ℕ} (hn : 0 < n) (x : U) : dn n x ≤ x := by
  change (dn n x).val ≤ x.val
  rw [val_dn, div_le_iff₀ (show 0 < (n : ℝ) by positivity), mul_comm]
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) x.property.1)

theorem dn_next {n : ℕ} (hn : 0 < n) (x : U) :
    x.val < ((rankN n x : ℝ) + 1) / n := by
  rw [lt_div_iff₀ (show 0 < (n : ℝ) by positivity), mul_comm]
  exact Nat.lt_floor_add_one _

theorem rank_cell {n k : ℕ} (hn : 0 < n) {x : U} :
    rankN n x = k ↔ (k : ℝ) / n ≤ x.val ∧ x.val < ((k : ℝ) + 1) / n := by
  have h : 0 < (n : ℝ) := by positivity
  unfold rankN
  rw [Nat.floor_eq_iff (mul_nonneg h.le x.property.1), div_le_iff₀ h, lt_div_iff₀ h,
    mul_comm x.val]

theorem dn_cell {n k : ℕ} (hn : 0 < n) {x : U} (lo : (k : ℝ) / n ≤ x.val)
    (hi : x.val < ((k : ℝ) + 1) / n) : dn n x = tick n k := by
  rw [dn, (rank_cell hn).2 ⟨lo, hi⟩]

theorem Grid.fixed {n : ℕ} (hn : 0 < n) {x : U} (hx : Grid n x) : dn n x = x := by
  obtain ⟨k, hk, e⟩ := hx
  have h : 0 < (n : ℝ) := by positivity
  have he := dn_cell hn (k := k) (x := x) e.ge (by
    rw [e]
    exact div_lt_div_of_pos_right (lt_add_one _) h)
  rw [he]
  exact Subtype.ext ((val_tick hk).trans e.symm)

theorem grid_iff {n : ℕ} (hn : 0 < n) (x : U) : Grid n x ↔ dn n x = x := by
  refine ⟨Grid.fixed hn, fun he => ?_⟩
  exact he ▸ dn_grid n x

theorem tick_lt {n k : ℕ} (hk : k < n) : tick n k < 1 := by
  change (tick n k).val < 1
  have h : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hk
  rw [val_tick hk.le, div_lt_iff₀ h, one_mul]
  exact_mod_cast hk

theorem tick_pos {n k : ℕ} (hn : 0 < n) (hk : 0 < k) : 0 < tick n k := by
  change (0 : ℝ) < min ((k : ℝ) / n) 1
  exact lt_min (by positivity) zero_lt_one

theorem tick_zero (n : ℕ) : tick n 0 = 0 := by
  apply Subtype.ext
  change (tick n 0).val = 0
  rw [val_tick (Nat.zero_le _)]
  simp

theorem tick_grid {n k : ℕ} (hk : k ≤ n) : Grid n (tick n k) :=
  ⟨k, hk, val_tick hk⟩

theorem zero_grid (n : ℕ) : Grid n 0 := tick_zero n ▸ tick_grid (Nat.zero_le n)

theorem one_grid {n : ℕ} (hn : 0 < n) : Grid n 1 := by
  refine ⟨n, le_rfl, ?_⟩
  exact (div_self (show (n : ℝ) ≠ 0 by positivity)).symm

theorem dn_zero {n : ℕ} (hn : 0 < n) {x : U} (h : x.val < 1 / (n : ℝ)) : dn n x = 0 := by
  rw [dn_cell (k := 0) hn (by simpa using x.property.1) (by simpa using h), tick_zero]

theorem dn_right {n : ℕ} (hn : 0 < n) (x : U) : ContinuousWithinAt (dn n) (Ici x) x := by
  refine (continuousWithinAt_const (b := dn n x)).congr_of_eventuallyEq ?_ rfl
  have near : ∀ᶠ y : U in 𝓝[≥] x, y.val < ((rankN n x : ℝ) + 1) / n :=
    (continuous_subtype_val.continuousWithinAt).eventually (gt_mem_nhds (dn_next hn x))
  filter_upwards [near, self_mem_nhdsWithin] with y hy hy'
  have e : (rankN n x : ℝ) / n ≤ y.val := by
    rw [← val_dn]
    exact (dn_le hn x).trans (show x ≤ y from hy')
  exact dn_cell hn e hy

noncomputable def capOne (F : Op) : Op :=
  fun x y => if x < 1 ∧ y < 1 then F x y else min x y

theorem cap_mid (F : Op) {x y : U} (hx : x < 1) (hy : y < 1) : capOne F x y = F x y :=
  ite_eq_left ⟨hx, hy⟩

theorem cap_one (F : Op) (x : U) : capOne F x 1 = x := by
  rw [capOne, ite_eq_right (by simp), min_eq_left (uHigh x)]

theorem cap_other (F : Op) (x : U) : capOne F 1 x = x := by
  rw [capOne, ite_eq_right (by simp), min_eq_right (uHigh x)]

theorem cap_basic {F : Op} (c : ∀ x y, F x y = F y x)
    (m : ∀ x, Monotone (F x)) (b : ∀ x y, F x y ≤ x) : BasicN (capOne F) := by
  refine ⟨?_, ?_, cap_one F⟩
  · intro x y
    rw [capOne, capOne, c, min_comm]
    simp only [and_comm]
  intro x y z hyz
  rcases (uHigh x).eq_or_lt with rfl | hx
  · rwa [cap_other, cap_other]
  rcases (uHigh z).eq_or_lt with rfl | hz
  · rw [cap_one]
    rcases (uHigh y).eq_or_lt with rfl | hy
    · rw [cap_one]
    rw [cap_mid _ hx hy]
    exact b _ _
  rw [cap_mid _ hx (hyz.trans_lt hz), cap_mid _ hx hz]
  exact m _ hyz

noncomputable def disc (n : ℕ) (T : Op) : Op :=
  capOne (fun x y => dn n (T (dn n x) (dn n y)))

theorem disc_mid {n : ℕ} {T : Op} {x y : U} (hx : x < 1) (hy : y < 1) :
    disc n T x y = dn n (T (dn n x) (dn n y)) := cap_mid _ hx hy

theorem disc_basic {T : Op} {n : ℕ} (hn : 0 < n) (h : BasicN T) : BasicN (disc n T) := by
  apply cap_basic
  · intro x y
    rw [h.comm]
  · intro x y z hyz
    exact dn_mono _ (h.mono _ (dn_mono _ hyz))
  intro x y
  exact (dn_le hn _).trans ((h.first _ _).trans (dn_le hn _))

def ClosedGrid (n : ℕ) (T : Op) : Prop :=
  ∀ x y, Grid n x → Grid n y → Grid n (T x y)

def DiscreteN (n : ℕ) (T : Op) : Prop :=
  ClosedGrid n T ∧
  (∀ x y, Grid n x → Grid n y → T x y = T y x) ∧
  (∀ x y z, Grid n x → Grid n y → Grid n z → T (T x y) z = T x (T y z)) ∧
  (∀ x y z, Grid n x → Grid n y → Grid n z → y ≤ z → T x y ≤ T x z) ∧
  (∀ x, Grid n x → T x 1 = x ∧ T 1 x = x)

theorem grid_disc {n : ℕ} {T : Op} (hn : 0 < n) (h : BasicN T) {x y : U}
    (gx : Grid n x) (gy : Grid n y) : disc n T x y = dn n (T x y) := by
  have b := disc_basic hn h
  rcases (uHigh x).eq_or_lt with rfl | hx
  · rw [b.oneLeft, h.oneLeft, gy.fixed hn]
  rcases (uHigh y).eq_or_lt with rfl | hy
  · rw [b.one, h.one, gx.fixed hn]
  rw [disc_mid hx hy, gx.fixed hn, gy.fixed hn]

theorem disc_restrict {n : ℕ} {T : Op} (hn : 0 < n) (h : BasicN T) {x y : U}
    (hx : x < 1) (hy : y < 1) :
    disc n T x y = disc n T (dn n x) (dn n y) := by
  rw [grid_disc hn h (dn_grid n x) (dn_grid n y), disc_mid hx hy]

theorem disc_iff {n : ℕ} {T : Op} (hn : 0 < n) (h : BasicN T) :
    Assoc (disc n T) ↔ DiscreteN n (disc n T) := by
  have b := disc_basic hn h
  have c : ClosedGrid n (disc n T) := by
    intro x y gx gy
    rw [grid_disc hn h gx gy]
    exact dn_grid _ _
  constructor
  · intro a
    exact ⟨c, fun x y _ _ => b.comm x y, fun x y z _ _ _ => a x y z,
      fun x y z _ _ _ hyz => b.mono x hyz, fun x _ => ⟨b.one x, b.oneLeft x⟩⟩
  intro q
  apply b.extendAssoc
  intro x y z hx hy hz
  rw [disc_restrict hn h ((b.first x y).trans_lt hx) hz,
      disc_restrict hn h hx ((b.first y z).trans_lt hy),
      disc_restrict hn h hx hy, disc_restrict hn h hy hz,
      (c _ _ (dn_grid n x) (dn_grid n y)).fixed hn,
      (c _ _ (dn_grid n y) (dn_grid n z)).fixed hn]
  exact q.2.2.1 _ _ _ (dn_grid n x) (dn_grid n y) (dn_grid n z)

theorem disc_closed {n : ℕ} {T : Op} (hn : 0 < n) (h : NormT T)
    (c : ClosedGrid n T) : NormT (disc n T) := by
  refine ⟨disc_basic hn h.toBasicN, ?_⟩
  have q : ∀ x y, Grid n x → Grid n y → disc n T x y = T x y := by
    intro x y gx gy
    rw [grid_disc hn h.toBasicN gx gy, (c x y gx gy).fixed hn]
  have b := disc_basic hn h.toBasicN
  apply (disc_iff hn h.toBasicN).2
  refine ⟨?_, fun x y _ _ => b.comm x y, ?_, fun x _ _ _ _ _ hyz => b.mono x hyz,
    fun x _ => ⟨b.one x, b.oneLeft x⟩⟩
  · intro x y gx gy
    rw [q _ _ gx gy]
    exact c _ _ gx gy
  intro x y z gx gy gz
  rw [q _ _ gx gy, q _ _ gy gz, q _ _ (c _ _ gx gy) gz, q _ _ gx (c _ _ gy gz), h.assoc]

def Tiny (n : ℕ) (T : Op) : Prop :=
  ∀ i j : ℕ, i < n → j < n → (T (tick n i) (tick n j)).val < 2 / (n : ℝ)

theorem belowAux {T : Op} (h : BasicN T) (b : Below T) {x y : U} {r : ℝ}
    (hr : 0 < r) (hx : x < 1) (hy : y < 1) (hxr : x.val ≤ r) : (T x y).val < r := by
  rcases (uLow x).eq_or_lt with e | e
  · rw [← e, h.zero]
    exact hr
  rcases (uLow y).eq_or_lt with f | f
  · rw [← f, h.comm, h.zero]
    exact hr
  exact lt_of_lt_of_le (show (T x y).val < x.val from
    (b x y e hx f hy).trans_le (min_le_left _ _)) hxr

theorem dn_tiny {n : ℕ} (hn : 0 < n) {x : U} (hx : x.val < 2 / (n : ℝ)) :
    dn n x = 0 ∨ dn n x = tick n 1 := by
  have h : rankN n x < 2 := by
    apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) x.property.1)).mpr
    rw [mul_comm]
    simpa using (lt_div_iff₀ (show 0 < (n : ℝ) by positivity)).mp hx
  have h' : rankN n x = 0 ∨ rankN n x = 1 := by omega
  rcases h' with e | e
  · exact Or.inl (by rw [dn, e, tick_zero])
  exact Or.inr (by rw [dn, e])

theorem disc_tiny {n : ℕ} (hn : 0 < n) {T : Op} (a : Tiny n T) {x y : U}
    (hx : x < 1) (hy : y < 1) : disc n T x y = 0 ∨ disc n T x y = tick n 1 := by
  rw [disc_mid hx hy]
  exact dn_tiny hn (a _ _ (rankN_lt hn hx) (rankN_lt hn hy))

theorem collapse {n : ℕ} (hn : 0 < n) {T : Op} (h : BasicN T) (b : Below T)
    (a : Tiny n T) {x y z : U} (hx : x < 1) (hy : y < 1) (hz : z < 1) :
    disc n T (disc n T x y) z = 0 := by
  have k := disc_basic hn h
  have hv : (disc n T x y).val ≤ 1 / (n : ℝ) := by
    rcases disc_tiny hn a hx hy with e | e
    · rw [e]
      exact (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
    rw [e, val_tick (show 1 ≤ n by omega), Nat.cast_one]
  have q := (k.first x y).trans_lt hx
  rw [disc_mid q hz]
  apply dn_zero hn
  exact belowAux h b (by positivity) ((dn_le hn _).trans_lt q)
    ((dn_le hn _).trans_lt hz) ((show (dn n (disc n T x y)).val ≤ (disc n T x y).val
      from dn_le hn _).trans hv)

theorem tinyNorm {n : ℕ} (hn : 0 < n) {T : Op} (h : BasicN T) (b : Below T)
    (a : Tiny n T) : NormT (disc n T) := by
  have k := disc_basic hn h
  refine ⟨k, k.extendAssoc ?_⟩
  intro x y z hx hy hz
  rw [collapse hn h b a hx hy hz, k.comm x, collapse hn h b a hy hz hx]

theorem tiny_small {n : ℕ} (hn : 0 < n) (hs : n ≤ 3) {T : Op}
    (h : BasicN T) (b : Below T) : Tiny n T := by
  intro i j hi hj
  apply belowAux h b (by positivity) (tick_lt hi) (tick_lt hj)
  rw [val_tick hi.le]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast (show i ≤ 2 by omega)

theorem anyBelow {T : Op} (h : NormT T) (a : Below T ∨ ArchT T ∨ StrictT T) :
    Below T := a.elim id (fun e => e.elim (archBelow h) (strictBelow h.toBasicN))

abbrev Gen := U → ℝ≥0∞

structure AddGen (T : Op) (t : Gen) : Prop where
  anti : StrictAnti t
  one : t 1 = 0
  add : ∀ x y, t (T x y) = min (t 0) (t x + t y)

theorem AddGen.fin {T : Op} {t : Gen} (g : AddGen T t) {x : U} (hx : 0 < x) :
    t x ≠ ∞ := ne_top_of_lt (g.anti hx)

theorem AddGen.pos {T : Op} {t : Gen} (g : AddGen T t) {x : U} (hx : x < 1) :
    0 < t x := g.one ▸ g.anti hx

theorem AddGen.below {T : Op} {t : Gen} (h : BasicN T) (g : AddGen T t) : Below T := by
  have q (x y : U) (hx : 0 < x) (hy : y < 1) : T x y < x := by
    apply g.anti.lt_iff_gt.mp
    rw [g.add]
    exact lt_min (g.anti hx)
      ((add_zero (t x)).symm.trans_lt (ENNReal.add_lt_add_left (g.fin hx) (g.pos hy)))
  intro x y hx hx' hy hy'
  refine lt_min (q x y hx hy') ?_
  rw [h.comm]
  exact q y x hy hx'

def GenTiny (n : ℕ) (t : Gen) : Prop :=
  ∀ i j : ℕ, i < n → j < n → ∃ w : U, w.val < 2 / (n : ℝ) ∧
    t (tick n i) + t (tick n j) = t w

theorem AddGen.tiny {n : ℕ} {T : Op} {t : Gen} (g : AddGen T t)
    (a : GenTiny n t) : Tiny n T := by
  intro i j hi hj
  obtain ⟨w, hw, e⟩ := a i j hi hj
  have he : T (tick n i) (tick n j) = w := by
    apply g.anti.injective
    rw [g.add, e, min_eq_right (g.anti.antitone (uLow w))]
  rwa [he]

theorem AddGen.pow {T : Op} {t : Gen} (g : AddGen T t) (x : U) (n : ℕ) :
    t (powerT T x n) = min (t 0) (n • t x) := by
  induction n with
  | zero => rw [powerT, g.one, zero_smul, min_eq_right zero_le]
  | succ n ih =>
    rw [powerT, g.add, ih, succ_nsmul, ← min_add_add_right, ← min_assoc,
      min_eq_left le_self_add]

theorem AddGen.arch {T : Op} {t : Gen} (g : AddGen T t) : ArchT T := by
  intro x y hx hx' hy _
  have p := ENNReal.toReal_pos (g.pos hx').ne' (g.fin hx)
  obtain ⟨m, hm⟩ := exists_nat_gt ((t y).toReal / (t x).toReal)
  refine ⟨m + 1, by omega, g.anti.lt_iff_gt.mp ?_⟩
  rw [g.pow]
  refine lt_min (g.anti hy) ?_
  by_contra! e
  have he := ENNReal.toReal_mono (g.fin hy) e
  rw [ENNReal.toReal_nsmul, nsmul_eq_mul, Nat.cast_succ] at he
  linarith [(div_lt_iff₀ p).mp hm]

noncomputable def productN : Op := fun x y => x * y

theorem norm_product : NormT productN := by
  refine ⟨⟨mul_comm, ?_, mul_one⟩, mul_assoc⟩
  intro x y z hyz
  exact mul_le_mul_of_nonneg_left (show y.val ≤ z.val from hyz) x.property.1

theorem strict_product : StrictT productN := by
  intro x hx y z hyz
  exact mul_lt_mul_of_pos_left (show y.val < z.val from hyz) (show (0 : ℝ) < x.val from hx)

theorem arch_dom_product {T : Op} (h : ∀ x y, T x y ≤ productN x y) : ArchT T := by
  intro x y _ hx' hy hy'
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < y.val from hy)
    (show x.val < 1 from hx')
  have h0 : 0 < n := Nat.pos_of_ne_zero (by
    intro e
    rw [e, pow_zero] at hn
    exact hn.not_ge y.property.2)
  have q (m : ℕ) : (powerT T x m).val ≤ x.val ^ m := by
    induction m with
    | zero => rw [powerT, pow_zero]; exact le_rfl
    | succ m ih =>
      rw [powerT, pow_succ]
      exact le_trans (show (T (powerT T x m) x).val ≤ (powerT T x m).val * x.val
        from h _ _) (mul_le_mul_of_nonneg_right ih x.property.1)
  exact ⟨n, h0, (q n).trans_lt hn⟩

theorem arch_product : ArchT productN := arch_dom_product (fun _ _ => le_rfl)

noncomputable def highP (n : ℕ) := tick n (n - 1)
noncomputable def nextP (n : ℕ) := tick n (n - 2)
noncomputable def twoP (n : ℕ) := tick n 2
noncomputable def lowP (n : ℕ) := tick n 1

def Crosses (n : ℕ) (T : Op) : Prop :=
  nextP n ≤ T (highP n) (highP n) ∧ lowP n ≤ T (nextP n) (twoP n)

theorem tick_step {n k : ℕ} (hk : k < n) {x : U}
    (lo : tick n k ≤ x) (hi : x < tick n (k + 1)) : dn n x = tick n k := by
  apply dn_cell (Nat.zero_lt_of_lt hk)
  · rw [← val_tick hk.le]
    exact lo
  change x.val < (tick n (k + 1)).val at hi
  rwa [val_tick (show k + 1 ≤ n by omega), Nat.cast_succ] at hi

theorem cross_witness {T : Op} {n : ℕ} (hn : 4 ≤ n) (h : BasicN T)
    (b : Below T) (q : Crosses n T) :
    disc n T (highP n) (highP n) = nextP n ∧
    disc n T (nextP n) (twoP n) = lowP n ∧
    disc n T (highP n) (twoP n) = lowP n ∧
    disc n T (highP n) (lowP n) = 0 := by
  have h0 : 0 < n := by omega
  have ph : 0 < highP n := tick_pos h0 (by omega)
  have pn : 0 < nextP n := tick_pos h0 (by omega)
  have pt : 0 < twoP n := tick_pos h0 (by omega)
  have pl : 0 < lowP n := tick_pos h0 (by omega)
  have th : highP n < 1 := tick_lt (by omega)
  have tn : nextP n < 1 := tick_lt (by omega)
  have tt : twoP n < 1 := tick_lt (by omega)
  have tl : lowP n < 1 := tick_lt (by omega)
  have gh : Grid n (highP n) := tick_grid (by omega)
  have gn : Grid n (nextP n) := tick_grid (by omega)
  have gt : Grid n (twoP n) := tick_grid (by omega)
  have gl : Grid n (lowP n) := tick_grid (by omega)
  have nh : nextP n ≤ highP n := by
    change (tick n (n - 2)).val ≤ (tick n (n - 1)).val
    rw [val_tick (by omega), val_tick (by omega)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (show n - 2 ≤ n - 1 by omega)
  rw [grid_disc h0 h gh gh, grid_disc h0 h gn gt, grid_disc h0 h gh gt, grid_disc h0 h gh gl]
  refine ⟨tick_step (by omega) q.1 ?_, tick_step (by omega) q.2 ?_,
    tick_step (by omega) (q.2.trans (h.left nh _)) ?_, ?_⟩
  · rw [show n - 2 + 1 = n - 1 by omega]
    exact (b _ _ ph th ph th).trans_le (min_le_left _ _)
  · exact (b _ _ pn tn pt tt).trans_le (min_le_right _ _)
  · exact (b _ _ ph th pt tt).trans_le (min_le_right _ _)
  · rw [← tick_zero n]
    exact tick_step h0 (by rw [tick_zero]; exact uLow _)
      ((b _ _ ph th pl tl).trans_le (min_le_right _ _))

theorem cross_fails {T : Op} {n : ℕ} (hn : 4 ≤ n) (h : BasicN T)
    (b : Below T) (q : Crosses n T) : ¬ Assoc (disc n T) := by
  intro a
  obtain ⟨r, s, v, w⟩ := cross_witness hn h b q
  have e := a (highP n) (highP n) (twoP n)
  rw [r, s, v, w] at e
  exact (tick_pos (show 0 < n by omega) (show 0 < (1 : ℕ) by omega)).ne' e

theorem high_val {n : ℕ} (hn : 4 ≤ n) : (highP n).val = ((n : ℝ) - 1) / n := by
  rw [highP, val_tick (by omega), Nat.cast_sub (by omega), Nat.cast_one]

theorem next_val {n : ℕ} (hn : 4 ≤ n) : (nextP n).val = ((n : ℝ) - 2) / n := by
  rw [nextP, val_tick (by omega), Nat.cast_sub (by omega), Nat.cast_ofNat]

theorem low_val {n : ℕ} (hn : 4 ≤ n) : (lowP n).val = 1 / (n : ℝ) := by
  rw [lowP, val_tick (by omega), Nat.cast_one]

theorem two_val {n : ℕ} (hn : 4 ≤ n) : (twoP n).val = 2 / (n : ℝ) := by
  rw [twoP, val_tick (by omega), Nat.cast_ofNat]

theorem product_cross {n : ℕ} (hn : 4 ≤ n) : Crosses n productN := by
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by linarith
  constructor
  · change (nextP n).val ≤ (highP n).val * (highP n).val
    rw [high_val hn, next_val hn]
    field_simp
    nlinarith
  change (lowP n).val ≤ (nextP n).val * (twoP n).val
  rw [next_val hn, two_val hn, low_val hn]
  field_simp
  linarith

theorem product_fails {n : ℕ} (hn : 4 ≤ n) : ¬ Assoc (disc n productN) :=
  cross_fails hn norm_product.toBasicN (strictBelow norm_product.toBasicN strict_product)
    (product_cross hn)

theorem product_small {n : ℕ} (hn : 0 < n) (hs : n ≤ 3) :
    NormT (disc n productN) :=
  tinyNorm hn norm_product.toBasicN (strictBelow norm_product.toBasicN strict_product)
    (tiny_small hn hs norm_product.toBasicN (strictBelow norm_product.toBasicN strict_product))

def claim_1 : Prop :=
  (∀ (n : ℕ) (T : Op), 0 < n → NormT T → BasicN (disc n T)) ∧
  (∃ (n : ℕ) (T : Op), 0 < n ∧ NormT T ∧ ¬ Assoc (disc n T))

theorem prove_claim_1 : claim_1 :=
  ⟨fun _ _ hn h => disc_basic hn h.toBasicN,
    4, productN, by decide, norm_product, product_fails le_rfl⟩

def claim_2 : Prop := ∀ (n : ℕ) (T : Op), 0 < n → NormT T → Below T →
    Tiny n T → NormT (disc n T)

theorem prove_claim_2 : claim_2 := fun _ _ hn h b a => tinyNorm hn h.toBasicN b a

def claim_3 : Prop := ∀ (n : ℕ) (T : Op), 0 < n → NormT T →
    (ArchT T → Tiny n T → NormT (disc n T)) ∧
    (StrictT T → Tiny n T → NormT (disc n T)) ∧
    (∀ t : Gen, AddGen T t → GenTiny n t → NormT (disc n T))

theorem prove_claim_3 : claim_3 := by
  intro n T hn h
  exact ⟨fun a => tinyNorm hn h.toBasicN (archBelow h a),
    fun s => tinyNorm hn h.toBasicN (strictBelow h.toBasicN s),
    fun _ g a => tinyNorm hn h.toBasicN (g.below h.toBasicN) (g.tiny a)⟩

def claim_4 : Prop := ∀ T : Op, NormT T → (Below T ∨ ArchT T ∨ StrictT T) →
    NormT (disc 2 T) ∧ NormT (disc 3 T)

theorem prove_claim_4 : claim_4 := by
  intro T h a
  have b := anyBelow h a
  have aux {n : ℕ} (hn : 0 < n) (hs : n ≤ 3) :=
    tinyNorm hn h.toBasicN b (tiny_small hn hs h.toBasicN b)
  exact ⟨aux (by decide) (by decide), aux (by decide) (by decide)⟩

def IsCont (T : Op) : Prop := Continuous (fun p : U × U => T p.1 p.2)

structure PartI where
  a : U
  e : U
  op : Op
  pos : a < e

def PartI.seg (C : PartI) : Set U := Icc C.a C.e

noncomputable def PartI.phi (C : PartI) (x : U) : U :=
  projIcc 0 1 zero_le_one ((x.val - C.a.val) / (C.e.val - C.a.val))

theorem PartI.width (C : PartI) : (0 : ℝ) < C.e.val - C.a.val :=
  sub_pos.mpr C.pos

theorem PartI.val_phi {C : PartI} {x : U} (hx : x ∈ C.seg) :
    (C.phi x).val = (x.val - C.a.val) / (C.e.val - C.a.val) := by
  have h1 : C.a.val ≤ x.val := hx.1
  have h2 : x.val ≤ C.e.val := hx.2
  have hr : (x.val - C.a.val) / (C.e.val - C.a.val) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr h1) C.width.le, ?_⟩
    rw [div_le_iff₀ C.width, one_mul]
    exact sub_le_sub_right h2 _
  rw [phi, projIcc_of_mem zero_le_one hr]

theorem PartI.a_mem (C : PartI) : C.a ∈ C.seg := ⟨le_rfl, C.pos.le⟩
theorem PartI.e_mem (C : PartI) : C.e ∈ C.seg := ⟨C.pos.le, le_rfl⟩

theorem PartI.phi_a (C : PartI) : C.phi C.a = 0 := by
  apply Subtype.ext
  rw [val_phi C.a_mem, sub_self, zero_div]
  rfl

theorem PartI.phi_e (C : PartI) : C.phi C.e = 1 := by
  apply Subtype.ext
  rw [val_phi C.e_mem, div_self C.width.ne']
  rfl

theorem PartI.le_phi {C : PartI} {x y : U} (hx : x ∈ C.seg) (hy : y ∈ C.seg) :
    C.phi x ≤ C.phi y ↔ x ≤ y := by
  change (C.phi x).val ≤ (C.phi y).val ↔ x.val ≤ y.val
  rw [val_phi hx, val_phi hy, div_le_div_iff_of_pos_right C.width, sub_le_sub_iff_right]

theorem PartI.eq_phi {C : PartI} {x y : U} (hx : x ∈ C.seg) (hy : y ∈ C.seg) :
    C.phi x = C.phi y ↔ x = y := by
  rw [le_antisymm_iff, le_phi hx hy, le_phi hy hx, le_antisymm_iff]

structure SumRep (T : Op) (D : Set PartI) (P : Op → Prop) (outside : Op) : Prop where
  populated : D.Nonempty
  spaced : ∀ C ∈ D, ∀ E ∈ D, C ≠ E → C.e ≤ E.a ∨ E.e ≤ C.a
  part : ∀ C ∈ D, P C.op
  inside : ∀ C ∈ D, ∀ x y, x ∈ C.seg → y ∈ C.seg →
    T x y ∈ C.seg ∧ C.phi (T x y) = C.op (C.phi x) (C.phi y)
  rest : ∀ x y, (¬ ∃ C ∈ D, x ∈ C.seg ∧ y ∈ C.seg) → T x y = outside x y

def ContArchN (T : Op) : Prop := NormT T ∧ IsCont T ∧ ArchT T

def OrdN (T : Op) (D : Set PartI) : Prop := SumRep T D ContArchN min

def CompatibleGrid (n : ℕ) (D : Set PartI) (p : U → Prop) : Prop :=
  ∀ C ∈ D, ∀ x y, Grid n x → Grid n y → p x → p y → x ∈ C.seg → y ∈ C.seg →
    ∃ z, Grid n z ∧ p z ∧ z ∈ C.seg ∧ C.op (C.phi x) (C.phi y) = C.phi z

theorem OrdN.comm {T : Op} {D : Set PartI} (r : OrdN T D) (x y : U) : T x y = T y x := by
  by_cases p : ∃ C ∈ D, x ∈ C.seg ∧ y ∈ C.seg
  · obtain ⟨C, hC, hx, hy⟩ := p
    obtain ⟨h, e⟩ := r.inside C hC x y hx hy
    obtain ⟨h', e'⟩ := r.inside C hC y x hy hx
    apply (PartI.eq_phi h h').mp
    rw [e, e', (r.part C hC).1.comm]
  have q : ¬ ∃ C ∈ D, y ∈ C.seg ∧ x ∈ C.seg := by
    rintro ⟨C, hC, hy, hx⟩
    exact p ⟨C, hC, hx, hy⟩
  rw [r.rest _ _ p, r.rest _ _ q, min_comm]

theorem OrdN.first {T : Op} {D : Set PartI} (r : OrdN T D) (x y : U) : T x y ≤ x := by
  by_cases p : ∃ C ∈ D, x ∈ C.seg ∧ y ∈ C.seg
  · obtain ⟨C, hC, hx, hy⟩ := p
    obtain ⟨h, e⟩ := r.inside C hC x y hx hy
    apply (PartI.le_phi h hx).mp
    rw [e]
    exact (r.part C hC).1.first _ _
  rw [r.rest _ _ p]
  exact min_le_left _ _

theorem OrdN.second {T : Op} {D : Set PartI} (r : OrdN T D) (x y : U) : T x y ≤ y := by
  rw [r.comm]
  exact r.first _ _

theorem OrdN.mono {T : Op} {D : Set PartI} (r : OrdN T D) (x : U) : Monotone (T x) := by
  intro y z hyz
  by_cases p : ∃ C ∈ D, x ∈ C.seg ∧ z ∈ C.seg
  · obtain ⟨C, hC, hx, hz⟩ := p
    obtain ⟨h, e⟩ := r.inside C hC x z hx hz
    rcases le_total y C.a with hy | hy
    · exact (r.second _ _).trans (hy.trans h.1)
    have hy' : y ∈ C.seg := ⟨hy, hyz.trans hz.2⟩
    obtain ⟨h', e'⟩ := r.inside C hC x y hx hy'
    apply (PartI.le_phi h' h).mp
    rw [e', e]
    exact (r.part C hC).1.mono _ ((PartI.le_phi hy' hz).mpr hyz)
  rw [r.rest _ _ p]
  exact le_min (r.first _ _) ((r.second _ _).trans hyz)

theorem OrdN.endRight {T : Op} {D : Set PartI} (r : OrdN T D) {C : PartI}
    (hc : C ∈ D) {x : U} (hx : x ∈ C.seg) : T x C.e = x := by
  obtain ⟨h, e⟩ := r.inside C hc _ _ hx C.e_mem
  apply (PartI.eq_phi h hx).mp
  rw [e, C.phi_e, (r.part C hc).1.one]

theorem OrdN.endLeft {T : Op} {D : Set PartI} (r : OrdN T D) {C : PartI}
    (hc : C ∈ D) {x : U} (hx : x ∈ C.seg) : T C.a x = C.a := by
  obtain ⟨h, e⟩ := r.inside C hc _ _ C.a_mem hx
  apply (PartI.eq_phi h C.a_mem).mp
  rw [e, C.phi_a, (r.part C hc).1.zero]

theorem OrdN.above {T : Op} {D : Set PartI} (r : OrdN T D) {C : PartI}
    (hc : C ∈ D) {x z : U} (hx : x ∈ C.seg) (hz : C.e ≤ z) : T x z = x :=
  le_antisymm (r.first _ _) ((r.endRight hc hx).symm.le.trans (r.mono _ hz))

theorem OrdN.below {T : Op} {D : Set PartI} (r : OrdN T D) {C : PartI}
    (hc : C ∈ D) {x z : U} (hx : x ∈ C.seg) (hz : z ≤ C.a) : T z x = z := by
  by_cases q : ∃ E ∈ D, z ∈ E.seg ∧ x ∈ E.seg
  · obtain ⟨E, he, hze, hxe⟩ := q
    by_cases eq : C = E
    · subst E
      rw [hz.antisymm hze.1]
      exact r.endLeft hc hx
    rcases r.spaced C hc E he eq with l | l
    · exact False.elim (C.pos.not_ge (l.trans (hze.1.trans hz)))
    exact r.above he hze (l.trans hx.1)
  rw [r.rest _ _ q, min_eq_left (hz.trans hx.1)]

theorem OrdN.one {T : Op} {D : Set PartI} (r : OrdN T D) (x : U) : T x 1 = x := by
  by_cases q : ∃ E ∈ D, x ∈ E.seg ∧ (1 : U) ∈ E.seg
  · obtain ⟨E, he, hx, _⟩ := q
    exact r.above he hx (uHigh _)
  rw [r.rest _ _ q, min_eq_left (uHigh _)]

theorem OrdN.rotateIn {T : Op} {D : Set PartI} (r : OrdN T D) {C : PartI}
    (hc : C ∈ D) {x y : U} (hx : x ∈ C.seg) (hy : y ∈ C.seg) (z : U) :
    T (T x y) z = T (T x z) y := by
  obtain ⟨hxy, exy⟩ := r.inside C hc x y hx hy
  rcases le_total z C.a with hz | hz
  · rw [r.comm _ z, r.below hc hxy hz, r.comm x z, r.below hc hx hz, r.below hc hy hz]
  rcases le_total C.e z with hp | hp
  · rw [r.above hc hxy hp, r.above hc hx hp]
  have h : z ∈ C.seg := ⟨hz, hp⟩
  obtain ⟨hxz, exz⟩ := r.inside C hc x z hx h
  obtain ⟨l, el⟩ := r.inside C hc _ _ hxy h
  obtain ⟨s, es⟩ := r.inside C hc _ _ hxz hy
  have k := (r.part C hc).1
  apply (PartI.eq_phi l s).mp
  rw [el, es, exy, exz, k.assoc, k.assoc, k.comm (C.phi y) (C.phi z)]

theorem OrdN.rotate {T : Op} {D : Set PartI} (r : OrdN T D) (x y z : U) :
    T (T x y) z = T (T x z) y := by
  by_cases p : ∃ C ∈ D, x ∈ C.seg ∧ y ∈ C.seg
  · obtain ⟨C, hc, hx, hy⟩ := p
    exact r.rotateIn hc hx hy z
  by_cases q : ∃ C ∈ D, x ∈ C.seg ∧ z ∈ C.seg
  · obtain ⟨C, hc, hx, hz⟩ := q
    exact (r.rotateIn hc hx hz y).symm
  have e1 := r.rest _ _ p
  have e2 := r.rest _ _ q
  rw [e1, e2]
  rcases le_total x y with h | h <;> rcases le_total x z with k | k
  · rw [min_eq_left h, min_eq_left k, e1, e2, min_eq_left h, min_eq_left k]
  · rw [min_eq_left h, min_eq_right k, e2, min_eq_right k]
    have v : T z x = z := (r.comm z x).trans (e2.trans (min_eq_right k))
    exact le_antisymm (v.symm.le.trans (r.mono _ h)) (r.first z y)
  · rw [min_eq_right h, min_eq_left k, e1, min_eq_right h]
    have v : T y x = y := (r.comm y x).trans (e1.trans (min_eq_right h))
    exact (r.first _ _).antisymm (v.symm.le.trans (r.mono _ k))
  · rw [min_eq_right h, min_eq_right k, r.comm]

theorem OrdN.norm {T : Op} {D : Set PartI} (r : OrdN T D) : NormT T := by
  refine ⟨⟨r.comm, r.mono, r.one⟩, ?_⟩
  intro x y z
  rw [r.comm x y, r.rotate, r.comm (T y z)]

theorem sum_inner_grid {n : ℕ} {T : Op} {D : Set PartI} {P : Op → Prop}
    {M : Op} {p : U → Prop} (r : SumRep T D P M) (g : CompatibleGrid n D p)
    (hm : ClosedGrid n M) {x y : U} (gx : Grid n x) (gy : Grid n y) (px : p x)
    (py : p y) : Grid n (T x y) := by
  by_cases q : ∃ C ∈ D, x ∈ C.seg ∧ y ∈ C.seg
  · obtain ⟨C, hc, hx, hy⟩ := q
    obtain ⟨h, e⟩ := r.inside _ hc _ _ hx hy
    obtain ⟨z, gz, _, hz, he⟩ := g _ hc _ _ gx gy px py hx hy
    rwa [(PartI.eq_phi h hz).mp (e.trans he)]
  rw [r.rest x y q]
  exact hm _ _ gx gy

theorem min_grid (n : ℕ) : ClosedGrid n min := by
  intro x y gx gy
  rcases le_total x y with h | h
  · rwa [min_eq_left h]
  rwa [min_eq_right h]

theorem OrdN.closed {n : ℕ} {T : Op} {D : Set PartI}
    (r : OrdN T D) (g : CompatibleGrid n D (fun x => x < 1)) : ClosedGrid n T := by
  intro x y gx gy
  rcases (uHigh x).eq_or_lt with e | e
  · rwa [e, r.norm.oneLeft]
  rcases (uHigh y).eq_or_lt with f | f
  · rwa [f, r.one]
  exact sum_inner_grid r g (min_grid n) gx gy e f

def claim_5 : Prop := ∀ (n : ℕ) (T : Op) (D : Set PartI), 0 < n →
    OrdN T D → (∀ E, OrdN T E → E = D) →
    CompatibleGrid n D (fun x => x < 1) → NormT (disc n T)

theorem prove_claim_5 : claim_5 := fun _ _ _ hn r _ g =>
  disc_closed hn r.norm (r.closed g)

noncomputable def toU (x : ℝ) : U := projIcc 0 1 zero_le_one x

theorem toU_val (x : U) : toU x.val = x :=
  projIcc_of_mem zero_le_one x.property

theorem toU_mem {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : (toU x).val = x := by
  rw [toU, projIcc_of_mem zero_le_one h]

noncomputable def finiteGen (t : Gen) : Set ℝ :=
  if t 0 = ∞ then Ioc 0 1 else Icc 0 1

noncomputable def genVal (t : Gen) (x : ℝ) : ℝ := (t (toU x)).toReal

def ConvexGen (t : Gen) : Prop := ConvexOn ℝ (finiteGen t) (genVal t)

theorem finiteConvex (t : Gen) : Convex ℝ (finiteGen t) := by
  unfold finiteGen
  split
  · exact convex_Ioc _ _
  exact convex_Icc _ _

theorem mem_fin_pos (t : Gen) {x : ℝ} (h : x ∈ Ioc (0 : ℝ) 1) : x ∈ finiteGen t := by
  unfold finiteGen
  split
  · exact h
  exact ⟨h.1.le, h.2⟩

theorem fin_mem {t : Gen} {x : ℝ} (h : x ∈ finiteGen t) : x ∈ Icc (0 : ℝ) 1 := by
  unfold finiteGen at h
  split at h
  · exact ⟨h.1.le, h.2⟩
  exact h

theorem AddGen.mem {T : Op} {t : Gen} (g : AddGen T t) (x : U) :
    x.val ∈ finiteGen t ↔ t x ≠ ∞ := by
  rcases (uLow x).eq_or_lt with he | hp
  · rw [← he]
    change (0 : ℝ) ∈ finiteGen t ↔ t 0 ≠ ∞
    unfold finiteGen
    split <;> simp_all
  exact iff_of_true (mem_fin_pos t ⟨hp, x.property.2⟩) (g.fin hp)

theorem AddGen.anti_val {T : Op} {t : Gen} (g : AddGen T t) :
    StrictAntiOn (genVal t) (finiteGen t) := by
  intro x hx y hy hxy
  have h1 := toU_mem (fin_mem hx)
  have h2 := toU_mem (fin_mem hy)
  have f1 := (g.mem (toU x)).mp (h1.symm ▸ hx)
  have f2 := (g.mem (toU y)).mp (h2.symm ▸ hy)
  exact (ENNReal.toReal_lt_toReal f2 f1).2 (g.anti (show toU x < toU y from
    h1.trans_lt (hxy.trans_eq h2.symm)))

theorem genVal_val (t : Gen) (x : U) : genVal t x.val = (t x).toReal := by
  rw [genVal, toU_val]

def GenBound (n : ℕ) (t : Gen) : Prop :=
  t (nextP n) + t (twoP n) ≤ t (lowP n)

theorem AddGen.bound {T : Op} {t : Gen} (g : AddGen T t) {x y z : U}
    (e : t x + t y ≤ t z) : z ≤ T x y := by
  apply g.anti.le_iff_ge.mp
  rw [g.add]
  exact (min_le_right _ _).trans e

theorem AddGen.cross {T : Op} {t : Gen} (g : AddGen T t) {n : ℕ}
    (hn : 4 ≤ n) (c : ConvexGen t) (p : GenBound n t) : Crosses n T := by
  refine ⟨g.bound ?_, g.bound p⟩
  have h0 : 0 < n := by omega
  have hp : 0 < highP n := tick_pos h0 (by omega)
  have np : 0 < nextP n := tick_pos h0 (by omega)
  have po : (0 : U) < 1 := by exact (show (0 : ℝ) < 1 by norm_num)
  have m : (1 / 2 : ℝ) • (nextP n).val + (1 / 2 : ℝ) • (1 : U).val = (highP n).val := by
    rw [smul_eq_mul, smul_eq_mul, high_val hn, next_val hn]
    change 1 / 2 * (((n : ℝ) - 2) / n) + 1 / 2 * 1 = _
    field_simp
    ring
  have w := c.2 ((g.mem _).2 (g.fin np)) ((g.mem _).2 (g.fin po))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rw [m, genVal_val, genVal_val, genVal_val, g.one, ENNReal.toReal_zero,
    smul_eq_mul, smul_eq_mul] at w
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨g.fin hp, g.fin hp⟩) (g.fin np)).mp
  rw [ENNReal.toReal_add (g.fin hp) (g.fin hp)]
  linarith

def claim_6 : Prop := ∀ (n : ℕ) (T : Op) (t : Gen), 4 ≤ n → NormT T → StrictT T →
    AddGen T t → ConvexGen t → GenBound n t → ¬ Assoc (disc n T)

theorem prove_claim_6 : claim_6 := fun _ _ _ hn h s g c p =>
  cross_fails hn h.toBasicN (strictBelow h.toBasicN s) (g.cross hn c p)

def LipOne (T : Op) : Prop := ∀ x y u v : U,
  |(T x y).val - (T u v).val| ≤ |x.val - u.val| + |y.val - v.val|

def LipAxis (T : Op) : Prop := ∀ z x y : U, x ≤ y → (T z y).val - (T z x).val ≤ y.val - x.val

theorem lipAxis_iff {T : Op} (h : BasicN T) : LipOne T ↔ LipAxis T := by
  constructor
  · intro l z x y hxy
    have q := l z y z x
    rw [sub_self, abs_zero, zero_add, abs_of_nonneg (sub_nonneg.mpr
      (show x.val ≤ y.val from hxy))] at q
    exact (le_abs_self _).trans q
  intro l
  have hi (z x y : U) (hxy : x ≤ y) :
      |(T z y).val - (T z x).val| ≤ |y.val - x.val| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (show (T z x).val ≤ (T z y).val from h.mono _ hxy)),
      abs_of_nonneg (sub_nonneg.mpr (show x.val ≤ y.val from hxy))]
    exact l z x y hxy
  have all (z x y : U) : |(T z x).val - (T z y).val| ≤ |x.val - y.val| := by
    rcases le_total y x with e | e
    · exact hi z y x e
    rw [abs_sub_comm, abs_sub_comm x.val]
    exact hi z x y e
  intro x y u v
  refine (abs_sub_le _ (T u y).val _).trans (add_le_add ?_ (all u y v))
  rw [h.comm x y, h.comm u y]
  exact all y x u

theorem lip_cont {T : Op} (h : LipOne T) : IsCont T := by
  apply Metric.continuous_iff.mpr
  intro p ε hε
  refine ⟨ε / 2, by positivity, ?_⟩
  intro q hq
  rw [Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq,
    Real.dist_eq] at hq
  rw [Subtype.dist_eq, Real.dist_eq]
  exact (h q.1 q.2 p.1 p.2).trans_lt (by linarith [hq.1, hq.2])

theorem divides {T : Op} (h : BasicN T) (c : IsCont T) {x y : U} (hxy : x ≤ y) :
    ∃ z : U, T z y = x := by
  have hc : Continuous (fun z : U => T z y) :=
    Continuous.comp c (continuous_id.prodMk (continuous_const (y := y)))
  have hm : x ∈ Icc (T 0 y) (T 1 y) := by
    rw [h.zero, h.oneLeft]
    exact ⟨uLow _, hxy⟩
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc (uLow 1) hc.continuousOn hm
  exact ⟨z, hz⟩

theorem AddGen.raw {T : Op} {t : Gen} (g : AddGen T t) {x y : U}
    (hp : 0 < T x y) : t (T x y) = t x + t y := by
  have lt := g.anti hp
  rw [g.add] at lt ⊢
  exact min_eq_right (by
    rcases lt_or_ge (t x + t y) (t 0) with h | h
    · exact h.le
    rw [min_eq_left h] at lt
    exact False.elim (lt_irrefl _ lt))

theorem AddGen.raw_val {T : Op} {t : Gen} (g : AddGen T t) (h : BasicN T) {x y : U}
    (hp : 0 < T x y) : (t (T x y)).toReal = (t x).toReal + (t y).toReal := by
  rw [g.raw hp, ENNReal.toReal_add (g.fin (hp.trans_le (h.first _ _)))
    (g.fin (hp.trans_le (h.second _ _)))]

theorem balanced {s : Set ℝ} {f : ℝ → ℝ} (c : ConvexOn ℝ s f)
    {a b d : ℝ} (ha : a ∈ s) (hd : d ∈ s) (hab : a ≤ b) (hbd : b ≤ d) (had : a < d) :
    f (a + d - b) + f b ≤ f a + f d := by
  have h := sub_pos.mpr had
  have p : 0 ≤ (d - b) / (d - a) := div_nonneg (sub_nonneg.mpr hbd) h.le
  have q : 0 ≤ (b - a) / (d - a) := div_nonneg (sub_nonneg.mpr hab) h.le
  have eq : (d - b) / (d - a) + (b - a) / (d - a) = 1 := by field_simp; ring
  have v := c.2 ha hd p q eq
  have w := c.2 ha hd q p (by rw [add_comm, eq])
  simp only [smul_eq_mul] at v w
  rw [show (d - b) / (d - a) * a + (b - a) / (d - a) * d = b by field_simp; ring] at v
  rw [show (b - a) / (d - a) * a + (d - b) / (d - a) * d = a + d - b by
    field_simp; ring] at w
  apply (add_le_add w v).trans
  nlinarith only [congrArg (fun r => r * (f a + f d)) eq]

theorem convex_lip {T : Op} {t : Gen} (h : BasicN T) (g : AddGen T t)
    (c : ConvexGen t) : LipOne T := by
  apply (lipAxis_iff h).2
  intro z x y hxy
  by_contra! hj
  have xy : x.val ≤ y.val := hxy
  have ax : (T z x).val ≤ x.val := h.second _ _
  have by' : (T z y).val ≤ y.val := h.second _ _
  have za := (T z x).property.1
  have bx : 0 < T z y := show (0 : ℝ) < (T z y).val by linarith
  have xp : 0 < x := show (0 : ℝ) < x.val by linarith
  have zp := bx.trans_le (h.first _ _)
  have yp := xp.trans_le hxy
  have fin := ENNReal.add_ne_top.mpr ⟨g.fin zp, g.fin xp⟩
  have he : t (T z x) ≤ t z + t x := by rw [g.add]; exact min_le_right _ _
  have fa := (g.mem _).2 (ne_top_of_le_ne_top fin he)
  have fd := (g.mem _).2 (g.fin yp)
  have lt : (T z x).val < y.val := by linarith
  have hv := balanced (f := genVal t) c fa fd ax xy lt
  have hw := c.1.ordConnected.out fa fd (show (T z x).val + y.val - x.val ∈
      Icc (T z x).val y.val from ⟨by linarith, by linarith⟩)
  have hu := g.anti_val hw ((g.mem _).2 (g.fin bx)) (by linarith)
  simp only [genVal_val] at hu hv
  have hle := ENNReal.toReal_mono fin he
  rw [ENNReal.toReal_add (g.fin zp) (g.fin xp)] at hle
  linarith only [hu, hv, hle, g.raw_val h bx]

theorem lip_mid {T : Op} {t : Gen} (h : BasicN T) (g : AddGen T t) (l : LipOne T)
    {a m b : ℝ} (ha : 0 < a) (hb : b ≤ 1) (hab : a ≤ b) (he : 2 * m = a + b) :
    2 * genVal t m ≤ genVal t a + genVal t b := by
  let x : U := ⟨a, ha.le, hab.trans hb⟩
  let y : U := ⟨b, ha.le.trans hab, hb⟩
  let u : U := ⟨m, by linarith, by linarith⟩
  have hu : u ≤ y := show m ≤ b by linarith
  have hp : 0 < x := ha
  have up : 0 < u := show (0 : ℝ) < m by linarith
  obtain ⟨z, hz⟩ := divides h (lip_cont l) hu
  have hv := (lipAxis_iff h).1 l z u y hu
  rw [hz] at hv
  change m - (T z u).val ≤ b - m at hv
  have hv' : x ≤ T z u := show a ≤ (T z u).val by linarith
  have ht := ENNReal.toReal_mono (g.fin hp) (g.anti.antitone hv')
  rw [g.raw_val h (hp.trans_le hv')] at ht
  have e := g.raw_val h (show 0 < T z y by rwa [hz])
  rw [hz] at e
  change 2 * genVal t u.val ≤ genVal t x.val + genVal t y.val
  rw [genVal_val, genVal_val, genVal_val]
  linarith only [ht, e]

theorem lip_chord {T : Op} {t : Gen} (h : BasicN T) (g : AddGen T t) (l : LipOne T)
    {x y z : ℝ} (hx : 0 < x) (hz : z ≤ 1) (hxy : x ≤ y) (hyz : y ≤ z) :
    (z - x) * genVal t y ≤ (z - y) * genVal t x + (y - x) * genVal t z := by
  let f := genVal t
  let gap := fun m => (z - x) * f m - ((z - m) * f x + (m - x) * f z)
  have hzx := sub_nonneg.mpr (hxy.trans hyz)
  have step (m : ℝ) (hm : m ∈ Icc x z) : ∃ u ∈ Icc x z, 2 * gap m ≤ gap u := by
    obtain ⟨h1, h2⟩ := hm
    rcases le_total (2 * m) (x + z) with hm | hm
    · refine ⟨2 * m - x, ⟨by linarith, by linarith⟩, ?_⟩
      have e := lip_mid h g l (m := m) hx (show 2 * m - x ≤ 1 by linarith)
        (by linarith) (by ring)
      unfold gap f
      linarith only [mul_le_mul_of_nonneg_left e hzx]
    refine ⟨2 * m - z, ⟨by linarith, by linarith⟩, ?_⟩
    have e := lip_mid h g l (m := m) (show 0 < 2 * m - z by linarith) hz
      (by linarith) (by ring)
    unfold gap f
    linarith only [mul_le_mul_of_nonneg_left e hzx]
  have iterate (n : ℕ) : ∃ u ∈ Icc x z, 2 ^ n * gap y ≤ gap u := by
    induction n with
    | zero => exact ⟨y, ⟨hxy, hyz⟩, by simp⟩
    | succ n ih =>
      obtain ⟨v, hv, e⟩ := ih
      obtain ⟨u, hu, d⟩ := step v hv
      exact ⟨u, hu, by rw [pow_succ]; linarith only [e, d]⟩
  have bd (u : ℝ) (hu : u ∈ Icc x z) : gap u ≤ (z - x) * f x := by
    have hu' := g.anti_val.antitoneOn (mem_fin_pos t ⟨hx, (hxy.trans hyz).trans hz⟩)
      (mem_fin_pos t ⟨hx.trans_le hu.1, hu.2.trans hz⟩) hu.1
    have le1 : 0 ≤ f x := ENNReal.toReal_nonneg
    have le2 : 0 ≤ f z := ENNReal.toReal_nonneg
    apply (sub_le_self _ (add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) le1)
      (mul_nonneg (sub_nonneg.mpr hu.1) le2))).trans
    exact mul_le_mul_of_nonneg_left hu' hzx
  by_contra! e
  have pos : 0 < gap y := sub_pos.mpr e
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((z - x) * f x / gap y)
    (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨u, hu, he⟩ := iterate n
  exact ((div_lt_iff₀ pos).mp hn).not_ge (he.trans (bd _ hu))

theorem lip_convex {T : Op} {t : Gen} (h : BasicN T) (g : AddGen T t) (l : LipOne T) :
    ConvexGen t := by
  apply convexOn_of_slope_mono_adjacent (finiteConvex t)
  intro x y z hx hz hxy hyz
  rw [div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)]
  have nz := (fin_mem hz).2
  have k : (z - x) * genVal t y ≤ (z - y) * genVal t x + (y - x) * genVal t z := by
    have c1 : Continuous (fun u => (z - u) * genVal t y) := by fun_prop
    have c2 : Continuous (fun u => (z - y) * genVal t x +
        (y - u) * genVal t z) := by fun_prop
    have v : ∀ᶠ u in 𝓝[>] x, (z - u) * genVal t y ≤
        (z - y) * genVal t x + (y - u) * genVal t z := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hxy)]
        with u hu hv
      have hxu : x < u := hu
      have huy : u < y := hv
      have hx' := (fin_mem hx).1.trans_lt hxu
      have e := lip_chord h g l hx' nz huy.le hyz.le
      have q := g.anti_val.antitoneOn hx (mem_fin_pos t ⟨hx', (huy.trans hyz).le.trans nz⟩)
        hxu.le
      exact e.trans (add_le_add_left (mul_le_mul_of_nonneg_left q (sub_nonneg.mpr hyz.le)) _)
    have a : Tendsto (fun u => (z - u) * genVal t y) (𝓝[>] x)
        (𝓝 ((z - x) * genVal t y)) := c1.continuousWithinAt
    have b := c2.continuousWithinAt (x := x) (s := Ioi x)
    simpa using le_of_tendsto_of_tendsto a b v
  linarith only [k]

def claim_7 : Prop := ∀ (T : Op) (t : Gen), NormT T → IsCont T → ArchT T → AddGen T t →
    (LipOne T ↔ ConvexGen t)

theorem prove_claim_7 : claim_7 :=
  fun _ _ h _ _ g => ⟨lip_convex h.toBasicN g, convex_lip h.toBasicN g⟩

def claim_8 : Prop := ∀ (n : ℕ) (T : Op) (t : Gen), 4 ≤ n → NormT T → StrictT T →
    AddGen T t → GenBound n t → LipOne T → ¬ Assoc (disc n T)

theorem prove_claim_8 : claim_8 := fun n T t hn h s g p l =>
  prove_claim_6 n T t hn h s g (lip_convex h.toBasicN g l) p

def TwiceNonneg (f : ℝ → ℝ) (d : Set ℝ) : Prop :=
  DifferentiableOn ℝ f d ∧ DifferentiableOn ℝ (derivWithin f d) d ∧
  ∀ x ∈ d, 0 ≤ derivWithin (derivWithin f d) d x

theorem twice_convex {f : ℝ → ℝ} {d : Set ℝ} (c : Convex ℝ d) (u : TwiceNonneg f d) :
    ConvexOn ℝ d f := by
  have he (x : ℝ) (hx : x ∈ interior d) : derivWithin f d x = deriv f x :=
    derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)
  refine convexOn_of_deriv2_nonneg c u.1.continuousOn (u.1.mono interior_subset)
    ((u.2.1.mono interior_subset).congr (fun x hx => (he x hx).symm)) ?_
  intro x hx
  have h := u.2.2 x (interior_subset hx)
  have hj : derivWithin f d =ᶠ[𝓝 x] deriv f := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact he y hy
  rw [derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx), hj.deriv_eq] at h
  exact h

def claim_9 : Prop := ∀ (n : ℕ) (T : Op) (t : Gen), 4 ≤ n → NormT T → StrictT T →
    AddGen T t → TwiceNonneg (genVal t) (finiteGen t) → GenBound n t → ¬ Assoc (disc n T)

theorem prove_claim_9 : claim_9 := fun n T t hn h s g u p =>
  prove_claim_6 n T t hn h s g (twice_convex (finiteConvex t) u) p

noncomputable abbrev mir : U → U := unitInterval.symm

theorem m_m (x : U) : mir (mir x) = x := unitInterval.symm_symm _
theorem m0 : mir 0 = 1 := unitInterval.symm_zero
theorem m1 : mir 1 = 0 := unitInterval.symm_one
theorem mVal (x : U) : (mir x).val = 1 - x.val := rfl
theorem mLe {x y : U} : mir x ≤ mir y ↔ y ≤ x := unitInterval.symm_le_symm
theorem mLt {x y : U} : mir x < mir y ↔ y < x := unitInterval.symm_lt_symm

theorem mPos {x : U} : 0 < mir x ↔ x < 1 := by
  rw [← m1, mLt]

theorem mTop {x : U} : mir x < 1 ↔ 0 < x := by
  rw [← m0, mLt]

theorem mMax (x y : U) : mir (max x y) = min (mir x) (mir y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_right (mLe.2 h)]
  rw [max_eq_left h, min_eq_left (mLe.2 h)]

theorem mMin (x y : U) : mir (min x y) = max (mir x) (mir y) := by
  rw [← m_m x, ← m_m y, ← mMax, m_m, m_m, m_m]

noncomputable def dualT (S : Op) : Op := fun x y => mir (S (mir x) (mir y))

theorem dual_twice (T : Op) : dualT (dualT T) = T := by
  funext x y
  simp only [dualT, m_m]

theorem dual_assoc {T : Op} (a : Assoc T) : Assoc (dualT T) := by
  intro x y z
  simp only [dualT, m_m, a _ _ _]

theorem dual_assoc_iff (T : Op) : Assoc (dualT T) ↔ Assoc T := by
  refine ⟨fun a => ?_, dual_assoc⟩
  simpa only [dual_twice] using dual_assoc a

structure BasicC (S : Op) : Prop where
  comm : ∀ x y, S x y = S y x
  mono : ∀ x, Monotone (S x)
  zero : ∀ x, S x 0 = x

structure NormC (S : Op) : Prop extends BasicC S where
  assoc : Assoc S

theorem BasicC.toN {S : Op} (s : BasicC S) : BasicN (dualT S) := by
  constructor
  · intro x y
    rw [dualT, dualT, s.comm]
  · intro x y z hyz
    exact mLe.2 (s.mono _ (mLe.2 hyz))
  intro x
  rw [dualT, m1, s.zero, m_m]

theorem BasicN.toC {T : Op} (h : BasicN T) : BasicC (dualT T) := by
  constructor
  · intro x y
    rw [dualT, dualT, h.comm]
  · intro x y z hyz
    exact mLe.2 (h.mono _ (mLe.2 hyz))
  intro x
  rw [dualT, m0, h.one, m_m]

theorem NormC.toN {S : Op} (s : NormC S) : NormT (dualT S) :=
  ⟨s.toBasicC.toN, dual_assoc s.assoc⟩

theorem NormT.toC {T : Op} (h : NormT T) : NormC (dualT T) :=
  ⟨h.toBasicN.toC, dual_assoc h.assoc⟩

noncomputable def up (n : ℕ) (x : U) := tick n ⌈(n : ℝ) * x.val⌉₊

theorem ceil_le_n (n : ℕ) (x : U) : ⌈(n : ℝ) * x.val⌉₊ ≤ n := by
  rw [Nat.ceil_le]
  simpa using mul_le_mul_of_nonneg_left x.property.2 (Nat.cast_nonneg n)

theorem up_val (n : ℕ) (x : U) :
    (up n x).val = (⌈(n : ℝ) * x.val⌉₊ : ℝ) / n := val_tick (ceil_le_n n x)

theorem up_dual {n : ℕ} (hn : 0 < n) (x : U) : up n x = mir (dn n (mir x)) := by
  have p : 0 < (n : ℝ) := by positivity
  rcases (uLow x).eq_or_lt with e | hp
  · rw [← e, m0, (one_grid hn).fixed hn, m1]
    change tick n ⌈(n : ℝ) * 0⌉₊ = 0
    simp [tick_zero]
  have h := rankN_lt hn (mTop.mpr hp)
  have eq : ⌈(n : ℝ) * x.val⌉₊ = n - rankN n (mir x) := by
    rw [Nat.ceil_eq_iff (by omega), Nat.cast_sub (by omega), Nat.cast_sub h.le,
      Nat.cast_one]
    have b := (rank_cell hn (k := rankN n (mir x)) (x := mir x)).mp rfl
    rw [div_le_iff₀ p, lt_div_iff₀ p, mVal] at b
    constructor <;> linarith [b.1, b.2]
  apply Subtype.ext
  rw [up_val, eq, mVal, val_dn, Nat.cast_sub h.le]
  field_simp

noncomputable def codisc (n : ℕ) (S : Op) : Op := fun x y =>
  if 0 < x ∧ 0 < y then up n (S (up n x) (up n y)) else max x y

theorem codisc_dual {n : ℕ} (hn : 0 < n) (S : Op) :
    codisc n S = dualT (disc n (dualT S)) := by
  funext x y
  unfold codisc
  change _ = mir (capOne _ (mir x) (mir y))
  rw [capOne]
  simp only [mTop, dualT, up_dual hn]
  split <;> simp only [mMin, m_m]

theorem co_basic {n : ℕ} (hn : 0 < n) {S : Op} (s : BasicC S) :
    BasicC (codisc n S) := by
  rw [codisc_dual hn]
  exact (disc_basic hn s.toN).toC

def claim_10 : Prop :=
  (∀ (n : ℕ) (S : Op), 0 < n → NormC S → BasicC (codisc n S)) ∧
  (∃ (n : ℕ) (S : Op), 0 < n ∧ NormC S ∧ ¬ Assoc (codisc n S))

theorem prove_claim_10 : claim_10 := by
  refine ⟨fun _ _ hn h => co_basic hn h.toBasicC,
    4, dualT productN, by decide, norm_product.toC, ?_⟩
  rw [codisc_dual (by decide), dual_twice, dual_assoc_iff]
  exact product_fails le_rfl

def powerC (S : Op) (x : U) : ℕ → U
  | 0 => 0
  | n + 1 => S (powerC S x n) x

def ArchC (S : Op) : Prop := ∀ x y : U, 0 < x → x < 1 → 0 < y → y < 1 →
    ∃ n : ℕ, 0 < n ∧ y < powerC S x n

def StrictC (S : Op) : Prop := ∀ x : U, x < 1 → StrictMono (S x)

def Above (S : Op) : Prop := ∀ x y : U, 0 < x → x < 1 → 0 < y → y < 1 →
    max x y < S x y

theorem power_dual (S : Op) (x : U) (n : ℕ) :
    powerT (dualT S) x n = mir (powerC S (mir x) n) := by
  induction n with
  | zero => rw [powerT, powerC, m0]
  | succ n ih => rw [powerT, powerC, dualT, ih, m_m]

theorem arch_dual {S : Op} (a : ArchC S) : ArchT (dualT S) := by
  intro x y hx hx' hy hy'
  obtain ⟨n, hn, e⟩ := a _ _ (mPos.mpr hx') (mTop.mpr hx) (mPos.mpr hy') (mTop.mpr hy)
  refine ⟨n, hn, ?_⟩
  rw [power_dual]
  simpa only [m_m] using mLt.mpr e

theorem strict_dual {S : Op} (s : StrictC S) : StrictT (dualT S) :=
  fun x hx _ _ hyz => mLt.mpr (s (mir x) (mTop.mpr hx) (mLt.mpr hyz))

theorem above_dual {S : Op} (s : Above S) : Below (dualT S) := by
  intro x y hx hx' hy hy'
  have e := s _ _ (mPos.mpr hx') (mTop.mpr hx) (mPos.mpr hy') (mTop.mpr hy)
  simpa only [dualT, mMax, m_m] using mLt.mpr e

theorem any_dual {S : Op} (a : Above S ∨ ArchC S ∨ StrictC S) :
    Below (dualT S) ∨ ArchT (dualT S) ∨ StrictT (dualT S) :=
  a.imp above_dual (Or.imp arch_dual strict_dual)

def LargeGrid (n : ℕ) (S : Op) : Prop :=
  ∀ i j : ℕ, 0 < i → i ≤ n → 0 < j → j ≤ n →
    ((n : ℝ) - 2) / n < (S (tick n i) (tick n j)).val

theorem mir_tick {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) : mir (tick n i) = tick n (n - i) := by
  apply Subtype.ext
  rw [mVal, val_tick hi, val_tick (Nat.sub_le n i), Nat.cast_sub hi]
  have p : 0 < (n : ℝ) := by positivity
  field_simp

theorem Grid.mirror {n : ℕ} (hn : 0 < n) {x : U} (hx : Grid n x) : Grid n (mir x) := by
  obtain ⟨i, hi, e⟩ := hx
  have v : x = tick n i := Subtype.ext (e.trans (val_tick hi).symm)
  rw [v, mir_tick hn hi]
  exact tick_grid (Nat.sub_le _ _)

theorem large_dual {n : ℕ} (hn : 0 < n) {S : Op} (a : LargeGrid n S) : Tiny n (dualT S) := by
  intro i j hi hj
  have h := a (n - i) (n - j) (by omega) (by omega) (by omega) (by omega)
  rw [dualT, mVal, mir_tick hn hi.le, mir_tick hn hj.le]
  have hn' : 0 < (n : ℝ) := by positivity
  rw [div_lt_iff₀ hn'] at h
  rw [lt_div_iff₀ hn']
  linarith

def claim_11 : Prop := ∀ (n : ℕ) (S : Op), 0 < n → NormC S → LargeGrid n S →
    (Above S ∨ ArchC S ∨ StrictC S) → NormC (codisc n S)

theorem prove_claim_11 : claim_11 := by
  intro n S hn s a b
  rw [codisc_dual hn]
  exact (tinyNorm hn s.toN.toBasicN (anyBelow s.toN (any_dual b)) (large_dual hn a)).toC

def claim_12 : Prop := ∀ S : Op, NormC S → (Above S ∨ ArchC S ∨ StrictC S) →
    NormC (codisc 2 S) ∧ NormC (codisc 3 S)

theorem prove_claim_12 : claim_12 := by
  intro S s a
  obtain ⟨h, k⟩ := prove_claim_4 _ s.toN (any_dual a)
  rw [codisc_dual (by decide), codisc_dual (by decide)]
  exact ⟨h.toC, k.toC⟩

noncomputable def PartI.flip (C : PartI) : PartI :=
  ⟨mir C.e, mir C.a, dualT C.op, mLt.mpr C.pos⟩

theorem PartI.flip_mem {C : PartI} {x : U} : x ∈ C.flip.seg ↔ mir x ∈ C.seg := by
  change mir C.e ≤ x ∧ x ≤ mir C.a ↔ C.a ≤ mir x ∧ mir x ≤ C.e
  have l : mir C.e ≤ x ↔ mir x ≤ C.e := by rw [← mLe (x := x) (y := mir C.e), m_m]
  have r : x ≤ mir C.a ↔ C.a ≤ mir x := by rw [← mLe (x := mir C.a) (y := x), m_m]
  rw [l, r, and_comm]

theorem PartI.flip_phi {C : PartI} {x : U} (hx : x ∈ C.flip.seg) :
    C.flip.phi x = mir (C.phi (mir x)) := by
  apply Subtype.ext
  rw [val_phi hx, mVal, val_phi (flip_mem.mp hx)]
  change (x.val - (mir C.e).val) / ((mir C.a).val - (mir C.e).val) = _
  rw [mVal, mVal, mVal, show 1 - C.a.val - (1 - C.e.val) = C.e.val - C.a.val by ring]
  have h := C.width
  field_simp
  ring

def ContArchC (S : Op) : Prop := NormC S ∧ IsCont S ∧ ArchC S

def OrdC (S : Op) (D : Set PartI) : Prop := SumRep S D ContArchC max

theorem cont_dual {S : Op} (c : IsCont S) : IsCont (dualT S) := by
  have hc : Continuous mir := unitInterval.continuous_symm
  exact hc.comp (Continuous.comp c ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd)))

theorem OrdC.reflect {S : Op} {D : Set PartI} (r : OrdC S D) :
    OrdN (dualT S) (PartI.flip '' D) := by
  constructor
  · exact r.populated.image _
  · rintro _ ⟨C, hc, rfl⟩ _ ⟨E, he, rfl⟩ hne
    rcases r.spaced C hc E he (fun eq => hne (congrArg PartI.flip eq)) with h | h
    · exact Or.inr (mLe.mpr h)
    exact Or.inl (mLe.mpr h)
  · rintro _ ⟨C, hc, rfl⟩
    obtain ⟨h, k, a⟩ := r.part _ hc
    exact ⟨h.toN, cont_dual k, arch_dual a⟩
  · rintro _ ⟨C, hc, rfl⟩ x y hx hy
    obtain ⟨hm, e⟩ := r.inside C hc _ _ (PartI.flip_mem.mp hx) (PartI.flip_mem.mp hy)
    have hr : dualT S x y ∈ C.flip.seg := by
      rwa [PartI.flip_mem, dualT, m_m]
    refine ⟨hr, ?_⟩
    rw [PartI.flip_phi hr, PartI.flip_phi hx, PartI.flip_phi hy, dualT, m_m, e]
    change _ = dualT C.op _ _
    rw [dualT, m_m, m_m]
  intro x y no
  have p : ¬ ∃ C ∈ D, mir x ∈ C.seg ∧ mir y ∈ C.seg := by
    rintro ⟨C, hc, hx, hy⟩
    exact no ⟨C.flip, ⟨C, hc, rfl⟩, PartI.flip_mem.mpr hx, PartI.flip_mem.mpr hy⟩
  rw [dualT, r.rest _ _ p, mMax, m_m, m_m]

theorem OrdC.closed_dual {n : ℕ} (hn : 0 < n) {S : Op} {D : Set PartI}
    (r : OrdC S D) (g : CompatibleGrid n D (fun x => 0 < x)) : ClosedGrid n (dualT S) := by
  have hm : ClosedGrid n max := by
    intro x y gx gy
    rcases le_total x y with h | h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  intro x y gx gy
  rcases (uHigh x).eq_or_lt with e | e
  · rwa [e, r.reflect.norm.oneLeft]
  rcases (uHigh y).eq_or_lt with f | f
  · rwa [f, r.reflect.one]
  exact Grid.mirror hn
    (sum_inner_grid r g hm (Grid.mirror hn gx) (Grid.mirror hn gy) (mPos.mpr e) (mPos.mpr f))

def claim_13 : Prop := ∀ (n : ℕ) (S : Op) (D : Set PartI), 0 < n →
    OrdC S D → (∀ E, OrdC S E → E = D) →
    CompatibleGrid n D (fun x => 0 < x) → NormC (codisc n S)

theorem prove_claim_13 : claim_13 := by
  intro n S D hn r _ g
  rw [codisc_dual hn]
  exact (disc_closed hn r.reflect.norm (r.closed_dual hn g)).toC

structure CoGen (S : Op) (s : Gen) : Prop where
  mono : StrictMono s
  zero : s 0 = 0
  add : ∀ x y, s (S x y) = min (s 1) (s x + s y)

noncomputable def finiteCo (s : Gen) : Set ℝ :=
  if s 1 = ∞ then Ico 0 1 else Icc 0 1

def ConvexCo (s : Gen) : Prop := ConvexOn ℝ (finiteCo s) (genVal s)

theorem CoGen.dual {S : Op} {s : Gen} (g : CoGen S s) :
    AddGen (dualT S) (s ∘ mir) := by
  refine ⟨fun _ _ h => g.mono (mLt.mpr h), ?_, ?_⟩
  · rw [Function.comp_apply, m1, g.zero]
  intro x y
  simp only [Function.comp_apply, dualT, m_m, m0, g.add]

theorem dual_domain {s : Gen} {x : ℝ} (hx : x ∈ finiteGen (s ∘ mir)) :
    1 - x ∈ finiteCo s := by
  unfold finiteGen at hx
  unfold finiteCo
  rw [Function.comp_apply, m0] at hx
  split at hx
  · rename_i h
    rw [ite_eq_left h]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rename_i h
  rw [ite_eq_right h]
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem gen_flip {s : Gen} {x : ℝ} (hx : x ∈ finiteGen (s ∘ mir)) :
    genVal (s ∘ mir) x = genVal s (1 - x) := by
  have h := fin_mem hx
  have h' : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h.2], by linarith [h.1]⟩
  have e : mir (toU x) = toU (1 - x) := by
    apply Subtype.ext
    rw [mVal, toU_mem h, toU_mem h']
  rw [genVal, genVal, Function.comp_apply, e]

theorem ConvexCo.dual {s : Gen} (c : ConvexCo s) : ConvexGen (s ∘ mir) := by
  refine ⟨finiteConvex _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hm := finiteConvex _ hx hy ha hb hab
  rw [gen_flip hm, gen_flip hx, gen_flip hy,
    show 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) by
      simp only [smul_eq_mul]; linarith]
  exact c.2 (dual_domain hx) (dual_domain hy) ha hb hab

def CoBound (n : ℕ) (s : Gen) : Prop :=
  s (nextP n) + s (twoP n) ≤ s (highP n)

theorem co_bound_dual {n : ℕ} (hn : 4 ≤ n) {s : Gen} (b : CoBound n s) :
    GenBound n (s ∘ mir) := by
  have h0 : 0 < n := by omega
  have h : mir (nextP n) = twoP n := by
    rw [nextP, mir_tick h0 (by omega), show n - (n - 2) = 2 by omega]
    rfl
  have k : mir (twoP n) = nextP n := mir_tick h0 (by omega)
  have u : mir (lowP n) = highP n := mir_tick h0 (by omega)
  simp only [GenBound, Function.comp_apply, h, k, u]
  rw [add_comm]
  exact b

def claim_14 : Prop := ∀ (n : ℕ) (S : Op) (s : Gen), 4 ≤ n → NormC S → StrictC S →
    CoGen S s → ConvexCo s → CoBound n s → ¬ Assoc (codisc n S)

theorem prove_claim_14 : claim_14 := by
  intro n S s hn h q g c b
  rw [codisc_dual (by omega), dual_assoc_iff]
  exact prove_claim_6 n _ _ hn h.toN (strict_dual q) g.dual c.dual (co_bound_dual hn b)

def claim_15 : Prop := ∀ n : ℕ, 0 < n →
    (∀ (k : ℕ) (x : U), k < n → (k : ℝ) / n ≤ x.val →
      x.val < ((k : ℝ) + 1) / n → (dn n x).val = (k : ℝ) / n) ∧
    dn n 1 = 1 ∧ (∀ x, Grid n (dn n x)) ∧ Monotone (dn n) ∧
    (∀ x, ContinuousWithinAt (dn n) (Ici x) x)

theorem prove_claim_15 : claim_15 := by
  intro n hn
  refine ⟨?_, (one_grid hn).fixed hn, dn_grid _, dn_mono _, dn_right hn⟩
  intro k x hk lo hi
  rw [dn_cell hn lo hi, val_tick hk.le]

def claim_16 : Prop := ∀ (n : ℕ) (T : Op), 0 < n → NormT T →
    (Assoc (disc n T) ↔ DiscreteN n (disc n T)) ∧
    (NormT (disc n T) ↔ DiscreteN n (disc n T))

theorem prove_claim_16 : claim_16 := by
  intro n T hn h
  have e := disc_iff hn h.toBasicN
  exact ⟨e, fun k => e.mp k.assoc, fun k => ⟨disc_basic hn h.toBasicN, e.mpr k⟩⟩

theorem norm_min : NormT min := by
  exact ⟨⟨min_comm, fun _ _ _ h => min_le_min le_rfl h,
    fun x => min_eq_left (uHigh x)⟩, min_assoc⟩

noncomputable def drasticN : Op := capOne (fun _ _ => 0)

theorem norm_drastic : NormT drasticN := by
  have k : BasicN drasticN :=
    cap_basic (fun _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun x _ => uLow x)
  refine ⟨k, k.extendAssoc ?_⟩
  intro x y z hx hy hz
  have h : (0 : U) < 1 := show (0 : ℝ) < 1 by norm_num
  change capOne _ (capOne _ x y) z = capOne _ x (capOne _ y z)
  rw [cap_mid _ hx hy, cap_mid _ hy hz, cap_mid _ h hz, cap_mid _ hx h]

theorem grid_drastic (n : ℕ) : ClosedGrid n drasticN := by
  intro x y gx gy
  unfold drasticN capOne
  split
  · exact zero_grid _
  exact min_grid _ _ _ gx gy

noncomputable def luka : Op := fun x y => ⟨max 0 (x.val + y.val - 1), le_max_left _ _,
  max_le zero_le_one (by linarith [x.property.2, y.property.2])⟩

theorem luka_val (x y : U) : (luka x y).val = max 0 (x.val + y.val - 1) := rfl

theorem norm_luka : NormT luka := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y
    apply Subtype.ext
    rw [luka_val, luka_val, add_comm]
  · intro x y z h
    change (luka x y).val ≤ (luka x z).val
    rw [luka_val, luka_val]
    exact max_le_max le_rfl (sub_le_sub_right (add_le_add_right
      (show y.val ≤ z.val from h) _) _)
  · intro x
    apply Subtype.ext
    change max 0 (x.val + 1 - 1) = x.val
    rw [add_sub_cancel_right, max_eq_right x.property.1]
  intro x y z
  apply Subtype.ext
  simp only [luka_val, max_def]
  split_ifs <;> linarith [x.property.2, z.property.2]

theorem cont_luka : IsCont luka := by
  apply Continuous.subtype_mk
  fun_prop

theorem grid_luka {n : ℕ} (hn : 0 < n) : ClosedGrid n luka := by
  rintro x y ⟨i, hi, hx⟩ ⟨j, hj, hy⟩
  have p : 0 < (n : ℝ) := by positivity
  rw [Grid, luka_val, hx, hy]
  rcases le_total n (i + j) with h | h
  · refine ⟨i + j - n, by omega, ?_⟩
    rw [Nat.cast_sub h, Nat.cast_add, max_eq_right]
    · field_simp
    have h' : (n : ℝ) ≤ (i : ℝ) + j := by exact_mod_cast h
    field_simp
    linarith
  refine ⟨0, Nat.zero_le _, ?_⟩
  rw [Nat.cast_zero, zero_div, max_eq_left]
  have h' : (i : ℝ) + j ≤ (n : ℝ) := by exact_mod_cast h
  field_simp
  linarith

def claim_17 : Prop := ∀ n : ℕ, 0 < n → NormT (disc n min)

theorem prove_claim_17 : claim_17 := fun n hn => disc_closed hn norm_min (min_grid n)

def claim_18 : Prop := ∀ n : ℕ, 0 < n → NormT (disc n luka)

theorem prove_claim_18 : claim_18 := fun _ hn => disc_closed hn norm_luka (grid_luka hn)

def claim_19 : Prop := ∀ n : ℕ, 0 < n → NormT (disc n drasticN)

theorem prove_claim_19 : claim_19 := fun n hn => disc_closed hn norm_drastic (grid_drastic n)

def claim_20 : Prop := ∀ (T : Op) (n : ℕ), NormT T → StrictT T → 2 ≤ n →
    ¬ Assoc (disc n T)

theorem refute_claim_20 : ¬ claim_20 :=
  fun h => h productN 2 norm_product strict_product le_rfl
    (product_small (by decide : 0 < 2) (by decide)).assoc

theorem val_two_mid {x : U} (hx : x < 1) : (dn 2 x).val = 0 ∨ (dn 2 x).val = 1 / 2 := by
  have h := rankN_lt (by decide : 0 < 2) hx
  rw [val_dn]
  interval_cases rankN 2 x <;> norm_num

theorem product_two {x y : U} (hx : x < 1) (hy : y < 1) : disc 2 productN x y = 0 := by
  rw [disc_mid hx hy]
  apply dn_zero (by decide)
  change (dn 2 x).val * (dn 2 y).val < 1 / (↑(2 : ℕ) : ℝ)
  rcases val_two_mid hx with ex | ex <;> rcases val_two_mid hy with ey | ey <;>
    rw [ex, ey] <;> norm_num

def TripleZero (T : Op) : Prop := ∀ x y z, x < (1 : U) → y < 1 → z < 1 →
    T (T x y) z = 0 ∧ T x (T y z) = 0

theorem tinyTriple {n : ℕ} (hn : 0 < n) {T : Op} (h : BasicN T) (b : Below T)
    (a : Tiny n T) : TripleZero (disc n T) := by
  intro x y z hx hy hz
  refine ⟨collapse hn h b a hx hy hz, ?_⟩
  rw [(disc_basic hn h).comm, collapse hn h b a hy hz hx]

def claim_21 : Prop :=
  (∀ x : U, x < 1 → (dn 2 x).val = 0 ∨ (dn 2 x).val = 1 / 2) ∧
  (∀ x y : U, x < 1 → y < 1 → disc 2 productN x y = 0) ∧
  TripleZero (disc 2 productN) ∧ Assoc (disc 2 productN)

theorem prove_claim_21 : claim_21 := by
  have b := strictBelow norm_product.toBasicN strict_product
  exact ⟨fun _ h => val_two_mid h, fun _ _ h k => product_two h k,
    tinyTriple (by decide) norm_product.toBasicN b
      (tiny_small (by decide) (by decide) norm_product.toBasicN b),
    (product_small (by decide) (by decide)).assoc⟩

theorem val_three_mid {x : U} (hx : x < 1) :
    (dn 3 x).val = 0 ∨ (dn 3 x).val = 1 / 3 ∨ (dn 3 x).val = 2 / 3 := by
  have h := rankN_lt (by decide : 0 < 3) hx
  rw [val_dn]
  interval_cases rankN 3 x <;> norm_num

def claim_22 : Prop :=
  (∀ x : U, x < 1 → (dn 3 x).val = 0 ∨ (dn 3 x).val = 1 / 3 ∨ (dn 3 x).val = 2 / 3) ∧
  (∀ x y z : U, x < 1 → y < 1 → z < 1 →
    ((disc 3 productN x y).val = 0 ∨ (disc 3 productN x y).val = 1 / 3) ∧
    (disc 3 productN x y).val * (dn 3 z).val ≤ 2 / 9) ∧
  TripleZero (disc 3 productN) ∧ Assoc (disc 3 productN)

theorem prove_claim_22 : claim_22 := by
  have b := strictBelow norm_product.toBasicN strict_product
  have a := tiny_small (by decide : 0 < 3) le_rfl norm_product.toBasicN b
  refine ⟨fun _ h => val_three_mid h, ?_, tinyTriple (by decide) norm_product.toBasicN b a,
    (product_small (by decide) le_rfl).assoc⟩
  intro x y z hx hy hz
  have v : (disc 3 productN x y).val = 0 ∨ (disc 3 productN x y).val = 1 / 3 := by
    rcases disc_tiny (by decide) a hx hy with e | e
    · exact Or.inl (by rw [e]; rfl)
    exact Or.inr (by rw [e, val_tick (by decide)]; norm_num)
  refine ⟨v, ?_⟩
  rcases v with h | h <;> rcases val_three_mid hz with e | e | e <;>
    rw [h, e] <;> norm_num

def BandWitness (n : ℕ) (T : Op) : Prop :=
  ∀ x y z : U, ((n : ℝ) - 1) / n ≤ x.val → x < 1 →
    ((n : ℝ) - 1) / n ≤ y.val → y < 1 → 2 / (n : ℝ) ≤ z.val → z.val < 3 / (n : ℝ) →
    (disc n T x y).val = ((n : ℝ) - 2) / n ∧
    (disc n T y z).val = 1 / (n : ℝ) ∧
    (disc n T (disc n T x y) z).val = 1 / (n : ℝ) ∧ disc n T x (disc n T y z) = 0

theorem band_cross {n : ℕ} (hn : 4 ≤ n) {T : Op} (h : BasicN T)
    (b : Below T) (q : Crosses n T) : BandWitness n T := by
  intro x y z lx hx ly hy lz hz
  have h0 : 0 < n := by omega
  have hn' : 0 < (n : ℝ) := by positivity
  have high {u : U} (lu : ((n : ℝ) - 1) / n ≤ u.val) (hu : u < 1) : dn n u = highP n := by
    apply dn_cell h0
    · simpa [Nat.cast_sub (show 1 ≤ n by omega)] using lu
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel, div_self hn'.ne']
    exact hu
  have v : dn n z = twoP n := by
    apply dn_cell h0
    · simpa using lz
    norm_num
    exact hz
  have z1 : z < 1 := hz.trans (show 3 / (n : ℝ) < 1 by
    rw [div_lt_iff₀ hn', one_mul]
    exact_mod_cast (show 3 < n by omega))
  obtain ⟨a1, a2, a3, a4⟩ := cross_witness hn h b q
  have e1 : disc n T x y = nextP n := by
    rw [disc_restrict h0 h hx hy, high lx hx, high ly hy, a1]
  have e2 : disc n T y z = lowP n := by
    rw [disc_restrict h0 h hy z1, high ly hy, v, a3]
  rw [e1, e2, next_val hn, low_val hn, disc_restrict h0 h (show nextP n < 1 from tick_lt (by omega)) z1,
    disc_restrict h0 h hx (show lowP n < 1 from tick_lt (by omega)),
    (show Grid n (nextP n) from tick_grid (by omega)).fixed h0,
    (show Grid n (lowP n) from tick_grid (by omega)).fixed h0, high lx hx, v, a2, a4, low_val hn]
  exact ⟨rfl, rfl, rfl, rfl⟩

def claim_23 : Prop := ∀ n : ℕ, 4 ≤ n → BandWitness n productN ∧ ¬ Assoc (disc n productN)

theorem prove_claim_23 : claim_23 := fun _ hn =>
  ⟨band_cross hn norm_product.toBasicN (strictBelow norm_product.toBasicN strict_product)
    (product_cross hn), product_fails hn⟩

def claim_24 : Prop := ∀ n : ℕ, 0 < n → (Assoc (disc n productN) ↔ n = 1 ∨ n = 2 ∨ n = 3)

theorem prove_claim_24 : claim_24 := by
  intro n hn
  constructor
  · intro a
    have q : ¬ 4 ≤ n := fun e => product_fails e a
    omega
  intro k
  exact (product_small hn (by omega)).assoc

def claim_25 : Prop := ∀ (n : ℕ) (T : Op), 0 < n → NormT T → Below T → Tiny n T →
    TripleZero (disc n T)

theorem prove_claim_25 : claim_25 := fun _ _ hn h => tinyTriple hn h.toBasicN

def claim_26 : Prop := ∀ (n : ℕ) (T : Op) (t : Gen), 0 < n → NormT T → AddGen T t →
    GenTiny n t → ArchT T ∧ Tiny n T

theorem prove_claim_26 : claim_26 := fun _ _ _ _ _ g e => ⟨g.arch, g.tiny e⟩

def claim_27 : Prop := ∀ n : ℕ, 3 < n →
    ∃ T : Op, NormT T ∧ Below T ∧ ArchT T ∧ StrictT T ∧ ¬ Assoc (disc n T)

theorem prove_claim_27 : claim_27 := fun _ hn =>
  ⟨productN, norm_product, strictBelow norm_product.toBasicN strict_product,
    arch_product, strict_product, product_fails hn⟩

def claim_28 : Prop := ∀ (n : ℕ) (T : Op), 0 < n → NormT T → DiscreteN n T →
    NormT (disc n T)

theorem prove_claim_28 : claim_28 := fun _ _ hn h c => disc_closed hn h c.1

noncomputable def scaled (n : ℕ) : Op := capOne (fun x y => x * y * tick n 1)

theorem scale_val {n : ℕ} (hn : 0 < n) {x y : U} (hx : x < 1) (hy : y < 1) :
    (scaled n x y).val = x.val * y.val / n := by
  rw [scaled, cap_mid _ hx hy]
  change x.val * y.val * (tick n 1).val = _
  rw [val_tick (by omega), Nat.cast_one, mul_one_div]

theorem scale_basic (n : ℕ) : BasicN (scaled n) := by
  apply cap_basic
  · intro x y
    rw [mul_comm x y]
  · intro x y z h
    exact mul_le_mul_of_nonneg_right (show (x * y).val ≤ (x * z).val from
      norm_product.mono x h) (tick n 1).property.1
  intro x y
  exact unitInterval.mul_le_left.trans unitInterval.mul_le_left

theorem norm_scale (n : ℕ) : NormT (scaled n) := by
  have h := scale_basic n
  refine ⟨h, h.extendAssoc ?_⟩
  intro x y z hx hy hz
  have bx := (h.first x y).trans_lt hx
  have by' := (h.first y z).trans_lt hy
  unfold scaled at *
  rw [cap_mid _ bx hz, cap_mid _ hx by', cap_mid _ hx hy, cap_mid _ hy hz]
  ac_rfl

theorem scale_dom (n : ℕ) (x y : U) : scaled n x y ≤ productN x y := by
  rcases (uHigh x).eq_or_lt with e | e
  · rw [e, (scale_basic _).oneLeft, norm_product.oneLeft]
  rcases (uHigh y).eq_or_lt with f | f
  · rw [f, (scale_basic _).one, norm_product.one]
  rw [scaled, cap_mid _ e f]
  exact unitInterval.mul_le_left

theorem strict_scale {n : ℕ} (hn : 0 < n) : StrictT (scaled n) := by
  intro x px y z hyz
  rcases (uHigh x).eq_or_lt with e | e
  · rwa [e, (scale_basic _).oneLeft, (scale_basic _).oneLeft]
  rcases (uHigh z).eq_or_lt with f | f
  · rw [f, (scale_basic _).one]
    exact (scale_dom n x y).trans_lt ((strict_product x px (hyz.trans_eq f)).trans_eq
      (norm_product.one _))
  change (scaled n x y).val < (scaled n x z).val
  rw [scale_val hn e (hyz.trans f), scale_val hn e f]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (show y.val < z.val from hyz)
    (show (0 : ℝ) < x.val from px)) (by positivity)

theorem scale_small {n : ℕ} (hn : 0 < n) {x y : U} (hx : x < 1) (hy : y < 1) :
    (scaled n x y).val < 1 / (n : ℝ) := by
  rw [scale_val hn hx hy]
  apply div_lt_div_of_pos_right _ (by positivity)
  exact (norm_product.first x y).trans_lt hx

theorem disc_scale {n : ℕ} (hn : 0 < n) : disc n (scaled n) = drasticN := by
  funext x y
  rcases (uHigh x).eq_or_lt with e | e
  · rw [e, (disc_basic hn (scale_basic _)).oneLeft, norm_drastic.oneLeft]
  rcases (uHigh y).eq_or_lt with f | f
  · rw [f, (disc_basic hn (scale_basic _)).one, norm_drastic.one]
  rw [disc_mid e f, dn_zero hn (scale_small hn ((dn_le hn _).trans_lt e)
    ((dn_le hn _).trans_lt f)), drasticN, cap_mid _ e f]

def claim_29 : Prop := ∀ n : ℕ, 0 < n →
    NormT (scaled n) ∧ StrictT (scaled n) ∧ ArchT (scaled n) ∧
    (∀ i j : ℕ, i < n → j < n → (scaled n (tick n i) (tick n j)).val < 1 / (n : ℝ)) ∧
    NormT (disc n (scaled n))

theorem prove_claim_29 : claim_29 := by
  intro n hn
  exact ⟨norm_scale _, strict_scale hn, arch_dom_product (scale_dom n),
    fun _ _ hi hj => scale_small hn (tick_lt hi) (tick_lt hj),
    by rw [disc_scale hn]; exact norm_drastic⟩

theorem scale_discontinuous {n : ℕ} (hn : 1 < n) : ¬ IsCont (scaled n) := by
  intro c
  let y : U := tick n 1
  have hy : y < 1 := tick_lt hn
  have py : 0 < y := tick_pos (by omega) (by decide)
  have l : y * y < y := (strict_product y py hy).trans_eq (norm_product.one y)
  obtain ⟨x, lo, hi⟩ := exists_between l
  obtain ⟨z, hz⟩ := divides (scale_basic _) c hi.le
  rcases (uHigh z).eq_or_lt with h | h
  · rw [h, (scale_basic _).oneLeft] at hz
    exact hi.ne hz.symm
  rw [scaled, cap_mid _ h hy] at hz
  have le : z * y * y ≤ y * y :=
    mul_le_mul_of_nonneg_right (show (z * y).val ≤ y.val from unitInterval.mul_le_right)
      y.property.1
  exact lo.not_ge (hz ▸ le)

theorem no_small_grid {n : ℕ} (hn : 0 < n) {x : U} (hx : 0 < x)
    (h : x.val < 1 / (n : ℝ)) : ¬ Grid n x := by
  intro g
  exact hx.ne ((dn_zero hn h).symm.trans (g.fixed hn))

theorem scale_not_closed {n : ℕ} (hn : 1 < n) : ¬ ClosedGrid n (scaled n) := by
  intro c
  have h0 : 0 < n := by omega
  have g := tick_grid hn.le
  have l := tick_lt hn
  have p := tick_pos h0 (show 0 < (1 : ℕ) by omega)
  have e := strict_scale h0 _ p p
  rw [(scale_basic _).comm _ 0, (scale_basic _).zero] at e
  exact no_small_grid h0 e (scale_small h0 l l) (c _ _ g g)

def claim_30 : Prop := ∀ n : ℕ, 1 < n →
    ¬ IsCont (scaled n) ∧ ¬ ClosedGrid n (scaled n) ∧ ¬ DiscreteN n (scaled n)

theorem prove_claim_30 : claim_30 := fun _ hn =>
  ⟨scale_discontinuous hn, scale_not_closed hn, fun c => scale_not_closed hn c.1⟩

theorem scale_one : scaled 1 = productN := by
  funext x y
  rcases (uHigh x).eq_or_lt with h | h
  · rw [h, (scale_basic _).oneLeft, norm_product.oneLeft]
  rcases (uHigh y).eq_or_lt with k | k
  · rw [k, (scale_basic _).one, norm_product.one]
  apply Subtype.ext
  rw [scale_val (by decide) h k, Nat.cast_one, div_one]
  rfl

theorem product_one_closed : ClosedGrid 1 productN := by
  rintro x y ⟨i, hi, hx⟩ gy
  interval_cases i
  · have e : x = 0 := Subtype.ext (by simpa using hx)
    rw [e, norm_product.zero]
    exact zero_grid _
  have e : x = 1 := Subtype.ext (by simpa using hx)
  rwa [e, norm_product.oneLeft]

def claim_31 : Prop := ∀ n : ℕ, 0 < n →
    ¬ IsCont (scaled n) ∧ ¬ ClosedGrid n (scaled n)

theorem refute_claim_31 : ¬ claim_31 := by
  intro h
  have q := h 1 (by decide)
  rw [scale_one] at q
  have c : IsCont productN := continuous_fst.mul continuous_snd
  exact q.1 c

noncomputable def linearGen (c : ℝ) : Gen := fun x => ENNReal.ofReal (c - c * x.val)

theorem linear_add {c : ℝ} (hc : 0 < c) : AddGen luka (linearGen c) := by
  have p (x : U) : 0 ≤ c - c * x.val := by nlinarith [x.property.2]
  constructor
  · intro x y hxy
    have h : x.val < y.val := hxy
    have pos : 0 < c - c * x.val := by nlinarith [p y]
    exact (ENNReal.ofReal_lt_ofReal_iff pos).2 (by nlinarith)
  · change ENNReal.ofReal (c - c * 1) = 0
    simp
  intro x y
  unfold linearGen
  rw [luka_val, ← ENNReal.ofReal_add (p x) (p y), ← ENNReal.ofReal_min]
  change _ = ENNReal.ofReal (min (c - c * 0) _)
  congr 1
  rw [max_def, min_def]
  split_ifs <;> nlinarith

theorem gen_unique {T F : Op} {t : Gen} (h : AddGen T t) (k : AddGen F t) : T = F := by
  funext x y
  exact h.anti.injective ((h.add x y).trans (k.add x y).symm)

def NilpotentN (T : Op) : Prop :=
  ∀ x : U, 0 < x → x < 1 → ∃ n : ℕ, 0 < n ∧ powerT T x n = 0

theorem arch_luka : ArchT luka := (linear_add (c := 1) (by norm_num)).arch

theorem nil_luka : NilpotentN luka := by
  intro x hx hx'
  obtain ⟨n, _, e⟩ := arch_luka x (mir x) hx hx' (mPos.mpr hx') (mTop.mpr hx)
  refine ⟨n + 1, by omega, ?_⟩
  rw [powerT]
  apply Subtype.ext
  rw [luka_val, max_eq_left]
  · rfl
  change (powerT luka x n).val < 1 - x.val at e
  linarith

noncomputable def cut : U := ⟨1 / 3, by norm_num, by norm_num⟩
theorem cut_val : cut.val = 1 / 3 := rfl
theorem cut_pos : 0 < cut := show (0 : ℝ) < 1 / 3 by norm_num
theorem cut_lt : cut < 1 := show (1 : ℝ) / 3 < 1 by norm_num

noncomputable def lowPart : PartI := ⟨0, cut, luka, cut_pos⟩
noncomputable def upPart : PartI := ⟨cut, 1, luka, cut_lt⟩
noncomputable def twoParts : Set PartI := {lowPart, upPart}

noncomputable def splitL : Op := fun x y =>
  if x ≤ cut ∧ y ≤ cut then toU (max 0 (x.val + y.val - 1 / 3))
  else if cut ≤ x ∧ cut ≤ y then toU (max (1 / 3) (x.val + y.val - 1))
  else min x y

theorem split_low {x y : U} (hx : x ≤ cut) (hy : y ≤ cut) :
    (splitL x y).val = max 0 (x.val + y.val - 1 / 3) := by
  rw [splitL, ite_eq_left ⟨hx, hy⟩]
  change x.val ≤ 1 / 3 at hx
  change y.val ≤ 1 / 3 at hy
  exact toU_mem ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩

theorem split_high {x y : U} (hx : cut ≤ x) (hy : cut ≤ y) :
    (splitL x y).val = max (1 / 3) (x.val + y.val - 1) := by
  by_cases e : x ≤ cut ∧ y ≤ cut
  · rw [e.1.antisymm hx, e.2.antisymm hy, split_low le_rfl le_rfl, cut_val]
    norm_num
  rw [splitL, ite_eq_right e, ite_eq_left ⟨hx, hy⟩]
  exact toU_mem ⟨le_max_of_le_left (by norm_num), max_le (by norm_num)
    (by linarith [x.property.2, y.property.2])⟩

theorem split_cross {x y : U} (hx : x < cut) (hy : cut < y) : splitL x y = x := by
  rw [splitL, ite_eq_right (fun p => hy.not_ge p.2), ite_eq_right (fun p => hx.not_ge p.1),
    min_eq_left (hx.trans hy).le]

theorem low_formula {x y : U} (hx : x ∈ lowPart.seg) (hy : y ∈ lowPart.seg) :
    splitL x y ∈ lowPart.seg ∧
    lowPart.phi (splitL x y) = luka (lowPart.phi x) (lowPart.phi y) := by
  have e := split_low hx.2 hy.2
  have h : splitL x y ∈ lowPart.seg := by
    refine ⟨uLow _, ?_⟩
    change (splitL x y).val ≤ 1 / 3
    rw [e]
    have vx : x.val ≤ 1 / 3 := hx.2
    have vy : y.val ≤ 1 / 3 := hy.2
    exact max_le (by norm_num) (by linarith)
  refine ⟨h, Subtype.ext ?_⟩
  rw [PartI.val_phi h, luka_val, PartI.val_phi hx, PartI.val_phi hy, e]
  change (max 0 _ - 0) / (1 / 3 - 0) =
    max 0 ((x.val - 0) / (1 / 3 - 0) + (y.val - 0) / (1 / 3 - 0) - 1)
  norm_num [div_eq_mul_inv, max_def]
  split_ifs <;> linarith

theorem high_formula {x y : U} (hx : x ∈ upPart.seg) (hy : y ∈ upPart.seg) :
    splitL x y ∈ upPart.seg ∧
    upPart.phi (splitL x y) = luka (upPart.phi x) (upPart.phi y) := by
  have e := split_high hx.1 hy.1
  have h : splitL x y ∈ upPart.seg := by
    refine ⟨?_, uHigh _⟩
    change (1 : ℝ) / 3 ≤ (splitL x y).val
    rw [e]
    exact le_max_left _ _
  refine ⟨h, Subtype.ext ?_⟩
  rw [PartI.val_phi h, luka_val, PartI.val_phi hx, PartI.val_phi hy, e]
  change (max (1 / 3) _ - 1 / 3) / (1 - 1 / 3) =
    max 0 ((x.val - 1 / 3) / (1 - 1 / 3) + (y.val - 1 / 3) / (1 - 1 / 3) - 1)
  norm_num [div_eq_mul_inv, max_def]
  split_ifs <;> linarith

theorem split_rep : OrdN splitL twoParts := by
  have c : ContArchN luka := ⟨norm_luka, cont_luka, arch_luka⟩
  constructor
  · exact ⟨lowPart, Or.inl rfl⟩
  · intro C hc D hd hne
    simp only [twoParts, mem_insert_iff, mem_singleton_iff] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact (hne rfl).elim
    · exact Or.inl le_rfl
    · exact Or.inr le_rfl
    exact (hne rfl).elim
  · intro C hc
    simp only [twoParts, mem_insert_iff, mem_singleton_iff] at hc
    rcases hc with rfl | rfl <;> exact c
  · intro C hc x y hx hy
    simp only [twoParts, mem_insert_iff, mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · exact low_formula hx hy
    exact high_formula hx hy
  intro x y none
  have l : ¬ (x ≤ cut ∧ y ≤ cut) := fun e =>
    none ⟨lowPart, Or.inl rfl, ⟨uLow _, e.1⟩, ⟨uLow _, e.2⟩⟩
  have u : ¬ (cut ≤ x ∧ cut ≤ y) := fun e =>
    none ⟨upPart, Or.inr rfl, ⟨e.1, uHigh _⟩, ⟨e.2, uHigh _⟩⟩
  rw [splitL, ite_eq_right l, ite_eq_right u]

theorem split_cut : splitL cut cut = cut := by
  apply Subtype.ext
  rw [split_low le_rfl le_rfl, cut_val]
  norm_num

def claim_32 : Prop :=
  (∀ c ∈ ({1 / 3, 2 / 3} : Set ℝ), AddGen luka (linearGen c) ∧
    ∀ T : Op, AddGen T (linearGen c) → T = luka) ∧
  NormT luka ∧ NilpotentN luka ∧ IsCont luka ∧ ArchT luka ∧ OrdN splitL twoParts ∧ NormT splitL

theorem prove_claim_32 : claim_32 := by
  refine ⟨?_, norm_luka, nil_luka, cont_luka, arch_luka, split_rep, split_rep.norm⟩
  intro c hc
  have h : 0 < c := by
    simp only [mem_insert_iff, mem_singleton_iff] at hc
    rcases hc with rfl | rfl <;> norm_num
  exact ⟨linear_add h, fun _ g => gen_unique g (linear_add h)⟩

def claim_33 : Prop :=
  (∀ x y : U, x ≤ cut → y ≤ cut →
    (splitL x y).val = max 0 (x.val + y.val - 1 / 3) ∧ splitL x y ∈ lowPart.seg) ∧
  (∀ x y : U, cut ≤ x → cut ≤ y →
    (splitL x y).val = max (1 / 3) (x.val + y.val - 1) ∧ splitL x y ∈ upPart.seg)

theorem prove_claim_33 : claim_33 :=
  ⟨fun _ _ hx hy => ⟨split_low hx hy, (low_formula ⟨uLow _, hx⟩ ⟨uLow _, hy⟩).1⟩,
    fun _ _ hx hy => ⟨split_high hx hy, (high_formula ⟨hx, uHigh _⟩ ⟨hy, uHigh _⟩).1⟩⟩

theorem split_strict_low {x : U} (hx : 0 < x) (hx' : x < cut) : splitL x x < x := by
  change (splitL x x).val < x.val
  rw [split_low hx'.le hx'.le]
  change x.val < 1 / 3 at hx'
  exact max_lt hx (by linarith)

theorem split_grid_fails {n : ℕ} (hn : 4 ≤ n) (hd : ¬ 3 ∣ n) :
    ¬ Assoc (disc n splitL) := by
  let i := n / 3
  let x := tick n i
  let y := tick n (i + 1)
  have hi : 0 < i := by unfold i; omega
  have hu : i + 1 ≤ n := by unfold i; omega
  have l : 3 * i < n := by unfold i; omega
  have r : n < 3 * (i + 1) := by unfold i; omega
  have t : 3 * (i + 1) ≤ 2 * n := by unfold i; omega
  have l' : 3 * (i : ℝ) < n := by exact_mod_cast l
  have r' : (n : ℝ) < 3 * ((i : ℝ) + 1) := by exact_mod_cast r
  have t' : 3 * ((i : ℝ) + 1) ≤ 2 * n := by exact_mod_cast t
  have hn0 : 0 < n := by omega
  have p : 0 < (n : ℝ) := by positivity
  have lx : x < cut := by
    change (tick n i).val < cut.val
    rw [val_tick (by omega), cut_val, div_lt_div_iff₀ p (by norm_num)]
    linarith
  have ly : cut < y := by
    change cut.val < (tick n (i + 1)).val
    rw [val_tick hu, cut_val, Nat.cast_succ, div_lt_div_iff₀ (by norm_num) p]
    linarith
  have uy : y.val ≤ 2 / 3 := by
    unfold y
    rw [val_tick hu, Nat.cast_succ, div_le_div_iff₀ p (by norm_num)]
    linarith
  have dc : dn n cut = x := by
    apply dn_cell hn0
    · rw [← val_tick (show i ≤ n by omega)]
      exact lx.le
    have e : cut.val < (tick n (i + 1)).val := ly
    rwa [val_tick hu, Nat.cast_succ] at e
  have yy : splitL y y = cut := by
    apply Subtype.ext
    rw [split_high ly.le ly.le, cut_val, max_eq_left (by linarith)]
  have gx : Grid n x := tick_grid (by omega)
  have gy : Grid n y := tick_grid hu
  have xy' : disc n splitL x y = x := by
    rw [grid_disc hn0 split_rep.norm.toBasicN gx gy, split_cross lx ly, gx.fixed hn0]
  have yy' : disc n splitL y y = x := by
    rw [grid_disc hn0 split_rep.norm.toBasicN gy gy, yy, dc]
  have xx : disc n splitL x x < x := by
    rw [grid_disc hn0 split_rep.norm.toBasicN gx gx]
    exact (dn_le hn0 _).trans_lt (split_strict_low (tick_pos hn0 hi) lx)
  intro a
  have e := a x y y
  rw [xy', xy', yy'] at e
  exact xx.ne' e

def claim_34 : Prop := ∀ n : ℕ, 0 < n → NormT (disc n splitL)

theorem refute_claim_34 : ¬ claim_34 :=
  fun h => split_grid_fails (by decide : 4 ≤ 4) (by decide) (h 4 (by decide)).assoc

theorem disc_le_two {T : Op} {n : ℕ} (h : BasicN T) (hn : 0 < n) (k : n ≤ 2) :
    NormT (disc n T) := by
  have d (x : U) (hx : x < 1) : dn n x = 0 ∨ dn n x = tick n 1 := by
    have v := rankN_lt hn hx
    have p : rankN n x = 0 ∨ rankN n x = 1 := by omega
    rcases p with e | e
    · exact Or.inl (by rw [dn, e, tick_zero])
    exact Or.inr (by rw [dn, e])
  have b := disc_basic hn h
  have right (x : U) : disc n T x 0 = 0 := by rw [b.comm, b.zero]
  have e (x y : U) (hx : x < 1) (hy : y < 1) : dn n (disc n T x y) = disc n T x y := by
    rw [disc_mid hx hy]
    exact (dn_grid _ _).fixed hn
  refine ⟨b, b.extendAssoc ?_⟩
  intro x y z hx hy hz
  rw [disc_restrict hn h ((b.first x y).trans_lt hx) hz,
    disc_restrict hn h hx ((b.first y z).trans_lt hy), e x y hx hy, e y z hy hz,
    disc_restrict hn h hx hy, disc_restrict hn h hy hz]
  rcases d x hx with ex | ex
  · rw [ex, b.zero, b.zero, b.zero]
  rcases d y hy with ey | ey
  · rw [ey, right, b.zero, right]
  rcases d z hz with ez | ez
  · rw [ez, right, right, right]
  rw [ex, ey, ez, b.comm (disc n T _ _)]

theorem split_grid_closed {n : ℕ} (hn : 0 < n) (gc : Grid n cut) :
    ClosedGrid n splitL := by
  have hp : 0 < (n : ℝ) := by positivity
  intro x y gx gy
  by_cases e : x ≤ cut ∧ y ≤ cut
  · rcases le_total (x.val + y.val) cut.val with l | l
    · have h : splitL x y = 0 := by
        apply Subtype.ext
        rw [split_low e.1 e.2, ← cut_val, max_eq_left (sub_nonpos.mpr l)]
        rfl
      rw [h]
      exact zero_grid n
    obtain ⟨i, hi, hv⟩ := gx
    obtain ⟨j, hj, hw⟩ := gy
    obtain ⟨k, hk, hc⟩ := gc
    have vy : y.val ≤ cut.val := e.2
    rw [hv, hw, hc, ← add_div, div_le_div_iff_of_pos_right hp] at l
    rw [hw, hc, div_le_div_iff_of_pos_right hp] at vy
    have l' : k ≤ i + j := by exact_mod_cast l
    have vy' : j ≤ k := by exact_mod_cast vy
    refine ⟨i + j - k, by omega, ?_⟩
    rw [split_low e.1 e.2, ← cut_val, hv, hw, hc, Nat.cast_sub l', Nat.cast_add,
      ← add_div, ← sub_div, max_eq_right (div_nonneg (sub_nonneg.mpr l) hp.le)]
  by_cases u : cut ≤ x ∧ cut ≤ y
  · rcases le_total (x.val + y.val - 1) cut.val with l | l
    · have h : splitL x y = cut := by
        apply Subtype.ext
        rw [split_high u.1 u.2, ← cut_val, max_eq_left l]
      rwa [h]
    have he : splitL x y = luka x y := by
      apply Subtype.ext
      rw [split_high u.1 u.2, luka_val, ← cut_val, max_eq_right l,
        max_eq_right (cut.property.1.trans l)]
    rw [he]
    exact grid_luka hn _ _ gx gy
  rw [splitL, ite_eq_right e, ite_eq_right u]
  exact min_grid _ _ _ gx gy

theorem split_spectrum {n : ℕ} (hn : 0 < n) :
    NormT (disc n splitL) ↔ n ≤ 2 ∨ 3 ∣ n := by
  constructor
  · intro h
    by_contra! e
    have h4 : 4 ≤ n := by omega
    exact split_grid_fails h4 e.2 h.assoc
  rintro (h | h)
  · exact disc_le_two split_rep.norm.toBasicN hn h
  have gc : Grid n cut := by
    refine ⟨n / 3, by omega, ?_⟩
    rw [cut_val, Nat.cast_div_charZero h, Nat.cast_ofNat]
    have hp : 0 < (n : ℝ) := by positivity
    field_simp
  exact disc_closed hn split_rep.norm (split_grid_closed hn gc)

def GridOutput (C : PartI) (n : ℕ) : Prop :=
  ∀ x y : U, Grid n x → Grid n y → x < 1 → y < 1 → x ∈ C.seg → y ∈ C.seg →
    ∃ z : U, Grid n z ∧ z < 1 ∧ z ∈ C.seg ∧ C.op (C.phi x) (C.phi y) = C.phi z

theorem split_not_grid {C : PartI} (hc : C ∈ twoParts) {x : U} (hx : x ∈ C.seg)
    (gx : Grid 4 x) (hx' : x < 1) (k : ¬ Grid 4 (splitL x x)) : ¬ GridOutput C 4 := by
  intro h
  obtain ⟨z, gz, _, hz, e⟩ := h x x gx gx hx' hx' hx hx
  obtain ⟨ht, et⟩ := split_rep.inside C hc x x hx hx
  apply k
  rwa [(PartI.eq_phi ht hz).mp (et.trans e)]

def claim_35 : Prop := ∀ n : ℕ, 0 < n → GridOutput lowPart n

theorem refute_claim_35 : ¬ claim_35 := by
  intro h
  let x := tick 4 1
  have hx : x.val = 1 / 4 := by rw [show x = tick 4 1 from rfl, val_tick (by decide)]; norm_num
  have l : x ≤ cut := by
    change x.val ≤ cut.val
    rw [hx, cut_val]
    norm_num
  apply split_not_grid (C := lowPart) (Or.inl rfl) (x := x) ⟨uLow _, l⟩
    (tick_grid (by decide)) (tick_lt (by decide)) _ (h 4 (by decide))
  have e : (splitL x x).val = 1 / 6 := by rw [split_low l l, hx]; norm_num
  apply no_small_grid (by decide)
  · change (0 : ℝ) < (splitL x x).val
    rw [e]
    norm_num
  rw [e]
  norm_num

def claim_36 : Prop := ∀ n : ℕ, 0 < n → GridOutput upPart n

theorem refute_claim_36 : ¬ claim_36 := by
  intro h
  let x := tick 4 2
  have hx : x.val = 1 / 2 := by rw [show x = tick 4 2 from rfl, val_tick (by decide)]; norm_num
  have l : cut ≤ x := by
    change cut.val ≤ x.val
    rw [hx, cut_val]
    norm_num
  apply split_not_grid (C := upPart) (Or.inr rfl) (x := x) ⟨l, uHigh _⟩
    (tick_grid (by decide)) (tick_lt (by decide)) _ (h 4 (by decide))
  rintro ⟨i, hi, he⟩
  rw [split_high l l, hx] at he
  interval_cases i <;> norm_num at he

def claim_37 : Prop := ¬ ArchT splitL ∧ ¬ StrictT splitL ∧ ¬ Below splitL

theorem prove_claim_37 : claim_37 := by
  have p : ¬ Below splitL := by
    intro b
    have e := b cut cut cut_pos cut_lt cut_pos cut_lt
    rw [split_cut, min_self] at e
    exact lt_irrefl _ e
  exact ⟨fun a => p (archBelow split_rep.norm a),
    fun q => p (strictBelow split_rep.norm.toBasicN q), p⟩

structure Shape (F : ℝ → ℝ) : Prop where
  zero : F 0 = 0
  pos : ∀ u : ℝ, 0 < u → 0 < F u
  convex : ConvexOn ℝ (Ici 0) F

theorem Shape.nonneg {F : ℝ → ℝ} (q : Shape F) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ F u := by
  rcases hu.eq_or_lt with h | h
  · rw [← h, q.zero]
  exact (q.pos _ h).le

theorem Shape.super {F : ℝ → ℝ} (q : Shape F) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    F u + F v ≤ F (u + v) := by
  rcases (add_nonneg hu hv).eq_or_lt with e | e
  · rw [show u = 0 by linarith, q.zero, zero_add, zero_add]
  have h := balanced q.convex (mem_Ici.mpr le_rfl) (mem_Ici.mpr e.le) hv
    (show v ≤ u + v by linarith) e
  rwa [q.zero, zero_add, zero_add, add_sub_cancel_right] at h

theorem Shape.strict {F : ℝ → ℝ} (q : Shape F) : StrictMonoOn F (Ici 0) := by
  intro x hx y _ hxy
  have p := sub_pos.mpr hxy
  have e := q.super (show 0 ≤ x from hx) p.le
  rw [add_sub_cancel] at e
  exact (lt_add_of_pos_right _ (q.pos _ p)).trans_le e

theorem Shape.onto {F : ℝ → ℝ} (q : Shape F) {y : ℝ} (hy : 0 ≤ y) :
    ∃ x : ℝ, 0 ≤ x ∧ F x = y := by
  rcases hy.eq_or_lt with e | e
  · exact ⟨0, le_rfl, q.zero.trans e⟩
  have p := q.pos 1 zero_lt_one
  have r := div_pos e p
  have a : ContinuousOn F (Ioi (0 : ℝ)) := by
    simpa only [interior_Ici] using q.convex.continuousOn_interior
  rcases lt_trichotomy (y / F 1) 1 with h | h | h
  · have b := q.convex.secant_mono_aux1 (mem_Ici.mpr le_rfl)
      (mem_Ici.mpr (show (0 : ℝ) ≤ 1 by norm_num)) r h
    rw [q.zero, sub_zero, sub_zero, mul_zero, zero_add, one_mul, div_mul_cancel₀ _ p.ne'] at b
    have s := a.mono (show Icc (y / F 1) 1 ⊆ Ioi 0 from fun _ h' => r.trans_le h'.1)
    obtain ⟨x, hx, ex⟩ := intermediate_value_Icc h.le s
      (show y ∈ Icc (F (y / F 1)) (F 1) from
        ⟨b, by simpa using ((div_lt_iff₀ p).mp h).le⟩)
    exact ⟨x, r.le.trans hx.1, ex⟩
  · exact ⟨1, zero_le_one, ((div_eq_one_iff_eq p.ne').mp h).symm⟩
  have b := q.convex.secant_mono_aux1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr r.le)
    (show (0 : ℝ) < 1 by norm_num) h
  rw [q.zero, sub_zero, sub_zero, mul_zero, zero_add, one_mul, div_mul_cancel₀ _ p.ne'] at b
  have s := a.mono (show Icc 1 (y / F 1) ⊆ Ioi 0 from fun _ h' =>
    lt_of_lt_of_le zero_lt_one h'.1)
  obtain ⟨x, hx, ex⟩ := intermediate_value_Icc h.le s
    (show y ∈ Icc (F 1) (F (y / F 1)) from
      ⟨by simpa using ((lt_div_iff₀ p).mp h).le, b⟩)
  exact ⟨x, zero_le_one.trans hx.1, ex⟩

theorem Shape.chain {F : ℝ → ℝ} (q : Shape F) {f : ℝ → ℝ} {s : Set ℝ}
    (c : ConvexOn ℝ s f) (nonneg : ∀ x ∈ s, 0 ≤ f x) :
    ConvexOn ℝ s (fun x => F (f x)) := by
  refine ⟨c.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have e := c.2 hx hy ha hb hab
  have h := q.convex.2 (mem_Ici.mpr (nonneg x hx)) (mem_Ici.mpr (nonneg y hy)) ha hb hab
  have k := nonneg _ (c.1 hx hy ha hb hab)
  exact (q.strict.monotoneOn (mem_Ici.mpr k) (mem_Ici.mpr (k.trans e)) e).trans h

theorem Shape.compose {F G : ℝ → ℝ} (q : Shape F) (p : Shape G) :
    Shape (fun u => F (G u)) :=
  ⟨by rw [p.zero, q.zero], fun u h => q.pos _ (p.pos u h),
    q.chain p.convex (fun _ h => p.nonneg h)⟩

noncomputable def extendGen (f : ℝ → ℝ) : Gen :=
  fun x => if x = 0 then ∞ else ENNReal.ofReal (f x.val)

theorem extend_zero (f : ℝ → ℝ) : extendGen f 0 = ∞ := by simp [extendGen]

theorem extend_val {f : ℝ → ℝ} {x : U} (hx : 0 < x) :
    extendGen f x = ENNReal.ofReal (f x.val) := ite_eq_right hx.ne'

def FromLog (f F : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → x ≤ 1 → f x = F (-Real.log x)

theorem nlog_nonneg {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.le hx')

theorem nlog_convex : ConvexOn ℝ (Ioc (0 : ℝ) 1) (fun x => -Real.log x) :=
  (strictConcaveOn_log_Ioi.concaveOn.neg).subset (fun _ h => h.1) (convex_Ioc _ _)

theorem FromLog.ext {F f : ℝ → ℝ} (a : FromLog f F) {x : U} (hx : 0 < x) :
    extendGen f x = ENNReal.ofReal (F (-Real.log x.val)) := by
  rw [extend_val hx, a _ hx x.property.2]

theorem FromLog.anti {F f : ℝ → ℝ} (a : FromLog f F) (q : Shape F) :
    StrictAnti (extendGen f) := by
  intro x y hxy
  have hy := (uLow x).trans_lt hxy
  rw [a.ext hy]
  rcases (uLow x).eq_or_lt with h | h
  · rw [← h, extend_zero]
    exact ENNReal.ofReal_lt_top
  rw [a.ext h]
  have bx := nlog_nonneg (x := x.val) h x.property.2
  have by' := nlog_nonneg (x := y.val) hy y.property.2
  have e := q.strict (mem_Ici.mpr by') (mem_Ici.mpr bx)
    (neg_lt_neg (Real.log_lt_log (show (0 : ℝ) < x.val from h) hxy))
  exact (ENNReal.ofReal_lt_ofReal_iff ((q.nonneg by').trans_lt e)).mpr e

theorem FromLog.one {F f : ℝ → ℝ} (a : FromLog f F) (q : Shape F) : extendGen f 1 = 0 := by
  rw [a.ext (show (0 : U) < 1 from zero_lt_one)]
  change ENNReal.ofReal (F (-Real.log 1)) = 0
  rw [Real.log_one, neg_zero, q.zero, ENNReal.ofReal_zero]

theorem FromLog.surjective {F f : ℝ → ℝ} (a : FromLog f F) (q : Shape F) :
    Function.Surjective (extendGen f) := by
  intro y
  by_cases h : y = ∞
  · exact ⟨0, (extend_zero f).trans h.symm⟩
  obtain ⟨u, hu, e⟩ := q.onto (show 0 ≤ y.toReal from ENNReal.toReal_nonneg)
  let x : U := ⟨Real.exp (-u), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)⟩
  refine ⟨x, ?_⟩
  rw [a.ext (show 0 < x from Real.exp_pos _)]
  change ENNReal.ofReal (F (-Real.log (Real.exp (-u)))) = _
  rw [Real.log_exp, neg_neg, e, ENNReal.ofReal_toReal h]

theorem FromLog.convex {F f : ℝ → ℝ} (a : FromLog f F) (q : Shape F) :
    ConvexGen (extendGen f) := by
  unfold ConvexGen finiteGen
  rw [ite_eq_left (extend_zero f)]
  apply (q.chain nlog_convex (fun _ h => nlog_nonneg h.1 h.2)).congr
  intro x hx
  have he := toU_mem (show x ∈ Icc (0 : ℝ) 1 from ⟨hx.1.le, hx.2⟩)
  have hp : 0 < toU x := show (0 : ℝ) < (toU x).val from hx.1.trans_eq he.symm
  rw [genVal, a.ext hp, he, ENNReal.toReal_ofReal (q.nonneg (nlog_nonneg hx.1 hx.2))]

theorem FromLog.bound {F f : ℝ → ℝ} (a : FromLog f F) (q : Shape F) {n : ℕ} (hn : 4 ≤ n) :
    GenBound n (extendGen f) := by
  have hn0 : 0 < n := by omega
  have h1 : 0 < (lowP n).val := tick_pos hn0 (by omega)
  have h2 : 0 < (nextP n).val := tick_pos hn0 (by omega)
  have h3 : 0 < (twoP n).val := tick_pos hn0 (by omega)
  have p1 := nlog_nonneg h1 (lowP n).property.2
  have p2 := nlog_nonneg h2 (nextP n).property.2
  have p3 := nlog_nonneg h3 (twoP n).property.2
  have h4 : (lowP n).val ≤ (nextP n).val * (twoP n).val := (product_cross hn).2
  have he := neg_le_neg (Real.log_le_log h1 h4)
  rw [Real.log_mul h2.ne' h3.ne', neg_add] at he
  unfold GenBound
  rw [a.ext (show 0 < nextP n from h2), a.ext (show 0 < twoP n from h3),
    a.ext (show 0 < lowP n from h1), ← ENNReal.ofReal_add (q.nonneg p2) (q.nonneg p3)]
  exact ENNReal.ofReal_le_ofReal ((q.super p2 p3).trans (q.strict.monotoneOn
    (mem_Ici.mpr (add_nonneg p2 p3)) (mem_Ici.mpr p1) he))

theorem strict_realization {t : Gen} (a : StrictAnti t) (s : Function.Surjective t)
    (h0 : t 0 = ∞) (h1 : t 1 = 0) :
    ∃ T : Op, AddGen T t ∧ NormT T ∧ IsCont T ∧ StrictT T := by
  let E : U ≃o (ℝ≥0∞)ᵒᵈ :=
    { toEquiv := Equiv.ofBijective (fun x => OrderDual.toDual (t x))
        ⟨fun _ _ h => a.injective h, fun y => s (OrderDual.ofDual y)⟩
      map_rel_iff' := a.le_iff_ge }
  let invT : ℝ≥0∞ → U := fun x => E.symm (OrderDual.toDual x)
  let T : Op := fun x y => invT (t x + t y)
  have val (x y : U) : t (T x y) = t x + t y := E.apply_symm_apply _
  have gen : AddGen T t := ⟨a, h1, fun x y => by rw [val, h0, min_eq_right le_top]⟩
  refine ⟨T, gen, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro x y
    apply a.injective
    rw [val, val, add_comm]
  · intro x y z h
    apply a.le_iff_ge.mp
    rw [val, val]
    exact add_le_add_right (a.antitone h) _
  · intro x
    apply a.injective
    rw [val, h1, add_zero]
  · intro x y z
    apply a.injective
    rw [val, val, val, val, add_assoc]
  · have ct : Continuous t := E.continuous
    have ci : Continuous invT := E.symm.continuous
    exact ci.comp ((ct.comp continuous_fst).add (ct.comp continuous_snd))
  intro x hx y z h
  apply a.lt_iff_gt.mp
  rw [val, val]
  exact ENNReal.add_lt_add_left (gen.fin hx) (a h)

def FamilyValid (f : ℝ → ℝ) : Prop :=
  (∃! T : Op, AddGen T (extendGen f)) ∧ ConvexGen (extendGen f) ∧
  ∀ T : Op, AddGen T (extendGen f) →
    NormT T ∧ IsCont T ∧ StrictT T ∧ ∀ n : ℕ, 4 ≤ n →
      GenBound n (extendGen f) ∧ ¬ Assoc (disc n T)

theorem family_valid {F f : ℝ → ℝ} (a : FromLog f F) (q : Shape F) : FamilyValid f := by
  obtain ⟨T, g, h, c, b⟩ := strict_realization (a.anti q) (a.surjective q)
    (extend_zero _) (a.one q)
  refine ⟨⟨T, g, fun _ k => gen_unique k g⟩, a.convex q, ?_⟩
  intro S hs
  have he := gen_unique hs g
  subst S
  exact ⟨h, c, b, fun n hn => ⟨a.bound q hn, prove_claim_6 n T _ hn h b g
    (a.convex q) (a.bound q hn)⟩⟩

def claim_38 : Prop := ∀ (n : ℕ) (T : Op) (t : Gen), 4 ≤ n → NormT T → StrictT T →
    AddGen T t → ConvexGen t → GenBound n t → BandWitness n T

theorem prove_claim_38 : claim_38 := fun _ _ _ hn h s g c p =>
  band_cross hn h.toBasicN (strictBelow h.toBasicN s) (g.cross hn c p)

def claim_39 : Prop := ∀ (T : Op) (t : Gen), NormT T → StrictT T →
    AddGen T t → ConvexGen t → Assoc (disc 2 T) ∧ Assoc (disc 3 T)

theorem prove_claim_39 : claim_39 := by
  intro T t h s _ _
  obtain ⟨e, f⟩ := prove_claim_4 T h (Or.inr (Or.inr s))
  exact ⟨e.assoc, f.assoc⟩

theorem shape_id : Shape (fun u => u) := by
  exact ⟨rfl, fun _ h => h, ⟨convex_Ici _, fun _ _ _ _ _ _ _ _ _ => le_rfl⟩⟩

theorem shape_rpow {p : ℝ} (hp : 1 ≤ p) : Shape (fun x : ℝ => x ^ p) :=
  ⟨Real.zero_rpow (by linarith), fun _ h => Real.rpow_pos_of_pos h _, convexOn_rpow hp⟩

noncomputable def expScale (k u : ℝ) : ℝ := (Real.exp (k * u) - 1) / k

theorem shape_expScale {k : ℝ} (hk : 0 < k) : Shape (expScale k) := by
  constructor
  · simp [expScale]
  · intro x hx
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hk hx))) hk
  refine ⟨convex_Ici _, ?_⟩
  intro x _ y _ a b ha hb hab
  have h := convexOn_exp.2 (mem_univ (k * x)) (mem_univ (k * y)) ha hb hab
  simp only [smul_eq_mul] at h
  unfold expScale
  simp only [smul_eq_mul, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hk.le
  rw [show k * (a * x + b * y) = a * (k * x) + b * (k * y) by ring]
  linarith

theorem shape_odds : Shape (fun u => Real.exp u - 1) := by
  have eq : expScale 1 = fun u => Real.exp u - 1 := by
    funext u
    simp [expScale]
  rw [← eq]
  exact shape_expScale zero_lt_one

theorem odds_log {x : ℝ} (hx : 0 < x) : (1 - x) / x = Real.exp (-Real.log x) - 1 := by
  rw [Real.exp_neg, Real.exp_log hx]
  field_simp

theorem log_family : FamilyValid (fun x => -Real.log x) :=
  family_valid (fun _ _ _ => rfl) shape_id

def claim_40 : Prop := FamilyValid (fun x => -Real.log x) ∧
    ∀ p : ℝ, p < 0 → FamilyValid (fun x => (1 - x ^ p) / p)

theorem prove_claim_40 : claim_40 := by
  refine ⟨log_family, ?_⟩
  intro p hp
  apply family_valid _ (shape_expScale (neg_pos.mpr hp))
  intro x hx _
  change (1 - x ^ p) / p = _
  rw [expScale, neg_mul_neg, mul_comm p, Real.rpow_def_of_pos hx]
  rw [div_neg, ← neg_div, neg_sub]

noncomputable def hamShape (p u : ℝ) : ℝ := Real.log (p * Real.exp u + (1 - p))

theorem ham_deriv {p : ℝ} (hp : 0 < p) (hp' : p < 1) (u : ℝ) :
    HasDerivAt (hamShape p) (p * Real.exp u / (p * Real.exp u + (1 - p))) u := by
  have h : 0 < p * Real.exp u + (1 - p) :=
    add_pos (mul_pos hp (Real.exp_pos _)) (sub_pos.mpr hp')
  exact (((Real.hasDerivAt_exp u).const_mul p).add_const (1 - p)).log h.ne'

theorem ham_shape {p : ℝ} (hp : 0 < p) (hp' : p < 1) : Shape (hamShape p) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hamShape, Real.exp_zero, mul_one, add_sub_cancel, Real.log_one]
  · intro u hu
    apply Real.log_pos
    nlinarith [Real.one_lt_exp_iff.mpr hu]
  have h : Differentiable ℝ (hamShape p) := fun u => (ham_deriv hp hp' u).differentiableAt
  apply ConvexOn.subset _ (subset_univ _) (convex_Ici _)
  apply Monotone.convexOn_univ_of_deriv h
  intro x y hxy
  rw [(ham_deriv hp hp' x).deriv, (ham_deriv hp hp' y).deriv]
  have q := sub_pos.mpr hp'
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy) hp.le) q.le]

def claim_41 : Prop := FamilyValid (fun x => (1 - x) / x) ∧
    ∀ p : ℝ, 0 < p → p < 1 →
      FamilyValid (fun x => Real.log ((p + (1 - p) * x) / x))

theorem prove_claim_41 : claim_41 := by
  refine ⟨family_valid (fun _ hx _ => odds_log hx) shape_odds, ?_⟩
  intro p hp hp'
  apply family_valid _ (ham_shape hp hp')
  intro x hx _
  change Real.log ((p + (1 - p) * x) / x) = _
  rw [hamShape, Real.exp_neg, Real.exp_log hx]
  congr 1
  field_simp

noncomputable def frankArg (k u : ℝ) := k * Real.exp (-u)

noncomputable def frankShape (k u : ℝ) :=
  Real.log (1 - Real.exp (-k)) - Real.log (1 - Real.exp (-(frankArg k u)))

theorem frankPos {k : ℝ} (hk : 0 < k) (u : ℝ) : 0 < frankArg k u :=
  mul_pos hk (Real.exp_pos _)

theorem one_minus_exp {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-x) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))

theorem frank_deriv {k : ℝ} (hk : 0 < k) (u : ℝ) :
    HasDerivAt (frankShape k) (frankArg k u / (Real.exp (frankArg k u) - 1)) u := by
  have v : HasDerivAt (frankArg k) (-(frankArg k u)) u := by
    convert ((hasDerivAt_id' u).neg.exp.const_mul k) using 1
    · rfl
    simp [frankArg]
  have h := (((v.neg.exp.const_sub 1).log (one_minus_exp (frankPos hk u)).ne').const_sub
    (Real.log (1 - Real.exp (-k))))
  have hp := Real.exp_pos (frankArg k u)
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr (frankPos hk u))
  convert h using 1
  · rfl
  simp only [Pi.neg_apply, neg_neg, Real.exp_neg]
  field_simp

theorem frank_shape {k : ℝ} (hk : 0 < k) : Shape (frankShape k) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [frankShape, frankArg]
  · intro u hu
    have h : frankArg k u < k := by
      have he := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu)
      simpa [frankArg] using mul_lt_mul_of_pos_left he hk
    exact sub_pos.mpr (Real.log_lt_log (one_minus_exp (frankPos hk u))
      (sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg h)) 1))
  apply ConvexOn.subset _ (subset_univ _) (convex_Ici _)
  apply Monotone.convexOn_univ_of_deriv (fun u => (frank_deriv hk u).differentiableAt)
  intro x y hxy
  rw [(frank_deriv hk x).deriv, (frank_deriv hk y).deriv]
  have hx := frankPos hk x
  have hy := frankPos hk y
  have h : frankArg k y ≤ frankArg k x :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hxy)) hk.le
  have e := convexOn_exp.secant_mono (mem_univ 0) (mem_univ (frankArg k y))
    (mem_univ (frankArg k x)) hy.ne' hx.ne' h
  rw [Real.exp_zero, sub_zero, sub_zero, div_le_div_iff₀ hy hx] at e
  rw [div_le_div_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hy))]
  linarith only [e]

def claim_42 : Prop := FamilyValid (fun x => -Real.log x) ∧
    ∀ p : ℝ, 0 < p → p < 1 → FamilyValid (fun x => Real.log ((p - 1) / (p ^ x - 1)))

theorem prove_claim_42 : claim_42 := by
  refine ⟨log_family, ?_⟩
  intro p hp hp'
  have hk := neg_pos.mpr (Real.log_neg hp hp')
  apply family_valid _ (frank_shape hk)
  intro x hx _
  change Real.log ((p - 1) / (p ^ x - 1)) = _
  rw [frankShape, ← Real.log_div (one_minus_exp hk).ne'
    (one_minus_exp (frankPos hk (-Real.log x))).ne', frankArg,
    neg_neg, neg_neg, Real.exp_log hp, Real.exp_log hx,
    neg_mul, neg_neg, ← Real.rpow_def_of_pos hp]
  rw [← neg_div_neg_eq (p - 1), neg_sub, neg_sub]

def claim_43 : Prop := ∀ p : ℝ, 1 ≤ p → FamilyValid (fun x => (-Real.log x) ^ p)

theorem prove_claim_43 : claim_43 :=
  fun _ hp => family_valid (fun _ _ _ => rfl) (shape_rpow hp)

def claim_44 : Prop := ∀ p : ℝ, 1 ≤ p → FamilyValid (fun x => ((1 - x) / x) ^ p)

theorem prove_claim_44 : claim_44 := by
  intro p hp
  apply family_valid _ ((shape_rpow hp).compose shape_odds)
  intro x hx _
  exact congrArg (fun u : ℝ => u ^ p) (odds_log hx)

def claim_45 : Prop := FamilyValid (fun x => -Real.log x)

theorem prove_claim_45 : claim_45 := log_family

theorem up_cell {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {x : U}
    (l : ((k : ℝ) - 1) / n < x.val) (r : x.val ≤ (k : ℝ) / n) :
    (up n x).val = (k : ℝ) / n := by
  have p : 0 < (n : ℝ) := by positivity
  rw [div_lt_iff₀ p] at l
  rw [le_div_iff₀ p] at r
  have eq : ⌈(n : ℝ) * x.val⌉₊ = k := by
    rw [Nat.ceil_eq_iff hk.ne', Nat.cast_sub (by omega), Nat.cast_one, mul_comm]
    exact ⟨l, r⟩
  rw [up_val, eq]

theorem up_left {n : ℕ} (hn : 0 < n) (x : U) : ContinuousWithinAt (up n) (Iic x) x := by
  have cm : Continuous mir := unitInterval.continuous_symm
  have p : MapsTo mir (Iic x) (Ici (mir x)) := fun _ h => mLe.mpr h
  have c := (dn_right hn (mir x)).comp (cm.continuousWithinAt (s := Iic x)) p
  have e : up n = mir ∘ (dn n ∘ mir) := funext (up_dual hn)
  rw [e]
  exact cm.continuousAt.comp_continuousWithinAt c

def claim_46 : Prop := ∀ n : ℕ, 0 < n →
    up n 0 = 0 ∧ (∀ x, Grid n (up n x)) ∧
    ∀ (k : ℕ) (x : U), 0 < k → k ≤ n → ((k : ℝ) - 1) / n < x.val →
      x.val ≤ (k : ℝ) / n → (up n x).val = (k : ℝ) / n

theorem prove_claim_46 : claim_46 := by
  intro n hn
  have e : up n 0 = 0 := by rw [up_dual hn, m0, (one_grid hn).fixed hn, m1]
  exact ⟨e, fun x => tick_grid (ceil_le_n n x), fun _ _ hk _ => up_cell hn hk⟩

def claim_47 : Prop := ∀ n : ℕ, 4 ≤ n → ∀ x : U,
    x = 0 ∨
    (∃ k : ℕ, 0 < k ∧ k ≤ n - 2 ∧ ((k : ℝ) - 1) / n < x.val ∧ x.val ≤ (k : ℝ) / n) ∨
    (((n : ℝ) - 2) / n < x.val ∧ x.val ≤ 1 / ((n : ℝ) - 1)) ∨
    (((n : ℝ) - 1) / n < x.val ∧ x.val ≤ 1)

theorem refute_claim_47 : ¬ claim_47 := by
  intro q
  have e := q 4 le_rfl (tick 4 3)
  rcases e with h | ⟨k, _, hk, _, h⟩ | h | h
  · exact (tick_pos (by decide : 0 < 4) (by decide : 0 < 3)).ne' h
  · rw [val_tick (by decide)] at h
    interval_cases k <;> norm_num at h
  · rw [val_tick (by decide)] at h
    norm_num at h
  rw [val_tick (by decide)] at h
  norm_num at h

def claim_48 : Prop := ∀ n : ℕ, 0 < n →
    Monotone (up n) ∧ (∀ x, ContinuousWithinAt (up n) (Iic x) x) ∧
    (∀ x, (dn n x).val = 1 - (up n (mir x)).val)

theorem prove_claim_48 : claim_48 := by
  intro n hn
  refine ⟨?_, up_left hn, ?_⟩
  · intro x y hxy
    rw [up_dual hn, up_dual hn, mLe]
    exact dn_mono _ (mLe.mpr hxy)
  intro x
  rw [up_dual hn, m_m, mVal]
  ring

def claim_49 : Prop := ∀ (n : ℕ) (T S : Op), 0 < n → NormC S → T = dualT S →
    ∀ x y, (disc n T x y).val = 1 - (codisc n S (mir x) (mir y)).val

theorem prove_claim_49 : claim_49 := by
  intro n T S hn _ e x y
  rw [e, codisc_dual hn, dualT, m_m, m_m, mVal]
  ring

def claim_50 : Prop := ∀ (n : ℕ) (S : Op) (s : Gen), 4 ≤ n → NormC S → StrictC S →
    CoGen S s → ConvexCo s → CoBound n s →
    NormT (dualT S) ∧ StrictT (dualT S) ∧ AddGen (dualT S) (s ∘ mir) ∧
    ConvexGen (s ∘ mir) ∧ GenBound n (s ∘ mir) ∧ ¬ Assoc (disc n (dualT S))

theorem prove_claim_50 : claim_50 := by
  intro n S s hn h b g c p
  exact ⟨h.toN, strict_dual b, g.dual, c.dual, co_bound_dual hn p,
    prove_claim_6 n _ _ hn h.toN (strict_dual b) g.dual c.dual (co_bound_dual hn p)⟩

def claim_51 : Prop := ∀ T : Op, NormT T →
    ∃! A : List U → U, A [] = 1 ∧ (∀ x : U, A [x] = x) ∧
      (∀ l k : List U, A (l ++ k) = T (A l) (A k)) ∧
      (∀ (n : ℕ) (x : U), A (List.replicate n x) = powerT T x n)

theorem prove_claim_51 : claim_51 := by
  intro T h
  let A := fun l : List U => l.foldr T 1
  have e (x : U) (l : List U) : A (x :: l) = T x (A l) := rfl
  have d : A [] = 1 := rfl
  have unit (x : U) : A [x] = x := h.one _
  have append (l k : List U) : A (l ++ k) = T (A l) (A k) := by
    induction l with
    | nil => rw [List.nil_append, d, h.oneLeft]
    | cons x l ih => rw [List.cons_append, e, e, ih, h.assoc]
  refine ⟨A, ⟨d, unit, append, ?_⟩, ?_⟩
  · intro n x
    induction n with
    | zero => exact d
    | succ n ih => rw [List.replicate_succ, e, ih, powerT, h.comm]
  rintro B ⟨b0, b1, b2, _⟩
  funext l
  induction l with
  | nil => exact b0
  | cons x l ih =>
    have v : B (x :: l) = T (B [x]) (B l) := b2 [x] l
    rw [v, b1, ih, e]

def claim_52 : Prop :=
  (∀ (n : ℕ) (x : U), 0 < n → 0 ≤ x.val - (dn n x).val ∧
    x.val - (dn n x).val < 1 / (n : ℝ)) ∧
  (∀ x : U, Tendsto (fun n : ℕ => x.val - (dn n x).val) atTop (𝓝 0))

theorem prove_claim_52 : claim_52 := by
  have q (n : ℕ) (x : U) (hn : 0 < n) :
      0 ≤ x.val - (dn n x).val ∧ x.val - (dn n x).val < 1 / (n : ℝ) := by
    refine ⟨sub_nonneg.mpr (dn_le hn x), ?_⟩
    have e := dn_next hn x
    rw [val_dn]
    rw [add_div] at e
    linarith only [e]
  refine ⟨q, ?_⟩
  intro x
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat
  · exact (eventually_ge_atTop 1).mono (fun n hn => (q n x hn).1)
  exact (eventually_ge_atTop 1).mono (fun n hn => (q n x hn).2.le)

end Audit.A5255
