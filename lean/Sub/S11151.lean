import Audit.A11132
import Audit.A11132s1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11151

open Audit.A11132s1
open Finset

theorem costStep {B : ℕ} {p : ℕ → ℝ} (h : dayLaw p) (x : ℕ) :
    skiCost B (x+1) p = skiCost B x p +
      (B : ℝ) * p x + ∑' i, p (i+(x+1)) := by
  have he := ((summable_nat_add_iff x).mpr h.2.summable).tsum_eq_zero_add
  simp only [zero_add, show ∀ i : ℕ, i+1+x = i+(x+1) from fun i => by omega] at he
  unfold skiCost
  rw [sum_range_succ,he]
  rw [Nat.cast_add,Nat.cast_one]
  generalize (∑' i, p (i+(x+1))) = v
  ring


noncomputable def moveTail (p : ℕ → ℝ) (B y i : ℕ) : ℝ :=
  if i < y then p i + (if i = y-B then ∑' j, p (j+y) else 0) else 0

theorem finish156 (p : ℕ → ℝ) (B y : ℕ) {i : ℕ} (hi : y ≤ i) :
    moveTail p B y i = 0 := by simp [moveTail,not_lt.mpr hi]

theorem prefix156 {B y : ℕ} (hb : 0 < B) (hy : B ≤ y)
    (p f : ℕ → ℝ) :
    ∑ i ∈ range y, f i * moveTail p B y i =
    (∑ i ∈ range y, f i * p i) + f (y-B) * ∑' j, p (j+y) := by
  have hz : y-B < y := by omega
  calc
    _ = ∑ i ∈ range y, (f i * p i + if i = y-B then f i * (∑' j, p (j+y)) else 0) := by
      refine sum_congr rfl ?_
      intro i hi
      rw [moveTail, ite_eq_left (mem_range.mp hi), mul_add, mul_ite, mul_zero]
    _ = _ := by simp [sum_add_distrib, hz]
theorem movedLaw {p : ℕ → ℝ} {B y : ℕ} (hb : 0 < B) (hy : B ≤ y)
    (h : dayLaw p) : dayLaw (moveTail p B y) := by
  constructor
  · intro i
    have ha : 0 ≤ ∑' j, p (j+y) := tsum_nonneg (fun _ => h.1 _)
    unfold moveTail
    split
    · apply add_nonneg (h.1 _); split <;> simp [ha]
    · exact le_rfl
  · have he := prefix156 hb hy p (fun _ => 1)
    simp only [one_mul] at he
    have hs := h.2.summable.sum_add_tsum_nat_add y
    rw [hs,h.2.tsum_eq] at he
    rw [← he]
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    exact finish156 p B y (le_of_not_gt (fun he => hi (mem_range.mpr he)))

theorem costPrefix156 {p : ℕ → ℝ} (h : dayLaw p) (B x : ℕ) :
    skiCost B x p = (∑ i ∈ range x, ((B:ℝ)+i)*p i) +
      x * (1 - ∑ i ∈ range x, p i) := by
  have hs := h.2.summable.sum_add_tsum_nat_add x
  rw [h.2.tsum_eq] at hs
  have ht : ∑' i, p (i+x) = 1 - ∑ i ∈ range x, p i := by linarith only [hs]
  rw [skiCost,ht]

theorem costSame156 {B y : ℕ} (hb : 0 < B) (hy : B ≤ y) (p : ℕ → ℝ) :
    skiCost B y (moveTail p B y) = skiCost B y p := by
  have he := prefix156 hb hy p (fun i => (B:ℝ)+i)
  have hz : (fun i => moveTail p B y (i+y)) = fun _ => 0 :=
    funext fun _ => finish156 p B y (by omega)
  have hby : (B:ℝ) + (y-B:ℕ) = y := by rw [Nat.cast_sub hy]; ring
  unfold skiCost
  rw [he,hby,hz,tsum_zero,mul_zero,add_zero]

theorem stopped156 {p : ℕ → ℝ} {y x : ℕ} (h : dayLaw p)
    (q : ∀ i, y ≤ i → p i = 0) (B : ℕ) (hle : y ≤ x) :
    skiCost B x p = skiCost B y p := by
  induction x,hle using Nat.le_induction with
  | base => rfl
  | succ x hx ih =>
    have he : (fun i => p (i+(x+1))) = fun _ => 0 := funext fun i => q _ (by omega)
    rw [costStep h,ih,q _ hx,he,tsum_zero]
    ring

theorem prefixCut155 {p : ℕ → ℝ} {B y x : ℕ} (hx : x ≤ y) (f : ℕ → ℝ) :
    ∑ i ∈ range x, f i * moveTail p B y i =
      (∑ i ∈ range x, f i * p i) +
        (if y-B < x then f (y-B) * ∑' j, p (j+y) else 0) := by
  calc
    _ = ∑ i ∈ range x, (f i * p i + if i = y-B then f i * (∑' j, p (j+y)) else 0) := by
      refine sum_congr rfl ?_
      intro i hi
      rw [moveTail, ite_eq_left ((mem_range.mp hi).trans_le hx), mul_add, mul_ite, mul_zero]
    _ = _ := by simp [sum_add_distrib]

theorem costCut155 {p : ℕ → ℝ} {B y x : ℕ} (hb : 0 < B) (hy : B ≤ y)
    (hx : x ≤ y) (hp : dayLaw p) : skiCost B x p ≤ skiCost B x (moveTail p B y) := by
  have sum1 := prefixCut155 (p := p) (B := B) hx (fun _ => 1)
  simp only [one_mul] at sum1
  have sum2 := prefixCut155 (p := p) (B := B) hx (fun i => (B:ℝ)+i)
  rw [show (B:ℝ) + (y-B:ℕ) = y by rw [Nat.cast_sub hy]; ring] at sum2
  rw [costPrefix156 hp,costPrefix156 (movedLaw hb hy hp),sum2,sum1]
  split
  · have hc : (x:ℝ) ≤ y := by exact_mod_cast hx
    have hs : 0 ≤ ∑' j, p (j+y) := tsum_nonneg fun _ => hp.1 _
    linarith only [mul_le_mul_of_nonneg_right hc hs]
  · simp

noncomputable def delay155 (p : ℕ → ℝ) (d i : ℕ) : ℝ :=
  if d ≤ i then p (i-d) else 0

theorem delaySum (d x : ℕ) (p f : ℕ → ℝ) :
    ∑ i ∈ range (d+x), f i * delay155 p d i =
      ∑ j ∈ range x, f (d+j) * p j := by
  rw [sum_range_add]
  have e : ∑ i ∈ range d, f i * delay155 p d i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [delay155,not_le.mpr (mem_range.mp hi)]
  rw [e,zero_add]
  simp [delay155]

theorem dayDelay (d : ℕ) {p : ℕ → ℝ} (hp : dayLaw p) : dayLaw (delay155 p d) := by
  refine ⟨fun i => ?_,?_⟩
  · unfold delay155
    split
    · exact hp.1 _
    · exact le_rfl
  · have e : (fun i => delay155 p d (i+d)) = p := funext fun i => by simp [delay155]
    have hs := (summable_nat_add_iff (f := delay155 p d) d).mp (by rw [e]; exact hp.2.summable)
    have hz : ∑ i ∈ range d, delay155 p d i = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [delay155,not_le.mpr (mem_range.mp hi)]
    have h := hs.sum_add_tsum_nat_add d
    rw [hz,zero_add,e,hp.2.tsum_eq] at h
    exact h.symm ▸ hs.hasSum

theorem delayCost155 (d x B : ℕ) {p : ℕ → ℝ} (hp : dayLaw p) :
    skiCost B (d+x) (delay155 p d) = skiCost B x p + d := by
  have m := delaySum d x p (fun _ => 1)
  simp only [one_mul] at m
  have e := delaySum d x p (fun i => (B:ℝ)+i)
  have e' : ∑ j ∈ range x, ((B:ℝ)+↑(d+j:ℕ))*p j =
      (∑ j ∈ range x, ((B:ℝ)+j)*p j) + d * ∑ j ∈ range x, p j := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [costPrefix156 (dayDelay d hp),costPrefix156 hp,e,m,e',Nat.cast_add]
  ring

theorem delayEarly155 (d x B : ℕ) (hx : x ≤ d) {p : ℕ → ℝ} (hp : dayLaw p) :
    skiCost B x (delay155 p d) = x := by
  rw [costPrefix156 (dayDelay d hp)]
  have e (i : ℕ) (hi : i ∈ range x) : delay155 p d i = 0 := by
    simp [delay155,not_le.mpr ((mem_range.mp hi).trans_le hx)]
  have eh : ∑ i ∈ range x, ((B:ℝ)+i)*delay155 p d i = 0 :=
    sum_eq_zero fun i hi => by rw [e i hi,mul_zero]
  rw [eh,sum_eq_zero e]
  ring

theorem relax155 (h : claim_1) {B y : ℕ} {β γ : ℝ} (hb : 0 < B) (hy : B ≤ y)
    (bg : β < γ) {p : ℕ → ℝ} (hp : dayLaw p) (c : consistentAt B y β p)
    {x : ℕ} (hbx : B ≤ x) (hxy : x ≤ y) : robustAt B γ p x := by
  unfold consistentAt at c
  rw [min_eq_left hy] at c
  let q := moveTail p B y
  have hq : dayLaw q := movedLaw hb hy hp
  have hqend : ∀ i, y ≤ i → q i = 0 := fun _ hi => finish156 _ _ _ hi
  have cy : skiCost B y q ≤ β * B := by rw [show skiCost B y q = skiCost B y p from costSame156 hb hy p]; exact c
  have gp : 0 ≤ γ := by
    have h0 : 0 ≤ skiCost B y p := by
      unfold skiCost
      exact add_nonneg (sum_nonneg fun _ _ => mul_nonneg (by positivity) (hp.1 _))
        (mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ => hp.1 _))
    exact ((nonneg_of_mul_nonneg_left (h0.trans c) (by exact_mod_cast hb : 0 < (B:ℝ)))).trans bg.le
  have hy' : B ≤ B+y := by omega
  have c' : consistentAt B (B+y) (β+1) (delay155 q B) := by
    unfold consistentAt
    rw [min_eq_left hy', delayCost155 _ _ _ hq]
    linarith only [cy]
  have tail (z : ℕ) (hz : 0 < z) (ho : z < B ∨ B+y < z) :
      robustAt B (γ+1) (delay155 q B) z := by
    unfold robustAt
    rcases ho with hs|hl
    · rw [min_eq_right hs.le, delayEarly155 _ _ _ hs.le hq]
      nlinarith only [mul_nonneg gp (Nat.cast_nonneg (α:=ℝ) z)]
    · have hyz : B ≤ z := by omega
      rw [min_eq_left hyz]
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hyz
      rw [delayCost155 _ _ _ hq, stopped156 hq hqend B (show y ≤ u by omega)]
      linarith only [cy,mul_le_mul_of_nonneg_right bg.le (Nat.cast_nonneg (α:=ℝ) B)]
  have hl := h B (B+y) hb hy' (β+1) (γ+1) (by linarith only [bg]) _
    (dayDelay _ hq) c' tail (B+x) (by omega) (by omega)
  unfold robustAt at hl ⊢
  rw [min_eq_left (show B ≤ B+x by omega),delayCost155 _ _ _ hq] at hl
  rw [min_eq_left hbx]
  exact (costCut155 hb hy hxy hp).trans (by change skiCost B x q ≤ _; linarith only [hl])

noncomputable def off155 (p : ℕ → ℝ) := fun i => p (i+1)
noncomputable def on155 (p : ℕ → ℝ) := fun i => p (i-1)

theorem mdbridge155 {p : ℕ → ℝ} (h : Audit.A11132.mdDist p) (B x : ℕ) :
    Audit.A11132.mdCost B x p = skiCost B x (off155 p) := by
  rw [costPrefix156 (show dayLaw (off155 p) from h)]
  rfl

theorem solution : Audit.A11132.claim_1 ↔ Audit.A11132s1.claim_1 := by
  constructor
  · intro h B y hb hy β γ bg p hp c _ x hbx hxy
    have he : off155 (on155 p) = p := by funext i; simp [off155,on155]
    have hd : Audit.A11132.mdDist (on155 p) := show dayLaw (off155 (on155 p)) from he.symm ▸ hp
    have hc : Audit.A11132.mdCost B y (on155 p) ≤ β * (min B y:ℕ) := by
      rw [mdbridge155 hd,he]
      exact c
    have hl := h B y β γ hb hy bg _ hd hc x hbx hxy
    rw [mdbridge155 hd,he] at hl
    exact hl
  · intro h B y β γ hb hy bg p hp c x hbx hxy
    rw [mdbridge155 hp] at c ⊢
    exact relax155 h hb hy bg (p:=off155 p) hp c hbx hxy

end Sub.S11151
