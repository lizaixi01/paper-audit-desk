import Mathlib
import Audit.A8990

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11062

open Audit.A8990 Finset Filter MeasureTheory
open scoped Classical ENNReal

noncomputable def kgI (b : Bool) : ℝ := if b then 1 else 0

noncomputable def kgWt {L : ℕ} (p : ℝ) (ω : Fin L → Bool) : ℝ :=
  ∏ i, if ω i then p else (1-p)

noncomputable def kgAv {L : ℕ} (p : ℝ) (f : (Fin L → Bool) → ℝ) : ℝ :=
  ∑ ω, kgWt p ω * f ω

def kgLip {L : ℕ} (f : (Fin L → Bool) → ℝ) : Prop :=
  ∀ (ω ξ : Fin L → Bool) (i : Fin L), (∀ j, j ≠ i → ω j = ξ j) → |f ω - f ξ| ≤ 2

noncomputable def kgF {L : ℕ} (ω : Fin L → Bool) (r : ℕ) : ℝ :=
  ∑ i : Fin (L-r), kgI (ω ⟨i.val, by omega⟩) * kgI (ω ⟨i.val+r, by omega⟩)

theorem kgNonneg {L : ℕ} {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (ω : Fin L → Bool) :
    0 ≤ kgWt p ω := by
  apply prod_nonneg
  intro i _
  exact ite_nonneg hp (sub_nonneg.mpr hq)

theorem kgTotal {L : ℕ} (p : ℝ) : (∑ ω : Fin L → Bool, kgWt p ω) = 1 := by
  unfold kgWt
  rw [← Fintype.prod_sum (fun (_ : Fin L) (a : Bool) => if a then p else 1 - p)]
  simp

def kgCSwap {L : ℕ} (i : Fin L) : ((Fin L → Bool) × Bool) ≃ ((Fin L → Bool) × Bool) :=
  Function.Involutive.toPerm (fun y : (Fin L → Bool) × Bool =>
    (Function.update y.1 i y.2, y.1 i)) (by intro y; simp)

theorem kgCWeight {L : ℕ} (p : ℝ) (i : Fin L) (ω : Fin L → Bool) (a : Bool) :
    kgWt p ω * (if a then p else 1 - p) =
      kgWt p (Function.update ω i a) * (if ω i then p else 1 - p) := by
  unfold kgWt
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _
    (fun j => if Function.update ω i a j then p else 1 - p) (mem_univ i)]
  rw [Function.update_self, mul_right_comm]
  congr 2
  refine prod_congr rfl (fun j hj => ?_)
  rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem kgCond {L : ℕ} (p : ℝ) (f : (Fin L → Bool) → ℝ) (i : Fin L) :
    kgAv p f = kgAv p (fun ω => p * f (Function.update ω i true) +
      (1-p) * f (Function.update ω i false)) := by
  let R := fun y : (Fin L → Bool) × Bool =>
    kgWt p y.1 * (if y.2 then p else 1 - p) * f (Function.update y.1 i y.2)
  let T := fun y : (Fin L → Bool) × Bool =>
    kgWt p y.1 * (if y.2 then p else 1 - p) * f y.1
  have he : ∑ y, T y = ∑ y, R y := by
    refine Fintype.sum_equiv (kgCSwap i) T R ?_
    rintro ⟨ω, a⟩
    change _ = R (Function.update ω i a, ω i)
    simp only [T, R, kgCWeight p i ω a, Function.update_idem, Function.update_eq_self]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simp [R, T] at he
  unfold kgAv
  refine Eq.trans ?_ (he.trans ?_) <;> apply sum_congr rfl <;> intro ω _ <;> ring

theorem kgCConst {L : ℕ} (p c : ℝ) :
    kgAv p (fun _ : Fin L → Bool => c) = c := by
  rw [kgAv, ← sum_mul, kgTotal, one_mul]

theorem kgPair {L : ℕ} (p : ℝ) (i j : Fin L) :
    kgAv p (fun ω => kgI (ω i) * kgI (ω j)) = if i = j then p else p^2 := by
  rw [kgCond p _ i]
  by_cases h : i = j
  · subst j
    simp [kgI, kgCConst]
  · simp only [Function.update_self, Function.update_of_ne (Ne.symm h), kgI, ite_eq_right h]
    rw [kgCond p _ j]
    simp [kgCConst, pow_two]

theorem kgAtom {K L : ℕ} (hK : 0 < K) (ω : Fin L → Bool) (hw : 0 < kgWt (K : ℝ)⁻¹ ω) :
    0 < Measure.pi (fun _ : Fin L => bernoulliMeasure K) {ω} := by
  have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
  have hle : (K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hK)
  have he (b : Bool) : bernoulliMeasure K {b} =
      ENNReal.ofReal (if b then (K : ℝ)⁻¹ else 1 - (K : ℝ)⁻¹) := by
    cases b <;> simp [bernoulliMeasure, ENNReal.ofReal_sub _ (inv_nonneg.mpr hK'.le),
      ENNReal.ofReal_inv_of_pos hK']
  let _ : IsFiniteMeasure (bernoulliMeasure K) := by
    constructor
    have hp : (K : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
    simp only [bernoulliMeasure, add_apply, smul_apply, Measure.dirac_apply,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨hp.lt_top, lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top⟩
  rw [Measure.pi_singleton]
  simp_rw [he]
  rw [← ENNReal.ofReal_prod_of_nonneg]
  · exact ENNReal.ofReal_pos.mpr hw
  · intro i _
    exact ite_nonneg (inv_nonneg.mpr hK'.le) (sub_nonneg.mpr hle)

theorem kgSSymm (A : Finset ℤ) (k : ℤ) :
    (A ∩ A.image (fun x => x + -k)).card = (A ∩ A.image (fun x => x+k)).card := by
  have heq : (A ∩ A.image (fun x => x + -k)).image (fun x => x+k) =
      A ∩ A.image (fun x => x+k) := by
    ext y
    simp only [mem_image, mem_inter]
    constructor
    · rintro ⟨x, ⟨hx, z, hz, hzx⟩, rfl⟩
      exact ⟨by rwa [show x+k = z by omega], x, hx, rfl⟩
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨x, ⟨hx, x+k, hy, by omega⟩, rfl⟩
  rw [← heq, card_image_of_injective _ (fun _ _ h => add_right_cancel h)]

theorem kgSPos {L : ℕ} (ω : Fin L → Bool) (a : ℤ) (r : ℕ) :
    let A := (univ.filter (fun i => ω i = true)).image (fun i => a + ((i.val : ℤ) + 1))
    ((A ∩ A.image (fun x => x + r)).card : ℝ) = kgF ω r := by
  intro A
  let u : Fin (L-r) → Fin L := fun i => ⟨i.val, by omega⟩
  let v : Fin (L-r) → Fin L := fun i => ⟨i.val+r, by omega⟩
  let f := fun i : Fin (L-r) => a + (((v i).val : ℤ) + 1)
  have hf : Function.Injective f := by
    intro i j h
    simp only [f, v] at h
    exact Fin.ext (by omega)
  have heq : A ∩ A.image (fun x => x + r) =
      (univ.filter (fun i => ω (u i) = true ∧ ω (v i) = true)).image f := by
    ext y
    simp only [A, mem_inter, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, hji⟩
      let z : Fin (L-r) := ⟨j.val, by omega⟩
      have hu : u z = j := Fin.ext rfl
      have hv : v z = i := Fin.ext (show j.val+r = i.val by omega)
      exact ⟨z, ⟨hu.symm ▸ hj, hv.symm ▸ hi⟩, by unfold f; rw [hv]⟩
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact ⟨⟨v z, hz', rfl⟩, _, ⟨u z, hz, rfl⟩, by simp only [u, v, f]; omega⟩
  rw [heq, card_image_of_injective _ hf, ← sum_boole]
  unfold kgF
  refine sum_congr rfl fun i _ => ?_
  change (if ω (u i) = true ∧ ω (v i) = true then (1:ℝ) else 0) =
    kgI (ω (u i)) * kgI (ω (v i))
  cases ω (u i) <;> cases ω (v i) <;> simp [kgI]

theorem kgShift (K N : ℕ) (ω : Fin (K*N) → Bool) (k : ℤ) :
    (((randomSet K N ω) ∩ ((randomSet K N ω).image fun x => x+k)).card : ℝ) =
      kgF ω k.natAbs := by
  have hset : randomSet K N ω = (univ.filter (fun i => ω i = true)).image
      (fun i => (K:ℤ)*N + ((i.val : ℤ) + 1)) := by
    ext y
    simp [randomSet]
  rw [hset]
  rcases le_total 0 k with h | h
  · have hs := kgSPos ω ((K:ℤ)*N) k.natAbs
    rw [Int.natCast_natAbs, abs_of_nonneg h] at hs
    exact hs
  · have hs := kgSPos ω ((K:ℤ)*N) k.natAbs
    rw [Int.natCast_natAbs, abs_of_nonpos h] at hs
    rw [← kgSSymm]
    exact hs

theorem kgSBound {L n : ℕ} (u : Fin n → Fin L) (hu : Function.Injective u)
    (ω ξ : Fin L → Bool) (i : Fin L) (h : ∀ j, j ≠ i → ω j = ξ j) :
    ∑ j, |kgI (ω (u j)) - kgI (ξ (u j))| ≤ 1 := by
  calc
    _ ≤ ∑ j, if u j = i then (1:ℝ) else 0 := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : u j = i
      · rw [ite_eq_left hj]
        cases ω (u j) <;> cases ξ (u j) <;> norm_num [kgI]
      · simp [h _ hj, hj]
    _ ≤ 1 := by
      rw [sum_boole]
      norm_cast
      exact card_le_one.mpr fun j hj k hk => hu
        ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm)

theorem kgSPair (a b c d : Bool) :
    |kgI a * kgI b - kgI c * kgI d| ≤ |kgI a - kgI c| + |kgI b - kgI d| := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [kgI]

theorem kgLipF {L : ℕ} (r : ℕ) : kgLip (L := L) (fun ω => kgF ω r) := by
  intro ω ξ i h
  let u : Fin (L-r) → Fin L := fun j => ⟨j.val, by omega⟩
  let v : Fin (L-r) → Fin L := fun j => ⟨j.val+r, by omega⟩
  have hu : Function.Injective u := fun _ _ h' => Fin.ext (congrArg (@Fin.val L) h')
  have hv : Function.Injective v := fun _ _ h' => Fin.ext (Nat.add_right_cancel (congrArg (@Fin.val L) h'))
  unfold kgF
  rw [← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ j, (|kgI (ω (u j)) - kgI (ξ (u j))| + |kgI (ω (v j)) - kgI (ξ (v j))|) :=
      sum_le_sum fun j _ => kgSPair _ _ _ _
    _ ≤ 2 := by
      rw [sum_add_distrib]
      linarith only [kgSBound u hu ω ξ i h, kgSBound v hv ω ξ i h]

theorem kgTAvg {p x y : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
    |p * x + (1-p) * y| ≤ 2 := by
  calc
    _ ≤ |p * x| + |(1-p) * y| := abs_add_le _ _
    _ ≤ p * 2 + (1-p) * 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg (sub_nonneg.mpr hq)]
      exact add_le_add (mul_le_mul_of_nonneg_left hx hp)
        (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hq))
    _ = 2 := by ring

theorem kgTCond {p s x y : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (hs : |s| ≤ 1/2)
    (hxy : |x-y| ≤ 2) (c : ℝ) :
    p * Real.exp (s*(x-c)) + (1-p) * Real.exp (s*(y-c)) ≤
      Real.exp (4*s^2) * Real.exp (s*(p*x + (1-p)*y - c)) := by
  let z := p*x + (1-p)*y
  have hlin (u : ℝ) (hu : |u-z| ≤ 2) :
      Real.exp (s*(u-c)) ≤ (Real.exp (4*s^2) + s*(u-z)) * Real.exp (s*(z-c)) := by
    have he : |s*(u-z)| ≤ 1 := by
      rw [abs_mul]
      nlinarith [mul_le_mul hs hu (abs_nonneg _) (show (0:ℝ) ≤ 1/2 by norm_num)]
    have hf := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le he)
    have hg : (s*(u-z))^2 ≤ 4*s^2 := by
      rw [mul_pow, mul_comm (4 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (sq_le_sq.mpr (hu.trans (le_abs_self 2))).trans (by norm_num)
    rw [show s*(u-c) = s*(u-z)+s*(z-c) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (4*s^2)])
      (Real.exp_pos _).le
  have hx : |x-z| ≤ 2 := by
    rw [show x-z = p*0 + (1-p)*(x-y) by dsimp [z]; ring]
    exact kgTAvg hp hq (by norm_num) hxy
  have hy : |y-z| ≤ 2 := by
    rw [show y-z = p*(y-x) + (1-p)*0 by dsimp [z]; ring]
    exact kgTAvg hp hq (by rw [abs_sub_comm]; exact hxy) (by norm_num)
  refine (add_le_add (mul_le_mul_of_nonneg_left (hlin x hx) hp)
    (mul_le_mul_of_nonneg_left (hlin y hy) (sub_nonneg.mpr hq))).trans ?_
  dsimp [z]
  exact le_of_eq (by ring)

theorem kgTMgf {L : ℕ} {p s : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (hs : |s| ≤ 1/2)
    (S : Finset (Fin L)) (f : (Fin L → Bool) → ℝ) (hf : kgLip f)
    (hd : ∀ ω ξ, (∀ i ∈ S, ω i = ξ i) → f ω = f ξ) :
    kgAv p (fun ω => Real.exp (s*(f ω - kgAv p f))) ≤ Real.exp (4*S.card*s^2) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have hc (ω : Fin L → Bool) : kgAv p f = f ω := by
      unfold kgAv
      calc
        _ = ∑ ξ, kgWt p ξ * f ω :=
          sum_congr rfl (fun ξ _ => by rw [hd ξ ω (by simp)])
        _ = f ω := by rw [← sum_mul, kgTotal, one_mul]
    change (∑ ω, kgWt p ω * Real.exp (s*(f ω - kgAv p f))) ≤ _
    simp only [← hc, sub_self, mul_zero, Real.exp_zero, mul_one, kgTotal,
      card_empty, Nat.cast_zero, zero_mul, le_refl]
  | @insert i S hi ih =>
    let g (ω : Fin L → Bool) := p * f (Function.update ω i true) +
      (1-p) * f (Function.update ω i false)
    have hg : kgLip g := by
      intro ω ξ j hj
      have he (b : Bool) :
          |f (Function.update ω i b) - f (Function.update ξ i b)| ≤ 2 := by
        apply hf _ _ j
        intro k hk
        by_cases hki : k = i
        · simp [hki]
        · simp [Function.update_of_ne hki, hj k hk]
      dsimp [g]
      rw [show ∀ x y z w : ℝ, p*x+(1-p)*y-(p*z+(1-p)*w) =
        p*(x-z)+(1-p)*(y-w) from by intros; ring]
      exact kgTAvg hp hq (he true) (he false)
    have hgd : ∀ ω ξ, (∀ j ∈ S, ω j = ξ j) → g ω = g ξ := by
      intro ω ξ h
      have he (b : Bool) : f (Function.update ω i b) = f (Function.update ξ i b) := by
        apply hd
        intro j hj
        by_cases hji : j = i
        · simp [hji]
        · simp [Function.update_of_ne hji, h j ((mem_insert.mp hj).resolve_left hji)]
      dsimp [g]
      rw [he true, he false]
    have hmean : kgAv p f = kgAv p g := kgCond p f i
    calc
      _ ≤ Real.exp (4*s^2) * kgAv p (fun ω => Real.exp (s*(g ω - kgAv p g))) := by
        rw [kgCond p (fun ω => Real.exp (s*(f ω - kgAv p f))) i, hmean]
        unfold kgAv
        rw [mul_sum]
        apply sum_le_sum
        intro ω _
        rw [mul_left_comm (Real.exp _)]
        apply mul_le_mul_of_nonneg_left _ (kgNonneg hp hq ω)
        apply kgTCond hp hq hs
        apply hf _ _ i
        intro j hj
        simp [Function.update_of_ne hj]
      _ ≤ Real.exp (4*s^2) * Real.exp (4*S.card*s^2) :=
        mul_le_mul_of_nonneg_left (ih g hg hgd) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add, card_insert_of_notMem hi]
        push_cast
        congr 1
        ring

theorem kgTail {L : ℕ} {p s a : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (f : (Fin L → Bool) → ℝ) (hf : kgLip f) :
    ∑ ω ∈ univ.filter (fun ω => a ≤ |f ω - kgAv p f|), kgWt p ω ≤
      2 * Real.exp (4 * L * s^2 - s*a) := by
  have hm (t : ℝ) (ht : |t| = s) :
      kgAv p (fun ω => Real.exp (t*(f ω - kgAv p f))) ≤ Real.exp (4*L*s^2) := by
    have ht' : t^2 = s^2 := by rw [← ht, sq_abs]
    have h := kgTMgf hp hq (ht.trans_le hs') univ f hf
      (fun ω ξ h => congrArg f (funext fun i => h i (mem_univ _)))
    simpa only [card_univ, Fintype.card_fin, ht'] using h
  rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _), two_mul]
  refine le_trans ?_ (add_le_add (hm s (abs_of_nonneg hs)) (hm (-s) (by simp [abs_of_nonneg hs])))
  unfold kgAv
  rw [sum_mul, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro ω _
  rw [← mul_add]
  have hw := kgNonneg hp hq ω
  split_ifs with h
  · apply mul_le_mul_of_nonneg_left _ hw
    rw [abs_eq_max_neg, le_max_iff] at h
    rcases h with h|h
    · exact le_add_of_le_of_nonneg
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hs)) (Real.exp_pos _).le
    · apply le_add_of_nonneg_of_le (Real.exp_pos _).le
      dsimp only
      rw [neg_mul, ← mul_neg]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hs)
  · exact mul_nonneg hw (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

theorem kgMean {L : ℕ} (p : ℝ) (r : ℕ) :
    kgAv p (fun ω : Fin L → Bool => kgF ω r) =
      ((L-r : ℕ) : ℝ) * (if r = 0 then p else p^2) := by
  unfold kgAv kgF
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _i : Fin (L-r), if r = 0 then p else p^2 := by
      refine sum_congr rfl fun i _ => ?_
      have hi := kgPair p (⟨i.val, by omega⟩ : Fin L) ⟨i.val+r, by omega⟩
      simpa [kgAv, Fin.ext_iff] using hi
    _ = _ := by simp

theorem kgSize (K N : ℕ) (ω : Fin (K*N) → Bool) :
    ((randomSet K N ω).card : ℝ) = kgF ω 0 := by
  simpa using kgShift K N ω 0

theorem kgFar {L : ℕ} (ω : Fin L → Bool) (r : ℕ) (hr : L ≤ r) :
    kgF ω r = 0 := by
  have h : IsEmpty (Fin (L-r)) := by rw [Nat.sub_eq_zero_of_le hr]; infer_instance
  exact sum_of_isEmpty _

theorem kgSimul {L : ℕ} {p s a : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (h : L * (2 * Real.exp (4 * L * s^2 - s*a)) < 1) :
    ∃ ω : Fin L → Bool, 0 < kgWt p ω ∧
      ∀ r < L, |kgF ω r - ((L-r : ℕ) : ℝ) * (if r = 0 then p else p^2)| < a := by
  let bad := fun (r : ℕ) (ω : Fin L → Bool) =>
    a ≤ |kgF ω r - kgAv p (fun ξ : Fin L → Bool => kgF ξ r)|
  by_contra! hn
  have hc : ∀ ω : Fin L → Bool, kgWt p ω ≤
      ∑ r ∈ range L, if bad r ω then kgWt p ω else 0 := by
    intro ω
    have hn0 : ∀ r ∈ range L, 0 ≤ if bad r ω then kgWt p ω else 0 :=
      fun _ _ => by split <;> simp [kgNonneg hp hq]
    by_cases hw : 0 < kgWt p ω
    · obtain ⟨r, hr, hx⟩ := hn ω hw
      have ht : bad r ω := by simpa [bad, kgMean] using hx
      simpa [ht] using single_le_sum hn0 (mem_range.mpr hr)
    · exact le_trans (le_of_not_gt hw) (sum_nonneg hn0)
  have hh := sum_le_sum (fun ω (_ : ω ∈ univ) => hc ω)
  rw [kgTotal, sum_comm] at hh
  refine (not_le.mpr h) (hh.trans ?_)
  calc
    _ ≤ ∑ _r ∈ range L, 2 * Real.exp (4 * L * s^2 - s*a) := by
      refine sum_le_sum fun r _ => ?_
      rw [← sum_filter]
      exact kgTail hp hq hs hs' _ (kgLipF r)
    _ = _ := by simp

theorem kgSmall {k n : ℝ} (hk : 1 ≤ k) (hn : 524288^2 < n)
    (hslow : k ≤ n ^ (1/14 : ℝ)) :
    k * n * (2 * Real.exp (4 * (k*n) * (1 / (32*k^2))^2 -
      (1 / (32*k^2)) * (n/(4*k)))) < 1 := by
  have hk0 : 0 < k := by linarith
  have hn0 : 0 < n := by linarith
  have h14 : k^14 ≤ n := by
    refine (pow_le_pow_left₀ hk0.le hslow 14).trans_eq ?_
    rw [← Real.rpow_mul_natCast hn0.le]
    norm_num
  have h7 : 524288 * k^7 < n := by
    have hu := mul_lt_mul_of_pos_right hn (show 0 < (k^7)^2 by positivity)
    nlinarith only [hu, mul_le_mul_of_nonneg_left h14 hn0.le, hn0, show 0 < k^7 by positivity]
  let z := n/(512 * k^3)
  have hz : 0 < z := by unfold z; positivity
  have h₁ : k * n * 2 < z * z := by
    unfold z
    field_simp
    nlinarith only [h7]
  have h₂ : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have he : 4 * (k*n) * (1 / (32*k^2))^2 - (1 / (32*k^2)) * (n/(4*k)) = -(z+z) := by
    unfold z
    field_simp
    ring
  rw [he, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _),
    Real.exp_add]
  exact h₁.trans_le (mul_self_le_mul_self hz.le h₂)

-- [REPAIR] L479 uses probability 1/K_N, so K_N must be positive. We require positivity at every index to define this law, and changing finitely many initial values cannot affect the eventual assertion.
-- [REPAIR] L479 and L499 use asymptotic slow growth. We prove the eventual statement using only K_N ≤ N^(1/14), so it also covers bounded positive K and needs no monotonicity.
-- [REPAIR] L497-499 only sketch concentration. The finite product argument above treats all shifts at once, with an explicit exceptional probability bound, including the deterministic K=1 case.
theorem prove_claim_1 : claim_1 := by
  intro K hK hslow
  obtain ⟨M, hM, hg⟩ := hslow (1/14) (by norm_num)
  refine ⟨max M (524288^2+1), hM.trans (le_max_left _ _), ?_⟩
  intro N hN
  obtain ⟨hm, hb⟩ := max_le_iff.mp hN
  have hn : 524288^2 < (N : ℝ) := by exact_mod_cast (show 524288^2 < N by omega)
  have hn' : 0 < N := by omega
  have hk : 1 ≤ (K N : ℝ) := by exact_mod_cast hK N
  have hk' := hK N
  have hn0 : 0 < (N : ℝ) := by positivity
  have hk0 : 0 < (K N : ℝ) := by positivity
  have hl := Nat.mul_pos hk' hn'
  have hs : (1:ℝ) / (32 * (K N : ℝ)^2) ≤ 1/2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith
  have hu := kgSmall hk hn (hg N hm)
  rw [← Nat.cast_mul] at hu
  obtain ⟨ω, hw, hall⟩ := kgSimul (by positivity) (inv_le_one_of_one_le₀ hk) (by positivity) hs hu
  have hclose (k : ℤ) (h : k ≠ 0) (hr : k.natAbs < K N * N) :
      |kgF ω k.natAbs - ((K N : ℝ) * N - |(k : ℝ)|) * ((K N : ℝ)⁻¹)^2| <
        (N : ℝ)/(4 * K N) := by
    simpa only [Int.natAbs_ne_zero.mpr h, ↓reduceIte, Nat.cast_sub hr.le, Nat.cast_mul,
      Nat.cast_natAbs, Int.cast_abs] using hall k.natAbs hr
  refine (kgAtom hk' ω hw).trans_le (measure_mono (Set.singleton_subset_iff.mpr ?_))
  refine ⟨?_, ?_, ?_⟩
  · intro k h
    rw [kgShift]
    by_cases hr : k.natAbs < K N * N
    · have ht := (abs_lt.mp (hclose k h hr)).2
      have hm' : ((K N : ℝ) * N - |(k : ℝ)|) * ((K N : ℝ)⁻¹)^2 ≤ (N : ℝ)/K N := by
        field_simp
        linarith [abs_nonneg (k : ℝ)]
      field_simp at ht hm' ⊢
      apply (mul_le_mul_iff_of_pos_left hk0).mp
      linarith [mul_pos hk0 hn0]
    · rw [kgFar _ _ (le_of_not_gt hr)]
      positivity
  · intro k h ht
    rw [kgShift]
    have hr : k.natAbs < K N * N := by
      have hv : (k.natAbs : ℝ) < ((K N * N : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
        linarith [abs_nonneg (k : ℝ)]
      exact_mod_cast hv
    have hb' := (abs_lt.mp (hclose k h hr)).1
    have hm' : 3 * (N : ℝ)/(4 * K N) ≤
        ((K N : ℝ) * N - |(k : ℝ)|) * ((K N : ℝ)⁻¹)^2 := by
      field_simp
      linarith [abs_nonneg (k : ℝ)]
    field_simp at hb' hm' ⊢
    apply (mul_lt_mul_iff_of_pos_left hk0).mp
    linarith
  · rw [kgSize]
    have he : ((K N : ℝ) * N) * (K N : ℝ)⁻¹ = N := by field_simp
    have ht := hall 0 hl
    rw [Nat.sub_zero, Nat.cast_mul, ite_eq_left rfl, he, abs_lt] at ht
    have hd : (N : ℝ) / (4 * K N) ≤ (N : ℝ) / 2 :=
      div_le_div_of_nonneg_left hn0.le (by norm_num) (by linarith)
    constructor <;> linarith

end Sub.S11062
