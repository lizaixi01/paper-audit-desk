import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Field

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11402

open scoped BigOperators InnerProductSpace

noncomputable def radSign (b : Bool) : ℝ := if b then 1 else -1

abbrev RadVec (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def radLayer {n k : ℕ} (W : Fin k → RadVec n) (σ : ℝ → ℝ)
    (x : RadVec n) : RadVec k :=
  WithLp.toLp 2 (fun j => σ ⟪W j, x⟫_ℝ)

-- Each map carries its own finite output dimension. Its input dimension is fixed.
abbrev RadMap (n : ℕ) := (k : ℕ) × (RadVec n → RadVec k)

def radHidden {n : ℕ} (M : ℕ → ℝ) (σ : ℕ → ℝ → ℝ) :
    ℕ → RadMap n → Prop
  | 0, f => f = ⟨n, id⟩
  | h+1, f => ∃ g : RadMap n, radHidden M σ h g ∧
      ∃ W : Fin f.1 → RadVec g.1, (∑ j, ‖W j‖ ^ 2) ≤ M h ^ 2 ∧
        f.2 = fun z => radLayer W (σ h) (g.2 z)

abbrev RadState (n : ℕ) (M : ℕ → ℝ) (σ : ℕ → ℝ → ℝ) (h : ℕ) :=
  {f : RadMap n // radHidden M σ h f}

abbrev RadRead (n : ℕ) (M : ℕ → ℝ) (σ : ℕ → ℝ → ℝ) (h : ℕ) (R : ℝ) :=
  (f : RadState n M σ h) × {w : RadVec f.val.1 // ‖w‖ ≤ R}

noncomputable def radEval {n h : ℕ} {M : ℕ → ℝ} {σ : ℕ → ℝ → ℝ} {R : ℝ}
    (a : RadRead n M σ h R) (z : RadVec n) : ℝ :=
  ⟪a.2.val, a.1.val.2 z⟫_ℝ

def radAct (φ : ℝ → ℝ) : Prop :=
  (∀ a b, |φ a - φ b| ≤ |a - b|) ∧ (∀ a z : ℝ, 0 ≤ a → φ (a * z) = a * φ z)

noncomputable def radScore {m n h : ℕ} {M : ℕ → ℝ} {σ : ℕ → ℝ → ℝ} {R : ℝ}
    (x : Fin m → RadVec n) (e : Fin m → Bool) (a : RadRead n M σ h R) : ℝ :=
  ∑ i, radSign (e i) * radEval a (x i)

noncomputable def radEmp {m n : ℕ} (x : Fin m → RadVec n)
    (M : ℕ → ℝ) (σ : ℕ → ℝ → ℝ) (h : ℕ) : ℝ :=
  (∑ e : Fin m → Bool, ⨆ a : RadRead n M σ h (M h), radScore x e a) / 2 ^ m / m

-- [REPAIR] TeX 573-604, 619-631, 798-812. The depth d = h+1 includes the
-- linear scalar output row. Sample size is positive and norm radii are
-- nonnegative. The first estimate holds even before fixing an input radius.
def claim_1 : Prop :=
  ∀ (n m h : ℕ) (M : ℕ → ℝ) (σ : ℕ → ℝ → ℝ) (x : Fin m → RadVec n),
    0 < m → (∀ j, j ≤ h → 0 ≤ M j) → (∀ j, j < h → radAct (σ j)) →
    let P := ∏ j ∈ Finset.range (h+1), M j
    let C := Real.sqrt (2 * Real.log 2 * ((h+1 : ℕ) : ℝ)) + 1
    let Q := P * C * Real.sqrt (∑ i, ‖x i‖ ^ 2) / m
    radEmp x M σ h ≤ Q ∧
      ∀ B : ℝ, 0 ≤ B → (∀ i, ‖x i‖ ≤ B) → Q ≤ B * C * P / Real.sqrt m

theorem rad_state_exists (n : ℕ) (M : ℕ → ℝ) (σ : ℕ → ℝ → ℝ) (h : ℕ) :
    Nonempty (RadState n M σ h) := by
  induction h with
  | zero => exact ⟨⟨⟨n, id⟩, rfl⟩⟩
  | succ h ih =>
    obtain ⟨f⟩ := ih
    let W : Fin 1 → RadVec f.val.1 := fun _ => 0
    refine ⟨⟨⟨1, fun z => radLayer W (σ h) (f.val.2 z)⟩, ?_⟩⟩
    rw [radHidden]
    exact ⟨f.val, f.property, W, by simpa [W] using sq_nonneg (M h), rfl⟩

theorem rad_read_exists (n : ℕ) (M : ℕ → ℝ) (σ : ℕ → ℝ → ℝ) (h : ℕ)
    (hm : 0 ≤ M h) : Nonempty (RadRead n M σ h (M h)) := by
  obtain ⟨f⟩ := rad_state_exists n M σ h
  exact ⟨⟨f, ⟨0, by simpa using hm⟩⟩⟩

noncomputable def radFeature {n m h : ℕ} {M : ℕ → ℝ} {σ : ℕ → ℝ → ℝ}
    (x : Fin m → RadVec n) (f : RadState n M σ h) (e : Fin m → Bool) : ℝ :=
  ‖∑ i, radSign (e i) • f.val.2 (x i)‖

theorem rad_read_le {m n h : ℕ} {M : ℕ → ℝ} {σ : ℕ → ℝ → ℝ} {R : ℝ}
    (x : Fin m → RadVec n) (a : RadRead n M σ h R) (e : Fin m → Bool) :
    radScore x e a ≤ R * radFeature x a.1 e := by
  unfold radScore radEval radFeature
  simp only [← real_inner_smul_right, ← inner_sum]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right a.2.property (norm_nonneg _))

-- The choice may depend on the entire sign vector. Boundedness follows
-- by varying one coordinate of a fixed choice. Approximate each supremum
-- to the same positive tolerance, so no compactness of the union is used.
theorem rad_choose_sum {E A : Type} [Fintype E] [Nonempty E] [Nonempty A]
    (u : E → A → ℝ) (K : ℝ) (hk : ∀ f : E → A, (∑ e, u e (f e)) ≤ K) :
    (∀ e, BddAbove (Set.range (u e))) ∧ (∑ e, ⨆ a, u e a) ≤ K := by
  classical
  constructor
  · intro e
    let z : A := Classical.arbitrary A
    refine ⟨K - ∑ j ∈ Finset.univ.erase e, u j z, ?_⟩
    rintro _ ⟨a, rfl⟩
    have he := hk (Function.update (fun _ => z) e a)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), Function.update_self] at he
    rw [le_sub_iff_add_le]
    refine le_trans (le_of_eq ?_) he
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  · by_contra! hc
    let L := ∑ e, ⨆ a, u e a
    have hn : 0 < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos
    let δ := (L - K) / (Fintype.card E : ℝ)
    have hp : 0 < δ := div_pos (sub_pos.mpr hc) hn
    have he (e : E) : ∃ a, (⨆ b, u e b) - δ < u e a :=
      exists_lt_of_lt_ciSup (sub_lt_self _ hp)
    choose f hf using he
    have hs := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun e _ => hf e)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    have hd : (Fintype.card E : ℝ) * δ = L - K := mul_div_cancel₀ _ hn.ne'
    rw [hd] at hs
    change L - (L - K) < _ at hs
    linarith only [hs, hk f]

theorem rad_uniform {n m : ℕ} (x : Fin m → RadVec n) (hm : 0 < m)
    (P C B : ℝ) (hp : 0 ≤ P) (hc : 0 ≤ C) (hb : 0 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B) :
    P * C * Real.sqrt (∑ i, ‖x i‖ ^ 2) / m ≤ B * C * P / Real.sqrt m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hs : (∑ i, ‖x i‖ ^ 2) ≤ (m : ℝ) * B ^ 2 := calc
    _ ≤ ∑ _ : Fin m, B ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
    _ = _ := by simp
  have hq := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_mul hm'.le, Real.sqrt_sq hb] at hq
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq (mul_nonneg hp hc))
    hm'.le).trans ?_
  apply le_of_eq
  rw [div_eq_div_iff hm'.ne' (Real.sqrt_pos_of_pos hm').ne']
  calc
    _ = B * C * P * Real.sqrt m ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hm'.le]

theorem rad_exp_two {a b c d : ℝ} (ha : a ≤ max c d) (hb : b ≤ max c d)
    (hs : a + b ≤ c + d) :
    Real.exp a + Real.exp b ≤ Real.exp c + Real.exp d := by
  have hp := Real.exp_le_exp.mpr hs
  rw [Real.exp_add, Real.exp_add] at hp
  have h := mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ha))
    (sub_nonneg.mpr (Real.exp_le_exp.mpr hb))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (max c d))
  rcases le_total c d with hcd | hdc
  · rw [max_eq_right hcd] at h ⊢
    nlinarith only [h, hp]
  · rw [max_eq_left hdc] at h ⊢
    nlinarith only [h, hp]

theorem rad_contract_pair {a b p q x y c d t : ℝ}
    (hp : |p| ≤ |x|) (hq : |q| ≤ |y|) (hl : |p - q| ≤ |x - y|)
    (h1 : a + x ≤ c) (h2 : a - x ≤ d) (h3 : b + y ≤ c) (h4 : b - y ≤ d)
    (ht : 0 ≤ t) :
    Real.exp (t * (a + p)) + Real.exp (t * (b - q)) ≤
      Real.exp (t * c) + Real.exp (t * d) := by
  have hc := le_max_left c d
  have hd := le_max_right c d
  have hx : |x| ≤ max c d - a := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy : |y| ≤ max c d - b := abs_le.mpr ⟨by linarith, by linarith⟩
  have hxy : |x - y| ≤ c + d - (a + b) := abs_le.mpr ⟨by linarith, by linarith⟩
  have ha : a + p ≤ max c d := by linarith only [(abs_le.mp (hp.trans hx)).2]
  have hb : b - q ≤ max c d := by linarith only [(abs_le.mp (hq.trans hy)).1]
  have hs : (a + p) + (b - q) ≤ c + d := by
    linarith only [(abs_le.mp (hl.trans hxy)).2]
  have hm : t * max c d ≤ max (t * c) (t * d) := by
    rcases le_total c d with he | he
    · rw [max_eq_right he]
      exact le_max_right _ _
    · rw [max_eq_left he]
      exact le_max_left _ _
  apply rad_exp_two ((mul_le_mul_of_nonneg_left ha ht).trans hm)
    ((mul_le_mul_of_nonneg_left hb ht).trans hm)
  simpa only [mul_add] using mul_le_mul_of_nonneg_left hs ht

-- Compare the two values of a chosen coordinate while holding the others fixed.
theorem rad_contract_step {m : ℕ} {A : Type} (x y : A → Fin m → ℝ)
    (k : Fin m) (hrest : ∀ a i, i ≠ k → y a i = x a i)
    (hz : ∀ a, |y a k| ≤ |x a k|)
    (hl : ∀ a b, |y a k - y b k| ≤ |x a k - x b k|)
    (t : ℝ) (ht : 0 ≤ t) (f : (Fin m → Bool) → A) :
    ∃ g : (Fin m → Bool) → A,
      (∑ e : Fin m → Bool, Real.exp (t * (∑ i, radSign (e i) * y (f e) i))) ≤
        ∑ e : Fin m → Bool, Real.exp (t * (∑ i, radSign (e i) * x (g e) i)) := by
  let F (e : Fin m → Bool) (i : Fin m) := if i = k then !(e i) else e i
  have hF (e : Fin m → Bool) : F (F e) = e := by
    funext i
    by_cases hi : i = k <;> simp [F, hi]
  have hsum (u : (Fin m → Bool) → ℝ) : (∑ e, u (F e)) = ∑ e, u e :=
    Fintype.sum_equiv ⟨F, F, hF, hF⟩ _ _ (fun _ => rfl)
  let U (e : Fin m → Bool) (a : A) := ∑ i, radSign (e i) * x a i
  let V (e : Fin m → Bool) (a : A) := ∑ i, radSign (e i) * y a i
  let g (e : Fin m → Bool) := if U e (f e) ≤ U e (f (F e)) then f (F e) else f e
  have hbest (e : Fin m → Bool) :
      U e (f e) ≤ U e (g e) ∧ U e (f (F e)) ≤ U e (g e) := by
    dsimp only [g]
    split
    · exact ⟨by assumption, le_rfl⟩
    · exact ⟨le_rfl, le_of_not_ge (by assumption)⟩
  let L (e : Fin m → Bool) := Real.exp (t * V e (f e))
  let R (e : Fin m → Bool) := Real.exp (t * U e (g e))
  refine ⟨g, ?_⟩
  change (∑ e, L e) ≤ ∑ e, R e
  have hpair (e : Fin m → Bool) : L e + L (F e) ≤ R e + R (F e) := by
    let r := radSign (e k)
    let z (a : A) := ∑ i ∈ Finset.univ.erase k, radSign (e i) * x a i
    have hf : radSign (F e k) = -r := by
      simp only [F, ite_true, r]
      cases e k <;> simp [radSign]
    have hu (a : A) : U e a = z a + r * x a k :=
      (Finset.sum_erase_add Finset.univ (fun i => radSign (e i) * x a i)
        (Finset.mem_univ k)).symm
    have hv (a : A) : V e a = z a + r * y a k := by
      unfold V
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
      refine congrArg (fun w => w + r * y a k) (Finset.sum_congr rfl ?_)
      intro i hi
      rw [hrest a i (Finset.mem_erase.mp hi).1]
    have hu' (a : A) : U (F e) a = z a - r * x a k := by
      unfold U
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), hf, neg_mul, sub_eq_add_neg]
      refine congrArg (fun w => w + -(r * x a k)) (Finset.sum_congr rfl ?_)
      intro i hi
      simp only [F, ite_eq_right (Finset.mem_erase.mp hi).1]
    have hv' (a : A) : V (F e) a = z a - r * y a k := by
      unfold V
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), hf, neg_mul, sub_eq_add_neg]
      refine congrArg (fun w => w + -(r * y a k)) (Finset.sum_congr rfl ?_)
      intro i hi
      simp only [F, ite_eq_right (Finset.mem_erase.mp hi).1, hrest a i (Finset.mem_erase.mp hi).1]
    have h1 := (hbest e).1
    have h2 := (hbest (F e)).2
    have h3 := (hbest e).2
    have h4 := (hbest (F e)).1
    rw [hu (f e)] at h1
    rw [hF, hu' (f e)] at h2
    rw [hu (f (F e))] at h3
    rw [hu' (f (F e))] at h4
    dsimp only [L, R]
    rw [hv (f e), hv' (f (F e))]
    apply rad_contract_pair _ _ _ h1 h2 h3 h4 ht
    · rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hz _) (abs_nonneg _)
    · rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hz _) (abs_nonneg _)
    · rw [← mul_sub, ← mul_sub, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hl _ _) (abs_nonneg _)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun e _ => hpair e)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum L, hsum R] at h
  linarith only [h]

theorem rad_contract {m : ℕ} {A : Type} (x : A → Fin m → ℝ) (σ : ℝ → ℝ)
    (hz : σ 0 = 0) (hl : ∀ a b, |σ a - σ b| ≤ |a - b|) (t : ℝ) (ht : 0 ≤ t)
    (f : (Fin m → Bool) → A) :
    ∃ g : (Fin m → Bool) → A,
      (∑ e : Fin m → Bool, Real.exp (t * (∑ i, radSign (e i) * σ (x (f e) i)))) ≤
        ∑ e : Fin m → Bool, Real.exp (t * (∑ i, radSign (e i) * x (g e) i)) := by
  let Y (s : Finset (Fin m)) (a : A) (i : Fin m) := if i ∈ s then σ (x a i) else x a i
  let T (y : A → Fin m → ℝ) (u : (Fin m → Bool) → A) :=
    ∑ e : Fin m → Bool, Real.exp (t * (∑ i, radSign (e i) * y (u e) i))
  have h (s : Finset (Fin m)) (u : (Fin m → Bool) → A) :
      ∃ g : (Fin m → Bool) → A, T (Y s) u ≤ T x g := by
    induction s using Finset.induction_on generalizing u with
    | empty => exact ⟨u, by simp [Y]⟩
    | @insert k s hk ih =>
      have hrest (a : A) (i : Fin m) (hi : i ≠ k) : Y (insert k s) a i = Y s a i := by
        simp [Y, hi]
      have ha (a : A) : |Y (insert k s) a k| ≤ |Y s a k| := by
        simpa [Y, hk, hz] using hl (x a k) 0
      have hb (a b : A) :
          |Y (insert k s) a k - Y (insert k s) b k| ≤ |Y s a k - Y s b k| := by
        simpa [Y, hk] using hl (x a k) (x b k)
      obtain ⟨v, hv⟩ := rad_contract_step _ _ k hrest ha hb t ht u
      obtain ⟨g, hg⟩ := ih v
      exact ⟨g, hv.trans hg⟩
  simpa [T, Y] using h Finset.univ f

-- [REPAIR] Normalization sends zero rows to zero. Adding the zero vector
-- also gives a candidate when there are no rows (paper, lines 748-755).
theorem rad_row {m n k : ℕ} (x : Fin m → RadVec n) (W : Fin k → RadVec n)
    (σ : ℝ → ℝ) (hh : ∀ a z : ℝ, 0 ≤ a → σ (a * z) = a * σ z)
    (R : ℝ) (hR : 0 ≤ R) (hW : (∑ j, ‖W j‖ ^ 2) ≤ R ^ 2)
    (e : Fin m → Bool) :
    ∃ w : RadVec n, ‖w‖ ≤ 1 ∧
      ‖∑ i, radSign (e i) • radLayer W σ (x i)‖ ≤
        R * |∑ i, radSign (e i) * σ ⟪w, x i⟫_ℝ| := by
  classical
  let rows : Finset (RadVec n) :=
    insert 0 (Finset.univ.image fun j => NormedSpace.normalize (W j))
  let score (v : RadVec n) := ∑ i, radSign (e i) * σ ⟪v, x i⟫_ℝ
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image rows (fun v => |score v|)
    ⟨0, Finset.mem_insert_self _ _⟩
  refine ⟨w, ?_, ?_⟩
  · rcases Finset.mem_insert.mp hw with rfl | h
    · simp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    by_cases hj : W j = 0
    · simp [hj]
    · exact (NormedSpace.norm_normalize hj).le
  let y := ∑ i, radSign (e i) • radLayer W σ (x i)
  have coord (j : Fin k) : y j = ‖W j‖ * score (NormedSpace.normalize (W j)) := by
    change (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin k => ℝ) j)
      (∑ i, radSign (e i) • radLayer W σ (x i)) = _
    unfold score
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change radSign (e i) * σ ⟪W j, x i⟫_ℝ =
      ‖W j‖ * (radSign (e i) * σ ⟪NormedSpace.normalize (W j), x i⟫_ℝ)
    rw [mul_left_comm ‖W j‖, ← hh _ _ (norm_nonneg (W j)),
      ← real_inner_smul_left, NormedSpace.norm_smul_normalize]
  change ‖y‖ ≤ R * |score w|
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (abs_nonneg _))).mp
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, sq_abs]
  calc
    ∑ j, (y j) ^ 2 ≤ ∑ j, ‖W j‖ ^ 2 * score w ^ 2 := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [coord j, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr (hmax (NormedSpace.normalize (W j)) (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem (fun l => NormedSpace.normalize (W l)) hj)))) (sq_nonneg _)
    _ = (∑ j, ‖W j‖ ^ 2) * score w ^ 2 := by rw [Finset.sum_mul]
    _ ≤ R ^ 2 * score w ^ 2 := mul_le_mul_of_nonneg_right hW (sq_nonneg _)

-- Tangent upper bound for the two possible radii in one sign reveal.
theorem rad_tangent {a r z : ℝ} (hr : 0 ≤ r) (ha : a ^ 2 = r ^ 2 + 2 * z) (hz0 : r = 0 → z = 0) :
    a ≤ r + z / r := by
  rcases hr.eq_or_lt with h | h
  · subst r
    simp only [div_zero, add_zero]
    have hzero := hz0 rfl
    exact le_of_sq_le_sq (by linarith) le_rfl
  · apply sub_le_iff_le_add'.mp
    apply (le_div_iff₀ h).mpr
    nlinarith only [ha, sq_nonneg (a - r)]

theorem rad_exp_pair {a b r z w t : ℝ} (c : ℝ)
    (hr : 0 ≤ r) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (ha : a ^ 2 = r ^ 2 + 2 * z) (hb : b ^ 2 = r ^ 2 - 2 * z) (hz : |z| ≤ r * w) :
    Real.exp (t * a + c) + Real.exp (t * b + c) ≤
      2 * Real.exp (t * r + c + t ^ 2 * w ^ 2 / 2) := by
  have hz0 : r = 0 → z = 0 := by
    intro h
    exact abs_eq_zero.mp (le_antisymm (by simpa [h] using hz) (abs_nonneg z))
  have hx : |z / r| ≤ w := by
    rcases hr.eq_or_lt with h | h
    · subst r; simpa using hw
    · rw [abs_div, abs_of_pos h, div_le_iff₀ h, mul_comm w]
      exact hz
  have h₁ := rad_tangent hr ha hz0
  have h₂ := rad_tangent (a := b) (z := -z) hr (by linarith only [hb])
    (fun h => neg_eq_zero.mpr (hz0 h))
  rw [neg_div] at h₂
  have hsq : (t * (z / r)) ^ 2 ≤ t ^ 2 * w ^ 2 := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  calc
    _ ≤ Real.exp ((t*r+c) + t * (z/r)) + Real.exp ((t*r+c) + -(t * (z/r))) := by
      apply add_le_add
      · apply Real.exp_le_exp.mpr
        linarith only [mul_le_mul_of_nonneg_left h₁ ht]
      · apply Real.exp_le_exp.mpr
        linarith only [mul_le_mul_of_nonneg_left h₂ ht]
    _ = (2 * Real.exp (t*r+c)) * Real.cosh (t * (z/r)) := by
      rw [Real.exp_add (t*r+c), Real.exp_add (t*r+c), Real.cosh_eq]
      ring
    _ ≤ (2 * Real.exp (t*r+c)) * Real.exp (t ^ 2 * w ^ 2 / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr (by linarith only [hsq]))
    _ = _ := by rw [Real.exp_add (t*r+c), mul_assoc]

theorem rad_vec_pair {n : ℕ} (u x : RadVec n) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Real.exp (t * Real.sqrt (‖u + x‖ ^ 2 + s) + t ^ 2 * s / 2) +
    Real.exp (t * Real.sqrt (‖u - x‖ ^ 2 + s) + t ^ 2 * s / 2) ≤
      2 * Real.exp (t * Real.sqrt (‖u‖ ^ 2 + (‖x‖ ^ 2 + s)) +
        t ^ 2 * (‖x‖ ^ 2 + s) / 2) := by
  have hr : ‖u‖ ≤ Real.sqrt (‖u‖ ^ 2 + (‖x‖ ^ 2 + s)) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  rw [show t ^ 2 * (‖x‖ ^ 2 + s) / 2 = t ^ 2 * s / 2 + t ^ 2 * ‖x‖ ^ 2 / 2 by ring,
    ← add_assoc]
  refine rad_exp_pair _ (Real.sqrt_nonneg _) (norm_nonneg x) ht ?_ ?_
    ((abs_real_inner_le_norm u x).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _)))
  · rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), norm_add_sq_real]
    ring
  · rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), norm_sub_sq_real]
    ring

theorem rad_vec_offset {m n : ℕ} (x : Fin m → RadVec n) (u : RadVec n) (t : ℝ)
    (ht : 0 ≤ t) :
    (∑ e : Fin m → Bool, Real.exp (t * ‖u + ∑ i, radSign (e i) • x i‖)) ≤
      2 ^ m * Real.exp (t * Real.sqrt (‖u‖ ^ 2 + (∑ i, ‖x i‖ ^ 2)) +
        t ^ 2 * (∑ i, ‖x i‖ ^ 2) / 2) := by
  induction m generalizing u with
  | zero => simp [Real.sqrt_sq (norm_nonneg u)]
  | succ m ih =>
    have ht' : radSign true = 1 := rfl
    have hf' : radSign false = -1 := rfl
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Bool)).sum_comp
      (fun e => Real.exp (t * ‖u + ∑ i, radSign (e i) • x i‖)),
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ht', hf', one_smul, neg_smul, ← add_assoc u, ← sub_eq_add_neg]
    let y := fun i : Fin m => x i.succ
    apply (add_le_add (ih y (u + x 0)) (ih y (u - x 0))).trans
    rw [← mul_add, pow_succ (2 : ℝ) m, mul_assoc (2 ^ m : ℝ) 2]
    exact mul_le_mul_of_nonneg_left
      (rad_vec_pair u (x 0) (∑ i, ‖y i‖ ^ 2) t (by positivity) ht) (by positivity)

theorem rad_vector {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) (t : ℝ) (ht : 0 ≤ t) :
    (∑ e : Fin m → Bool, Real.exp (t * ‖∑ i, radSign (e i) • x i‖)) ≤
      2 ^ m * Real.exp (t * Real.sqrt (∑ i, ‖x i‖ ^ 2) +
        t ^ 2 * (∑ i, ‖x i‖ ^ 2) / 2) := by
  simpa using rad_vec_offset x 0 t ht

theorem rad_exp_linear {m : ℕ} (y : (Fin m → Bool) → ℝ) (t U : ℝ)
    (h : (∑ e, Real.exp (t * y e)) ≤ 2 ^ m * Real.exp U) :
    t * (∑ e, y e) ≤ 2 ^ m * U := by
  have hsum : (∑ e, (t * y e - U + 1)) ≤ (2 : ℝ) ^ m := by
    calc
      _ ≤ ∑ e, Real.exp (t * y e - U) :=
        Finset.sum_le_sum fun _ _ => Real.add_one_le_exp _
      _ = (∑ e, Real.exp (t * y e)) / Real.exp U := by
        simp only [Real.exp_sub, Finset.sum_div]
      _ ≤ _ := (div_le_iff₀ (Real.exp_pos U)).mpr h
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_one] at hsum
  exact sub_nonpos.mp (le_of_add_le_add_right (hsum.trans_eq (zero_add _).symm))

theorem rad_opt_scalar (Y N A L : ℝ) (ha : 0 ≤ A) (hl : 0 < L)
    (h : ∀ t : ℝ, 0 < t → t * Y ≤ N * (L + t * A + (t * A) ^ 2 / 2)) :
    Y ≤ N * (A * (Real.sqrt (2 * L) + 1)) := by
  rcases ha.eq_or_lt with hzero | hpos
  · subst A
    simp only [mul_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0), zero_div] at h ⊢
    by_contra! hY
    have hk := h ((|N * L| + 1) / Y) (by positivity)
    rw [div_mul_cancel₀ _ hY.ne'] at hk
    linarith only [hk, le_abs_self (N * L)]
  · let c := Real.sqrt (2 * L)
    have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hcs : c ^ 2 = 2 * L := Real.sq_sqrt (by positivity)
    have hdiv : 0 < c / A := div_pos hc hpos
    apply le_of_mul_le_mul_left _ hdiv
    refine (h _ hdiv).trans_eq ?_
    rw [div_mul_cancel₀ _ hpos.ne']
    change N * (L + c + c ^ 2 / 2) = c / A * (N * (A * (c + 1)))
    calc
      _ = N * (c ^ 2 + c) := by rw [hcs]; ring
      _ = _ := by field_simp

theorem rad_optim {m d : ℕ} (y : (Fin m → Bool) → ℝ) (P S : ℝ)
    (hp : 0 ≤ P) (hs : 0 ≤ S) (hd : 0 < d)
    (h : ∀ t : ℝ, 0 < t → (∑ e, Real.exp (t * y e)) ≤ 2 ^ d *
      (2 ^ m * Real.exp (t * P * Real.sqrt S + (t * P) ^ 2 * S / 2))) :
    (∑ e, y e) ≤ 2 ^ m * (P * (Real.sqrt (2 * Real.log 2 * d) + 1) * Real.sqrt S) := by
  have hl : 0 < (d : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hd) (Real.log_pos (by norm_num))
  have haux : (∑ e, y e) ≤ (2 : ℝ) ^ m *
      (P * Real.sqrt S * (Real.sqrt (2 * ((d : ℝ) * Real.log 2)) + 1)) := by
    apply rad_opt_scalar _ _ _ _ (by positivity) hl
    intro t ht
    apply rad_exp_linear
    refine (h t ht).trans_eq ?_
    rw [show (d : ℝ) * Real.log 2 + t * (P * Real.sqrt S) +
        (t * (P * Real.sqrt S)) ^ 2 / 2 =
        Real.log (2 ^ d) + (t * P * Real.sqrt S + (t * P) ^ 2 * S / 2) by
      rw [Real.log_pow, mul_pow, mul_pow P, Real.sq_sqrt hs]
      ring]
    rw [Real.exp_add (Real.log (2 ^ d)), Real.exp_log (by positivity : (0 : ℝ) < 2 ^ d)]
    ring
  rw [show 2 * Real.log 2 * (d : ℝ) = 2 * ((d : ℝ) * Real.log 2) by ring]
  exact haux.trans_eq (by ring)

-- Split the absolute value using sign symmetry, then remove the fixed scalar
-- activation without requiring an extremizer over a function space.
theorem rad_abs {m : ℕ} {A : Type} (z : A → Fin m → ℝ) (φ : ℝ → ℝ)
    (ha : radAct φ) (t : ℝ) (ht : 0 ≤ t) (f : (Fin m → Bool) → A) (K : ℝ)
    (hk : ∀ g : (Fin m → Bool) → A,
      (∑ e, Real.exp (t * (∑ i, radSign (e i) * z (g e) i))) ≤ K) :
    (∑ e, Real.exp (t * |∑ i, radSign (e i) * φ (z (f e) i)|)) ≤ 2 * K := by
  let S (e : Fin m → Bool) (a : A) := ∑ i, radSign (e i) * φ (z a i)
  have hz : φ 0 = 0 := by simpa using ha.2 0 0 le_rfl
  have hp (g : (Fin m → Bool) → A) : (∑ e, Real.exp (t * S e (g e))) ≤ K := by
    obtain ⟨q, hq⟩ := rad_contract z φ hz ha.1 t ht g
    exact hq.trans (hk q)
  let F (e : Fin m → Bool) (i : Fin m) := !(e i)
  have hF (e : Fin m → Bool) : F (F e) = e := by funext i; simp [F]
  have hn : (∑ e, Real.exp (t * -S e (f e))) ≤ K := by
    refine le_trans (le_of_eq ?_) (hp (fun e => f (F e)))
    refine Fintype.sum_equiv ⟨F, F, hF, hF⟩ _ _ (fun e => ?_)
    have hf (i : Fin m) : radSign (F e i) = -radSign (e i) := by
      unfold F
      cases e i <;> simp [radSign]
    change Real.exp (t * -S e (f e)) = Real.exp (t * S (F e) (f (F (F e))))
    simp only [hF, S, hf, neg_mul, Finset.sum_neg_distrib]
  rw [two_mul]
  refine le_trans ?_ (add_le_add (hp f) hn)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  change Real.exp (t * |S e (f e)|) ≤ Real.exp (t * S e (f e)) + Real.exp (t * -S e (f e))
  rcases le_total 0 (S e (f e)) with he | he
  · rw [abs_of_nonneg he]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos he]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem rad_reduce {n m h : ℕ} {M : ℕ → ℝ} {σ : ℕ → ℝ → ℝ}
    (x : Fin m → RadVec n) (hm : 0 ≤ M h) (ha : radAct (σ h))
    (f : RadState n M σ (h+1)) (e : Fin m → Bool) :
    ∃ a : RadRead n M σ h 1,
      radFeature x f e ≤ M h * |∑ i, radSign (e i) * σ h (radEval a (x i))| := by
  have hf := f.property
  rw [radHidden] at hf
  obtain ⟨g, hg, W, hW, hfg⟩ := hf
  obtain ⟨w, hw, hs⟩ := rad_row (fun i => g.2 (x i)) W (σ h) ha.2 (M h) hm hW e
  refine ⟨⟨⟨g, hg⟩, ⟨w, hw⟩⟩, ?_⟩
  unfold radFeature
  rw [hfg]
  exact hs

noncomputable def radMoment {m n : ℕ} (x : Fin m → RadVec n) (t : ℝ) : ℝ :=
  ∑ e : Fin m → Bool, Real.exp (t * ‖∑ i, radSign (e i) • x i‖)

theorem rad_hidden_moment {n m h : ℕ} {M : ℕ → ℝ} {σ : ℕ → ℝ → ℝ}
    (x : Fin m → RadVec n) (hm : ∀ j, j < h → 0 ≤ M j)
    (ha : ∀ j, j < h → radAct (σ j)) (t : ℝ) (ht : 0 ≤ t)
    (f : (Fin m → Bool) → RadState n M σ h) :
    (∑ e, Real.exp (t * radFeature x (f e) e)) ≤
      2 ^ h * radMoment x (t * ∏ j ∈ Finset.range h, M j) := by
  induction h generalizing t with
  | zero =>
    simp only [pow_zero, one_mul, Finset.range_zero, Finset.prod_empty, mul_one, radMoment]
    refine Finset.sum_le_sum fun e _ => ?_
    have hf : (f e).val = ⟨n, id⟩ := (f e).property
    unfold radFeature
    rw [hf]
    exact le_rfl
  | succ h ih =>
    have hm' := hm h (Nat.lt_succ_self h)
    have ha' := ha h (Nat.lt_succ_self h)
    let s := t * M h
    have hs : 0 ≤ s := mul_nonneg ht hm'
    let K := 2 ^ h * radMoment x (s * ∏ j ∈ Finset.range h, M j)
    have hi (g : (Fin m → Bool) → RadState n M σ h) :
        (∑ e, Real.exp (s * radFeature x (g e) e)) ≤ K :=
      ih (fun j hj => hm j (Nat.lt_succ_of_lt hj)) (fun j hj => ha j (Nat.lt_succ_of_lt hj)) s hs g
    let z (a : RadRead n M σ h 1) (i : Fin m) := radEval a (x i)
    have hk (g : (Fin m → Bool) → RadRead n M σ h 1) :
        (∑ e, Real.exp (s * (∑ i, radSign (e i) * z (g e) i))) ≤ K := by
      refine le_trans ?_ (hi fun e => (g e).1)
      refine Finset.sum_le_sum fun e _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hs)
      have hh := rad_read_le x (g e) e
      rw [one_mul] at hh
      exact hh
    choose a hrow using fun e => rad_reduce x hm' ha' (f e) e
    have hbound := rad_abs z (σ h) ha' s hs a K hk
    have heq : 2 ^ (h+1) * radMoment x (t * ∏ j ∈ Finset.range (h+1), M j) = 2 * K := by
      unfold K s
      rw [Finset.prod_range_succ, mul_comm _ (M h), ← mul_assoc t, pow_succ]
      ring
    rw [heq]
    refine le_trans ?_ hbound
    refine Finset.sum_le_sum fun e _ => Real.exp_le_exp.mpr ?_
    exact (mul_le_mul_of_nonneg_left (hrow e) ht).trans_eq (mul_assoc _ _ _).symm

theorem rad_read_moment {n m h : ℕ} {M : ℕ → ℝ} {σ : ℕ → ℝ → ℝ}
    (x : Fin m → RadVec n) (hm : ∀ j, j ≤ h → 0 ≤ M j)
    (ha : ∀ j, j < h → radAct (σ j)) (t : ℝ) (ht : 0 < t)
    (f : (Fin m → Bool) → RadRead n M σ h (M h)) :
    let P := ∏ j ∈ Finset.range (h+1), M j
    let S := ∑ i, ‖x i‖ ^ 2
    (∑ e, Real.exp (t * radScore x e (f e))) ≤ 2 ^ (h+1) *
      (2 ^ m * Real.exp (t * P * Real.sqrt S + (t * P) ^ 2 * S / 2)) := by
  let P := ∏ j ∈ Finset.range (h+1), M j
  have hp : 0 ≤ P := Finset.prod_nonneg fun j hj =>
    hm j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hh := rad_hidden_moment x (fun j hj => hm j hj.le) ha (t * M h)
    (mul_nonneg ht.le (hm h le_rfl)) (fun e => (f e).1)
  have he : t * M h * (∏ j ∈ Finset.range h, M j) = t * P := by
    unfold P
    rw [Finset.prod_range_succ]
    ring
  rw [he] at hh
  refine le_trans ?_ (hh.trans ?_)
  · refine Finset.sum_le_sum fun e _ => Real.exp_le_exp.mpr ?_
    exact (mul_le_mul_of_nonneg_left (rad_read_le x (f e) e) ht.le).trans_eq (mul_assoc _ _ _).symm
  · have hd : (2 : ℝ) ^ h ≤ 2 ^ (h+1) := by
      rw [pow_succ]
      linarith only [show (0 : ℝ) ≤ 2 ^ h by positivity]
    exact mul_le_mul hd (rad_vector x (t * P) (mul_nonneg ht.le hp))
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)

-- [REPAIR] At TeX 894-896 the displayed parameter requires P√S > 0.
-- rad_opt_scalar also treats P√S = 0 by taking arbitrarily large t,
-- so all zero radii and zero samples are included.
theorem prove_claim_1 : claim_1 := by
  intro n m h M σ x hm hM ha
  let P := ∏ j ∈ Finset.range (h+1), M j
  let C := Real.sqrt (2 * Real.log 2 * ((h+1 : ℕ) : ℝ)) + 1
  let S := ∑ i, ‖x i‖ ^ 2
  have hp : 0 ≤ P := Finset.prod_nonneg fun j hj =>
    hM j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let U (e : Fin m → Bool) (a : RadRead n M σ h (M h)) := radScore x e a
  have hsum (f : (Fin m → Bool) → RadRead n M σ h (M h)) :
      (∑ e, U e (f e)) ≤ 2 ^ m * (P * C * Real.sqrt S) :=
    rad_optim (d := h+1) (fun e => U e (f e)) P S hp hs (Nat.succ_pos h)
      (fun t ht => rad_read_moment x hM ha t ht f)
  let _ := rad_read_exists n M σ h (hM h le_rfl)
  have hall := rad_choose_sum U _ hsum
  constructor
  · unfold radEmp
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ m)).mpr
    exact hall.2.trans_eq (mul_comm _ _)
  · intro B hb hx
    exact rad_uniform x hm P C B hp (by unfold C; positivity) hb hx

end Audit.A11402
