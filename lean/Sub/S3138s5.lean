import Mathlib
import Audit.A3138
import Audit.A3138s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3138s5

open Finset Audit.A3138 Audit.A3138s5
open scoped Classical
universe u v u' v'

variable {A : Type u} {X : Type v} [Fintype A] [DecidableEq A]

private noncomputable def corners (f : (A → X) → ℝ) (x y : A → X) : ℝ :=
  ∏ w : A → Bool, f (fun a => if w a then y a else x a)

private theorem splitCorners (k : A) (f : (A → X) → ℝ)
    (U V : X → A → X) (hk : ∀ t, U t k = V t k)
    (ho : ∀ a, a ≠ k → ∀ s t, U s a = U t a ∧ V s a = V t a) :
    ∃ q : X → ℝ, ∀ s t, corners f (U s) (V t) = q s * q t := by
  let e := (Equiv.piSplitAt k (fun _ => Bool)).symm
  let L := {a : A // a ≠ k} → Bool
  let r := fun (s t : X) (b : Bool) (w : L) (a : A) =>
    if e (b,w) a then V t a else U s a
  let q := fun t => ∏ w : L, f (r t t false w)
  refine ⟨q, ?_⟩
  intro s t
  have hf (w : L) : r s t false w = r s s false w := by
    funext a
    by_cases ha : a = k
    · simp [r,e,ha,Equiv.piSplitAt_symm_apply]
    · simp only [r,(ho a ha t s).2]
  have ht (w : L) : r s t true w = r t t false w := by
    funext a
    by_cases ha : a = k
    · simp [r,e,ha,Equiv.piSplitAt_symm_apply,hk]
    · simp [r,e,Equiv.piSplitAt_symm_apply,ha,(ho a ha s t).1]
  unfold corners
  rw [← e.prod_comp, Fintype.prod_prod_type, Fintype.prod_bool]
  change (∏ w : L, f (r s t true w)) * (∏ w : L, f (r s t false w)) = _
  simp only [hf,ht,q]
  exact mul_comm _ _

private noncomputable def without (i : A) (x : A → X) : {a // a ≠ i} → X :=
  fun a => x a.val

private noncomputable def integrand (f : (A → X) → ℝ)
    (ν : ∀ i : A, ({a // a ≠ i} → X) → ℝ) (x y : A → X) : ℝ :=
  corners f x y * ∏ i, corners (ν i) (without i x) (without i y)

variable [Fintype X]

private theorem positiveSlice [Nonempty X] (k : A) (f : (A → X) → ℝ)
    (ν : ∀ i : A, ({a // a ≠ i} → X) → ℝ) (hn : ∀ i x, 0 ≤ ν i x)
    (U V : X → A → X) (hk : ∀ t, U t k = V t k)
    (ho : ∀ a, a ≠ k → ∀ s t, U s a = U t a ∧ V s a = V t a) :
    0 ≤ ∑ s, ∑ t, integrand f ν (U s) (V t) := by
  obtain ⟨p,hp⟩ := splitCorners k f U V hk ho
  have hw (i : A) : ∃ c : ℝ, 0 ≤ c ∧ ∃ q : X → ℝ,
      ∀ s t, corners (ν i) (without i (U s)) (without i (V t)) = c * (q s * q t) := by
    by_cases h : i = k
    · subst i
      obtain ⟨z⟩ := (inferInstance : Nonempty X)
      refine ⟨corners (ν k) (without k (U z)) (without k (V z)),
        prod_nonneg fun _ _ => hn k _, (fun _ => 1), ?_⟩
      intro s t
      have hu : without k (U s) = without k (U z) :=
        funext fun a => (ho a.val a.property s z).1
      have hv : without k (V t) = without k (V z) :=
        funext fun a => (ho a.val a.property t z).2
      rw [hu,hv,mul_one,mul_one]
    · let j : {a // a ≠ i} := ⟨k,Ne.symm h⟩
      obtain ⟨q,hq⟩ := splitCorners j (ν i) (fun s => without i (U s))
        (fun t => without i (V t)) hk (by
          intro a ha s t
          exact ho a.val (fun e => ha (Subtype.ext e)) s t)
      exact ⟨1,zero_le_one,q,fun s t => (hq s t).trans (one_mul _).symm⟩
  choose c hc hw' using hw
  choose q hq using hw'
  let a := fun t => p t * ∏ i, q i t
  have hst (s t : X) : integrand f ν (U s) (V t) = (∏ i, c i) * (a s * a t) := by
    simp only [integrand, hp, hq, prod_mul_distrib, a]
    ring
  simp only [hst, ← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_nonneg (prod_nonneg fun i _ => hc i) (mul_self_nonneg _)

private theorem positivePower [Nonempty X] [Nonempty A] (f : (A → X) → ℝ)
    (ν : ∀ i : A, ({a // a ≠ i} → X) → ℝ) (hn : ∀ i x, 0 ≤ ν i x) :
    0 ≤ weightedBoxNormPow f ν := by
  obtain ⟨k⟩ := (inferInstance : Nonempty A)
  let L := {a // a ≠ k} → X
  let e : (L × X) ≃ (A → X) :=
    (Equiv.prodComm L X).trans (Equiv.piSplitAt k (fun _ => X)).symm
  have eval (a : L) (s : X) (i : A) :
      e (a,s) i = if hi : i = k then s else a ⟨i,hi⟩ := by
    change (Equiv.piSplitAt k (fun _ => X)).symm (s,a) i = _
    rw [Equiv.piSplitAt_symm_apply k (fun _ => X) (s,a) i]
    by_cases h : i = k
    · subst i
      simp
    · simp [h]
  have sumSplit (g : (A → X) → ℝ) :
      ∑ x, g x = ∑ l : L, ∑ t : X, g (e (l,t)) := by
    rw [← e.sum_comp g, Fintype.sum_prod_type]
  change 0 ≤ (∑ x, ∑ y, integrand f ν x y) / ((Fintype.card X:ℝ)^(2 * Fintype.card A))
  refine div_nonneg ?_ (by positivity)
  simp only [sumSplit]
  refine sum_nonneg fun a _ => ?_
  rw [sum_comm]
  refine sum_nonneg fun b _ => positiveSlice k f ν hn (fun t => e (a,t))
    (fun t => e (b,t)) ?_ ?_
  · intro t
    simp [eval]
  · intro i hi s t
    simp [eval,hi]

private theorem matchWeighted [Nonempty X] [Nonempty A] [DecidableEq X]
    (f : (A → X) → ℝ) (ν : ∀ i : A, ({a // a ≠ i} → X) → ℝ) (hn : ∀ i x, 0 ≤ ν i x) :
    weighted_box_norm X A f ν = |weightedBoxNorm f ν| := by
  have h : weighted_box_norm_pow X A f ν = weightedBoxNormPow f ν := by
    unfold weighted_box_norm_pow weightedBoxNormPow Audit.A3138s5.diag
    rw [one_div, div_eq_mul_inv, mul_comm]
  have hn' := positivePower f ν hn
  unfold weighted_box_norm weightedBoxNorm
  rw [h,abs_of_nonneg hn',abs_of_nonneg (Real.rpow_nonneg hn' _)]

private theorem matchPlain [DecidableEq X] (f : (A → X) → ℝ) :
    box_norm X A f = boxNorm f := by
  unfold box_norm boxNorm
  congr 1
  unfold box_norm_pow boxNormPow Audit.A3138s5.diag
  rw [one_div, div_eq_mul_inv, mul_comm]

variable {B : Type u'} {Y : Type v'} [Fintype B] [DecidableEq B] [Fintype Y]

private def rest (d : B ≃ A) (i : B) :
    {b : B // b ≠ i} ≃ {a : A // a ≠ d i} :=
  Equiv.subtypeEquiv d fun _ => not_congr d.injective.eq_iff.symm

private def pull (d : B ≃ A) (e : Y ≃ X) (f : (A → X) → ℝ) (y : B → Y) :=
  f ((d.arrowCongr e) y)

private def pullFamily (d : B ≃ A) (e : Y ≃ X)
    (ν : ∀ i : A, ({a // a ≠ i} → X) → ℝ) (i : B) :=
  pull (rest d i) e (ν (d i))

private theorem withoutMap (d : B ≃ A) (e : Y ≃ X) (i : B) (y : B → Y) :
    ((rest d i).arrowCongr e) (without i y) =
      without (d i) ((d.arrowCongr e) y) := by
  rfl

private theorem pullCorners (d : B ≃ A) (e : Y ≃ X) (f : (A → X) → ℝ) (y z : B → Y) :
    corners (pull d e f) y z = corners f (d.arrowCongr e y) (d.arrowCongr e z) := by
  refine Fintype.prod_equiv (d.arrowCongr (Equiv.refl Bool)) _ _ fun w => ?_
  unfold pull
  apply congrArg f
  funext a
  simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply]
  split <;> rfl

private theorem pullIntegrand (d : B ≃ A) (e : Y ≃ X) (f : (A → X) → ℝ)
    (ν : ∀ i : A, ({a // a ≠ i} → X) → ℝ) (y z : B → Y) :
    integrand (pull d e f) (pullFamily d e ν) y z =
    integrand f ν (d.arrowCongr e y) (d.arrowCongr e z) := by
  unfold integrand
  rw [pullCorners]
  apply congrArg (_ * ·)
  refine Fintype.prod_equiv d _ _ fun i => ?_
  unfold pullFamily
  rw [pullCorners, withoutMap, withoutMap]

private theorem pullNorm (d : B ≃ A) (e : Y ≃ X) (f : (A → X) → ℝ) :
    boxNorm (pull d e f) = boxNorm f := by
  unfold boxNorm boxNormPow
  rw [Fintype.card_congr d, Fintype.card_congr e]
  congr 2
  refine Fintype.sum_equiv (d.arrowCongr e) _ _ fun y =>
    Fintype.sum_equiv (d.arrowCongr e) _ _ fun z => pullCorners d e f y z

private theorem pullWeighted (d : B ≃ A) (e : Y ≃ X) (f : (A → X) → ℝ)
    (ν : ∀ i : A, ({a // a ≠ i} → X) → ℝ) :
    weightedBoxNorm (pull d e f) (pullFamily d e ν) = weightedBoxNorm f ν := by
  unfold weightedBoxNorm weightedBoxNormPow
  rw [Fintype.card_congr d, Fintype.card_congr e]
  congr 2
  refine Fintype.sum_equiv (d.arrowCongr e) _ _ fun y =>
    Fintype.sum_equiv (d.arrowCongr e) _ _ fun z => pullIntegrand d e f ν y z

private noncomputable def inputMean (f : (A → X) → ℝ)
    (g : ∀ i : A, ({a // a ≠ i} → X) → ℝ) : ℝ :=
  (∑ x : A → X, f x * ∏ i, g i (without i x)) / ((Fintype.card X:ℝ) ^ Fintype.card A)

private theorem pullMean (d : B ≃ A) (e : Y ≃ X) (f : (A → X) → ℝ)
    (g : ∀ i : A, ({a // a ≠ i} → X) → ℝ) :
    inputMean (pull d e f) (pullFamily d e g) = inputMean f g := by
  unfold inputMean
  rw [Fintype.card_congr d, Fintype.card_congr e]
  congr 1
  refine Fintype.sum_equiv (d.arrowCongr e) _ _ fun y => ?_
  unfold pull
  apply congrArg (_ * ·)
  refine Fintype.prod_equiv d _ _ fun i => ?_
  rfl

private def bound (f : (A → X) → ℝ)
    (g ν : ∀ i : A, ({a // a ≠ i} → X) → ℝ) : Prop :=
  |inputMean f g| ≤ |weightedBoxNorm f ν| * ∏ i, boxNorm (ν i) ^ ((1:ℝ)/2)

private theorem pullBound (d : B ≃ A) (e : Y ≃ X) (f : (A → X) → ℝ)
    (g ν : ∀ i : A, ({a // a ≠ i} → X) → ℝ) :
    bound (pull d e f) (pullFamily d e g) (pullFamily d e ν) ↔ bound f g ν := by
  unfold bound
  rw [pullMean, pullWeighted]
  have hp : (∏ i, boxNorm (pullFamily d e ν i) ^ ((1:ℝ)/2)) =
      ∏ j, boxNorm (ν j) ^ ((1:ℝ)/2) := by
    refine Fintype.prod_equiv d _ _ fun i => ?_
    unfold pullFamily
    rw [pullNorm]
  rw [hp]

private def secondBound [DecidableEq X] (f : (A → X) → ℝ)
    (g ν : ∀ i : A, ({a // a ≠ i} → X) → ℝ) : Prop :=
  |((1 : ℝ) / (Fintype.card X : ℝ) ^ (Fintype.card A)) *
    ∑ m : A → X, f m * ∏ i, g i (fun j => m j.val)| ≤
    weighted_box_norm X A f ν *
    ∏ i : A, (box_norm X {j : A // j ≠ i} (ν i)) ^ ((1 : ℝ) / 2)

private theorem sameBound [Nonempty X] [Nonempty A] [DecidableEq X]
    (f : (A → X) → ℝ) (g ν : ∀ i : A, ({a // a ≠ i} → X) → ℝ)
    (hn : ∀ i x, 0 ≤ ν i x) : secondBound f g ν ↔ bound f g ν := by
  unfold secondBound bound inputMean without
  simp only [matchWeighted f ν hn, matchPlain]
  rw [one_div, mul_comm ((Fintype.card X : ℝ) ^ Fintype.card A)⁻¹, ← div_eq_mul_inv]

private theorem emptyBound [IsEmpty X] [Nonempty A] [DecidableEq X]
    (f : (A → X) → ℝ) (g ν : ∀ i : A, ({a // a ≠ i} → X) → ℝ) : secondBound f g ν := by
  haveI : IsEmpty (A → X) := ⟨fun x => isEmptyElim (x (Classical.arbitrary A))⟩
  have ht : (1 : ℝ) / 2^(Fintype.card A) ≠ 0 := by positivity
  simp only [secondBound,weighted_box_norm,weighted_box_norm_pow,
    Fintype.sum_empty, mul_zero, abs_zero, Real.zero_rpow ht, zero_mul, le_refl]

private theorem forward (h : Audit.A3138.claim_5) : Audit.A3138s5.claim_1.{v,u} := by
  intro Y _ _ B _ _ hB f g ν hn hg
  letI : Nonempty B := hB
  rcases isEmpty_or_nonempty Y with hy | hy
  · exact emptyBound f g ν
  let d := (equivShrink.{0} B).symm
  let e := (equivShrink.{0} Y).symm
  letI : Nonempty (Shrink.{0} B) := d.nonempty
  letI : Nonempty (Shrink.{0} Y) := e.nonempty
  apply (sameBound f g ν hn).mpr
  apply (pullBound d e f g ν).mp
  exact h _ _ (pull d e f) (pullFamily d e g) (pullFamily d e ν)
    (fun i x => hn (d i) _) (fun i x => hg (d i) _)

private theorem backward (h : Audit.A3138s5.claim_1.{v,u}) : Audit.A3138.claim_5 := by
  intro Y B _ _ _ _ _ f g ν hn hg
  let d := Equiv.ulift.{u} (α := B)
  let e := Equiv.ulift.{v} (α := Y)
  have hn' : ∀ i x, 0 ≤ pullFamily d e ν i x := fun i x => hn (d i) _
  apply (pullBound d e f g ν).mp
  apply (sameBound _ _ _ hn').mp
  exact h _ _ d.nonempty (pull d e f) (pullFamily d e g) (pullFamily d e ν)
    hn' (fun i x => hg (d i) _)

theorem solution : Audit.A3138.claim_5 ↔ Audit.A3138s5.claim_1 := ⟨forward,backward⟩

end Sub.S3138s5
