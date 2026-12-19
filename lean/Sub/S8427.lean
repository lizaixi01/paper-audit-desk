import Mathlib
import Audit.A5820
import Audit.A5820s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8427

def qmulA (a b : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3
  | 1 => a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2
  | 2 => a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1
  | 3 => a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0

def qconjA (a : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => a 0
  | 1 => -a 1
  | 2 => -a 2
  | 3 => -a 3

def pureQA (v : Fin 3 → ℝ) : Fin 4 → ℝ
  | 0 => 0
  | 1 => v 0
  | 2 => v 1
  | 3 => v 2

def onS2A (v : Fin 3 → ℝ) : Prop :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1

def alphaA (l r : Fin 3 → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  qmulA (qmulA (qconjA (pureQA l)) x) (pureQA r)

def claim1A : Prop :=
  ∀ l r : Fin 3 → ℝ, onS2A l → onS2A r →
    ∀ x : Fin 4 → ℝ, alphaA (-l) (-r) x = x ↔ alphaA l r x = x



def toQ (x : Fin 4 → ℝ) : Quaternion ℝ := ⟨x 0, x 1, x 2, x 3⟩

def ofQ (q : Quaternion ℝ) : Fin 4 → ℝ := ![q.re, q.imI, q.imJ, q.imK]

lemma ofQ_toQ (x : Fin 4 → ℝ) : ofQ (toQ x) = x := by
  funext i
  fin_cases i <;> simp [toQ, ofQ]

lemma toQ_ofQ (q : Quaternion ℝ) : toQ (ofQ q) = q := by
  apply Quaternion.ext <;> simp [toQ, ofQ]

lemma toQ_injective : Function.Injective toQ :=
  Function.LeftInverse.injective ofQ_toQ

lemma toQ_qmul (a b : Fin 4 → ℝ) : toQ (qmulA a b) = toQ a * toQ b := by
  apply Quaternion.ext <;> simp [toQ, qmulA] <;> ring

lemma toQ_qconj_pureQ (v : Fin 3 → ℝ) :
    toQ (qconjA (pureQA v)) = - toQ (pureQA v) := by
  apply Quaternion.ext <;> simp [toQ, qconjA, pureQA]

lemma toQ_pureQ_neg (v : Fin 3 → ℝ) :
    toQ (pureQA (-v)) = - toQ (pureQA v) := by
  apply Quaternion.ext <;> simp [toQ, pureQA]

lemma toQ_alpha (l r : Fin 3 → ℝ) (x : Fin 4 → ℝ) :
    toQ (alphaA l r x) = (- toQ (pureQA l)) * toQ x * toQ (pureQA r) := by
  unfold alphaA
  rw [toQ_qmul, toQ_qmul, toQ_qconj_pureQ]

lemma invLR_apply (l r x : Quaternion ℝ) : Audit.A5820.invLR l r x = (-l) * x * r := by
  simp only [Audit.A5820.invLR, Audit.A5820.leftMul, Audit.A5820.rightMul, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mul_apply', LinearMap.flip_apply, mul_assoc]

lemma mem_planeOf (l r x : Quaternion ℝ) :
    x ∈ Audit.A5820.planeOf l r ↔ Audit.A5820.invLR l r x = x := by
  unfold Audit.A5820.planeOf
  rw [LinearMap.mem_ker]
  simp [LinearMap.sub_apply, sub_eq_zero]

lemma alpha_mem (l r : Fin 3 → ℝ) (x : Fin 4 → ℝ) :
    alphaA l r x = x ↔
      toQ x ∈ Audit.A5820.planeOf (toQ (pureQA l)) (toQ (pureQA r)) := by
  rw [mem_planeOf, invLR_apply, ← toQ_alpha]
  constructor
  · intro h
    rw [h]
  · intro h
    exact toQ_injective h

lemma fwd_pointwise (h3 : Audit.A5820.claim_3) (l r : Fin 3 → ℝ)
    (x : Fin 4 → ℝ) :
    alphaA (-l) (-r) x = x ↔ alphaA l r x = x := by
  rw [alpha_mem (-l) (-r), alpha_mem l r, toQ_pureQ_neg, toQ_pureQ_neg,
    h3 (toQ (pureQA l)) (toQ (pureQA r))]


def purePart (q : Quaternion ℝ) : Quaternion ℝ := ⟨0, q.imI, q.imJ, q.imK⟩

lemma purePart_re (q : Quaternion ℝ) : (purePart q).re = 0 := rfl
lemma purePart_imI (q : Quaternion ℝ) : (purePart q).imI = q.imI := rfl
lemma purePart_imJ (q : Quaternion ℝ) : (purePart q).imJ = q.imJ := rfl
lemma purePart_imK (q : Quaternion ℝ) : (purePart q).imK = q.imK := rfl

lemma add_purePart (q : Quaternion ℝ) :
    (↑q.re : Quaternion ℝ) + purePart q = q := by
  apply Quaternion.ext <;> simp [purePart]

lemma purePart_neg (q : Quaternion ℝ) : purePart (-q) = - purePart q := by
  apply Quaternion.ext <;> simp [purePart]

lemma coe_mul (c : ℝ) (x : Quaternion ℝ) : (↑c : Quaternion ℝ) * x = c • x :=
  (Algebra.smul_def c x).symm

lemma mul_coe (c : ℝ) (x : Quaternion ℝ) : x * (↑c : Quaternion ℝ) = c • x := by
  apply Quaternion.ext <;> simp <;> ring

lemma mk_mul (c : ℝ) (x : Quaternion ℝ) :
    (⟨c, 0, 0, 0⟩ : Quaternion ℝ) * x = c • x :=
  (Algebra.smul_def c x).symm

lemma purePart_mul_self (q : Quaternion ℝ) :
    purePart q * purePart q =
      ⟨-(q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2), 0, 0, 0⟩ := by
  apply Quaternion.ext <;> simp [purePart] <;> ring

lemma purePart_comm (q : Quaternion ℝ) : purePart q * q = q * purePart q := by
  apply Quaternion.ext <;> simp [purePart] <;> ring

lemma re_mul_comm_aux (a b : Quaternion ℝ) : (a * b).re = (b * a).re := by
  simp
  ring

lemma re_cyc_aux (a b c : Quaternion ℝ) : (a * b * c).re = (b * c * a).re := by
  simp
  ring

def expSum (l r X : Quaternion ℝ) : Quaternion ℝ :=
  (l.re * r.re) • X + l.re • (X * purePart r) + r.re • (purePart l * X)
    + purePart l * X * purePart r

lemma expand_mul (l r X : Quaternion ℝ) : l * X * r = expSum l r X := by
  conv_lhs => rw [← add_purePart l, ← add_purePart r]
  simp only [add_mul, mul_add, coe_mul, mul_coe, smul_mul_assoc, smul_smul]
  unfold expSum
  module

lemma expand_neg (l r X : Quaternion ℝ) : (-l) * X * r = - expSum l r X := by
  have h : (-l) * X * r = -(l * X * r) := by simp only [neg_mul]
  rw [h, expand_mul]

lemma expand_neg' (l r X : Quaternion ℝ) : l * X * (-r) = - expSum l r X := by
  have h : l * X * (-r) = -(l * X * r) := by simp only [mul_neg]
  rw [h, expand_mul]

lemma expSum_L (l r X : Quaternion ℝ) :
    purePart l * expSum l r X =
      (l.re * r.re) • (purePart l * X) + l.re • (purePart l * X * purePart r)
        - (r.re * (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) • X
        - (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2) • (X * purePart r) := by
  have e1 : purePart l * ((l.re * r.re) • X)
      = (l.re * r.re) • (purePart l * X) := mul_smul_comm _ _ _
  have e2 : purePart l * (l.re • (X * purePart r))
      = l.re • (purePart l * X * purePart r) := by
    rw [mul_smul_comm, mul_assoc]
  have e3 : purePart l * (r.re • (purePart l * X))
      = -(r.re * (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) • X := by
    rw [mul_smul_comm, ← mul_assoc, purePart_mul_self, mk_mul, smul_smul]
    congr 1
    ring
  have e4 : purePart l * (purePart l * X * purePart r)
      = -(l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2) • (X * purePart r) := by
    rw [← mul_assoc (purePart l) (purePart l * X) (purePart r),
      ← mul_assoc (purePart l) (purePart l) X, purePart_mul_self, mk_mul,
      smul_mul_assoc]
  unfold expSum
  simp only [mul_add, e1, e2, e3, e4]
  module

lemma key1_of_expSum {l r X : Quaternion ℝ} (hE : expSum l r X = -X) :
    purePart l * X =
      (l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) • X
        + (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) • (X * purePart r) := by
  have hEL : purePart l * expSum l r X = -(purePart l * X) := by
    rw [hE, mul_neg]
  have hcomb : l.re • expSum l r X - purePart l * expSum l r X
      = -(l.re • X) + purePart l * X := by
    have h1 : l.re • expSum l r X = l.re • (-X) := by rw [hE]
    rw [h1, hEL]
    simp [smul_neg]
  have hexp : l.re • expSum l r X - purePart l * expSum l r X
      = (r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) • X
        + (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) • (X * purePart r) := by
    rw [expSum_L]
    unfold expSum
    simp only [smul_add, smul_smul]
    module
  rw [hexp] at hcomb
  have key : purePart l * X = l.re • X
      + (r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) • X
      + (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) • (X * purePart r) := by
    calc purePart l * X = (-(l.re • X) + purePart l * X) + l.re • X := by
            abel
      _ = ((r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) • X
            + (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) • (X * purePart r))
            + l.re • X := by rw [← hcomb]
      _ = l.re • X
            + (r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) • X
            + (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) • (X * purePart r) := by
          abel
  rw [add_smul]
  exact key

lemma norm_sq_eq (q : Quaternion ℝ) :
    ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

lemma inner_X_XR (X R : Quaternion ℝ) :
    inner ℝ X (X * R) = Quaternion.normSq X * R.re := by
  rw [Quaternion.inner_def, star_mul, ← mul_assoc]
  have h1 : (X * star R * star X).re = (star X * X * star R).re := by
    rw [re_cyc_aux X (star R) (star X), re_cyc_aux (star R) (star X) X]
  rw [h1, Quaternion.star_mul_self]
  simp

lemma key2_of_expSum {l r X : Quaternion ℝ} (hE : expSum l r X = -X)
    (hbt : l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) = 0)
    (ht0 : (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) ≠ 0) :
    purePart l * X * purePart r =
      (-((l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
        / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))) • X := by
  have hEL : purePart l * expSum l r X = -(purePart l * X) := by
    rw [hE, mul_neg]
  have hexp : -(l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2) • expSum l r X
        - l.re • (purePart l * expSum l r X)
      = -(r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) • (purePart l * X)
        - (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) • (purePart l * X * purePart r) := by
    rw [expSum_L]
    unfold expSum
    simp only [smul_add, smul_smul]
    module
  have hval : -(l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2) • expSum l r X
        - l.re • (purePart l * expSum l r X)
      = (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2) • X + l.re • (purePart l * X) := by
    have h1 : -(l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2) • expSum l r X
        = (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2) • X := by
      rw [hE, neg_smul, smul_neg, neg_neg]
    have h2 : l.re • (purePart l * expSum l r X)
        = -(l.re • (purePart l * X)) := by
      rw [hEL, smul_neg]
    rw [h1, h2]
    abel
  rw [hexp] at hval
  rw [neg_smul] at hval
  have htX : (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) • (purePart l * X * purePart r)
      = (-(l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) • X := by
    have hstep : (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) • (purePart l * X * purePart r)
        = -((r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) • (purePart l * X))
          - ((l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2) • X + l.re • (purePart l * X)) := by
      rw [eq_sub_iff_add_eq]
      have h2 : -((r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) • (purePart l * X))
          = ((l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2) • X + l.re • (purePart l * X))
            + (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) • (purePart l * X * purePart r) :=
        sub_eq_iff_eq_add.mp hval
      rw [h2]
      abel
    rw [hstep]
    have h3 : l.re • (purePart l * X)
        + (r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) • (purePart l * X) = 0 := by
      rw [← add_smul, hbt, zero_smul]
    have h4 : -((r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) • (purePart l * X))
          - ((l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2) • X + l.re • (purePart l * X))
        = (-(l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) • X := by
      have h5 : -((r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) • (purePart l * X))
            - ((l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2) • X + l.re • (purePart l * X))
          = -((l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2) • X)
            - (l.re • (purePart l * X)
              + (r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) • (purePart l * X)) := by
        abel
      rw [h5, h3, sub_zero, neg_smul]
    exact h4
  have hdiv : purePart l * X * purePart r
      = (-((l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
        / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))) • X := by
    have h := congrArg
      (fun Y => ((l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))⁻¹ : ℝ) • Y) htX
    rw [smul_smul, smul_smul, inv_mul_cancel₀ ht0, one_smul] at h
    convert h using 2
    ring
  exact hdiv

lemma expSum_of_fixed {l r X : Quaternion ℝ} (h : (-l) * X * r = X) :
    expSum l r X = -X := by
  rw [expand_neg] at h
  exact neg_eq_iff_eq_neg.mp h

lemma expSum_of_fixed' {l r X : Quaternion ℝ} (h : l * X * (-r) = X) :
    expSum l r X = -X := by
  rw [expand_neg'] at h
  exact neg_eq_iff_eq_neg.mp h

lemma mul_mk (c : ℝ) (x : Quaternion ℝ) :
    x * (⟨c, 0, 0, 0⟩ : Quaternion ℝ) = c • x :=
  mul_coe c x

lemma expSum_R (l r X : Quaternion ℝ) :
    expSum l r (X * purePart r) =
      (l.re * r.re) • (X * purePart r)
        - (l.re * (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)) • X
        + r.re • (purePart l * X * purePart r)
        - (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2) • (purePart l * X) := by
  have e1 : (X * purePart r) * purePart r
      = -(r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2) • X := by
    rw [mul_assoc X (purePart r) (purePart r), purePart_mul_self, mul_mk]
  have e2 : purePart l * (X * purePart r) = purePart l * X * purePart r :=
    (mul_assoc _ _ _).symm
  have e3 : (purePart l * X * purePart r) * purePart r
      = -(r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2) • (purePart l * X) := by
    rw [mul_assoc (purePart l * X) (purePart r) (purePart r), purePart_mul_self, mul_mk]
  unfold expSum
  simp only [e1, e2, e3, smul_smul]
  module

lemma fixed_XR {l r X : Quaternion ℝ} (h : (-l) * X * r = X) :
    (-l) * (X * purePart r) * r = X * purePart r := by
  calc (-l) * (X * purePart r) * r
      = (((-l) * X) * purePart r) * r := by rw [← mul_assoc]
    _ = ((-l) * X) * (purePart r * r) := mul_assoc _ _ _
    _ = ((-l) * X) * (r * purePart r) := by rw [purePart_comm]
    _ = ((-l) * X * r) * purePart r := by rw [← mul_assoc]
    _ = X * purePart r := by rw [h]

lemma expSum_XR_of_fixed {l r X : Quaternion ℝ} (h : (-l) * X * r = X) :
    expSum l r (X * purePart r) = -(X * purePart r) := by
  have hXR := fixed_XR h
  rw [expand_neg] at hXR
  exact neg_eq_iff_eq_neg.mp hXR

lemma fixed_eq_zero_of_ne {l r X : Quaternion ℝ}
    (hE : expSum l r X = -X)
    (hAB : (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))
        * (r.re ^ 2 + (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)) = 1)
    (hne : l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) ≠ 0) :
    X = 0 := by
  have hfix : (-l) * X * r = X := by rw [expand_neg, hE, neg_neg]
  have hE1 : expSum l r X + X = 0 := by rw [hE]; simp
  have hE2 : purePart l * (expSum l r X + X) = 0 := by rw [hE1, mul_zero]
  have hE3 : expSum l r (X * purePart r) + X * purePart r = 0 := by
    rw [expSum_XR_of_fixed hfix]
    simp
  have hcomb : (l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))
        • (expSum l r X + X)
        - purePart l * (expSum l r X + X)
        - (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))
          • (expSum l r (X * purePart r) + X * purePart r) = 0 := by
    simp [hE1, hE3]
  have hexp : (l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))
        • (expSum l r X + X)
        - purePart l * (expSum l r X + X)
        - (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))
          • (expSum l r (X * purePart r) + X * purePart r)
        = (2 * (l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))) • X := by
    have eA : (l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))
          • (expSum l r X + X)
        = ((l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))
            * (l.re * r.re + 1)) • X
          + ((l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) * l.re)
            • (X * purePart r)
          + ((l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) * r.re)
            • (purePart l * X)
          + (l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))
            • (purePart l * X * purePart r) := by
      unfold expSum
      simp only [smul_add, smul_smul]
      module
    have eB : purePart l * (expSum l r X + X)
        = (-(r.re * (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) • X
          + (-(l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) • (X * purePart r)
          + ((l.re * r.re) + 1) • (purePart l * X)
          + l.re • (purePart l * X * purePart r) := by
      rw [mul_add, expSum_L]
      module
    have eC : (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))
          • (expSum l r (X * purePart r) + X * purePart r)
        = (-((l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))
            * (l.re * (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)))) • X
          + ((l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) * (l.re * r.re + 1))
            • (X * purePart r)
          + (-((l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))
            * (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))) • (purePart l * X)
          + ((l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) * r.re)
            • (purePart l * X * purePart r) := by
      rw [smul_add, expSum_R]
      simp only [smul_add, smul_sub, smul_smul]
      module
    have hcoll : (((l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))
            * (l.re * r.re + 1)) • X
          + ((l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) * l.re)
            • (X * purePart r)
          + ((l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) * r.re)
            • (purePart l * X)
          + (l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))
            • (purePart l * X * purePart r))
          - ((-(r.re * (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) • X
          + (-(l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) • (X * purePart r)
          + ((l.re * r.re) + 1) • (purePart l * X)
          + l.re • (purePart l * X * purePart r))
          - ((-((l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))
            * (l.re * (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)))) • X
          + ((l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) * (l.re * r.re + 1))
            • (X * purePart r)
          + (-((l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))
            * (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))) • (purePart l * X)
          + ((l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) * r.re)
            • (purePart l * X * purePart r))
        = (((l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))
            * (l.re * r.re + 1))
          + r.re * (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
          + (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))
            * (l.re * (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))) • X
          + (((l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) * l.re)
            + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
            - (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) * (l.re * r.re + 1))
            • (X * purePart r)
          + (((l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) * r.re)
            - ((l.re * r.re) + 1)
            + (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))
              * (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)) • (purePart l * X)
          + ((l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) - l.re
            - (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) * r.re)
            • (purePart l * X * purePart r) := by
      module
    have hXc : ((l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))
            * (l.re * r.re + 1))
          + r.re * (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
          + (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))
            * (l.re * (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))
        = 2 * (l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) := by
      linear_combination l.re * hAB
    have hRc : ((l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) * l.re)
            + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
            - (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) * (l.re * r.re + 1)
        = 0 := by
      ring
    have hLc : ((l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) * r.re)
            - ((l.re * r.re) + 1)
            + (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))
              * (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)
        = 0 := by
      linear_combination hAB
    have hWc : (l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) - l.re
            - (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) * r.re
        = 0 := by
      ring
    rw [eA, eB, eC, hcoll, hXc, hRc, hLc, hWc]
    simp only [zero_smul, add_zero]
  rw [hexp] at hcomb
  rcases smul_eq_zero.mp hcomb with h2 | h2
  · exact absurd (by linarith [h2] :
      (l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) = 0) hne
  · exact h2

lemma mem_iff_zero_of_norm_ne {l r X : Quaternion ℝ}
    (h : ‖l‖ * ‖r‖ ≠ 1) :
    (Audit.A5820.invLR l r X = X ↔ X = 0) := by
  constructor
  · intro hfix
    by_contra hX0
    have hXn : ‖X‖ ≠ 0 := norm_ne_zero_iff.mpr hX0
    have h1 : ‖Audit.A5820.invLR l r X‖ = ‖X‖ := by rw [hfix]
    rw [invLR_apply, norm_mul, norm_mul, norm_neg] at h1
    have h2 : (‖l‖ * ‖r‖ - 1) * ‖X‖ = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h (by linarith [h3])
    · exact hXn h3
  · intro hX
    rw [hX]
    simp


noncomputable def pureUnitVec (q : Quaternion ℝ) : Fin 3 → ℝ :=
  fun i => ![q.imI, q.imJ, q.imK] i /
    Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2)

lemma onS2_pureUnitVec {q : Quaternion ℝ}
    (hq : 0 < q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) :
    onS2A (pureUnitVec q) := by
  have e0 : pureUnitVec q 0
      = q.imI / Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) := rfl
  have e1 : pureUnitVec q 1
      = q.imJ / Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) := rfl
  have e2 : pureUnitVec q 2
      = q.imK / Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) := rfl
  unfold onS2A
  rw [e0, e1, e2, div_pow, div_pow, div_pow, ← add_div, ← add_div,
    Real.sq_sqrt (by positivity)]
  exact div_self (ne_of_gt hq)

lemma toQ_pureQ_pureUnitVec (q : Quaternion ℝ) :
    toQ (pureQA (pureUnitVec q)) =
      (Real.sqrt (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2))⁻¹ • purePart q := by
  apply Quaternion.ext <;>
    simp [pureQA, toQ, purePart, pureUnitVec, div_eq_mul_inv] <;> ring

lemma toQ_alpha_pureUnitVec (l r X : Quaternion ℝ) :
    toQ (alphaA (pureUnitVec l) (pureUnitVec r) (ofQ X))
      = -(((Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))⁻¹
          * (Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))⁻¹))
        • (purePart l * X * purePart r) := by
  rw [toQ_alpha, toQ_ofQ, toQ_pureQ_pureUnitVec, toQ_pureQ_pureUnitVec,
    neg_mul, neg_mul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
    mul_comm (Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))⁻¹
      (Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))⁻¹, neg_smul]

lemma toQ_alpha_neg_pureUnitVec (l r X : Quaternion ℝ) :
    toQ (alphaA (-pureUnitVec l) (-pureUnitVec r) (ofQ X))
      = -(((Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))⁻¹
          * (Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))⁻¹))
        • (purePart l * X * purePart r) := by
  rw [toQ_alpha, toQ_ofQ, toQ_pureQ_neg, toQ_pureQ_neg, neg_neg,
    toQ_pureQ_pureUnitVec, toQ_pureQ_pureUnitVec,
    mul_neg, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
    mul_comm (Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))⁻¹
      (Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))⁻¹, neg_smul]

lemma sqrt_mul_eq {l r : Quaternion ℝ}
    (hqq : (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)
        = (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
          / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) ^ 2) :
    Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
        * Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)
      = (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
        / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) := by
  rw [← Real.sqrt_mul (by positivity :
    (0:ℝ) ≤ l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2), hqq]
  rw [show (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
        * ((l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
          / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) ^ 2)
      = (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2) ^ 2
        / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) ^ 2 by ring,
    Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (by positivity :
      (0:ℝ) ≤ l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2),
    Real.sqrt_sq (by positivity :
      (0:ℝ) ≤ l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))]

lemma alpha_of_pure {l r X : Quaternion ℝ}
    (hp : 0 < l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
    (hq : 0 < r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)
    (hsqrt : Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
        * Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)
      = (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
        / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))
    (h : purePart l * X * purePart r
        = (-((l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
          / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))) • X) :
    alphaA (pureUnitVec l) (pureUnitVec r) (ofQ X) = ofQ X := by
  have htpos : 0 < l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2) :=
    add_pos_of_nonneg_of_pos (sq_nonneg l.re) hp
  have hpt : (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
        / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) ≠ 0 :=
    div_ne_zero (ne_of_gt hp) (ne_of_gt htpos)
  have hscalar : (-((Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))⁻¹
          * (Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))⁻¹))
        * (-((l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
          / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))) = 1 := by
    rw [mul_neg, neg_mul, neg_neg, ← mul_inv, hsqrt, inv_mul_cancel₀ hpt]
  apply toQ_injective
  rw [toQ_alpha_pureUnitVec, h, toQ_ofQ, smul_smul, hscalar, one_smul]

lemma alpha_neg_of_pure {l r X : Quaternion ℝ}
    (hp : 0 < l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
    (hq : 0 < r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)
    (hsqrt : Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
        * Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)
      = (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
        / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))
    (h : purePart l * X * purePart r
        = (-((l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
          / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))) • X) :
    alphaA (-pureUnitVec l) (-pureUnitVec r) (ofQ X) = ofQ X := by
  have htpos : 0 < l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2) :=
    add_pos_of_nonneg_of_pos (sq_nonneg l.re) hp
  have hpt : (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
        / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) ≠ 0 :=
    div_ne_zero (ne_of_gt hp) (ne_of_gt htpos)
  have hscalar : (-((Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))⁻¹
          * (Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))⁻¹))
        * (-((l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
          / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))) = 1 := by
    rw [mul_neg, neg_mul, neg_neg, ← mul_inv, hsqrt, inv_mul_cancel₀ hpt]
  apply toQ_injective
  rw [toQ_alpha_neg_pureUnitVec, h, toQ_ofQ, smul_smul, hscalar, one_smul]

lemma pure_of_alpha {l r X : Quaternion ℝ}
    (hp : 0 < l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
    (hq : 0 < r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)
    (hsqrt : Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
        * Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)
      = (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
        / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))
    (h : alphaA (pureUnitVec l) (pureUnitVec r) (ofQ X) = ofQ X) :
    purePart l * X * purePart r
      = (-((l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
        / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))) • X := by
  have hc : (Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))⁻¹
        * (Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))⁻¹ ≠ 0 :=
    mul_ne_zero (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hp)))
      (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hq)))
  have hc_inv : ((Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))⁻¹
        * (Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))⁻¹)⁻¹
      = (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
        / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) := by
    rw [← mul_inv, inv_inv]
    exact hsqrt
  have h2 := congrArg toQ h
  rw [toQ_alpha_pureUnitVec, toQ_ofQ, neg_smul] at h2
  have hY : ((Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))⁻¹
        * (Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))⁻¹)
        • (purePart l * X * purePart r) = -X :=
    neg_eq_iff_eq_neg.mp h2
  have h3 : (((Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))⁻¹
        * (Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))⁻¹)⁻¹)
        • (((Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))⁻¹
        * (Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))⁻¹)
        • (purePart l * X * purePart r))
      = (((Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))⁻¹
        * (Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))⁻¹)⁻¹) • (-X) :=
    congrArg ((((Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))⁻¹
        * (Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))⁻¹)⁻¹) • ·) hY
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_neg, hc_inv, ← neg_smul] at h3
  exact h3

lemma pure_of_alpha_neg {l r X : Quaternion ℝ}
    (hp : 0 < l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
    (hq : 0 < r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)
    (hsqrt : Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
        * Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)
      = (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
        / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))
    (h : alphaA (-pureUnitVec l) (-pureUnitVec r) (ofQ X) = ofQ X) :
    purePart l * X * purePart r
      = (-((l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
        / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))) • X := by
  have hc : (Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))⁻¹
        * (Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))⁻¹ ≠ 0 :=
    mul_ne_zero (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hp)))
      (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hq)))
  have hc_inv : ((Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))⁻¹
        * (Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))⁻¹)⁻¹
      = (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
        / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) := by
    rw [← mul_inv, inv_inv]
    exact hsqrt
  have h2 := congrArg toQ h
  rw [toQ_alpha_neg_pureUnitVec, toQ_ofQ, neg_smul] at h2
  have hY : ((Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))⁻¹
        * (Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))⁻¹)
        • (purePart l * X * purePart r) = -X :=
    neg_eq_iff_eq_neg.mp h2
  have h3 : (((Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))⁻¹
        * (Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))⁻¹)⁻¹)
        • (((Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))⁻¹
        * (Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))⁻¹)
        • (purePart l * X * purePart r))
      = (((Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))⁻¹
        * (Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))⁻¹)⁻¹) • (-X) :=
    congrArg ((((Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))⁻¹
        * (Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))⁻¹)⁻¹) • ·) hY
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_neg, hc_inv, ← neg_smul] at h3
  exact h3

lemma expSum_eq_neg_of_key_pure {l r X : Quaternion ℝ}
    (hbt : l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) = 0)
    (ht0 : (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) ≠ 0)
    (hkey : purePart l * X
        = (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) • (X * purePart r))
    (hpure : purePart l * X * purePart r
        = (-((l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
          / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))) • X) :
    expSum l r X = -X := by
  have hre : expSum l r X + X
      = ((l.re * r.re + 1)
          - (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
            / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) • X
        + (l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))
          • (X * purePart r) := by
    unfold expSum
    rw [hpure, hkey]
    module
  have hcoeff : (l.re * r.re + 1)
        - (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
          / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) = 0 := by
    rw [sub_eq_zero, eq_div_iff ht0]
    linear_combination l.re * hbt
  have hsum : expSum l r X + X = 0 := by
    rw [hre, hbt, zero_smul, add_zero, hcoeff, zero_smul]
  exact eq_neg_of_add_eq_zero_left hsum

lemma rev_pointwise (h1 : claim1A)
    (l r : Quaternion ℝ) (X : Quaternion ℝ) :
    X ∈ Audit.A5820.planeOf (-l) (-r) ↔ X ∈ Audit.A5820.planeOf l r := by
  rw [mem_planeOf, mem_planeOf]
  by_cases hprod : ‖l‖ * ‖r‖ = 1
  ·
    have htB : (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))
        * (r.re ^ 2 + (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)) = 1 := by
      have h1' : ‖l‖ ^ 2 * ‖r‖ ^ 2 = 1 := by
        rw [← mul_pow, hprod]
        norm_num
      rw [norm_sq_eq, norm_sq_eq] at h1'
      linear_combination h1'
    have ht0 : (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) ≠ 0 := by
      intro ht
      rw [ht, zero_mul] at htB
      exact one_ne_zero htB.symm
    have hB0 : (r.re ^ 2 + (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)) ≠ 0 := by
      intro hB
      rw [hB, mul_zero] at htB
      exact one_ne_zero htB.symm
    by_cases hbt : l.re + r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) = 0
    · by_cases hp : (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2) = 0
      ·
        have hiI2 : l.imI ^ 2 = 0 := by
          have hle : l.imI ^ 2 ≤ 0 := by
            linarith [hp, sq_nonneg l.imJ, sq_nonneg l.imK]
          exact le_antisymm hle (sq_nonneg _)
        have hiJ2 : l.imJ ^ 2 = 0 := by
          have hle : l.imJ ^ 2 ≤ 0 := by
            linarith [hp, sq_nonneg l.imI, sq_nonneg l.imK]
          exact le_antisymm hle (sq_nonneg _)
        have hiK2 : l.imK ^ 2 = 0 := by
          have hle : l.imK ^ 2 ≤ 0 := by
            linarith [hp, sq_nonneg l.imI, sq_nonneg l.imJ]
          exact le_antisymm hle (sq_nonneg _)
        have hiI : l.imI = 0 := sq_eq_zero_iff.mp hiI2
        have hiJ : l.imJ = 0 := sq_eq_zero_iff.mp hiJ2
        have hiK : l.imK = 0 := sq_eq_zero_iff.mp hiK2
        have hL0 : purePart l = 0 := by
          apply Quaternion.ext <;> simp [purePart, hiI, hiJ, hiK]
        have hl : l = (↑l.re : Quaternion ℝ) := by
          have h := add_purePart l
          rw [hL0, add_zero] at h
          exact h.symm
        rw [hl]
        have e1 : Audit.A5820.invLR (-(↑l.re : Quaternion ℝ)) (-r) X
            = -((l.re) • (X * r)) := by
          rw [invLR_apply]
          simp only [neg_neg]
          rw [mul_neg, coe_mul, smul_mul_assoc]
        have e2 : Audit.A5820.invLR (↑l.re : Quaternion ℝ) r X
            = -((l.re) • (X * r)) := by
          rw [invLR_apply, neg_mul, coe_mul, neg_mul, smul_mul_assoc]
        rw [e1, e2]
      ·
        have hp0 : 0 < (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2) :=
          lt_of_le_of_ne (by positivity) (Ne.symm hp)
        have htpos : 0 < l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2) :=
          add_pos_of_nonneg_of_pos (sq_nonneg l.re) hp0
        have hqq : (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)
            = (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
              / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) ^ 2 := by
          have hbt' : r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))
              = -l.re := by
            linarith [hbt]
          have hbt2 : (r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) ^ 2
              = l.re ^ 2 := by
            rw [hbt']
            ring
          have hqq2 : (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)
                * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) ^ 2
              = (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2) := by
            have e : (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)
                  * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) ^ 2
                = (r.re ^ 2 + (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))
                    * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) ^ 2
                  - (r.re * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))) ^ 2 := by
              ring
            have e2 : (r.re ^ 2 + (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2))
                  * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) ^ 2
                = ((l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2))
                    * (r.re ^ 2 + (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)))
                  * (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) := by
              ring
            rw [e, e2, htB, hbt2]
            ring
          rw [eq_div_iff (pow_ne_zero 2 (ne_of_gt htpos))]
          exact hqq2
        have hq0 : 0 < (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2) := by
          rw [hqq]
          exact div_pos hp0 (pow_pos htpos 2)
        have hsqrt : Real.sqrt (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
            * Real.sqrt (r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2)
          = (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
            / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) :=
          sqrt_mul_eq hqq
        have hu : onS2A (pureUnitVec l) := onS2_pureUnitVec hp0
        have hv : onS2A (pureUnitVec r) := onS2_pureUnitVec hq0
        constructor
        · intro hflip
          have hE : expSum l r X = -X := by
            rw [invLR_apply] at hflip
            simp only [neg_neg] at hflip
            exact expSum_of_fixed' hflip
          have hkey : purePart l * X
              = (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) • (X * purePart r) := by
            have h := key1_of_expSum hE
            rw [hbt] at h
            simpa using h
          have hpure : purePart l * X * purePart r
              = (-((l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
                / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))) • X :=
            key2_of_expSum hE hbt ht0
          have hα : alphaA (pureUnitVec l) (pureUnitVec r) (ofQ X) = ofQ X :=
            alpha_of_pure hp0 hq0 hsqrt hpure
          have hα' : alphaA (-pureUnitVec l) (-pureUnitVec r) (ofQ X) = ofQ X :=
            (h1 (pureUnitVec l) (pureUnitVec r) hu hv (ofQ X)).mpr hα
          have hpure' : purePart l * X * purePart r
              = (-((l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
                / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))) • X :=
            pure_of_alpha_neg hp0 hq0 hsqrt hα'
          have hE2 : expSum l r X = -X :=
            expSum_eq_neg_of_key_pure hbt ht0 hkey hpure'
          rw [invLR_apply, expand_neg, hE2, neg_neg]
        · intro horig
          have hE : expSum l r X = -X := by
            rw [invLR_apply] at horig
            exact expSum_of_fixed horig
          have hkey : purePart l * X
              = (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)) • (X * purePart r) := by
            have h := key1_of_expSum hE
            rw [hbt] at h
            simpa using h
          have hpure : purePart l * X * purePart r
              = (-((l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
                / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))) • X :=
            key2_of_expSum hE hbt ht0
          have hαneg : alphaA (-pureUnitVec l) (-pureUnitVec r) (ofQ X) = ofQ X :=
            alpha_neg_of_pure hp0 hq0 hsqrt hpure
          have hα : alphaA (pureUnitVec l) (pureUnitVec r) (ofQ X) = ofQ X :=
            (h1 (pureUnitVec l) (pureUnitVec r) hu hv (ofQ X)).mp hαneg
          have hpure' : purePart l * X * purePart r
              = (-((l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)
                / (l.re ^ 2 + (l.imI ^ 2 + l.imJ ^ 2 + l.imK ^ 2)))) • X :=
            pure_of_alpha hp0 hq0 hsqrt hα
          have hE2 : expSum l r X = -X :=
            expSum_eq_neg_of_key_pure hbt ht0 hkey hpure'
          rw [invLR_apply]
          simp only [neg_neg]
          rw [expand_neg', hE2, neg_neg]
    ·
      constructor
      · intro hflip
        have hE : expSum l r X = -X := by
          rw [invLR_apply] at hflip
          simp only [neg_neg] at hflip
          exact expSum_of_fixed' hflip
        have hX0 : X = 0 := fixed_eq_zero_of_ne hE htB hbt
        rw [hX0]
        simp
      · intro horig
        have hE : expSum l r X = -X := by
          rw [invLR_apply] at horig
          exact expSum_of_fixed horig
        have hX0 : X = 0 := fixed_eq_zero_of_ne hE htB hbt
        rw [hX0]
        simp
  ·
    rw [mem_iff_zero_of_norm_ne (l := -l) (r := -r) (by simpa using hprod),
      mem_iff_zero_of_norm_ne (l := l) (r := r) hprod]

theorem solution : Audit.A5820.claim_3 ↔ Audit.A5820s3.claim_1 := by
  constructor
  · intro h3
    show claim1A
    intro l r hl hr x
    exact fwd_pointwise h3 l r x
  · intro h1
    have h1A : claim1A := h1
    intro l r
    ext X
    exact rev_pointwise h1A l r X

end Sub.S8427
