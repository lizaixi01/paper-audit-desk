import Mathlib
import Audit.A10265
import Audit.A10265s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s8

open Audit.A10265 Audit.A10265s8
open scoped Matrix Matrix.Norms.Elementwise

theorem dot_swap {h : ℕ} (x y : Fin h → ℝ) : hiddenDot x y = hiddenDot y x := by
  simp [hiddenDot, mul_comm]

theorem component {n m h : ℕ} (i : Fin n) (v : Fin h → ℝ)
    (w : Fin m → Fin h → ℝ) (c : ℝ) (j : Fin h) :
    (∑ k, w k j * ((if k.val = i.val then c else 0) - hiddenDot v (w k))) =
    (c - hiddenDot v (bAt w i)) * bAt w i j -
      ∑ k, if i.val ≠ k.val then w k j * hiddenDot v (w k) else 0 := by
  have aux : (∑ k, if k.val = i.val then (c - hiddenDot v (w k)) * w k j else 0) =
      (c - hiddenDot v (bAt w i)) * bAt w i j := by
    by_cases hi : i.val < m
    · let k : Fin m := ⟨i.val,hi⟩
      have test : ∀ l : Fin m, (l.val = i.val) = (l = k) := fun l => propext (show l.val = k.val ↔ l = k from ⟨Fin.ext, fun e => congrArg Fin.val e⟩)
      simp only [test,bAt,dif_pos hi,Finset.sum_ite_eq',Finset.mem_univ, if_true,k]
    · have hm : ∀ l : Fin m, l.val ≠ i.val := fun l e => hi (e ▸ l.isLt)
      simp [bAt,hi,hm]
  rw [← aux,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases e : k.val = i.val
  · rw [if_pos e,if_pos e,if_neg (not_not.mpr e.symm)]
    ring
  · rw [if_neg e,if_neg e,if_pos (Ne.symm e)]
    ring

theorem fieldA {n m h : ℕ} (a : Fin n → Fin h → ℝ) (b : Fin m → Fin h → ℝ)
    (s : Fin n → ℝ) (i : Fin n) (j : Fin h) :
    leftF (rectangular m s) (Matrix.of a)ᵀ (Matrix.of b) j i = aField n h m s a b i j := by
  rw [← show (s i - hiddenDot (a i) (bAt b i)) * bAt b i j -
      (∑ k, if i.val ≠ k.val then b k j * hiddenDot (a i) (b k) else 0) =
      aField n h m s a b i j from rfl, ← component]
  simp only [leftF,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Matrix.sub_apply,rectangular]
  simp [hiddenDot,mul_comm]

theorem fieldB {n m h : ℕ} (a : Fin n → Fin h → ℝ) (b : Fin m → Fin h → ℝ)
    (s : Fin n → ℝ) (i : Fin m) (j : Fin h) :
    rightF (rectangular m s) (Matrix.of a)ᵀ (Matrix.of b) i j = bField n h m s a b i j := by
  change _ = (sAt s i - hiddenDot (aAt a i) (b i)) * (aAt a i j) -
    ∑ k, if i.val ≠ k.val then a k j * hiddenDot (b i) (a k) else 0
  rw [dot_swap (aAt a i), show aAt a i = bAt a i from rfl,← component]
  simp only [rightF,Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Matrix.sub_apply,rectangular,hiddenDot]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm _ (a k j)]
  by_cases he : i.val = k.val
  · have hi : i.val < n := by rw [he];exact k.isLt
    rw [if_pos he, if_pos he.symm, sAt, dif_pos hi, show (⟨i.val,hi⟩ : Fin n) = k from Fin.ext he]
  · rw [if_neg he,if_neg (Ne.symm he)]

theorem energy {n m h : ℕ} (a : Fin n → Fin h → ℝ) (b : Fin m → Fin h → ℝ)
    (s : Fin n → ℝ) (hzero : ∀ i : Fin n, m ≤ i.val → s i = 0) (lam : ℝ) :
    modeEnergy n h m lam s a b =
    errSq (rectangular m s) (Matrix.of b * (Matrix.of a)ᵀ) / (2 * tauOf lam) := by
  unfold modeEnergy errSq ips
  rw [← mul_add, one_div, inv_mul_eq_div, ← Finset.sum_add_distrib]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have diag : (s i - hiddenDot (a i) (bAt b i))^2 =
      ∑ k, if k.val = i.val then (s i - hiddenDot (a i) (b k))^2 else 0 := by
    by_cases hi : i.val < m
    · let k : Fin m := ⟨i.val,hi⟩
      have test : ∀ l : Fin m, (l.val = i.val) = (l = k) := fun l => propext (show l.val = k.val ↔ l = k from ⟨Fin.ext, fun e => congrArg Fin.val e⟩)
      simp only [test,bAt,dif_pos hi,Finset.sum_ite_eq',Finset.mem_univ, if_true,k]
    · have hm : ∀ l : Fin m, l.val ≠ i.val := fun l e => hi (e ▸ l.isLt)
      simp [bAt,hi,hm,hzero i (le_of_not_gt hi),hiddenDot]
  rw [diag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.sub_apply,rectangular,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply]
  have prod : (∑ l, b k l * a i l) = hiddenDot (a i) (b k) := by simp [hiddenDot,mul_comm]
  rw [prod]
  by_cases e : k.val = i.val
  · rw [if_pos e,if_neg (not_not.mpr e.symm),if_pos e];ring
  · rw [if_neg e,if_pos (Ne.symm e),if_neg e];ring

theorem perturb {m h : ℕ} (w : Fin m → Fin h → ℝ) (i : Fin m) (j : Fin h) (t : ℝ) :
    Matrix.of (perturbMode w i j t) = Matrix.of w + t • Matrix.single i j (1:ℝ) := by
  ext k l
  by_cases e : k = i
  · subst k
    by_cases hl : l = j
    · subst l;simp [perturbMode,Matrix.single_apply]
    · simp [perturbMode,Function.update_apply,Matrix.single_apply,hl,Ne.symm hl]
  · simp [perturbMode,Function.update_apply,Matrix.single_apply,e,Ne.symm e]

theorem perturb_trans {m h : ℕ} (w : Fin m → Fin h → ℝ) (i : Fin m) (j : Fin h) (t : ℝ) :
    (Matrix.of (perturbMode w i j t))ᵀ = (Matrix.of w)ᵀ + t • Matrix.single j i (1:ℝ) := by
  rw [perturb,Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_single]

theorem single_dot {n m : ℕ} (G : Design n m) (i : Fin n) (j : Fin m) :
    ips G (Matrix.single i j 1) = G i j := by
  simp [ips, Matrix.single_apply, ite_and]

theorem to_directions {n m : ℕ} (f : Design n m → ℝ) (A G : Design n m) (c : ℝ)
    (hf : Differentiable ℝ f)
    (hp : ∀ i j, deriv (fun t : ℝ => f (A + t • Matrix.single i j (1:ℝ))) 0 = c * G i j)
    (D : Design n m) :
    HasDerivAt (fun t : ℝ => f (A + t • D)) (c * ips G D) 0 := by
  have step (E : Design n m) :
      HasDerivAt (fun t : ℝ => f (A + t • E)) (fderiv ℝ f A E) 0 := by
    have w := ((hasDerivAt_id' (0 : ℝ)).smul_const E).const_add A
    have v : HasFDerivAt f (fderiv ℝ f A) (A + (0 : ℝ) • E) := by
      simpa using (hf A).hasFDerivAt
    rw [one_smul] at w
    exact v.comp_hasDerivAt 0 w
  have hs (i : Fin n) (j : Fin m) : fderiv ℝ f A (Matrix.single i j 1) = c * G i j := by
    simpa only [(step (Matrix.single i j 1)).deriv] using hp i j
  have lin : fderiv ℝ f A D = c * ips G D := by
    calc
      _ = fderiv ℝ f A (∑ i, ∑ j, Matrix.single i j (D i j)) :=
        congrArg _ (Matrix.matrix_eq_sum_single D)
      _ = _ := by
        simp only [map_sum, ips, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have e : Matrix.single i j (D i j) = D i j • Matrix.single i j (1 : ℝ) := by
          simp [Matrix.smul_single]
        rw [e, map_smul, hs, smul_eq_mul]
        ring
  rw [← lin]
  exact step D


theorem unit_entries {n m h : ℕ} (a : Fin n → Fin h → ℝ) (b : Fin m → Fin h → ℝ)
    (s : Fin n → ℝ) (hzero : ∀ i : Fin n, m ≤ i.val → s i = 0) (lam : ℝ) :
    ((∀ i j, gradA n h m lam s a b i j = - (1/tauOf lam) * aField n h m s a b i j) ∧
     (∀ i j, gradB n h m lam s a b i j = - (1/tauOf lam) * bField n h m s a b i j)) ↔
    ((∀ i j, deriv (fun t : ℝ => errSq (rectangular m s)
         (Matrix.of b * ((Matrix.of a)ᵀ + t • Matrix.single j i (1:ℝ))) / (2*tauOf lam)) 0 =
         - (1 / tauOf lam) * leftF (rectangular m s) (Matrix.of a)ᵀ (Matrix.of b) j i) ∧
     (∀ i j, deriv (fun t : ℝ => errSq (rectangular m s)
         ((Matrix.of b + t • Matrix.single i j (1:ℝ)) * (Matrix.of a)ᵀ) / (2*tauOf lam)) 0 =
         - (1 / tauOf lam) * rightF (rectangular m s) (Matrix.of a)ᵀ (Matrix.of b) i j)) := by
  simp only [gradA,gradB,energy _ _ s hzero,perturb_trans,fieldA,fieldB]
  simp only [perturb]

theorem zero_direction (g : Audit.A10265s8.claim_1) {n m h : ℕ}
    (A : Design h n) (B : Design m h) (D : Design h n) (F : Design m h)
    (τ : ℝ) (ht : 0 < τ) :
    HasDerivAt (fun t : ℝ => errSq 0 (B*(A+t • D))/(2*τ)) (-ips (leftF 0 A B) D/τ) 0 ∧
    HasDerivAt (fun t : ℝ => errSq 0 ((B+t • F)*A)/(2*τ)) (-ips (rightF 0 A B) F/τ) 0 := by
  by_cases pos : 0 < n ∧ 0 < h ∧ 0 < m
  · obtain ⟨hn,hh,hm⟩ := pos
    have step := (unit_entries (n:=n) (m:=m) (h:=h) (a:=fun i j => A j i) (b:=fun i j => B i j)
      0 (fun _ _ => rfl) (1/τ)).mp (g n h m hn hh hm _ (one_div_pos.mpr ht) 0
        (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => rfl) _ _)
    have hτ : tauOf (1/τ) = τ := by simp [tauOf]
    have zero : rectangular m (0 : Fin n → ℝ) = 0 := by ext;simp [rectangular]
    have ua : (Matrix.of (fun (i : Fin n) (j : Fin h) => A j i))ᵀ = A := rfl
    have ub : Matrix.of (fun (i : Fin m) (j : Fin h) => B i j) = B := rfl
    simp only [zero,hτ,ua,ub] at step
    have diffA : Differentiable ℝ (fun X : Design h n => errSq 0 (B*X)/(2*τ)) := by
      simp only [errSq,ips,Matrix.sub_apply,Matrix.mul_apply]
      fun_prop
    have diffB : Differentiable ℝ (fun X : Design m h => errSq 0 (X*A)/(2*τ)) := by
      simp only [errSq,ips,Matrix.sub_apply,Matrix.mul_apply]
      fun_prop
    constructor
    · convert to_directions _ A (leftF 0 A B) (-(1/τ)) diffA (fun j i => step.1 i j) D using 1
      ring
    · convert to_directions _ B (rightF 0 A B) (-(1/τ)) diffB step.2 F using 1
      ring
  · have dim : n = 0 ∨ h = 0 ∨ m = 0 := by omega
    rcases dim with e|e|e <;> subst_vars <;>
      simp [ips,errSq,leftF,rightF,Matrix.mul_apply,hasDerivAt_const]

theorem add_target {m n : ℕ} (Z X Y : Design m n) (τ d : ℝ)
    (h : HasDerivAt (fun t : ℝ => errSq 0 (X + t • Y) / (2*τ)) d 0) :
    HasDerivAt (fun t : ℝ => errSq Z (X + t • Y) / (2*τ)) (d - ips Z Y / τ) 0 := by
  have expand (t : ℝ) :
      errSq Z (X + t • Y) =
        errSq 0 (X + t • Y) + (errSq Z X - errSq 0 X) - (2*t) * ips Z Y := by
    simp only [errSq,ips,Matrix.sub_apply,Matrix.zero_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h' := (h.add_const ((errSq Z X - errSq 0 X)/(2*τ))).sub
    ((hasDerivAt_id' (0:ℝ)).mul_const (ips Z Y / τ))
  simp only [one_mul] at h'
  convert h' using 1
  ext t
  dsimp
  rw [expand]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem adjoint_left {m n h : ℕ} (Z : Design m n) (A : Design h n)
    (B : Design m h) (D : Design h n) :
    ips (leftF Z A B) D = ips (leftF 0 A B) D + ips Z (B*D) := by
  have adj : ips Z (B*D) = ips (Bᵀ*Z) D := by
    simp only [ips, Matrix.mul_apply, Matrix.transpose_apply,Finset.mul_sum,Finset.sum_mul]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [adj]
  have t : leftF Z A B = leftF 0 A B + Bᵀ*Z := by
    unfold leftF
    rw [← Matrix.mul_add]
    congr 1
    abel
  rw [t]
  simp [ips,add_mul,Finset.sum_add_distrib]

theorem adjoint_right {m n h : ℕ} (Z : Design m n) (A : Design h n)
    (B : Design m h) (F : Design m h) :
    ips (rightF Z A B) F = ips (rightF 0 A B) F + ips Z (F*A) := by
  have adj : ips Z (F*A) = ips (Z*Aᵀ) F := by
    simp only [ips, Matrix.mul_apply, Matrix.transpose_apply,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [adj]
  have t : rightF Z A B = rightF 0 A B + Z*Aᵀ := by
    unfold rightF
    rw [← Matrix.add_mul]
    congr 1
    abel
  rw [t]
  simp [ips,add_mul,Finset.sum_add_distrib]

theorem solution : Audit.A10265.claim_8 ↔ Audit.A10265s8.claim_1 := by
  constructor
  · intro g n h m hn hh hm lam hl s _ _ hz a b
    apply (unit_entries a b s hz lam).mpr
    have hd : diagRect (rectangular m s) := by
      intro i j e
      simp [rectangular,e]
    have ht : 0 < tauOf lam := one_div_pos.mpr hl
    have given := fun D F => g n m h (rectangular m s) (Matrix.of a)ᵀ (Matrix.of b) D F (tauOf lam) hd ht
    constructor
    · intro i j
      have step := (given (Matrix.single j i 1) 0).1.deriv
      rw [single_dot] at step
      rw [step]
      ring
    · intro i j
      have step := (given 0 (Matrix.single i j 1)).2.deriv
      rw [single_dot] at step
      rw [step]
      ring
  · intro g n m h Z A B D F τ _ ht
    obtain ⟨u,v⟩ := zero_direction g A B D F τ ht
    simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul] at u v ⊢
    constructor
    · rw [adjoint_left]
      convert add_target Z (B*A) (B*D) τ _ u using 1
      ring
    · rw [adjoint_right]
      convert add_target Z (B*A) (F*A) τ _ v using 1
      ring

end Sub.S10265s8
