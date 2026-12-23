import Mathlib
import Audit.A2741

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9292

open Audit.A2741

open scoped BigOperators

lemma w404_zero_pow {F : Type} [Field F] {q : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q) :
    (0 : F) ^ q = 0 := by
  have h := hFrob (0 : F) 0
  simp only [add_zero] at h
  exact add_eq_left.mp h.symm

lemma w404_neg_pow {F : Type} [Field F] {q : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q) (y : F) :
    (-y) ^ q = -(y ^ q) := by
  have h := hFrob y (-y)
  rw [add_neg_cancel, w404_zero_pow hFrob] at h
  exact eq_neg_of_add_eq_zero_right h.symm

def w404_Ksub {F : Type} [Field F] {q : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q) : Subfield F where
  carrier := {y | y ^ q = y}
  mul_mem' := by
    intro a b ha hb
    show (a * b) ^ q = a * b
    rw [mul_pow, ha, hb]
  one_mem' := one_pow q
  add_mem' := by
    intro a b ha hb
    show (a + b) ^ q = a + b
    rw [hFrob, ha, hb]
  zero_mem' := w404_zero_pow hFrob
  neg_mem' := by
    intro a ha
    show (-a) ^ q = -a
    rw [w404_neg_pow hFrob, ha]
  inv_mem' := by
    intro a ha
    show (a⁻¹) ^ q = a⁻¹
    rw [inv_pow, ha]

lemma w404_smul_apply {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (a : ↥(w404_Ksub hFrob)) (x : Fin n → F) (i : Fin n) :
    (a • x) i = (a : F) * x i := by
  rw [Pi.smul_apply, Algebra.smul_def]
  congr 1

lemma w395_sum_pow {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (s : Finset (Fin n)) (f : Fin n → F) :
    (∑ i ∈ s, f i) ^ q = ∑ i ∈ s, (f i) ^ q := by
  induction s using Finset.induction with
  | empty => simp [w404_zero_pow hFrob]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, hFrob, ih, Finset.sum_insert ha]

lemma w395_pow_eq_zero {F : Type} [Field F] {q : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x)
    {s : F} (hs : s ^ q = 0) :
    s = 0 := by
  calc s = s ^ (q ^ 2) := (hpow s).symm
    _ = (s ^ q) ^ q := by rw [pow_two, pow_mul]
    _ = 0 := by rw [hs, w404_zero_pow hFrob]

def w397_frob {F : Type} [Field F] (q : ℕ) {n : ℕ} (v : Fin n → F) : Fin n → F :=
  fun i => (v i) ^ q

lemma w397_frob_frob {F : Type} [Field F] {q n : ℕ}
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (v : Fin n → F) :
    w397_frob q (w397_frob q v) = v := by
  funext i
  show ((v i) ^ q) ^ q = v i
  rw [← pow_mul, ← pow_two]
  exact hpow (v i)

lemma w397_frob_add {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q) (x y : Fin n → F) :
    w397_frob q (x + y) = w397_frob q x + w397_frob q y := by
  funext i
  show (x i + y i) ^ q = (x i) ^ q + (y i) ^ q
  exact hFrob (x i) (y i)

lemma w397_frob_smul {F : Type} [Field F] {q n : ℕ} (a : F) (x : Fin n → F) :
    w397_frob q (a • x) = a ^ q • w397_frob q x := by
  funext i
  show (a * x i) ^ q = a ^ q * (x i) ^ q
  exact mul_pow a (x i) q

lemma w397_frob_zero {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q) :
    w397_frob q (0 : Fin n → F) = 0 := by
  funext i
  show (0 : F) ^ q = 0
  exact w404_zero_pow hFrob

def w397_frobSub {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (C : QCode F n) : QCode F n where
  carrier := {x | w397_frob q x ∈ C}
  zero_mem' := by
    show w397_frob q (0 : Fin n → F) ∈ C
    rw [w397_frob_zero hFrob]
    exact C.zero_mem
  add_mem' := by
    intro x y hx hy
    show w397_frob q (x + y) ∈ C
    rw [w397_frob_add hFrob]
    exact C.add_mem hx hy
  smul_mem' := by
    intro a x hx
    show w397_frob q (a • x) ∈ C
    rw [w397_frob_smul]
    exact C.smul_mem _ hx

def w397_dot {F : Type} [Field F] {n : ℕ} :
    LinearMap.BilinForm F (Fin n → F) :=
  ∑ i, (LinearMap.proj i).smulRight (LinearMap.proj i)

lemma w397_dot_apply {F : Type} [Field F] {n : ℕ} (x y : Fin n → F) :
    w397_dot x y = ∑ i, x i * y i := by
  simp [w397_dot, LinearMap.sum_apply]

lemma w397_dot_eq_zero_of_forall {F : Type} [Field F] {n : ℕ} {x : Fin n → F}
    (hx : ∀ y, w397_dot x y = 0) : x = 0 := by
  funext i
  have h := hx (Pi.single i 1)
  rw [w397_dot_apply] at h
  have hsum : (∑ j, x j * (Pi.single i (1 : F) : Fin n → F) j) = x i := by
    simp [Pi.single_apply]
  rw [hsum] at h
  exact h

lemma w397_dot_nondegenerate {F : Type} [Field F] {n : ℕ} :
    (w397_dot (F := F) (n := n)).Nondegenerate := by
  unfold LinearMap.BilinForm.Nondegenerate LinearMap.Nondegenerate
    LinearMap.SeparatingLeft LinearMap.SeparatingRight
  constructor
  · intro x hx
    exact w397_dot_eq_zero_of_forall hx
  · intro x hx
    apply w397_dot_eq_zero_of_forall
    intro y
    rw [w397_dot_apply, ← hx y, w397_dot_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm (x i) (y i)

lemma w397_dot_isRefl {F : Type} [Field F] {n : ℕ} :
    (w397_dot (F := F) (n := n)).IsRefl := by
  intro x y h
  rw [w397_dot_apply] at h
  rw [w397_dot_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm (y i) (x i)

lemma w397_qHerm_eq_orthogonal {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x)
    (C : QCode F n) :
    qHerm q C = w397_dot.orthogonal (w397_frobSub hFrob C) := by
  ext x
  constructor
  · intro hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro u hu
    have hx' : ∀ w ∈ C, ∑ i, (w i) ^ q * x i = 0 := hx
    have hu' : w397_frob q u ∈ C := hu
    have h := hx' (w397_frob q u) hu'
    rw [w397_dot_apply, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    show u i * x i = ((u i) ^ q) ^ q * x i
    rw [← pow_mul, ← pow_two, hpow]
  · intro hx
    show ∀ w ∈ C, ∑ i, (w i) ^ q * x i = 0
    intro w hw
    have h := (LinearMap.BilinForm.mem_orthogonal_iff.mp hx) (w397_frob q w)
      (show w397_frob q (w397_frob q w) ∈ C by
        rw [w397_frob_frob hpow]; exact hw)
    rw [w397_dot_apply] at h
    exact h

lemma w397_frobSub_qHerm {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x)
    (C : QCode F n) :
    w397_frobSub hFrob (qHerm q C) = w397_dot.orthogonal C := by
  ext y
  constructor
  · intro hy
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro w hw
    have hy' : ∀ w ∈ C, ∑ i, (w i) ^ q * (w397_frob q y) i = 0 := hy
    have h := hy' w hw
    rw [w397_dot_apply]
    apply w395_pow_eq_zero hFrob hpow
    rw [w395_sum_pow hFrob, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (w i * y i) ^ q = (w i) ^ q * (y i) ^ q
    exact mul_pow (w i) (y i) q
  · intro hy
    show ∀ w ∈ C, ∑ i, (w i) ^ q * (w397_frob q y) i = 0
    intro w hw
    have h := (LinearMap.BilinForm.mem_orthogonal_iff.mp hy) w hw
    rw [w397_dot_apply] at h
    calc (∑ i, (w i) ^ q * (w397_frob q y) i)
        = (∑ i, w i * y i) ^ q := by
          rw [w395_sum_pow hFrob]
          refine Finset.sum_congr rfl fun i _ => ?_
          show (w i) ^ q * (y i) ^ q = (w i * y i) ^ q
          exact (mul_pow (w i) (y i) q).symm
      _ = 0 := by rw [h, w404_zero_pow hFrob]

lemma w397_qHerm_invol {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x)
    (C : QCode F n) :
    qHerm q (qHerm q C) = C := by
  rw [w397_qHerm_eq_orthogonal hFrob hpow, w397_frobSub_qHerm hFrob hpow]
  exact LinearMap.BilinForm.orthogonal_orthogonal
    w397_dot_nondegenerate w397_dot_isRefl C

def w438_tauK {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) :
    (Fin n → F) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → ↥(w404_Ksub hFrob)) where
  toFun v := fun i => ⟨v i + (v i) ^ q, by
    show (v i + (v i) ^ q) ^ q = v i + (v i) ^ q
    rw [hFrob]
    have h : ((v i) ^ q) ^ q = v i := by
      rw [← pow_mul, ← pow_two]
      exact hpow (v i)
    rw [h]
    ring⟩
  map_add' x y := by
    funext i
    apply Subtype.ext
    show (x + y) i + ((x + y) i) ^ q =
      ((x i + (x i) ^ q) + (y i + (y i) ^ q) : F)
    rw [Pi.add_apply, hFrob]
    ring
  map_smul' a v := by
    funext i
    apply Subtype.ext
    show (a • v) i + ((a • v) i) ^ q =
      ((a : F) * (v i + (v i) ^ q) : F)
    rw [w404_smul_apply hFrob, mul_pow, a.2]
    ring

lemma w438_tauK_apply_coe {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (v : Fin n → F) (i : Fin n) :
    ((w438_tauK hFrob hpow v i : ↥(w404_Ksub hFrob)) : F) =
      v i + (v i) ^ q := rfl

def w459_tau {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) :
    (Fin n → F) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → ↥(w404_Ksub hFrob)) :=
  w438_tauK hFrob hpow

lemma w459_tau_apply_coe {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (v : Fin n → F) (i : Fin n) :
    ((w459_tau hFrob hpow v i : ↥(w404_Ksub hFrob)) : F) =
      v i + (v i) ^ q := rfl

def w459_sigma {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) :
    (Fin n → F) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → ↥(w404_Ksub hFrob)) where
  toFun v := fun i => ⟨ξ * v i + (ξ * v i) ^ q, by
    show (ξ * v i + (ξ * v i) ^ q) ^ q = ξ * v i + (ξ * v i) ^ q
    rw [hFrob]
    have h : ((ξ * v i) ^ q) ^ q = ξ * v i := by
      rw [← pow_mul, ← pow_two]
      exact hpow (ξ * v i)
    rw [h]
    ring⟩
  map_add' x y := by
    funext i
    apply Subtype.ext
    show ξ * (x + y) i + (ξ * (x + y) i) ^ q =
      ((ξ * x i + (ξ * x i) ^ q) + (ξ * y i + (ξ * y i) ^ q) : F)
    rw [Pi.add_apply]
    have h1 : ξ * (x i + y i) = ξ * x i + ξ * y i := by ring
    rw [h1, hFrob]
    ring
  map_smul' a v := by
    funext i
    apply Subtype.ext
    show ξ * (a • v) i + (ξ * (a • v) i) ^ q =
      ((a : F) * (ξ * v i + (ξ * v i) ^ q) : F)
    rw [w404_smul_apply hFrob]
    have h1 : ξ * ((a : F) * v i) = (a : F) * (ξ * v i) := by ring
    rw [h1, mul_pow, a.2]
    ring

lemma w459_sigma_apply_coe {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (v : Fin n → F)
    (i : Fin n) :
    ((w459_sigma hFrob hpow ξ v i : ↥(w404_Ksub hFrob)) : F) =
      ξ * v i + (ξ * v i) ^ q := rfl

def w459_herm {F : Type} [Field F] {q n : ℕ} (w w' : Fin n → F) : F :=
  ∑ i, (w i) ^ q * w' i

lemma w459_herm_smul_right {F : Type} [Field F] {q n : ℕ}
    (a : F) (w w' : Fin n → F) :
    w459_herm (q := q) w (a • w') = a * w459_herm (q := q) w w' := by
  rw [w459_herm, w459_herm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma w459_herm_swap_pow {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (w w' : Fin n → F) :
    (w459_herm (q := q) w w') ^ q = w459_herm (q := q) w' w := by
  rw [w459_herm, w459_herm, w395_sum_pow hFrob]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← pow_mul, ← pow_two, hpow]
  ring

def w459_omega {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) :
    LinearMap.BilinForm ↥(w404_Ksub hFrob) (Fin n → F) :=
  (w397_dot.compl₁₂ (w459_sigma hFrob hpow ξ) (w459_tau hFrob hpow)) -
    (w397_dot.compl₁₂ (w459_sigma hFrob hpow ξ)
      (w459_tau hFrob hpow)).flip

lemma w459_omega_apply {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (w w' : Fin n → F) :
    w459_omega hFrob hpow ξ w w' =
      (∑ i, w459_sigma hFrob hpow ξ w i * w459_tau hFrob hpow w' i) -
        ∑ i, w459_sigma hFrob hpow ξ w' i * w459_tau hFrob hpow w i := by
  simp [w459_omega, w397_dot_apply]

lemma w459_omega_antisymm {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (w w' : Fin n → F) :
    w459_omega hFrob hpow ξ w' w = -w459_omega hFrob hpow ξ w w' := by
  rw [w459_omega_apply, w459_omega_apply]
  ring

lemma w459_omega_self {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (w : Fin n → F) :
    w459_omega hFrob hpow ξ w w = 0 := by
  rw [w459_omega_apply, sub_self]

lemma w459_omega_coe {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (w w' : Fin n → F) :
    ((w459_omega hFrob hpow ξ w w' : ↥(w404_Ksub hFrob)) : F) =
      (ξ - ξ ^ q) * ((w459_herm (q := q) w w') ^ q -
        w459_herm (q := q) w w') := by
  rw [w459_omega_apply, w459_herm_swap_pow hFrob hpow]
  push_cast [w459_sigma_apply_coe, w459_tau_apply_coe]
  simp only [w459_herm, mul_pow]
  rw [← Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma w459_omega_eq_zero_iff {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ)
    (w w' : Fin n → F) :
    w459_omega hFrob hpow ξ w w' = 0 ↔
      (w459_herm (q := q) w w') ^ q = w459_herm (q := q) w w' := by
  constructor
  · intro h
    have hc := congrArg (fun x : ↥(w404_Ksub hFrob) => (x : F)) h
    rw [w459_omega_coe] at hc
    simp only [ZeroMemClass.coe_zero] at hc
    rcases mul_eq_zero.mp hc with h1 | h2
    · exact absurd (sub_eq_zero.mp h1).symm hξ
    · exact sub_eq_zero.mp h2
  · intro h
    apply Subtype.ext
    show ((w459_omega hFrob hpow ξ w w' : ↥(w404_Ksub hFrob)) : F) = 0
    rw [w459_omega_coe, h, sub_self, mul_zero]

lemma w459_omega_eq_zero_of_herm_eq_zero {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) {w w' : Fin n → F}
    (h : w459_herm (q := q) w w' = 0) :
    w459_omega hFrob hpow ξ w w' = 0 := by
  apply Subtype.ext
  show ((w459_omega hFrob hpow ξ w w' : ↥(w404_Ksub hFrob)) : F) = 0
  rw [w459_omega_coe, h, w404_zero_pow hFrob, sub_self, mul_zero]

lemma w459_herm_eq_zero_of_omega_forall {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ)
    {D : QCode F n} {w : Fin n → F}
    (h : ∀ u ∈ D, w459_omega hFrob hpow ξ w u = 0) :
    ∀ u ∈ D, w459_herm (q := q) w u = 0 := by
  intro u hu
  by_contra hne
  have h1 := (w459_omega_eq_zero_iff hFrob hpow ξ hξ w
    ((ξ / w459_herm (q := q) w u) • u)).mp
    (h _ (D.smul_mem _ hu))
  rw [w459_herm_smul_right, div_mul_cancel₀ ξ hne] at h1
  exact hξ h1

lemma w459_herm_eq_zero_of_omega_forall_left {F : Type} [Field F]
    {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ)
    {D : QCode F n} {w : Fin n → F}
    (h : ∀ u ∈ D, w459_omega hFrob hpow ξ u w = 0) :
    ∀ u ∈ D, w459_herm (q := q) u w = 0 := by
  have h' : ∀ u ∈ D, w459_herm (q := q) w u = 0 :=
    w459_herm_eq_zero_of_omega_forall hFrob hpow ξ hξ (fun u hu => by
      rw [w459_omega_antisymm, h u hu, neg_zero])
  intro u hu
  have h2 : (w459_herm (q := q) w u) ^ q = w459_herm (q := q) u w :=
    w459_herm_swap_pow hFrob hpow w u
  rw [h' u hu, w404_zero_pow hFrob] at h2
  exact h2.symm

def w459_tauSigmaEquiv {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ) :
    (Fin n → F) ≃ₗ[↥(w404_Ksub hFrob)]
      (Fin n → ↥(w404_Ksub hFrob)) × (Fin n → ↥(w404_Ksub hFrob)) where
  toFun v := (w459_tau hFrob hpow v, w459_sigma hFrob hpow ξ v)
  map_add' x y := Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' a v := Prod.ext (map_smul _ _ _) (map_smul _ _ _)
  invFun p := fun i =>
    (ξ ^ q * (p.1 i : F) - (p.2 i : F)) / (ξ ^ q - ξ)
  left_inv v := by
    have hd : ξ ^ q - ξ ≠ 0 := sub_ne_zero.mpr hξ
    funext i
    show (ξ ^ q * (v i + (v i) ^ q) - (ξ * v i + (ξ * v i) ^ q)) /
        (ξ ^ q - ξ) = v i
    rw [mul_pow, div_eq_iff hd]
    ring
  right_inv p := by
    have hd : ξ ^ q - ξ ≠ 0 := sub_ne_zero.mpr hξ
    have hvq : ∀ i : Fin n,
        ((ξ ^ q * (p.1 i : F) - (p.2 i : F)) / (ξ ^ q - ξ)) ^ q =
          ((p.2 i : F) - ξ * (p.1 i : F)) / (ξ ^ q - ξ) := by
      intro i
      have hA : ((p.1 i : F)) ^ q = (p.1 i : F) := (p.1 i).2
      have hB : ((p.2 i : F)) ^ q = (p.2 i : F) := (p.2 i).2
      have hnum : (ξ ^ q * (p.1 i : F) - (p.2 i : F)) ^ q =
          ξ * (p.1 i : F) - (p.2 i : F) := by
        have h1 : ξ ^ q * (p.1 i : F) - (p.2 i : F) =
            ξ ^ q * (p.1 i : F) + (-(p.2 i : F)) := by ring
        rw [h1, hFrob, mul_pow, w404_neg_pow hFrob, hA, hB, ← pow_mul,
          ← pow_two, hpow]
        ring
      have hden : (ξ ^ q - ξ) ^ q = -(ξ ^ q - ξ) := by
        have h1 : ξ ^ q - ξ = ξ ^ q + (-ξ) := by ring
        rw [h1, hFrob, w404_neg_pow hFrob, ← pow_mul, ← pow_two, hpow]
        ring
      rw [div_pow, hnum, hden, div_neg, ← neg_div, neg_sub]
    apply Prod.ext <;> funext i <;> apply Subtype.ext
    · show (ξ ^ q * (p.1 i : F) - (p.2 i : F)) / (ξ ^ q - ξ) +
          ((ξ ^ q * (p.1 i : F) - (p.2 i : F)) / (ξ ^ q - ξ)) ^ q =
        (p.1 i : F)
      rw [hvq i, ← add_div, div_eq_iff hd]
      ring
    · show ξ * ((ξ ^ q * (p.1 i : F) - (p.2 i : F)) / (ξ ^ q - ξ)) +
          (ξ * ((ξ ^ q * (p.1 i : F) - (p.2 i : F)) / (ξ ^ q - ξ))) ^ q =
        (p.2 i : F)
      rw [mul_pow, hvq i]
      field_simp
      ring

lemma w459_omega_nondegenerate {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ) :
    (w459_omega (n := n) hFrob hpow ξ).Nondegenerate := by
  have key : ∀ w : Fin n → F,
      (∀ w', w459_omega hFrob hpow ξ w w' = 0) → w = 0 := by
    intro w hw
    have hh : ∀ u ∈ (⊤ : QCode F n), w459_herm (q := q) w u = 0 :=
      w459_herm_eq_zero_of_omega_forall hFrob hpow ξ hξ
        (fun u _ => hw u)
    funext i
    have h1 := hh (Pi.single i 1) (Submodule.mem_top)
    have h2 : (w i) ^ q = 0 := by
      simpa [w459_herm, Pi.single_apply] using h1
    exact w395_pow_eq_zero hFrob hpow h2
  unfold LinearMap.BilinForm.Nondegenerate LinearMap.Nondegenerate
    LinearMap.SeparatingLeft LinearMap.SeparatingRight
  constructor
  · exact key
  · intro w hw
    apply key
    intro w'
    rw [w459_omega_antisymm, hw w', neg_zero]

lemma w459_omega_isRefl {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) :
    (w459_omega (n := n) hFrob hpow ξ).IsRefl := by
  intro x y h
  rw [w459_omega_antisymm, h, neg_zero]

lemma w459_omega_eq_zero_of_mem_C_B {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (C : QCode F n)
    {c b : Fin n → F} (hc : c ∈ C) (hb : b ∈ qHerm q C) :
    w459_omega hFrob hpow ξ c b = 0 :=
  w459_omega_eq_zero_of_herm_eq_zero hFrob hpow ξ (hb c hc)

lemma w459_omega_eq_zero_of_mem_Nsub {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (C : QCode F n)
    {δ δ' : Fin n → F} (hδ : δ ∈ C ⊓ qHerm q C)
    (hδ' : δ' ∈ C ⊓ qHerm q C) :
    w459_omega hFrob hpow ξ δ δ' = 0 :=
  w459_omega_eq_zero_of_mem_C_B hFrob hpow ξ C hδ.1 hδ'.2

lemma w459_omega_orthogonal_C {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ)
    (C : QCode F n) :
    (w459_omega hFrob hpow ξ).orthogonal
        (C.restrictScalars ↥(w404_Ksub hFrob)) =
      (qHerm q C).restrictScalars ↥(w404_Ksub hFrob) := by
  ext w
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h
    show ∀ c ∈ C, w459_herm (q := q) c w = 0
    exact w459_herm_eq_zero_of_omega_forall_left hFrob hpow ξ hξ h
  · intro hw c hc
    exact w459_omega_eq_zero_of_mem_C_B hFrob hpow ξ C hc hw

lemma w459_omega_orthogonal_B {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ)
    (C : QCode F n) :
    (w459_omega hFrob hpow ξ).orthogonal
        ((qHerm q C).restrictScalars ↥(w404_Ksub hFrob)) =
      C.restrictScalars ↥(w404_Ksub hFrob) := by
  ext w
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h
    have hw : w ∈ qHerm q (qHerm q C) :=
      w459_herm_eq_zero_of_omega_forall_left hFrob hpow ξ hξ h
    rwa [w397_qHerm_invol hFrob hpow C] at hw
  · intro hw b hb
    rw [w459_omega_antisymm]
    rw [w459_omega_eq_zero_of_mem_C_B hFrob hpow ξ C hw hb, neg_zero]

lemma w459_orthogonal_sup {K V : Type} [Field K] [AddCommGroup V]
    [Module K V] (Ω : LinearMap.BilinForm K V)
    (S T : Submodule K V) :
    Ω.orthogonal (S ⊔ T) = Ω.orthogonal S ⊓ Ω.orthogonal T := by
  ext w
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_inf]
  constructor
  · intro h
    exact ⟨fun s hs => h s (Submodule.mem_sup_left hs),
      fun t ht => h t (Submodule.mem_sup_right ht)⟩
  · rintro ⟨hS, hT⟩ x hx
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, LinearMap.add_apply, hS s hs, hT t ht, add_zero]

lemma w459_omega_orthogonal_Nsub {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ)
    (C : QCode F n) :
    (w459_omega hFrob hpow ξ).orthogonal
        ((C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob)) =
      C.restrictScalars ↥(w404_Ksub hFrob) ⊔
        (qHerm q C).restrictScalars ↥(w404_Ksub hFrob) := by
  have hN : (C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob) =
      (w459_omega hFrob hpow ξ).orthogonal
        (C.restrictScalars ↥(w404_Ksub hFrob) ⊔
          (qHerm q C).restrictScalars ↥(w404_Ksub hFrob)) := by
    rw [w459_orthogonal_sup, w459_omega_orthogonal_C hFrob hpow ξ hξ,
      w459_omega_orthogonal_B hFrob hpow ξ hξ]
    ext x
    simp only [Submodule.mem_inf]
    exact and_comm
  rw [hN]
  haveI : Module.Finite ↥(w404_Ksub hFrob) (Fin n → F) :=
    Module.Finite.of_surjective
      (w459_tauSigmaEquiv hFrob hpow ξ hξ).symm.toLinearMap
      (w459_tauSigmaEquiv hFrob hpow ξ hξ).symm.surjective
  exact LinearMap.BilinForm.orthogonal_orthogonal
    (w459_omega_nondegenerate hFrob hpow ξ hξ)
    (w459_omega_isRefl hFrob hpow ξ) _

theorem w459_omega_perp_Nsub {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ)
    (C : QCode F n) (w : Fin n → F) :
    (∀ δ ∈ C ⊓ qHerm q C, w459_omega hFrob hpow ξ w δ = 0) ↔
      w ∈ C ⊔ qHerm q C := by
  have hsub := w459_omega_orthogonal_Nsub hFrob hpow ξ hξ C
  constructor
  · intro h
    have hw : w ∈ (w459_omega hFrob hpow ξ).orthogonal
        ((C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob)) := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro δ hδ
      rw [w459_omega_antisymm, h δ hδ, neg_zero]
    rw [hsub] at hw
    obtain ⟨c, hc, b, hb, hcb⟩ := Submodule.mem_sup.mp hw
    rw [← hcb]
    exact Submodule.add_mem_sup hc hb
  · intro hw δ hδ
    obtain ⟨c, hc, b, hb, hcb⟩ := Submodule.mem_sup.mp hw
    rw [← hcb, map_add, LinearMap.add_apply,
      w459_omega_eq_zero_of_mem_C_B hFrob hpow ξ C hc hδ.2,
      show w459_omega hFrob hpow ξ b δ = 0 from by
        rw [w459_omega_antisymm,
          w459_omega_eq_zero_of_mem_C_B hFrob hpow ξ C hδ.1 hb,
          neg_zero],
      add_zero]

def w459_rad {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (Ω : LinearMap.BilinForm K V) (S : Submodule K V) :
    Submodule K V where
  carrier := {x | x ∈ S ∧ ∀ y ∈ S, Ω x y = 0}
  zero_mem' := ⟨S.zero_mem, fun y _ => by simp⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨S.add_mem hx.1 hy.1, fun z hz => ?_⟩
    rw [map_add, LinearMap.add_apply, hx.2 z hz, hy.2 z hz, add_zero]
  smul_mem' := by
    intro a x hx
    refine ⟨S.smul_mem a hx.1, fun z hz => ?_⟩
    rw [map_smul, LinearMap.smul_apply, hx.2 z hz, smul_zero]

lemma w459_rad_C {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ)
    (C : QCode F n) :
    w459_rad (w459_omega hFrob hpow ξ)
        (C.restrictScalars ↥(w404_Ksub hFrob)) =
      (C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob) := by
  ext x
  constructor
  · rintro ⟨hxC, h⟩
    refine ⟨hxC, ?_⟩
    show ∀ c ∈ C, w459_herm (q := q) c x = 0
    apply w459_herm_eq_zero_of_omega_forall_left hFrob hpow ξ hξ
    intro c hc
    rw [w459_omega_antisymm, h c hc, neg_zero]
  · rintro ⟨hxC, hxB⟩
    refine ⟨hxC, fun y hy => ?_⟩
    rw [w459_omega_antisymm,
      w459_omega_eq_zero_of_mem_C_B hFrob hpow ξ C hy hxB, neg_zero]

lemma w459_rad_B {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ)
    (C : QCode F n) :
    w459_rad (w459_omega hFrob hpow ξ)
        ((qHerm q C).restrictScalars ↥(w404_Ksub hFrob)) =
      (C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob) := by
  ext x
  constructor
  · rintro ⟨hxB, h⟩
    have hxC : x ∈ qHerm q (qHerm q C) :=
      w459_herm_eq_zero_of_omega_forall_left hFrob hpow ξ hξ
        (fun u hu => by
          rw [w459_omega_antisymm, h u hu, neg_zero])
    rw [w397_qHerm_invol hFrob hpow C] at hxC
    exact ⟨hxC, hxB⟩
  · rintro ⟨hxC, hxB⟩
    exact ⟨hxB, fun y hy =>
      w459_omega_eq_zero_of_mem_C_B hFrob hpow ξ C hxC hy⟩

lemma w460_antisymm_of_alt {K V : Type} [Field K] [AddCommGroup V]
    [Module K V] (Ω : LinearMap.BilinForm K V)
    (halt : ∀ x : V, Ω x x = 0) (x y : V) :
    Ω y x = -Ω x y := by
  have h := halt (x + y)
  simp only [map_add, LinearMap.add_apply, halt x, halt y, zero_add,
    add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

lemma w460_exists_symplectic_basis {K V : Type} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Ω : LinearMap.BilinForm K V) (halt : ∀ x : V, Ω x x = 0)
    (S N : Submodule K V) (hNS : N ≤ S)
    (hrad : ∀ x ∈ S, (∀ y ∈ S, Ω x y = 0) ↔ x ∈ N) :
    ∃ (m : ℕ) (e f : Fin m → V),
      (∀ i, e i ∈ S) ∧ (∀ i, f i ∈ S) ∧
      (∀ i j, Ω (e i) (e j) = 0) ∧ (∀ i j, Ω (f i) (f j) = 0) ∧
      (∀ i j, Ω (e i) (f j) = if i = j then 1 else 0) ∧
      (∀ x ∈ S, ∃ δ ∈ N, ∃ a b : Fin m → K,
        x = δ + (∑ i, a i • e i) + ∑ i, b i • f i) ∧
      (∀ δ ∈ N, ∀ a b : Fin m → K,
        δ + (∑ i, a i • e i) + (∑ i, b i • f i) = 0 →
        δ = 0 ∧ a = 0 ∧ b = 0) := by
  suffices h : ∀ d : ℕ, ∀ S N : Submodule K V,
      Module.finrank K ↥S = d → N ≤ S →
      (∀ x ∈ S, (∀ y ∈ S, Ω x y = 0) ↔ x ∈ N) →
      ∃ (m : ℕ) (e f : Fin m → V),
        (∀ i, e i ∈ S) ∧ (∀ i, f i ∈ S) ∧
        (∀ i j, Ω (e i) (e j) = 0) ∧ (∀ i j, Ω (f i) (f j) = 0) ∧
        (∀ i j, Ω (e i) (f j) = if i = j then 1 else 0) ∧
        (∀ x ∈ S, ∃ δ ∈ N, ∃ a b : Fin m → K,
          x = δ + (∑ i, a i • e i) + ∑ i, b i • f i) ∧
        (∀ δ ∈ N, ∀ a b : Fin m → K,
          δ + (∑ i, a i • e i) + (∑ i, b i • f i) = 0 →
          δ = 0 ∧ a = 0 ∧ b = 0) from
    h _ S N rfl hNS hrad
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro S N hd hNS hrad
    by_cases hSN : S ≤ N
    · refine ⟨0, fun _ => 0, fun _ => 0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, ?_, ?_⟩
      · intro x hx
        exact ⟨x, hSN hx, 0, 0, by simp⟩
      · intro δ _ a b h
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
        exact ⟨h, funext fun i => i.elim0, funext fun i => i.elim0⟩
    · obtain ⟨e, heS, heN⟩ : ∃ e ∈ S, e ∉ N := by
        by_contra hcon
        apply hSN
        intro x hx
        by_contra hxN
        exact hcon ⟨x, hx, hxN⟩
      have hne : ¬ ∀ y ∈ S, Ω e y = 0 :=
        fun h => heN ((hrad e heS).mp h)
      push_neg at hne
      obtain ⟨f₀, hf₀S, hf₀⟩ := hne
      set f := (Ω e f₀)⁻¹ • f₀ with hf_def
      have hfS : f ∈ S := S.smul_mem _ hf₀S
      have hef : Ω e f = 1 := by
        rw [hf_def]
        simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hf₀]
      have hfe : Ω f e = -1 := by
        rw [w460_antisymm_of_alt Ω halt e f, hef]
      set S' := S ⊓ Ω.orthogonal (Submodule.span K {e, f}) with hS'_def
      have hS'S : S' ≤ S := inf_le_left
      have memS' : ∀ x : V, x ∈ S' ↔ x ∈ S ∧ Ω e x = 0 ∧ Ω f x = 0 := by
        intro x
        constructor
        · intro hx
          have horth := LinearMap.BilinForm.mem_orthogonal_iff.mp hx.2
          exact ⟨hx.1,
            horth e (Submodule.subset_span (by simp)),
            horth f (Submodule.subset_span (by simp))⟩
        · rintro ⟨hxS, hex, hfx⟩
          refine ⟨hxS, LinearMap.BilinForm.mem_orthogonal_iff.mpr ?_⟩
          intro y hy
          obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
          simp [map_add, map_smul, hex, hfx]
      have hNS' : N ≤ S' := by
        intro δ hδ
        have hδorth : ∀ y ∈ S, Ω δ y = 0 :=
          (hrad δ (hNS hδ)).mpr hδ
        rw [memS']
        refine ⟨hNS hδ, ?_, ?_⟩
        · rw [w460_antisymm_of_alt Ω halt δ e, hδorth e heS, neg_zero]
        · rw [w460_antisymm_of_alt Ω halt δ f, hδorth f hfS, neg_zero]

      have proj_mem : ∀ x ∈ S, x - Ω x f • e + Ω x e • f ∈ S' := by
        intro x hxS
        rw [memS']
        refine ⟨S.add_mem (S.sub_mem hxS (S.smul_mem _ heS))
          (S.smul_mem _ hfS), ?_, ?_⟩
        · have h1 : Ω e (x - Ω x f • e + Ω x e • f) = Ω e x + Ω x e := by
            simp [map_sub, map_add, map_smul, smul_eq_mul, halt, hef]
          rw [h1, w460_antisymm_of_alt Ω halt x e, neg_add_cancel]
        · have h1 : Ω f (x - Ω x f • e + Ω x e • f) = Ω f x + Ω x f := by
            simp [map_sub, map_add, map_smul, smul_eq_mul, halt, hfe]
          rw [h1, w460_antisymm_of_alt Ω halt x f, neg_add_cancel]
      have hrad' : ∀ x ∈ S', (∀ y ∈ S', Ω x y = 0) ↔ x ∈ N := by
        intro x hxS'
        constructor
        · intro hx
          apply (hrad x (hS'S hxS')).mp
          intro y hyS
          have hxS'mem := (memS' x).mp hxS'
          have hxe : Ω x e = 0 := by
            rw [w460_antisymm_of_alt Ω halt e x, hxS'mem.2.1, neg_zero]
          have hxf : Ω x f = 0 := by
            rw [w460_antisymm_of_alt Ω halt f x, hxS'mem.2.2, neg_zero]
          have hy_eq : y = (y - Ω y f • e + Ω y e • f) +
              Ω y f • e - Ω y e • f := by abel
          rw [hy_eq]
          simp [map_add, map_sub, map_smul,
            hx _ (proj_mem y hyS), hxe, hxf]
        · intro hxN y hyS'
          exact ((hrad x (hS'S hxS')).mpr hxN) y (hS'S hyS')
      have hlt : Module.finrank K ↥S' < d := by
        rw [← hd]
        apply Submodule.finrank_lt_finrank_of_lt
        refine lt_of_le_of_ne hS'S (fun h => ?_)
        have heS' : e ∈ S' := h ▸ heS
        have h0 : Ω f e = 0 := ((memS' e).mp heS').2.2
        rw [hfe] at h0
        exact one_ne_zero (neg_eq_zero.mp h0)
      obtain ⟨m, e', f', he'S', hf'S', hee, hff, hef', hspan, huniq⟩ :=
        ih _ hlt S' N rfl hNS' hrad'
      have he'mem : ∀ i, Ω e (e' i) = 0 ∧ Ω f (e' i) = 0 :=
        fun i => ⟨((memS' _).mp (he'S' i)).2.1, ((memS' _).mp (he'S' i)).2.2⟩
      have hf'mem : ∀ i, Ω e (f' i) = 0 ∧ Ω f (f' i) = 0 :=
        fun i => ⟨((memS' _).mp (hf'S' i)).2.1, ((memS' _).mp (hf'S' i)).2.2⟩
      refine ⟨m + 1, Fin.cons e e', Fin.cons f f', ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · intro i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · simpa using heS
        · simpa using hS'S (he'S' i)
      · intro i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · simpa using hfS
        · simpa using hS'S (hf'S' i)
      · intro i j
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩ <;>
          simp only [Fin.cons_zero, Fin.cons_succ]
        · exact halt e
        · exact (he'mem j).1
        · rw [w460_antisymm_of_alt Ω halt e (e' i), (he'mem i).1, neg_zero]
        · exact hee i j
      · intro i j
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩ <;>
          simp only [Fin.cons_zero, Fin.cons_succ]
        · exact halt f
        · exact (hf'mem j).2
        · rw [w460_antisymm_of_alt Ω halt f (f' i), (hf'mem i).2, neg_zero]
        · exact hff i j
      · intro i j
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩ <;>
          simp only [Fin.cons_zero, Fin.cons_succ]
        · simp [hef]
        · rw [if_neg (fun h => Fin.succ_ne_zero j h.symm), (hf'mem j).1]
        · have h1 : Ω (e' i) f = 0 := by
            rw [w460_antisymm_of_alt Ω halt f (e' i), (he'mem i).2,
              neg_zero]
          rw [if_neg (Fin.succ_ne_zero i), h1]
        · rw [hef' i j]
          simp
      · intro x hxS
        obtain ⟨δ, hδ, a', b', hx'eq⟩ :=
          hspan _ (proj_mem x hxS)
        refine ⟨δ, hδ, Fin.cons (Ω x f) a', Fin.cons (-Ω x e) b', ?_⟩
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hx_eq : x = (x - Ω x f • e + Ω x e • f) +
            Ω x f • e - Ω x e • f := by abel
        nth_rewrite 1 [hx_eq]
        rw [hx'eq]
        simp only [sub_eq_add_neg, neg_smul]
        abel
      · intro δ hδ a b h
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
        simp only [Fin.cons_zero, Fin.cons_succ] at h
        set A := ∑ i, a i.succ • e' i with hA_def
        set B := ∑ i, b i.succ • f' i with hB_def
        have hAS' : A ∈ S' :=
          Submodule.sum_mem _ fun i _ => S'.smul_mem _ (he'S' i)
        have hBS' : B ∈ S' :=
          Submodule.sum_mem _ fun i _ => S'.smul_mem _ (hf'S' i)
        have hyS' : δ + A + B ∈ S' :=
          S'.add_mem (S'.add_mem (hNS' hδ) hAS') hBS'
        have hy_eq : (δ + A + B) + a 0 • e + b 0 • f = 0 := by
          have h2 : (δ + A + B) + a 0 • e + b 0 • f =
              δ + (a 0 • e + A) + (b 0 • f + B) := by abel
          rw [h2]
          exact h
        have ha0 : a 0 = 0 := by
          have h1 := congrArg (fun z => Ω z f) hy_eq
          have hδf : Ω δ f = 0 := by
            rw [w460_antisymm_of_alt Ω halt f δ,
              ((memS' _).mp (hNS' hδ)).2.2, neg_zero]
          have hAf : Ω A f = 0 := by
            rw [w460_antisymm_of_alt Ω halt f A,
              ((memS' _).mp hAS').2.2, neg_zero]
          have hBf : Ω B f = 0 := by
            rw [w460_antisymm_of_alt Ω halt f B,
              ((memS' _).mp hBS').2.2, neg_zero]
          simp only [map_add, map_smul, LinearMap.add_apply,
            LinearMap.smul_apply, smul_eq_mul, hδf, hAf, hBf, hef, halt f,
            mul_one, mul_zero, add_zero, zero_add, map_zero,
            LinearMap.zero_apply] at h1
          exact h1
        have hb0 : b 0 = 0 := by
          have h1 := congrArg (fun z => Ω z e) hy_eq
          have hδe : Ω δ e = 0 := by
            rw [w460_antisymm_of_alt Ω halt e δ,
              ((memS' _).mp (hNS' hδ)).2.1, neg_zero]
          have hAe : Ω A e = 0 := by
            rw [w460_antisymm_of_alt Ω halt e A,
              ((memS' _).mp hAS').2.1, neg_zero]
          have hBe : Ω B e = 0 := by
            rw [w460_antisymm_of_alt Ω halt e B,
              ((memS' _).mp hBS').2.1, neg_zero]
          simp only [map_add, map_smul, LinearMap.add_apply,
            LinearMap.smul_apply, smul_eq_mul, hδe, hAe, hBe, hfe, halt e,
            mul_zero, add_zero, zero_add, map_zero,
            LinearMap.zero_apply] at h1
          have h2 : b 0 * (-1 : K) = 0 := h1
          simpa using h2
        rw [ha0, hb0] at hy_eq
        simp only [zero_smul, add_zero] at hy_eq
        obtain ⟨hδ0, ha', hb'⟩ :=
          huniq δ hδ (fun i => a i.succ) (fun i => b i.succ) hy_eq
        refine ⟨hδ0, funext fun i => ?_, funext fun i => ?_⟩ <;>
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · simpa using ha0
        · simpa using congrFun ha' i
        · simpa using hb0
        · simpa using congrFun hb' i

lemma w460_omega_sum_sum {K V : Type} [Field K] [AddCommGroup V]
    [Module K V] (Ω : LinearMap.BilinForm K V) {m : ℕ}
    (e f : Fin m → V) (a b : Fin m → K) :
    Ω (∑ i, a i • e i) (∑ j, b j • f j) =
      ∑ i, ∑ j, a i * b j * Ω (e i) (f j) := by
  have h1 : ∀ x : V, Ω (∑ i, a i • e i) x = ∑ i, a i * Ω (e i) x := by
    intro x
    rw [map_sum]
    simp [LinearMap.sum_apply, map_smul, smul_eq_mul]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

lemma w460_lagrangian_of_rad {K V : Type} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Ω : LinearMap.BilinForm K V) (halt : ∀ x : V, Ω x x = 0)
    (S N : Submodule K V) (hNS : N ≤ S)
    (hrad : ∀ x ∈ S, (∀ y ∈ S, Ω x y = 0) ↔ x ∈ N) :
    ∃ (m : ℕ) (L L' : Submodule K V)
      (l l' : (Fin m → K) →ₗ[K] V),
      L ≤ S ∧ L' ≤ S ∧ S = N ⊔ L ⊔ L' ∧
      Disjoint N (L ⊔ L') ∧ Disjoint L L' ∧
      Module.finrank K ↥L = m ∧ Module.finrank K ↥L' = m ∧
      Module.finrank K ↥S = Module.finrank K ↥N + 2 * m ∧
      (∀ x ∈ L, ∀ y ∈ L, Ω x y = 0) ∧
      (∀ x ∈ L', ∀ y ∈ L', Ω x y = 0) ∧
      (∀ x ∈ L, (∀ y ∈ L', Ω x y = 0) → x = 0) ∧
      (∀ y ∈ L', (∀ x ∈ L, Ω x y = 0) → y = 0) ∧
      LinearMap.range l = L ∧ LinearMap.range l' = L' ∧
      Function.Injective l ∧ Function.Injective l' ∧
      (∀ a b, Ω (l a) (l' b) = ∑ i, a i * b i) ∧
      (∀ a b, Ω (l a) (l b) = 0) ∧ (∀ a b, Ω (l' a) (l' b) = 0) ∧
      (∀ x ∈ S, ∃ δ ∈ N, ∃ a b, x = δ + l a + l' b) ∧
      (∀ δ ∈ N, ∀ a b, δ + l a + l' b = 0 → δ = 0 ∧ a = 0 ∧ b = 0) := by
  obtain ⟨m, e, f, heS, hfS, hee, hff, hef, hspan, huniq⟩ :=
    w460_exists_symplectic_basis Ω halt S N hNS hrad
  set L := Submodule.span K (Set.range e) with hL_def
  set L' := Submodule.span K (Set.range f) with hL'_def
  set l : (Fin m → K) →ₗ[K] V :=
    ∑ i, (LinearMap.proj i).smulRight (e i) with hl_def
  set l' : (Fin m → K) →ₗ[K] V :=
    ∑ i, (LinearMap.proj i).smulRight (f i) with hl'_def
  have hl_apply : ∀ a, l a = ∑ i, a i • e i := by
    intro a
    simp [hl_def, LinearMap.sum_apply, LinearMap.smulRight_apply]
  have hl'_apply : ∀ a, l' a = ∑ i, a i • f i := by
    intro a
    simp [hl'_def, LinearMap.sum_apply, LinearMap.smulRight_apply]
  have hLS : L ≤ S :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr heS)
  have hL'S : L' ≤ S :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hfS)
  have hrange_l : LinearMap.range l = L := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      rw [hl_apply]
      exact Submodule.sum_mem _ fun i _ =>
        L.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro hx
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
      exact ⟨a, by rw [hl_apply]; exact ha⟩
  have hrange_l' : LinearMap.range l' = L' := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      rw [hl'_apply]
      exact Submodule.sum_mem _ fun i _ =>
        L'.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro hx
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
      exact ⟨a, by rw [hl'_apply]; exact ha⟩
  have huniq_l : ∀ δ ∈ N, ∀ a b, δ + l a + l' b = 0 →
      δ = 0 ∧ a = 0 ∧ b = 0 := by
    intro δ hδ a b h
    rw [hl_apply, hl'_apply] at h
    exact huniq δ hδ a b h
  have hinj_l : Function.Injective l := by
    intro a a' h
    have h0 : (0 : V) + l (a - a') + l' 0 = 0 := by
      simp [map_sub, h]
    have := (huniq_l 0 N.zero_mem (a - a') 0 h0).2.1
    exact sub_eq_zero.mp this
  have hinj_l' : Function.Injective l' := by
    intro b b' h
    have h0 : (0 : V) + l 0 + l' (b - b') = 0 := by
      simp [map_sub, h]
    have := (huniq_l 0 N.zero_mem 0 (b - b') h0).2.2
    exact sub_eq_zero.mp this
  have hfinL : Module.finrank K ↥L = m := by
    have hlin : LinearIndependent K e := by
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      have h0 : (0 : V) + (∑ i, a i • e i) + ∑ i, (0 : Fin m → K) i • f i
          = 0 := by simp [ha]
      have := (huniq 0 N.zero_mem a 0 h0).2.1
      rw [this]
      rfl
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  have hfinL' : Module.finrank K ↥L' = m := by
    have hlin : LinearIndependent K f := by
      rw [Fintype.linearIndependent_iff]
      intro b hb i
      have h0 : (0 : V) + (∑ i, (0 : Fin m → K) i • e i) +
          ∑ i, b i • f i = 0 := by simp [hb]
      have := (huniq 0 N.zero_mem 0 b h0).2.2
      rw [this]
      rfl
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  have hSeq : S = N ⊔ L ⊔ L' := by
    apply le_antisymm
    · intro x hxS
      obtain ⟨δ, hδ, a, b, rfl⟩ := hspan x hxS
      have hA : (∑ i, a i • e i) ∈ L := by
        rw [← hl_apply a, ← hrange_l]
        exact ⟨a, rfl⟩
      have hB : (∑ i, b i • f i) ∈ L' := by
        rw [← hl'_apply b, ← hrange_l']
        exact ⟨b, rfl⟩
      exact Submodule.add_mem_sup (Submodule.add_mem_sup hδ hA) hB
    · exact sup_le (sup_le hNS hLS) hL'S
  have hdisjNL : Disjoint N (L ⊔ L') := by
    rw [disjoint_iff_inf_le]
    intro x hx
    obtain ⟨hxN, hxLL⟩ := hx
    obtain ⟨u, huL, v, hvL', huv⟩ := Submodule.mem_sup.mp hxLL
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp huL
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hvL'
    have h0 : x + l (-a) + l' (-b) = 0 := by
      rw [hl_apply, hl'_apply]
      simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
      rw [ha, hb, ← huv]
      abel
    have hx0 := (huniq_l x hxN (-a) (-b) h0).1
    rw [Submodule.mem_bot]
    exact hx0
  have hdisjLL : Disjoint L L' := by
    rw [disjoint_iff_inf_le]
    intro x hx
    obtain ⟨hxL, hxL'⟩ := hx
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hxL
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hxL'
    have h0 : (0 : V) + l a + l' (-b) = 0 := by
      rw [hl_apply, hl'_apply]
      simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
      rw [ha, hb]
      simp
    have ha0 := (huniq_l 0 N.zero_mem a (-b) h0).2.1
    rw [Submodule.mem_bot]
    rw [← ha, ha0]
    simp
  have hfinS : Module.finrank K ↥S =
      Module.finrank K ↥N + 2 * m := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq N (L ⊔ L')
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq L L'
    rw [hdisjNL.eq_bot] at h1
    rw [hdisjLL.eq_bot] at h2
    simp only [Module.finrank_zero_of_subsingleton, add_zero] at h1 h2
    have hSeq2 : S = N ⊔ (L ⊔ L') := by
      rw [hSeq, sup_assoc]
    rw [hSeq2]
    omega
  have hisoL : ∀ x ∈ L, ∀ y ∈ L, Ω x y = 0 := by
    intro x hx y hy
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hy
    rw [← ha, ← hb, w460_omega_sum_sum]
    simp [hee]
  have hisoL' : ∀ x ∈ L', ∀ y ∈ L', Ω x y = 0 := by
    intro x hx y hy
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hy
    rw [← ha, ← hb, w460_omega_sum_sum]
    simp [hff]
  have hpair : ∀ a b, Ω (l a) (l' b) = ∑ i, a i * b i := by
    intro a b
    rw [hl_apply, hl'_apply, w460_omega_sum_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [hef]
    · intro j _ hji
      simp [hef, Ne.symm hji]
    · simp
  have hnondegL : ∀ x ∈ L, (∀ y ∈ L', Ω x y = 0) → x = 0 := by
    intro x hx h
    obtain ⟨a, rfl⟩ : ∃ a, l a = x := hrange_l.ge hx
    have ha : a = 0 := by
      funext i
      have h1 := h (l' (Pi.single i 1)) (by
        rw [← hrange_l']; exact ⟨_, rfl⟩)
      rw [hpair] at h1
      simp [Pi.single_apply] at h1
      exact h1
    rw [ha]
    simp
  have hnondegL' : ∀ y ∈ L', (∀ x ∈ L, Ω x y = 0) → y = 0 := by
    intro y hy h
    obtain ⟨b, rfl⟩ : ∃ b, l' b = y := hrange_l'.ge hy
    have hb : b = 0 := by
      funext i
      have h1 := h (l (Pi.single i 1)) (by
        rw [← hrange_l]; exact ⟨_, rfl⟩)
      rw [hpair] at h1
      simp [Pi.single_apply] at h1
      exact h1
    rw [hb]
    simp
  refine ⟨m, L, L', l, l', hLS, hL'S, hSeq, hdisjNL, hdisjLL,
    hfinL, hfinL', hfinS, hisoL, hisoL', hnondegL, hnondegL',
    hrange_l, hrange_l', hinj_l, hinj_l', hpair, ?_, ?_, ?_, huniq_l⟩
  · intro a b
    exact hisoL _ (by rw [← hrange_l]; exact ⟨a, rfl⟩) _
      (by rw [← hrange_l]; exact ⟨b, rfl⟩)
  · intro a b
    exact hisoL' _ (by rw [← hrange_l']; exact ⟨a, rfl⟩) _
      (by rw [← hrange_l']; exact ⟨b, rfl⟩)
  · intro x hxS
    obtain ⟨δ, hδ, a, b, hx⟩ := hspan x hxS
    exact ⟨δ, hδ, a, b, by rw [hx, hl_apply, hl'_apply]⟩

noncomputable def w460_kEnc {F : Type} [Field F] {n : ℕ} (q : ℕ) (C : QCode F n) : ℕ :=
  Module.finrank F ↥C - Module.finrank F ↥(C ⊓ qHerm q C)

noncomputable def w460_cEnc {F : Type} [Field F] {n : ℕ} (q : ℕ) (C : QCode F n) : ℕ :=
  n - Module.finrank F ↥C - Module.finrank F ↥(C ⊓ qHerm q C)

lemma w460_pow_pow {F : Type} [Field F] {q : ℕ}
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (x : F) :
    (x ^ q) ^ q = x := by
  rw [← pow_mul, ← pow_two]
  exact hpow x

lemma w460_sub_pow {F : Type} [Field F] {q : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q) (a b : F) :
    (a - b) ^ q = a ^ q - b ^ q := by
  have h : a - b = a + (-b) := by ring
  rw [h, hFrob, w404_neg_pow hFrob]
  ring

lemma w460_exists_K_decomp {F : Type} [Field F] {q : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ)
    (x : F) :
    ∃ a b : ↥(w404_Ksub hFrob), x = (a : F) + (b : F) * ξ := by
  have hd : ξ - ξ ^ q ≠ 0 := sub_ne_zero.mpr (Ne.symm hξ)
  set b : F := (x - x ^ q) / (ξ - ξ ^ q) with hb_def
  have hb_mem : b ^ q = b := by
    rw [hb_def, div_pow, w460_sub_pow hFrob, w460_sub_pow hFrob,
      w460_pow_pow hpow, w460_pow_pow hpow]
    rw [show x ^ q - x = -(x - x ^ q) by ring,
      show ξ ^ q - ξ = -(ξ - ξ ^ q) by ring, neg_div_neg_eq]
  have hb_eq : b * (ξ - ξ ^ q) = x - x ^ q := by
    rw [hb_def]
    exact div_mul_cancel₀ _ hd
  set a : F := x - b * ξ with ha_def
  have ha_mem : a ^ q = a := by
    rw [ha_def, w460_sub_pow hFrob, mul_pow, hb_mem]
    linear_combination hb_eq
  exact ⟨⟨a, ha_mem⟩, ⟨b, hb_mem⟩, by simp [ha_def]⟩

lemma w460_algebraMap_coe {F : Type} [Field F] (S : Subfield F)
    (a : ↥S) : algebraMap ↥S F a = (a : F) := rfl

lemma w460_finrank_K_F {F : Type} [Field F] {q : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ) :
    Module.finrank ↥(w404_Ksub hFrob) F = 2 := by
  have hlin : LinearIndependent ↥(w404_Ksub hFrob) ![1, ξ] := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    rw [Fin.sum_univ_two] at ha
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      at ha
    have ha' : (a 0 : F) + (a 1 : F) * ξ = 0 := by
      have h1 : a 0 • (1 : F) = (a 0 : F) := by
        simp only [Algebra.smul_def, w460_algebraMap_coe, mul_one]
      have h2 : a 1 • ξ = (a 1 : F) * ξ := by
        simp only [Algebra.smul_def, w460_algebraMap_coe]
      rw [h1, h2] at ha
      exact ha
    have ha'' : (a 0 : F) + (a 1 : F) * ξ ^ q = 0 := by
      have h := congrArg (fun y : F => y ^ q) ha'
      rw [hFrob, mul_pow, (a 0).2, (a 1).2, w404_zero_pow hFrob] at h
      exact h
    have hb1 : (a 1 : F) = 0 := by
      have hsub : (a 1 : F) * (ξ - ξ ^ q) = 0 := by
        linear_combination ha' - ha''
      rcases mul_eq_zero.mp hsub with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h).symm hξ
    have ha0 : (a 0 : F) = 0 := by
      rw [hb1, zero_mul, add_zero] at ha'
      exact ha'
    fin_cases i
    · exact Subtype.ext ha0
    · exact Subtype.ext hb1
  have hspan : ⊤ ≤ Submodule.span ↥(w404_Ksub hFrob)
      (Set.range ![1, ξ]) := by
    intro x _
    obtain ⟨a, b, hx⟩ := w460_exists_K_decomp hFrob hpow ξ hξ x
    rw [hx]
    have hform : (a : F) + (b : F) * ξ = a • (1 : F) + b • ξ := by
      simp only [Algebra.smul_def, w460_algebraMap_coe, mul_one]
    rw [hform]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩))
  have hbasis := Module.Basis.mk hlin hspan
  rw [Module.finrank_eq_card_basis hbasis, Fintype.card_fin]

lemma w460_finrank_restrictScalars {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ)
    (D : QCode F n) :
    Module.finrank ↥(w404_Ksub hFrob)
        ↥(D.restrictScalars ↥(w404_Ksub hFrob)) =
      2 * Module.finrank F ↥D := by
  classical
  set d := Module.finrank F ↥D with hd_def
  have hbasis : Module.Basis (Fin d) F ↥D :=
    Module.finBasisOfFinrankEq F ↥D rfl
  have e : ↥(D.restrictScalars ↥(w404_Ksub hFrob)) ≃ₗ[↥(w404_Ksub hFrob)]
      (Fin d →₀ F) :=
    { toFun := fun x => hbasis.repr ⟨x.1, x.2⟩
      invFun := fun y => ⟨(hbasis.repr.symm y).1, (hbasis.repr.symm y).2⟩
      map_add' := fun x y => by
        show hbasis.repr ⟨x.1 + y.1, _⟩ = _
        rw [show (⟨x.1 + y.1, D.add_mem x.2 y.2⟩ : ↥D) =
          ⟨x.1, x.2⟩ + ⟨y.1, y.2⟩ from rfl]
        exact map_add _ _ _
      map_smul' := fun r x => by
        show hbasis.repr ⟨(r • x).1, _⟩ = r • hbasis.repr ⟨x.1, x.2⟩
        have h1 : (⟨(r • x).1, (r • x).2⟩ : ↥D) =
            (r : F) • ⟨x.1, x.2⟩ := by
          apply Subtype.ext
          show (r • x).1 = ((r : F) • (⟨x.1, x.2⟩ : ↥D)).1
          funext i
          show ((r • x : Fin n → F)) i = (r : F) * x.1 i
          rw [w404_smul_apply hFrob]
        rw [h1, map_smul]
        ext i
        simp only [Finsupp.smul_apply, Algebra.smul_def,
          w460_algebraMap_coe, Algebra.algebraMap_self, RingHom.id_apply,
          smul_eq_mul]
      left_inv := fun x => by
        apply Subtype.ext
        show (hbasis.repr.symm (hbasis.repr ⟨x.1, x.2⟩)).1 = x.1
        simp
      right_inv := fun y => by
        show hbasis.repr ⟨(hbasis.repr.symm y).1, _⟩ = y
        rw [show (⟨(hbasis.repr.symm y).1, (hbasis.repr.symm y).2⟩ : ↥D) =
          hbasis.repr.symm y from rfl]
        simp }
  calc Module.finrank ↥(w404_Ksub hFrob)
        ↥(D.restrictScalars ↥(w404_Ksub hFrob))
      = Module.finrank ↥(w404_Ksub hFrob) (Fin d →₀ F) := e.finrank_eq
    _ = Module.finrank ↥(w404_Ksub hFrob) F *
        Module.finrank F (Fin d →₀ F) :=
        (Module.finrank_mul_finrank _ _ _).symm
    _ = 2 * d := by
        rw [w460_finrank_K_F hFrob hpow ξ hξ, Module.finrank_finsupp,
          Fintype.card_fin, Module.finrank_self, mul_one]

lemma w460_finrank_ambient {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ) :
    Module.finrank ↥(w404_Ksub hFrob) (Fin n → F) = 2 * n := by
  calc Module.finrank ↥(w404_Ksub hFrob) (Fin n → F)
      = Module.finrank ↥(w404_Ksub hFrob) F *
        Module.finrank F (Fin n → F) :=
        (Module.finrank_mul_finrank _ _ _).symm
    _ = 2 * n := by
        rw [w460_finrank_K_F hFrob hpow ξ hξ,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

lemma w460_finrank_qHerm {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ)
    (C : QCode F n) :
    Module.finrank F ↥(qHerm q C) = n - Module.finrank F ↥C := by
  haveI : FiniteDimensional ↥(w404_Ksub hFrob) (Fin n → F) :=
    Module.Finite.of_surjective
      (w459_tauSigmaEquiv hFrob hpow ξ hξ).symm.toLinearMap
      (w459_tauSigmaEquiv hFrob hpow ξ hξ).symm.surjective
  have horth := LinearMap.BilinForm.finrank_add_finrank_orthogonal
    (B := w459_omega hFrob hpow ξ) (w459_omega_isRefl hFrob hpow ξ)
    (C.restrictScalars ↥(w404_Ksub hFrob))
  rw [w459_omega_orthogonal_C hFrob hpow ξ hξ,
    LinearMap.BilinForm.orthogonal_top_eq_bot
      (w459_omega_nondegenerate hFrob hpow ξ hξ), inf_bot_eq] at horth
  have hbot : Module.finrank ↥(w404_Ksub hFrob)
      ↥(⊥ : Submodule ↥(w404_Ksub hFrob) (Fin n → F)) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hdimC := w460_finrank_restrictScalars hFrob hpow ξ hξ C
  have hdimB := w460_finrank_restrictScalars hFrob hpow ξ hξ (qHerm q C)
  have hamb := w460_finrank_ambient hFrob hpow ξ hξ (n := n)
  have h2 : 2 * Module.finrank F ↥C +
      2 * Module.finrank F ↥(qHerm q C) = 2 * n + 0 := by
    rw [← hdimC, ← hdimB, ← hamb, ← hbot]
    exact horth
  have hkC : Module.finrank F ↥C ≤ n := by
    have hle := Submodule.finrank_mono (le_top (a := C))
    have htop : Module.finrank F ↥(⊤ : QCode F n) = n := by
      rw [Submodule.topEquiv.finrank_eq,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rwa [htop] at hle
  omega

lemma w460_enc_dims {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ)
    (C : QCode F n) :
    w460_kEnc q C + Module.finrank F ↥(C ⊓ qHerm q C) =
        Module.finrank F ↥C ∧
      w460_cEnc q C + Module.finrank F ↥(C ⊓ qHerm q C) =
        n - Module.finrank F ↥C ∧
      w460_kEnc q C + w460_cEnc q C +
        2 * Module.finrank F ↥(C ⊓ qHerm q C) = n := by
  have hNleC : Module.finrank F ↥(C ⊓ qHerm q C) ≤
      Module.finrank F ↥C :=
    Submodule.finrank_mono inf_le_left
  have hNleB : Module.finrank F ↥(C ⊓ qHerm q C) ≤
      Module.finrank F ↥(qHerm q C) :=
    Submodule.finrank_mono inf_le_right
  rw [w460_finrank_qHerm hFrob hpow ξ hξ C] at hNleB
  have hkC : Module.finrank F ↥C ≤ n := by
    have hle := Submodule.finrank_mono (le_top (a := C))
    have htop : Module.finrank F ↥(⊤ : QCode F n) = n := by
      rw [Submodule.topEquiv.finrank_eq,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rwa [htop] at hle
  unfold w460_kEnc w460_cEnc
  omega

lemma w460_finrank_quotient_C {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ)
    (C : QCode F n) :
    Module.finrank ↥(w404_Ksub hFrob)
        (↥(C.restrictScalars ↥(w404_Ksub hFrob)) ⧸
          ((C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob)).comap
            (C.restrictScalars ↥(w404_Ksub hFrob)).subtype) =
      2 * w460_kEnc q C := by
  haveI : FiniteDimensional ↥(w404_Ksub hFrob) (Fin n → F) :=
    Module.Finite.of_surjective
      (w459_tauSigmaEquiv hFrob hpow ξ hξ).symm.toLinearMap
      (w459_tauSigmaEquiv hFrob hpow ξ hξ).symm.surjective
  have hNle : (C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob) ≤
      C.restrictScalars ↥(w404_Ksub hFrob) :=
    fun x hx => hx.1
  have h := Submodule.finrank_quotient_add_finrank
    (((C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob)).comap
      (C.restrictScalars ↥(w404_Ksub hFrob)).subtype)
  have hcomap := (Submodule.comapSubtypeEquivOfLe hNle).finrank_eq
  have hdimC := w460_finrank_restrictScalars hFrob hpow ξ hξ C
  have hdimN := w460_finrank_restrictScalars hFrob hpow ξ hξ
    (C ⊓ qHerm q C)
  have hNleC : Module.finrank F ↥(C ⊓ qHerm q C) ≤
      Module.finrank F ↥C :=
    Submodule.finrank_mono inf_le_left
  have e1 : Module.finrank ↥(w404_Ksub hFrob)
        (↥(C.restrictScalars ↥(w404_Ksub hFrob)) ⧸
          ((C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob)).comap
            (C.restrictScalars ↥(w404_Ksub hFrob)).subtype) +
      Module.finrank ↥(w404_Ksub hFrob)
        ↥(((C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob)).comap
          (C.restrictScalars ↥(w404_Ksub hFrob)).subtype) =
      Module.finrank ↥(w404_Ksub hFrob)
        ↥(C.restrictScalars ↥(w404_Ksub hFrob)) := h
  have e2 : Module.finrank ↥(w404_Ksub hFrob)
        ↥(((C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob)).comap
          (C.restrictScalars ↥(w404_Ksub hFrob)).subtype) =
      2 * Module.finrank F ↥(C ⊓ qHerm q C) :=
    hcomap.trans hdimN
  have e3 : Module.finrank ↥(w404_Ksub hFrob)
        ↥(C.restrictScalars ↥(w404_Ksub hFrob)) =
      2 * Module.finrank F ↥C := hdimC
  unfold w460_kEnc
  omega

lemma w460_finrank_quotient_B {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ)
    (C : QCode F n) :
    Module.finrank ↥(w404_Ksub hFrob)
        (↥((qHerm q C).restrictScalars ↥(w404_Ksub hFrob)) ⧸
          ((C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob)).comap
            ((qHerm q C).restrictScalars ↥(w404_Ksub hFrob)).subtype) =
      2 * w460_cEnc q C := by
  haveI : FiniteDimensional ↥(w404_Ksub hFrob) (Fin n → F) :=
    Module.Finite.of_surjective
      (w459_tauSigmaEquiv hFrob hpow ξ hξ).symm.toLinearMap
      (w459_tauSigmaEquiv hFrob hpow ξ hξ).symm.surjective
  have hNle : (C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob) ≤
      (qHerm q C).restrictScalars ↥(w404_Ksub hFrob) :=
    fun x hx => hx.2
  have h := Submodule.finrank_quotient_add_finrank
    (((C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob)).comap
      ((qHerm q C).restrictScalars ↥(w404_Ksub hFrob)).subtype)
  have hcomap := (Submodule.comapSubtypeEquivOfLe hNle).finrank_eq
  have hdimB := w460_finrank_restrictScalars hFrob hpow ξ hξ (qHerm q C)
  have hdimN := w460_finrank_restrictScalars hFrob hpow ξ hξ
    (C ⊓ qHerm q C)
  have hfinB := w460_finrank_qHerm hFrob hpow ξ hξ C
  have hNleB : Module.finrank F ↥(C ⊓ qHerm q C) ≤
      Module.finrank F ↥(qHerm q C) :=
    Submodule.finrank_mono inf_le_right
  rw [w460_finrank_qHerm hFrob hpow ξ hξ C] at hNleB
  have hkC : Module.finrank F ↥C ≤ n := by
    have hle := Submodule.finrank_mono (le_top (a := C))
    have htop : Module.finrank F ↥(⊤ : QCode F n) = n := by
      rw [Submodule.topEquiv.finrank_eq,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rwa [htop] at hle
  have e1 : Module.finrank ↥(w404_Ksub hFrob)
        (↥((qHerm q C).restrictScalars ↥(w404_Ksub hFrob)) ⧸
          ((C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob)).comap
            ((qHerm q C).restrictScalars ↥(w404_Ksub hFrob)).subtype) +
      Module.finrank ↥(w404_Ksub hFrob)
        ↥(((C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob)).comap
          ((qHerm q C).restrictScalars ↥(w404_Ksub hFrob)).subtype) =
      Module.finrank ↥(w404_Ksub hFrob)
        ↥((qHerm q C).restrictScalars ↥(w404_Ksub hFrob)) := h
  have e2 : Module.finrank ↥(w404_Ksub hFrob)
        ↥(((C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob)).comap
          ((qHerm q C).restrictScalars ↥(w404_Ksub hFrob)).subtype) =
      2 * Module.finrank F ↥(C ⊓ qHerm q C) :=
    hcomap.trans hdimN
  have e3 : Module.finrank ↥(w404_Ksub hFrob)
        ↥((qHerm q C).restrictScalars ↥(w404_Ksub hFrob)) =
      2 * (n - Module.finrank F ↥C) := by
    rw [← hfinB]
    exact hdimB
  unfold w460_cEnc
  omega

theorem w460_lagrangian_splitting {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ)
    (C : QCode F n) :
    ∃ (L L' R R' : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
      (l l' : (Fin (w460_kEnc q C) → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
        (Fin n → F))
      (r r' : (Fin (w460_cEnc q C) → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
        (Fin n → F)),
      L ≤ C.restrictScalars ↥(w404_Ksub hFrob) ∧
      L' ≤ C.restrictScalars ↥(w404_Ksub hFrob) ∧
      C.restrictScalars ↥(w404_Ksub hFrob) =
        (C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob) ⊔ L ⊔ L' ∧
      Disjoint ((C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob))
        (L ⊔ L') ∧
      Disjoint L L' ∧
      Module.finrank ↥(w404_Ksub hFrob) ↥L = w460_kEnc q C ∧
      Module.finrank ↥(w404_Ksub hFrob) ↥L' = w460_kEnc q C ∧
      (∀ x ∈ L, ∀ y ∈ L, w459_omega hFrob hpow ξ x y = 0) ∧
      (∀ x ∈ L', ∀ y ∈ L', w459_omega hFrob hpow ξ x y = 0) ∧
      (∀ x ∈ L, (∀ y ∈ L', w459_omega hFrob hpow ξ x y = 0) → x = 0) ∧
      (∀ y ∈ L', (∀ x ∈ L, w459_omega hFrob hpow ξ x y = 0) → y = 0) ∧
      LinearMap.range l = L ∧ LinearMap.range l' = L' ∧
      Function.Injective l ∧ Function.Injective l' ∧
      (∀ a b, w459_omega hFrob hpow ξ (l a) (l' b) = ∑ i, a i * b i) ∧
      (∀ a b, w459_omega hFrob hpow ξ (l a) (l b) = 0) ∧
      (∀ a b, w459_omega hFrob hpow ξ (l' a) (l' b) = 0) ∧
      (∀ x ∈ C.restrictScalars ↥(w404_Ksub hFrob),
        ∃ δ ∈ (C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob),
          ∃ a b, x = δ + l a + l' b) ∧
      (∀ δ ∈ (C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob),
        ∀ a b, δ + l a + l' b = 0 → δ = 0 ∧ a = 0 ∧ b = 0) ∧
      R ≤ (qHerm q C).restrictScalars ↥(w404_Ksub hFrob) ∧
      R' ≤ (qHerm q C).restrictScalars ↥(w404_Ksub hFrob) ∧
      (qHerm q C).restrictScalars ↥(w404_Ksub hFrob) =
        (C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob) ⊔ R ⊔ R' ∧
      Disjoint ((C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob))
        (R ⊔ R') ∧
      Disjoint R R' ∧
      Module.finrank ↥(w404_Ksub hFrob) ↥R = w460_cEnc q C ∧
      Module.finrank ↥(w404_Ksub hFrob) ↥R' = w460_cEnc q C ∧
      (∀ x ∈ R, ∀ y ∈ R, w459_omega hFrob hpow ξ x y = 0) ∧
      (∀ x ∈ R', ∀ y ∈ R', w459_omega hFrob hpow ξ x y = 0) ∧
      (∀ x ∈ R, (∀ y ∈ R', w459_omega hFrob hpow ξ x y = 0) → x = 0) ∧
      (∀ y ∈ R', (∀ x ∈ R, w459_omega hFrob hpow ξ x y = 0) → y = 0) ∧
      LinearMap.range r = R ∧ LinearMap.range r' = R' ∧
      Function.Injective r ∧ Function.Injective r' ∧
      (∀ a b, w459_omega hFrob hpow ξ (r a) (r' b) = ∑ i, a i * b i) ∧
      (∀ a b, w459_omega hFrob hpow ξ (r a) (r b) = 0) ∧
      (∀ a b, w459_omega hFrob hpow ξ (r' a) (r' b) = 0) ∧
      (∀ x ∈ (qHerm q C).restrictScalars ↥(w404_Ksub hFrob),
        ∃ δ ∈ (C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob),
          ∃ a b, x = δ + r a + r' b) ∧
      (∀ δ ∈ (C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob),
        ∀ a b, δ + r a + r' b = 0 → δ = 0 ∧ a = 0 ∧ b = 0) := by
  haveI : FiniteDimensional ↥(w404_Ksub hFrob) (Fin n → F) :=
    Module.Finite.of_surjective
      (w459_tauSigmaEquiv hFrob hpow ξ hξ).symm.toLinearMap
      (w459_tauSigmaEquiv hFrob hpow ξ hξ).symm.surjective
  have hradC : ∀ x ∈ C.restrictScalars ↥(w404_Ksub hFrob),
      (∀ y ∈ C.restrictScalars ↥(w404_Ksub hFrob),
        w459_omega hFrob hpow ξ x y = 0) ↔
        x ∈ (C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob) := by
    intro x hx
    have h := Submodule.ext_iff.mp (w459_rad_C hFrob hpow ξ hξ C) x
    constructor
    · intro horth
      exact h.mp ⟨hx, horth⟩
    · intro hxN
      exact (h.mpr hxN).2
  have hradB : ∀ x ∈ (qHerm q C).restrictScalars ↥(w404_Ksub hFrob),
      (∀ y ∈ (qHerm q C).restrictScalars ↥(w404_Ksub hFrob),
        w459_omega hFrob hpow ξ x y = 0) ↔
        x ∈ (C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob) := by
    intro x hx
    have h := Submodule.ext_iff.mp (w459_rad_B hFrob hpow ξ hξ C) x
    constructor
    · intro horth
      exact h.mp ⟨hx, horth⟩
    · intro hxN
      exact (h.mpr hxN).2
  obtain ⟨m, L, L', l, l', hLS, hL'S, hSeq, hdisjNL, hdisjLL,
    hfinL, hfinL', hfinS, hisoL, hisoL', hnondegL, hnondegL',
    hrange_l, hrange_l', hinj_l, hinj_l', hpair, hiso_l, hiso_l',
    hspanC, huniqC⟩ :=
    w460_lagrangian_of_rad (w459_omega hFrob hpow ξ)
      (w459_omega_self hFrob hpow ξ)
      (C.restrictScalars ↥(w404_Ksub hFrob))
      ((C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob))
      (fun x hx => hx.1) hradC
  obtain ⟨m', R, R', r, r', hRS, hR'S, hSeqB, hdisjNR, hdisjRR,
    hfinR, hfinR', hfinSB, hisoR, hisoR', hnondegR, hnondegR',
    hrange_r, hrange_r', hinj_r, hinj_r', hpairB, hiso_r, hiso_r',
    hspanB, huniqB⟩ :=
    w460_lagrangian_of_rad (w459_omega hFrob hpow ξ)
      (w459_omega_self hFrob hpow ξ)
      ((qHerm q C).restrictScalars ↥(w404_Ksub hFrob))
      ((C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob))
      (fun x hx => hx.2) hradB
  have hdimC : Module.finrank ↥(w404_Ksub hFrob)
      ↥(C.restrictScalars ↥(w404_Ksub hFrob)) =
      2 * Module.finrank F ↥C :=
    w460_finrank_restrictScalars hFrob hpow ξ hξ C
  have hdimB : Module.finrank ↥(w404_Ksub hFrob)
      ↥((qHerm q C).restrictScalars ↥(w404_Ksub hFrob)) =
      2 * (n - Module.finrank F ↥C) := by
    rw [w460_finrank_restrictScalars hFrob hpow ξ hξ (qHerm q C),
      w460_finrank_qHerm hFrob hpow ξ hξ C]
  have hdimN : Module.finrank ↥(w404_Ksub hFrob)
      ↥((C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob)) =
      2 * Module.finrank F ↥(C ⊓ qHerm q C) :=
    w460_finrank_restrictScalars hFrob hpow ξ hξ (C ⊓ qHerm q C)
  have hNleC : Module.finrank F ↥(C ⊓ qHerm q C) ≤
      Module.finrank F ↥C :=
    Submodule.finrank_mono inf_le_left
  have hNleB : Module.finrank F ↥(C ⊓ qHerm q C) ≤
      n - Module.finrank F ↥C := by
    have h := Submodule.finrank_mono (s := C ⊓ qHerm q C)
      (t := qHerm q C) inf_le_right
    rwa [w460_finrank_qHerm hFrob hpow ξ hξ C] at h
  have eC : 2 * Module.finrank F ↥C =
      2 * Module.finrank F ↥(C ⊓ qHerm q C) + 2 * m := by
    rw [← hdimC, ← hdimN]
    exact hfinS
  have eB : 2 * (n - Module.finrank F ↥C) =
      2 * Module.finrank F ↥(C ⊓ qHerm q C) + 2 * m' := by
    rw [← hdimB, ← hdimN]
    exact hfinSB
  have hm : m = w460_kEnc q C := by
    unfold w460_kEnc
    omega
  have hm' : m' = w460_cEnc q C := by
    unfold w460_cEnc
    omega
  subst hm
  subst hm'
  exact ⟨L, L', R, R', l, l', r, r', hLS, hL'S, hSeq, hdisjNL, hdisjLL,
    hfinL, hfinL', hisoL, hisoL', hnondegL, hnondegL', hrange_l,
    hrange_l', hinj_l, hinj_l', hpair, hiso_l, hiso_l', hspanC, huniqC,
    hRS, hR'S, hSeqB, hdisjNR, hdisjRR, hfinR, hfinR', hisoR, hisoR',
    hnondegR, hnondegR', hrange_r, hrange_r', hinj_r, hinj_r', hpairB,
    hiso_r, hiso_r', hspanB, huniqB⟩

open scoped Classical

lemma w325_nontrivialChar {F : Type} [Field F] [Fintype F] {q : ℕ}
    (hq : IsPrimePow q) (hc : Fintype.card F = q ^ 2) :
    ∃ K : Subfield F, (∀ y : F, y ∈ K ↔ y ^ q = y) ∧
      ∃ χ : AddChar ↥K ℂ, χ ≠ 1 := by
  obtain ⟨p, e, hp, he, rfl⟩ := hq
  classical
  have hp' : p.Prime := Nat.prime_iff.mpr hp
  haveI : Fact p.Prime := ⟨hp'⟩
  have hq2 : 2 ≤ p ^ e :=
    calc 2 ≤ p := hp'.two_le
      _ ≤ p ^ e := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he) p
  have hq2' : 1 < p ^ e := by omega
  have hqne : p ^ e ≠ 0 := pow_ne_zero e hp'.ne_zero

  haveI : CharP F (ringChar F) := ringChar.charP F
  have hrc : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  obtain ⟨m, -, hcard⟩ := FiniteField.card F (ringChar F)
  have hcard2 : (p ^ e) ^ 2 = (ringChar F) ^ (m : ℕ) := by
    rw [← hc]; exact hcard
  have hm : (m : ℕ) ≠ 0 := Nat.pos_iff_ne_zero.mp m.pos
  have hdvd : ringChar F ∣ p := by
    have h1 : ringChar F ∣ (p ^ e) ^ 2 := by
      rw [hcard2]
      exact dvd_pow_self _ hm
    exact hrc.dvd_of_dvd_pow (hrc.dvd_of_dvd_pow h1)
  have hpe : p = ringChar F := (hp'.dvd_iff_eq hrc.ne_one).mp hdvd
  haveI : CharP F p := by
    rw [hpe]; exact ringChar.charP F
  have hadd : ∀ a b : F, (a + b) ^ (p ^ e) = a ^ (p ^ e) + b ^ (p ^ e) :=
    fun a b => add_pow_char_pow a b p e

  let K : Subfield F :=
    { carrier := {z | z ^ (p ^ e) = z}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [mul_pow, ha, hb]
      one_mem' := by
        simp only [Set.mem_ofPred_eq]
        exact one_pow _
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [hadd, ha, hb]
      zero_mem' := by
        simp only [Set.mem_ofPred_eq]
        exact zero_pow hqne
      neg_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have h0 : (-a + a) ^ (p ^ e) = 0 := by
          rw [neg_add_cancel]
          exact zero_pow hqne
        rw [hadd] at h0
        rw [ha] at h0
        exact eq_neg_of_add_eq_zero_left h0
      inv_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [inv_pow, ha] }
  refine ⟨K, fun y => Iff.rfl, ?_⟩

  refine ⟨AddChar.FiniteField.primitiveChar_to_Complex ↥K, ?_⟩
  intro h
  have hprim := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive ↥K
  have e : AddChar.mulShift (AddChar.FiniteField.primitiveChar_to_Complex ↥K) 1 =
      AddChar.FiniteField.primitiveChar_to_Complex ↥K := by
    ext x
    simp
  have h1 : AddChar.mulShift (AddChar.FiniteField.primitiveChar_to_Complex ↥K) 1 = 1 := by
    rw [e, h]
  exact hprim one_ne_zero h1

lemma w444_exists_chiK {F : Type} [Field F] [Fintype F] {q : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hq : IsPrimePow q) (hc : Fintype.card F = q ^ 2) :
    ∃ χK : AddChar ↥(w404_Ksub hFrob) ℂ, χK ≠ 1 := by
  obtain ⟨K, hK, χK, hχK⟩ := w325_nontrivialChar hq hc
  have hKeq : K = w404_Ksub hFrob := by
    ext y
    exact hK y
  subst hKeq
  exact ⟨χK, hχK⟩

def w461_dot {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (u x : Fin n → ↥(w404_Ksub hFrob)) : ↥(w404_Ksub hFrob) :=
  ∑ i, u i * x i

lemma w461_dot_eq {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (u x : Fin n → ↥(w404_Ksub hFrob)) :
    w461_dot hFrob u x = w397_dot u x := by
  rw [w461_dot, w397_dot_apply]

lemma w461_dot_add_left {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (u u' x : Fin n → ↥(w404_Ksub hFrob)) :
    w461_dot hFrob (u + u') x =
      w461_dot hFrob u x + w461_dot hFrob u' x := by
  simp only [w461_dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma w461_dot_add_right {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (u x x' : Fin n → ↥(w404_Ksub hFrob)) :
    w461_dot hFrob u (x + x') =
      w461_dot hFrob u x + w461_dot hFrob u x' := by
  simp only [w461_dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma w461_dot_sub_right {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (u x x' : Fin n → ↥(w404_Ksub hFrob)) :
    w461_dot hFrob u (x - x') =
      w461_dot hFrob u x - w461_dot hFrob u x' := by
  simp only [w461_dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma w461_dot_neg_left {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (u x : Fin n → ↥(w404_Ksub hFrob)) :
    w461_dot hFrob (-u) x = -w461_dot hFrob u x := by
  simp only [w461_dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma w461_dot_neg_right {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (u x : Fin n → ↥(w404_Ksub hFrob)) :
    w461_dot hFrob u (-x) = -w461_dot hFrob u x := by
  simp only [w461_dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma w461_dot_zero_left {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (x : Fin n → ↥(w404_Ksub hFrob)) :
    w461_dot hFrob 0 x = 0 := by
  simp [w461_dot]

def w461_weyl {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (w : Fin n → F) :
    ((Fin n → ↥(w404_Ksub hFrob)) → ℂ) →ₗ[ℂ]
      ((Fin n → ↥(w404_Ksub hFrob)) → ℂ) where
  toFun f := fun x =>
    χ (w461_dot hFrob (w459_sigma hFrob hpow ξ w) x) *
      f (x - w459_tau hFrob hpow w)
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, mul_add]
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma w461_weyl_apply {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (w : Fin n → F)
    (f : (Fin n → ↥(w404_Ksub hFrob)) → ℂ)
    (x : Fin n → ↥(w404_Ksub hFrob)) :
    w461_weyl hFrob hpow ξ χ w f x =
      χ (w461_dot hFrob (w459_sigma hFrob hpow ξ w) x) *
        f (x - w459_tau hFrob hpow w) := rfl

lemma w461_weyl_zero {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) :
    w461_weyl (n := n) hFrob hpow ξ χ 0 = LinearMap.id := by
  ext f x
  rw [w461_weyl_apply]
  simp [w461_dot_zero_left]

theorem w461_weyl_mul {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (w w' : Fin n → F) :
    (w461_weyl hFrob hpow ξ χ w) ∘ₗ (w461_weyl hFrob hpow ξ χ w') =
      χ (-(w461_dot hFrob (w459_sigma hFrob hpow ξ w')
        (w459_tau hFrob hpow w))) •
        w461_weyl hFrob hpow ξ χ (w + w') := by
  ext f x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, w461_weyl_apply]
  have e1 : χ (w461_dot hFrob (w459_sigma hFrob hpow ξ (w + w')) x) =
      χ (w461_dot hFrob (w459_sigma hFrob hpow ξ w) x) *
        χ (w461_dot hFrob (w459_sigma hFrob hpow ξ w') x) := by
    rw [map_add, w461_dot_add_left, AddChar.map_add_eq_mul]
  have e2 : χ (w461_dot hFrob (w459_sigma hFrob hpow ξ w')
        (x - w459_tau hFrob hpow w)) =
      χ (w461_dot hFrob (w459_sigma hFrob hpow ξ w') x) *
        χ (-(w461_dot hFrob (w459_sigma hFrob hpow ξ w')
          (w459_tau hFrob hpow w))) := by
    rw [w461_dot_sub_right, sub_eq_add_neg, AddChar.map_add_eq_mul]
  have e3 : x - w459_tau hFrob hpow w - w459_tau hFrob hpow w' =
      x - w459_tau hFrob hpow (w + w') := by
    rw [map_add]
    abel
  rw [e2, e3, e1]
  ring

theorem w461_weyl_comm {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (w w' : Fin n → F) :
    (w461_weyl hFrob hpow ξ χ w) ∘ₗ (w461_weyl hFrob hpow ξ χ w') =
      χ (w459_omega hFrob hpow ξ w w') •
        ((w461_weyl hFrob hpow ξ χ w') ∘ₗ
          (w461_weyl hFrob hpow ξ χ w)) := by
  rw [w461_weyl_mul, w461_weyl_mul, smul_smul,
    add_comm w' w]
  congr 1
  rw [← AddChar.map_add_eq_mul, w459_omega_apply]
  congr 1
  simp only [w461_dot]
  ring

theorem w461_weyl_inv_left {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (w : Fin n → F) :
    (χ (-(w461_dot hFrob (w459_sigma hFrob hpow ξ w)
        (w459_tau hFrob hpow w))) • w461_weyl hFrob hpow ξ χ (-w)) ∘ₗ
      (w461_weyl hFrob hpow ξ χ w) = LinearMap.id := by
  rw [LinearMap.smul_comp, w461_weyl_mul]
  have hτ : w459_tau hFrob hpow (-w) = -w459_tau hFrob hpow w :=
    map_neg _ _
  rw [hτ, w461_dot_neg_right, neg_neg, neg_add_cancel,
    w461_weyl_zero, smul_smul, ← AddChar.map_add_eq_mul, neg_add_cancel]
  simp

theorem w461_weyl_inv_right {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (w : Fin n → F) :
    (w461_weyl hFrob hpow ξ χ w) ∘ₗ
      (χ (-(w461_dot hFrob (w459_sigma hFrob hpow ξ w)
        (w459_tau hFrob hpow w))) • w461_weyl hFrob hpow ξ χ (-w)) =
      LinearMap.id := by
  rw [LinearMap.comp_smul, w461_weyl_mul]
  have hσ : w459_sigma hFrob hpow ξ (-w) =
      -w459_sigma hFrob hpow ξ w := map_neg _ _
  rw [hσ, w461_dot_neg_left, neg_neg, add_neg_cancel,
    w461_weyl_zero, smul_smul, ← AddChar.map_add_eq_mul, neg_add_cancel]
  simp

noncomputable def w461_inner {F : Type} [Field F] [Fintype F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (f g : (Fin n → ↥(w404_Ksub hFrob)) → ℂ) : ℂ :=
  ∑ x, (starRingEnd ℂ) (f x) * g x

theorem w461_inner_weyl {F : Type} [Field F] [Fintype F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (w : Fin n → F)
    (f g : (Fin n → ↥(w404_Ksub hFrob)) → ℂ) :
    w461_inner hFrob (w461_weyl hFrob hpow ξ χ w f)
        (w461_weyl hFrob hpow ξ χ w g) =
      w461_inner hFrob f g := by
  have hχ1 : ∀ a : ↥(w404_Ksub hFrob),
      (starRingEnd ℂ) (χ a) * χ a = 1 := by
    intro a
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    simp
  let e : (Fin n → ↥(w404_Ksub hFrob)) ≃
      (Fin n → ↥(w404_Ksub hFrob)) :=
    { toFun := fun x => x - w459_tau hFrob hpow w,
      invFun := fun x => x + w459_tau hFrob hpow w,
      left_inv := fun x => sub_add_cancel x _,
      right_inv := fun x => add_sub_cancel_right x _ }
  rw [w461_inner, w461_inner, ← Equiv.sum_comp e
    (fun y => (starRingEnd ℂ) (f y) * g y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [w461_weyl_apply, w461_weyl_apply, map_mul]
  calc (starRingEnd ℂ)
        (χ (w461_dot hFrob (w459_sigma hFrob hpow ξ w) x)) *
        (starRingEnd ℂ) (f (x - w459_tau hFrob hpow w)) *
        (χ (w461_dot hFrob (w459_sigma hFrob hpow ξ w) x) *
          g (x - w459_tau hFrob hpow w))
      = ((starRingEnd ℂ)
          (χ (w461_dot hFrob (w459_sigma hFrob hpow ξ w) x)) *
          χ (w461_dot hFrob (w459_sigma hFrob hpow ξ w) x)) *
          ((starRingEnd ℂ) (f (x - w459_tau hFrob hpow w)) *
            g (x - w459_tau hFrob hpow w)) := by ring
    _ = (starRingEnd ℂ) (f (x - w459_tau hFrob hpow w)) *
          g (x - w459_tau hFrob hpow w) := by
        rw [hχ1, one_mul]

theorem w461_weyl_norm_sq {F : Type} [Field F] [Fintype F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (w : Fin n → F)
    (f : (Fin n → ↥(w404_Ksub hFrob)) → ℂ) :
    (∑ x, ‖w461_weyl hFrob hpow ξ χ w f x‖ ^ 2) =
      ∑ x, ‖f x‖ ^ 2 := by
  let e : (Fin n → ↥(w404_Ksub hFrob)) ≃
      (Fin n → ↥(w404_Ksub hFrob)) :=
    { toFun := fun x => x - w459_tau hFrob hpow w,
      invFun := fun x => x + w459_tau hFrob hpow w,
      left_inv := fun x => sub_add_cancel x _,
      right_inv := fun x => add_sub_cancel_right x _ }
  rw [← Equiv.sum_comp e (fun y => ‖f y‖ ^ 2)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [w461_weyl_apply, norm_mul, AddChar.norm_apply, one_mul]
  rfl

theorem w461_inner_weyl_adjoint {F : Type} [Field F] [Fintype F]
    {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (w : Fin n → F)
    (f g : (Fin n → ↥(w404_Ksub hFrob)) → ℂ) :
    w461_inner hFrob (w461_weyl hFrob hpow ξ χ w f) g =
      w461_inner hFrob f
        ((χ (-(w461_dot hFrob (w459_sigma hFrob hpow ξ w)
            (w459_tau hFrob hpow w))) •
          w461_weyl hFrob hpow ξ χ (-w)) g) := by
  have hχconj : ∀ a : ↥(w404_Ksub hFrob),
      (starRingEnd ℂ) (χ a) = χ (-a) := by
    intro a
    rw [← AddChar.map_neg_eq_conj]
  let e : (Fin n → ↥(w404_Ksub hFrob)) ≃
      (Fin n → ↥(w404_Ksub hFrob)) :=
    { toFun := fun x => x + w459_tau hFrob hpow w,
      invFun := fun x => x - w459_tau hFrob hpow w,
      left_inv := fun x => add_sub_cancel_right x _,
      right_inv := fun x => sub_add_cancel x _ }
  rw [w461_inner, w461_inner,
    ← Equiv.sum_comp e (fun x =>
      (starRingEnd ℂ) (w461_weyl hFrob hpow ξ χ w f x) * g x)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : e y = y + w459_tau hFrob hpow w := rfl
  rw [he]
  have hσ : w459_sigma hFrob hpow ξ (-w) =
      -w459_sigma hFrob hpow ξ w := map_neg _ _
  have hτ : w459_tau hFrob hpow (-w) = -w459_tau hFrob hpow w :=
    map_neg _ _
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    w461_weyl_apply, hσ, hτ,
    w461_dot_neg_left, sub_neg_eq_add]
  rw [map_mul, hχconj, w461_dot_add_right, neg_add,
    AddChar.map_add_eq_mul, add_sub_cancel_right]
  ring

lemma w461_sum_chi_dot {F : Type} [Field F] [Fintype F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (hχ : χ ≠ 1)
    (u : Fin n → ↥(w404_Ksub hFrob)) :
    (∑ x, χ (w461_dot hFrob u x)) =
      if u = 0 then (Fintype.card (Fin n → ↥(w404_Ksub hFrob)) : ℂ)
      else 0 := by
  by_cases hu : u = 0
  · rw [if_pos hu, hu]
    simp [w461_dot_zero_left]
  · rw [if_neg hu]
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hu (funext h)
    obtain ⟨a, ha⟩ : ∃ a, χ a ≠ 1 := by
      by_contra h
      push_neg at h
      exact hχ (by ext a; simp [h a])
    set t : Fin n → ↥(w404_Ksub hFrob) := Pi.single i (a / u i) with ht
    have hdot : w461_dot hFrob u t = a := by
      rw [w461_dot, ht]
      have hterm : ∀ x : Fin n,
          u x * (Pi.single i (a / u i) : Fin n → ↥(w404_Ksub hFrob)) x =
            if x = i then u i * (a / u i) else 0 := by
        intro x
        by_cases hx : x = i <;> simp [Pi.single_apply, hx]
      rw [Finset.sum_congr rfl (fun x _ => hterm x)]
      simp [mul_div_cancel₀ a hi]
    let e : (Fin n → ↥(w404_Ksub hFrob)) ≃
        (Fin n → ↥(w404_Ksub hFrob)) :=
      { toFun := fun x => x + t,
        invFun := fun x => x - t,
        left_inv := fun x => add_sub_cancel_right x _,
        right_inv := fun x => sub_add_cancel x _ }
    have hshift : (∑ x, χ (w461_dot hFrob u x)) =
        χ a * ∑ x, χ (w461_dot hFrob u x) := by
      calc (∑ x, χ (w461_dot hFrob u x))
          = ∑ x, χ (w461_dot hFrob u (x + t)) :=
            (Equiv.sum_comp e (fun x => χ (w461_dot hFrob u x))).symm
        _ = ∑ x, χ a * χ (w461_dot hFrob u x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [w461_dot_add_right, hdot, AddChar.map_add_eq_mul,
              mul_comm]
        _ = χ a * ∑ x, χ (w461_dot hFrob u x) := by
            rw [Finset.mul_sum]
    have h0 : (1 - χ a) * (∑ x, χ (w461_dot hFrob u x)) = 0 := by
      linear_combination hshift
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd (sub_eq_zero.mp h1).symm ha
    · exact h1

theorem w461_trace_weyl {F : Type} [Field F] [Fintype F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (hχ : χ ≠ 1)
    (hcard : Fintype.card ↥(w404_Ksub hFrob) = q) (w : Fin n → F) :
    LinearMap.trace ℂ ((Fin n → ↥(w404_Ksub hFrob)) → ℂ)
        (w461_weyl hFrob hpow ξ χ w) =
      if w = 0 then (q : ℂ) ^ n else 0 := by
  classical
  have hdiag : LinearMap.trace ℂ ((Fin n → ↥(w404_Ksub hFrob)) → ℂ)
        (w461_weyl hFrob hpow ξ χ w) =
      ∑ x, χ (w461_dot hFrob (w459_sigma hFrob hpow ξ w) x) *
        (Pi.single x (1 : ℂ) : (Fin n → ↥(w404_Ksub hFrob)) → ℂ)
          (x - w459_tau hFrob hpow w) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ
      (Pi.basisFun ℂ (Fin n → ↥(w404_Ksub hFrob)))]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
      Pi.basisFun_repr, Pi.basisFun_apply, w461_weyl_apply]
  rw [hdiag]
  by_cases hw : w = 0
  · rw [if_pos hw, hw]
    simp only [map_zero, w461_dot_zero_left]
    simp [hcard]
  · rw [if_neg hw]
    by_cases hτ : w459_tau hFrob hpow w = 0
    · have hσ : w459_sigma hFrob hpow ξ w ≠ 0 := by
        intro hσ0
        apply hw
        have h := (w459_tauSigmaEquiv hFrob hpow ξ hξ).injective
          (a₁ := w) (a₂ := 0) (by
            show (w459_tau hFrob hpow w, w459_sigma hFrob hpow ξ w) =
              (w459_tau hFrob hpow 0, w459_sigma hFrob hpow ξ 0)
            simp [hτ, hσ0])
        exact h
      have hterm : ∀ x : Fin n → ↥(w404_Ksub hFrob),
          χ (w461_dot hFrob (w459_sigma hFrob hpow ξ w) x) *
            (Pi.single x (1 : ℂ) : (Fin n → ↥(w404_Ksub hFrob)) → ℂ)
          (x - w459_tau hFrob hpow w) =
          χ (w461_dot hFrob (w459_sigma hFrob hpow ξ w) x) := by
        intro x
        rw [hτ, sub_zero]
        simp
      rw [Finset.sum_congr rfl (fun x _ => hterm x),
        w461_sum_chi_dot hFrob χ hχ, if_neg hσ]
    · refine Finset.sum_eq_zero fun x _ => ?_
      have hne : x - w459_tau hFrob hpow w ≠ x := by
        intro h
        apply hτ
        have h2 := congrArg (· - x) h
        simpa using h2.symm
      simp [Pi.single_apply, hne]

theorem w461_trace_weyl_adjoint_mul {F : Type} [Field F] [Fintype F]
    {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (hχ : χ ≠ 1)
    (hcard : Fintype.card ↥(w404_Ksub hFrob) = q) (w w' : Fin n → F) :
    LinearMap.trace ℂ ((Fin n → ↥(w404_Ksub hFrob)) → ℂ)
        ((χ (-(w461_dot hFrob (w459_sigma hFrob hpow ξ w)
            (w459_tau hFrob hpow w))) • w461_weyl hFrob hpow ξ χ (-w)) ∘ₗ
          (w461_weyl hFrob hpow ξ χ w')) =
      if w = w' then (q : ℂ) ^ n else 0 := by
  rw [LinearMap.smul_comp, w461_weyl_mul]
  have hτ : w459_tau hFrob hpow (-w) = -w459_tau hFrob hpow w :=
    map_neg _ _
  rw [hτ, w461_dot_neg_right, neg_neg]
  have hsub : -w + w' = w' - w := by abel
  rw [hsub]
  simp only [map_smul, smul_eq_mul]
  by_cases hww : w = w'
  · subst hww
    rw [if_pos rfl, sub_self,
      w461_trace_weyl hFrob hpow ξ hξ χ hχ hcard, if_pos rfl,
      ← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel]
    simp
  · rw [if_neg hww,
      w461_trace_weyl hFrob hpow ξ hξ χ hχ hcard,
      if_neg (sub_ne_zero.mpr (Ne.symm hww)), mul_zero, mul_zero]

def w462_cast {K : Type} [Field K] (p : ℕ) [CharP K p] : ZMod p →+* K :=
  ZMod.castHom (dvd_refl p) K

lemma w462_gamma_one {K : Type} [Field K] [Finite K] {p : ℕ} [CharP K p]
    (hp : p.Prime) (χ : AddChar K ℂ) (c : K) :
    ∃ γ : ZMod p → ℂ, (∀ α, ‖γ α‖ = 1) ∧
      ∀ α β, γ (α + β) = γ α * γ β *
        χ (w462_cast p α * w462_cast p β * c) := by
  by_cases h2 : (2 : K) = 0
  · have hp2 : p = 2 := by
      have hdvd : p ∣ 2 := by
        have h : ((2 : ℕ) : K) = 0 := by exact_mod_cast h2
        exact (CharP.cast_eq_zero_iff K p 2).mp h
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
    subst hp2
    obtain ⟨t, ht⟩ := IsAlgClosed.isSquare (χ c)
    have hχc : χ c * χ c = 1 := by
      rw [← AddChar.map_add_eq_mul]
      have hcc : c + c = 0 := by
        rw [← two_mul, h2, zero_mul]
      rw [hcc, AddChar.map_zero_eq_one]
    have ht_norm : ‖t‖ = 1 := by
      have hnorm : ‖t‖ * ‖t‖ = 1 := by
        rw [← norm_mul, ← ht, AddChar.norm_apply]
      nlinarith [norm_nonneg t]
    refine ⟨fun α => if α = 0 then 1 else t, ?_, ?_⟩
    · intro α
      by_cases hα : α = 0 <;> simp [hα, ht_norm]
    · intro α β
      have hα : α = 0 ∨ α = 1 := by
        revert α
        decide
      have hβ : β = 0 ∨ β = 1 := by
        revert β
        decide
      rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
      · simp [AddChar.map_zero_eq_one]
      · simp [AddChar.map_zero_eq_one]
      · simp [AddChar.map_zero_eq_one]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp [h11, h10, ← ht, hχc]
  · refine ⟨fun α => χ (w462_cast p α ^ 2 * c / 2),
      fun α => AddChar.norm_apply χ _, ?_⟩
    intro α β
    show χ (w462_cast p (α + β) ^ 2 * c / 2) =
      χ (w462_cast p α ^ 2 * c / 2) * χ (w462_cast p β ^ 2 * c / 2) *
        χ (w462_cast p α * w462_cast p β * c)
    rw [map_add, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    field_simp
    ring

lemma w462_chi_prod {K : Type} [Field K] (χ : AddChar K ℂ)
    (a b c d : ℂ) (P Q R S T U : K) (h : P + Q + R = S + T + U) :
    (a * b * χ P) * (c * d * χ Q) * χ R =
      (a * c * χ S) * (b * d * χ T) * χ U := by
  have h1 : χ P * χ Q * χ R = χ (P + Q + R) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  have h2 : χ S * χ T * χ U = χ (S + T + U) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  calc (a * b * χ P) * (c * d * χ Q) * χ R
      = (a * b * (c * d)) * (χ P * χ Q * χ R) := by ring
    _ = (a * b * (c * d)) * (χ S * χ T * χ U) := by rw [h1, h2, h]
    _ = (a * c * χ S) * (b * d * χ T) * χ U := by ring

lemma w462_gamma_fin {K : Type} [Field K] [Finite K] {p : ℕ} [CharP K p]
    (hp : p.Prime) (χ : AddChar K ℂ) :
    ∀ (n : ℕ) (B : (Fin n → ZMod p) → (Fin n → ZMod p) → K),
      (∀ x y z, B (x + y) z = B x z + B y z) →
      (∀ (α : ZMod p) x y, B (α • x) y = w462_cast p α * B x y) →
      (∀ x y, B x y = B y x) →
      ∃ Γ : (Fin n → ZMod p) → ℂ, (∀ u, ‖Γ u‖ = 1) ∧
        ∀ u v, Γ (u + v) = Γ u * Γ v * χ (B u v) := by
  intro n
  induction n with
  | zero =>
    intro B hadd _ _
    refine ⟨fun _ => 1, fun _ => norm_one, ?_⟩
    intro u v
    have hu : u = 0 := Subsingleton.elim u 0
    have hv : v = 0 := Subsingleton.elim v 0
    have hB : B u v = 0 := by
      rw [hu, hv]
      have h := hadd 0 0 0
      rw [add_zero] at h
      exact add_eq_left.mp h.symm
    show (1 : ℂ) = 1 * 1 * χ (B u v)
    rw [hB, AddChar.map_zero_eq_one]
    norm_num
  | succ n ih =>
    intro B hadd hsmul hsymm
    have hadd_right : ∀ x y z, B x (y + z) = B x y + B x z := by
      intro x y z
      rw [hsymm x (y + z), hadd, hsymm y x, hsymm z x]
    have hsmul_right : ∀ (α : ZMod p) x y,
        B x (α • y) = w462_cast p α * B x y := by
      intro α x y
      rw [hsymm x (α • y), hsmul, hsymm y x]
    set e : Fin (n + 1) → ZMod p := Fin.snoc 0 1 with he
    set emb : (Fin n → ZMod p) → (Fin (n + 1) → ZMod p) :=
      fun x => Fin.snoc x 0 with hemb
    have hemb_add : ∀ x y, emb (x + y) = emb x + emb y := by
      intro x y
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [hemb, Fin.snoc_last]
      · intro i
        simp [hemb, Fin.snoc_castSucc]
    have hemb_smul : ∀ (α : ZMod p) x, emb (α • x) = α • emb x := by
      intro α x
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [hemb, Fin.snoc_last]
      · intro i
        simp [hemb, Fin.snoc_castSucc]
    obtain ⟨Γ', hΓ'norm, hΓ'⟩ := ih (fun x y => B (emb x) (emb y))
      (fun x y z => by rw [hemb_add]; exact hadd _ _ _)
      (fun α x y => by rw [hemb_smul]; exact hsmul α _ _)
      (fun x y => hsymm _ _)
    obtain ⟨γ, hγnorm, hγ⟩ := w462_gamma_one hp χ (B e e)
    refine ⟨fun u => Γ' (Fin.init u) * γ (u (Fin.last n)) *
        χ (w462_cast p (u (Fin.last n)) * B (emb (Fin.init u)) e), ?_, ?_⟩
    · intro u
      rw [norm_mul, norm_mul, hΓ'norm, hγnorm, AddChar.norm_apply]
      norm_num
    · intro u v
      set x := Fin.init u with hx
      set y := Fin.init v with hy
      set α := u (Fin.last n) with hα
      set β := v (Fin.last n) with hβ
      have hinit : Fin.init (u + v) = x + y := by
        funext i
        simp [hx, hy, Fin.init]
      have hlast : (u + v) (Fin.last n) = α + β := rfl
      have hdecomp : ∀ (w : Fin (n + 1) → ZMod p),
          w = emb (Fin.init w) + w (Fin.last n) • e := by
        intro w
        have h1 : emb (Fin.init w) + w (Fin.last n) • e =
            Fin.snoc (Fin.init w) (w (Fin.last n)) := by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [hemb, he, Fin.snoc_last, smul_eq_mul]
          · intro i
            simp [hemb, he, Fin.snoc_castSucc]
        rw [h1, Fin.snoc_init_self]
      have hu_decomp : u = emb x + α • e := hdecomp u
      have hv_decomp : v = emb y + β • e := hdecomp v
      have hBexpand : B u v = B (emb x) (emb y) +
          w462_cast p β * B (emb x) e + w462_cast p α * B (emb y) e +
          w462_cast p α * w462_cast p β * B e e := by
        conv_lhs => rw [hu_decomp, hv_decomp]
        rw [hadd, hadd_right, hadd_right, hsmul, hsmul_right,
          hsmul_right, hsmul, hsymm e (emb y)]
        ring
      have hBemb_add : B (emb (x + y)) e = B (emb x) e + B (emb y) e := by
        rw [hemb_add]
        exact hadd _ _ _
      show Γ' (Fin.init (u + v)) * γ ((u + v) (Fin.last n)) *
            χ (w462_cast p ((u + v) (Fin.last n)) *
              B (emb (Fin.init (u + v))) e) =
          (Γ' x * γ α * χ (w462_cast p α * B (emb x) e)) *
            (Γ' y * γ β * χ (w462_cast p β * B (emb y) e)) *
            χ (B u v)
      rw [hinit, hlast, hΓ' x y, hγ α β, hBexpand, map_add, hBemb_add]
      exact w462_chi_prod χ _ _ _ _ _ _ _ _ _ _ (by ring)

lemma w462_zmod_smul {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {p : ℕ} [CharP K p] [NeZero p] [Module (ZMod p) V]
    (α : ZMod p) (w : V) :
    α • w = w462_cast (K := K) p α • w := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ((k : ZMod p)) = α :=
    ⟨α.val, ZMod.natCast_zmod_val α⟩
  rw [← hk, map_natCast (w462_cast (K := K) p) k,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

theorem w462_exists_refinement {K V : Type} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (χ : AddChar K ℂ) (B : LinearMap.BilinForm K V)
    (hB : ∀ u v, B u v = B v u) :
    ∃ Γ : V → ℂ, (∀ u, ‖Γ u‖ = 1) ∧
      ∀ u v, Γ (u + v) = Γ u * Γ v * χ (B u v) := by
  set p := ringChar K with hp_def
  haveI : CharP K p := ringChar.charP K
  have hp : p.Prime := CharP.char_is_prime K p
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Module (ZMod p) V := AddCommGroup.zmodModule (fun x => by
    rw [← Nat.cast_smul_eq_nsmul K p x, CharP.cast_eq_zero K p, zero_smul])
  haveI : Finite V :=
    Finite.of_equiv _ (Module.finBasis K V).equivFun.symm.toEquiv
  haveI : Module.Finite (ZMod p) V := Module.Finite.of_finite
  set e := (Module.finBasis (ZMod p) V).equivFun with he
  obtain ⟨Γ', hnorm, hΓ'⟩ := w462_gamma_fin hp χ
    (Module.finrank (ZMod p) V)
    (fun a a' => B (e.symm a) (e.symm a'))
    (fun a a' a'' => by
      simp only [map_add, LinearMap.add_apply])
    (fun α a a' => by
      rw [map_smul, w462_zmod_smul (K := K) α (e.symm a), map_smul,
        LinearMap.smul_apply,
        smul_eq_mul])
    (fun a a' => hB _ _)
  refine ⟨fun u => Γ' (e u), fun u => hnorm (e u), ?_⟩
  intro u v
  show Γ' (e (u + v)) = Γ' (e u) * Γ' (e v) * χ (B u v)
  rw [map_add, hΓ', LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

def w462_G {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q) (C : QCode F n)
    (L R : Submodule ↥(w404_Ksub hFrob) (Fin n → F)) :
    Submodule ↥(w404_Ksub hFrob) (Fin n → F) :=
  (C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob) ⊔ L ⊔ R

lemma w462_omega_G_eq_zero {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (C : QCode F n)
    {L R : Submodule ↥(w404_Ksub hFrob) (Fin n → F)}
    (hL : L ≤ C.restrictScalars ↥(w404_Ksub hFrob))
    (hR : R ≤ (qHerm q C).restrictScalars ↥(w404_Ksub hFrob))
    (hisoL : ∀ x ∈ L, ∀ y ∈ L, w459_omega hFrob hpow ξ x y = 0)
    (hisoR : ∀ x ∈ R, ∀ y ∈ R, w459_omega hFrob hpow ξ x y = 0)
    {x y : Fin n → F} (hx : x ∈ w462_G hFrob C L R)
    (hy : y ∈ w462_G hFrob C L R) :
    w459_omega hFrob hpow ξ x y = 0 := by
  obtain ⟨x1, hx1, rx, hrx, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨δx, hδx, lx, hlx, rfl⟩ := Submodule.mem_sup.mp hx1
  obtain ⟨y1, hy1, ry, hry, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨δy, hδy, ly, hly, rfl⟩ := Submodule.mem_sup.mp hy1
  have hδx' : δx ∈ C ⊓ qHerm q C := hδx
  have hδy' : δy ∈ C ⊓ qHerm q C := hδy
  have hlxC : lx ∈ C := hL hlx
  have hlyC : ly ∈ C := hL hly
  have hrxB : rx ∈ qHerm q C := hR hrx
  have hryB : ry ∈ qHerm q C := hR hry
  have hCB : ∀ {c b : Fin n → F}, c ∈ C → b ∈ qHerm q C →
      w459_omega hFrob hpow ξ c b = 0 :=
    fun hc hb => w459_omega_eq_zero_of_mem_C_B hFrob hpow ξ C hc hb
  have hanti : ∀ w w' : Fin n → F, w459_omega hFrob hpow ξ w' w =
      -w459_omega hFrob hpow ξ w w' :=
    w459_omega_antisymm hFrob hpow ξ
  have t1 : w459_omega hFrob hpow ξ δx δy = 0 := hCB hδx'.1 hδy'.2
  have t2 : w459_omega hFrob hpow ξ δx ly = 0 := by
    rw [hanti ly δx, hCB hlyC hδx'.2, neg_zero]
  have t3 : w459_omega hFrob hpow ξ δx ry = 0 := hCB hδx'.1 hryB
  have t4 : w459_omega hFrob hpow ξ lx δy = 0 := hCB hlxC hδy'.2
  have t5 : w459_omega hFrob hpow ξ lx ly = 0 := hisoL lx hlx ly hly
  have t6 : w459_omega hFrob hpow ξ lx ry = 0 := hCB hlxC hryB
  have t7 : w459_omega hFrob hpow ξ rx δy = 0 := by
    rw [hanti δy rx, hCB hδy'.1 hrxB, neg_zero]
  have t8 : w459_omega hFrob hpow ξ rx ly = 0 := by
    rw [hanti ly rx, hCB hlyC hrxB, neg_zero]
  have t9 : w459_omega hFrob hpow ξ rx ry = 0 := hisoR rx hrx ry hry
  simp only [map_add, LinearMap.add_apply, t1, t2, t3, t4, t5, t6, t7,
    t8, t9, add_zero]

lemma w462_exists_section {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F)) :
    ∃ s : ↥(Submodule.map (w459_tau hFrob hpow) G) →ₗ[↥(w404_Ksub hFrob)]
        ↥G,
      ∀ u, w459_tau hFrob hpow (s u : Fin n → F) =
        (u : Fin n → ↥(w404_Ksub hFrob)) := by
  set A := Submodule.map (w459_tau hFrob hpow) G with hA
  set τG : ↥G →ₗ[↥(w404_Ksub hFrob)] ↥A :=
    LinearMap.codRestrict A ((w459_tau hFrob hpow).comp G.subtype)
      (fun g => Submodule.mem_map.mpr ⟨(g : Fin n → F), g.2, rfl⟩) with hτG
  have hsurj : LinearMap.range τG = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro u
    obtain ⟨g, hgG, hg⟩ := Submodule.mem_map.mp u.2
    refine ⟨⟨g, hgG⟩, ?_⟩
    apply Subtype.ext
    show w459_tau hFrob hpow g = (u : Fin n → ↥(w404_Ksub hFrob))
    exact hg
  haveI : Module.Free ↥(w404_Ksub hFrob) ↥A :=
    Module.Free.of_divisionRing _ _
  haveI : Module.Projective ↥(w404_Ksub hFrob) ↥A :=
    Module.Projective.of_free
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective τG hsurj
  refine ⟨s, fun u => ?_⟩
  have h : τG (s u) = u := by
    have h := LinearMap.congr_fun hs u
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
  exact congrArg Subtype.val h

def w462_BG {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (s : ↥(Submodule.map (w459_tau hFrob hpow) G) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F)) :
    LinearMap.BilinForm ↥(w404_Ksub hFrob)
      ↥(Submodule.map (w459_tau hFrob hpow) G) :=
  (w397_dot.compl₁₂ ((w459_sigma hFrob hpow ξ).comp s)
    (Submodule.map (w459_tau hFrob hpow) G).subtype).flip

lemma w462_BG_apply {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (s : ↥(Submodule.map (w459_tau hFrob hpow) G) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (u u' : ↥(Submodule.map (w459_tau hFrob hpow) G)) :
    w462_BG hFrob hpow ξ G s u u' =
      w461_dot hFrob (w459_sigma hFrob hpow ξ (s u'))
        (u : Fin n → ↥(w404_Ksub hFrob)) := by
  simp [w462_BG, w461_dot, w397_dot_apply]

lemma w462_BG_symm {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (hGiso : ∀ x ∈ G, ∀ y ∈ G, w459_omega hFrob hpow ξ x y = 0)
    (s : ↥(Submodule.map (w459_tau hFrob hpow) G) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (hsτ : ∀ u, w459_tau hFrob hpow (s u) =
      (u : Fin n → ↥(w404_Ksub hFrob)))
    (hsG : ∀ u, s u ∈ G)
    (u u' : ↥(Submodule.map (w459_tau hFrob hpow) G)) :
    w462_BG hFrob hpow ξ G s u u' = w462_BG hFrob hpow ξ G s u' u := by
  rw [w462_BG_apply, w462_BG_apply]
  have hΩ := hGiso (s u) (hsG u) (s u') (hsG u')
  rw [w459_omega_apply, hsτ u, hsτ u'] at hΩ
  simp only [w461_dot]
  exact (sub_eq_zero.mp hΩ).symm

lemma w462_BG_indep {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (hGiso : ∀ x ∈ G, ∀ y ∈ G, w459_omega hFrob hpow ξ x y = 0)
    (s s' : ↥(Submodule.map (w459_tau hFrob hpow) G) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (hsτ : ∀ u, w459_tau hFrob hpow (s u) =
      (u : Fin n → ↥(w404_Ksub hFrob)))
    (hsG : ∀ u, s u ∈ G)
    (hs'τ : ∀ u, w459_tau hFrob hpow (s' u) =
      (u : Fin n → ↥(w404_Ksub hFrob)))
    (hs'G : ∀ u, s' u ∈ G)
    (u u' : ↥(Submodule.map (w459_tau hFrob hpow) G)) :
    w462_BG hFrob hpow ξ G s u u' = w462_BG hFrob hpow ξ G s' u u' := by
  rw [w462_BG_apply, w462_BG_apply]
  have hΩ := hGiso (s u' - s' u') (G.sub_mem (hsG u') (hs'G u'))
    (s u) (hsG u)
  rw [w459_omega_apply] at hΩ
  simp only [map_sub, hsτ, hs'τ, Pi.sub_apply, sub_self, mul_zero,
    Finset.sum_const_zero, sub_zero] at hΩ
  simp only [w461_dot]
  have hsum : (∑ i, w459_sigma hFrob hpow ξ (s u') i * (u : Fin n →
        ↥(w404_Ksub hFrob)) i) -
      (∑ i, w459_sigma hFrob hpow ξ (s' u') i * (u : Fin n →
        ↥(w404_Ksub hFrob)) i) = 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Eq.trans ?_ hΩ
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Pi.sub_apply, sub_mul]
  exact eq_of_sub_eq_zero hsum

def w462_t {F : Type} [Field F] {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F)) :
    ((Fin k → ↥(w404_Ksub hFrob)) × (Fin c → ↥(w404_Ksub hFrob))) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F) :=
  (l'.comp (LinearMap.fst ↥(w404_Ksub hFrob) _ _)) +
    (r'.comp (LinearMap.snd ↥(w404_Ksub hFrob) _ _))

lemma w462_t_apply {F : Type} [Field F] {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (p : (Fin k → ↥(w404_Ksub hFrob)) × (Fin c → ↥(w404_Ksub hFrob))) :
    w462_t hFrob l' r' p = l' p.1 + r' p.2 := by
  simp [w462_t]

def w462_Btheta {F : Type} [Field F] {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F)) :
    LinearMap.BilinForm ↥(w404_Ksub hFrob)
      ((Fin k → ↥(w404_Ksub hFrob)) × (Fin c → ↥(w404_Ksub hFrob))) :=
  -((w397_dot.compl₁₂
      ((w459_sigma hFrob hpow ξ).comp (w462_t hFrob l' r'))
      ((w459_tau hFrob hpow).comp (w462_t hFrob l' r'))).flip)

lemma w462_Btheta_apply {F : Type} [Field F] {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (p p' : (Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) :
    w462_Btheta hFrob hpow ξ l' r' p p' =
      -w461_dot hFrob (w459_sigma hFrob hpow ξ (w462_t hFrob l' r' p'))
        (w459_tau hFrob hpow (w462_t hFrob l' r' p)) := by
  simp [w462_Btheta, w461_dot, w397_dot_apply]

lemma w462_omega_t_eq_zero {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (C : QCode F n)
    {L' R' : Submodule ↥(w404_Ksub hFrob) (Fin n → F)}
    {l' : (Fin (w460_kEnc q C) → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F)}
    {r' : (Fin (w460_cEnc q C) → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F)}
    (hl'range : LinearMap.range l' = L')
    (hL' : L' ≤ C.restrictScalars ↥(w404_Ksub hFrob))
    (hr'range : LinearMap.range r' = R')
    (hR' : R' ≤ (qHerm q C).restrictScalars ↥(w404_Ksub hFrob))
    (hiso_l' : ∀ a b, w459_omega hFrob hpow ξ (l' a) (l' b) = 0)
    (hiso_r' : ∀ a b, w459_omega hFrob hpow ξ (r' a) (r' b) = 0)
    (p p' : (Fin (w460_kEnc q C) → ↥(w404_Ksub hFrob)) ×
      (Fin (w460_cEnc q C) → ↥(w404_Ksub hFrob))) :
    w459_omega hFrob hpow ξ (w462_t hFrob l' r' p)
      (w462_t hFrob l' r' p') = 0 := by
  have hl'mem : ∀ a, l' a ∈ C := by
    intro a
    have h : l' a ∈ L' := by
      rw [← hl'range]
      exact LinearMap.mem_range_self l' a
    exact hL' h
  have hr'mem : ∀ a, r' a ∈ qHerm q C := by
    intro a
    have h : r' a ∈ R' := by
      rw [← hr'range]
      exact LinearMap.mem_range_self r' a
    exact hR' h
  have hcross : ∀ a b, w459_omega hFrob hpow ξ (l' a) (r' b) = 0 :=
    fun a b => w459_omega_eq_zero_of_mem_C_B hFrob hpow ξ C
      (hl'mem a) (hr'mem b)
  have hcross' : ∀ a b, w459_omega hFrob hpow ξ (r' a) (l' b) = 0 := by
    intro a b
    rw [w459_omega_antisymm, hcross b a, neg_zero]
  rw [w462_t_apply, w462_t_apply]
  simp only [map_add, LinearMap.add_apply, hiso_l', hiso_r', hcross,
    hcross', add_zero]

lemma w462_Btheta_symm {F : Type} [Field F] {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (hΩt : ∀ p p', w459_omega hFrob hpow ξ (w462_t hFrob l' r' p)
      (w462_t hFrob l' r' p') = 0)
    (p p' : (Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) :
    w462_Btheta hFrob hpow ξ l' r' p p' =
      w462_Btheta hFrob hpow ξ l' r' p' p := by
  rw [w462_Btheta_apply, w462_Btheta_apply]
  have hΩ := hΩt p p'
  rw [w459_omega_apply] at hΩ
  simp only [w461_dot]
  rw [sub_eq_zero.mp hΩ]

theorem w462_exists_gamma {F : Type} [Field F] [Fintype F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (hGiso : ∀ x ∈ G, ∀ y ∈ G, w459_omega hFrob hpow ξ x y = 0)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) :
    ∃ (s : ↥(Submodule.map (w459_tau hFrob hpow) G) →ₗ[↥(w404_Ksub hFrob)]
          (Fin n → F))
      (Γ : ↥(Submodule.map (w459_tau hFrob hpow) G) → ℂ),
      (∀ u, w459_tau hFrob hpow (s u) =
        (u : Fin n → ↥(w404_Ksub hFrob))) ∧
      (∀ u, s u ∈ G) ∧
      (∀ u, ‖Γ u‖ = 1) ∧
      ∀ u u', Γ (u + u') = Γ u * Γ u' *
        χ (w462_BG hFrob hpow ξ G s u u') := by
  obtain ⟨s0, hs0⟩ := w462_exists_section hFrob hpow G
  set s := G.subtype.comp s0 with hs
  obtain ⟨Γ, hnorm, hΓ⟩ := w462_exists_refinement χ
    (w462_BG hFrob hpow ξ G s)
    (fun u u' => w462_BG_symm hFrob hpow ξ G hGiso s
      (fun u => hs0 u) (fun u => (s0 u).2) u u')
  exact ⟨s, Γ, fun u => hs0 u, fun u => (s0 u).2, hnorm, hΓ⟩

theorem w462_exists_theta {F : Type} [Field F] [Fintype F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (C : QCode F n)
    {L' R' : Submodule ↥(w404_Ksub hFrob) (Fin n → F)}
    {l' : (Fin (w460_kEnc q C) → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F)}
    {r' : (Fin (w460_cEnc q C) → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F)}
    (hl'range : LinearMap.range l' = L')
    (hL' : L' ≤ C.restrictScalars ↥(w404_Ksub hFrob))
    (hr'range : LinearMap.range r' = R')
    (hR' : R' ≤ (qHerm q C).restrictScalars ↥(w404_Ksub hFrob))
    (hiso_l' : ∀ a b, w459_omega hFrob hpow ξ (l' a) (l' b) = 0)
    (hiso_r' : ∀ a b, w459_omega hFrob hpow ξ (r' a) (r' b) = 0)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) :
    ∃ θ : ((Fin (w460_kEnc q C) → ↥(w404_Ksub hFrob)) ×
          (Fin (w460_cEnc q C) → ↥(w404_Ksub hFrob))) → ℂ,
      (∀ p, ‖θ p‖ = 1) ∧
      ∀ p p', θ (p + p') = θ p * θ p' *
        χ (w462_Btheta hFrob hpow ξ l' r' p p') :=
  w462_exists_refinement χ (w462_Btheta hFrob hpow ξ l' r')
    (fun p p' => w462_Btheta_symm hFrob hpow ξ l' r'
      (fun a b => w462_omega_t_eq_zero hFrob hpow ξ C hl'range hL'
        hr'range hR' hiso_l' hiso_r' a b) p p')

abbrev w358_K (F : Type) [Field F] (q : ℕ) : Type :=
  {y : F // y ^ q = y}

lemma w385_Kequiv {F : Type} [Field F] {q : ℕ}
    (K : Subfield F) (hK : ∀ y : F, y ∈ K ↔ y ^ q = y) :
    ∃ e : w358_K F q ≃ ↥K,
      (∀ y : w358_K F q, (e y : F) = (y : F)) ∧
      (∀ (a b : w358_K F q)
          (h : ((a : F) + (b : F)) ^ q = (a : F) + (b : F)),
        e ⟨(a : F) + (b : F), h⟩ = e a + e b) ∧
      (∀ (a b : w358_K F q)
          (h : ((a : F) * (b : F)) ^ q = (a : F) * (b : F)),
        e ⟨(a : F) * (b : F), h⟩ = e a * e b) := by
  refine ⟨{ toFun := fun y => ⟨(y : F), (hK (y : F)).mpr y.2⟩
            invFun := fun z => ⟨(z : F), (hK (z : F)).mp z.2⟩
            left_inv := fun y => Subtype.ext rfl
            right_inv := fun z => Subtype.ext rfl }, ?_, ?_, ?_⟩
  · intro y
    rfl
  · intro a b h
    apply Subtype.ext
    simp
  · intro a b h
    apply Subtype.ext
    simp

noncomputable def w441_KEquiv {F : Type} [Field F] {q : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q) :
    w358_K F q ≃ ↥(w404_Ksub hFrob) :=
  Classical.choose (w385_Kequiv (w404_Ksub hFrob) (fun _ => Iff.rfl))

lemma w441_KEquiv_coe {F : Type} [Field F] {q : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (y : w358_K F q) :
    ((w441_KEquiv hFrob y : ↥(w404_Ksub hFrob)) : F) = (y : F) :=
  (Classical.choose_spec
    (w385_Kequiv (w404_Ksub hFrob) (fun _ => Iff.rfl))).1 y

noncomputable def w441_qketEquiv {F : Type} [Field F] {q m : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (e_q : w358_K F q ≃ Fin q) :
    QKet q m ≃ (Fin m → ↥(w404_Ksub hFrob)) where
  toFun i t := w441_KEquiv hFrob (e_q.symm (i t))
  invFun u t := e_q ((w441_KEquiv hFrob).symm (u t))
  left_inv i := by
    funext t
    simp
  right_inv u := by
    funext t
    simp

noncomputable def w441_tilde {F : Type} [Field F] {q m : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (e_q : w358_K F q ≃ Fin q) (i : QKet q m) :
    Fin m → ↥(w404_Ksub hFrob) :=
  w441_qketEquiv hFrob e_q i

abbrev w463_A {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F)) :
    Submodule ↥(w404_Ksub hFrob) (Fin n → ↥(w404_Ksub hFrob)) :=
  Submodule.map (w459_tau hFrob hpow) G

noncomputable def w463_normConst {F : Type} [Field F] [Fintype F]
    {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F)) : ℂ :=
  ((Real.sqrt (Fintype.card ↥(w463_A hFrob hpow G)) : ℝ) : ℂ)⁻¹

noncomputable def w463_psi00 {F : Type} [Field F] [Fintype F]
    {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (Γ : ↥(w463_A hFrob hpow G) → ℂ) :
    (Fin n → ↥(w404_Ksub hFrob)) → ℂ :=
  fun x => if hx : x ∈ w463_A hFrob hpow G then
    w463_normConst hFrob hpow G * Γ ⟨x, hx⟩ else 0

lemma w463_psi00_apply_of_mem {F : Type} [Field F] [Fintype F]
    {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (Γ : ↥(w463_A hFrob hpow G) → ℂ)
    {x : Fin n → ↥(w404_Ksub hFrob)} (hx : x ∈ w463_A hFrob hpow G) :
    w463_psi00 hFrob hpow G Γ x =
      w463_normConst hFrob hpow G * Γ ⟨x, hx⟩ :=
  dif_pos hx

lemma w463_psi00_apply_of_not_mem {F : Type} [Field F] [Fintype F]
    {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (Γ : ↥(w463_A hFrob hpow G) → ℂ)
    {x : Fin n → ↥(w404_Ksub hFrob)}
    (hx : x ∉ w463_A hFrob hpow G) :
    w463_psi00 hFrob hpow G Γ x = 0 :=
  dif_neg hx

noncomputable def w463_lambda {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (Γ : ↥(w463_A hFrob hpow G) → ℂ)
    (g : Fin n → F) (hg : g ∈ G) : ℂ :=
  χ (w461_dot hFrob (w459_sigma hFrob hpow ξ g)
      (w459_tau hFrob hpow g)) /
    Γ ⟨w459_tau hFrob hpow g,
      Submodule.mem_map.mpr ⟨g, hg, rfl⟩⟩

lemma w463_BG_eq_dot_of_coe_eq_tau {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (hGiso : ∀ x ∈ G, ∀ y ∈ G, w459_omega hFrob hpow ξ x y = 0)
    (s : ↥(w463_A hFrob hpow G) →ₗ[↥(w404_Ksub hFrob)] (Fin n → F))
    (hsτ : ∀ u, w459_tau hFrob hpow (s u) =
      (u : Fin n → ↥(w404_Ksub hFrob)))
    (hsG : ∀ u, s u ∈ G)
    (u v : ↥(w463_A hFrob hpow G)) {g : Fin n → F} (hg : g ∈ G)
    (hv : (v : Fin n → ↥(w404_Ksub hFrob)) =
      w459_tau hFrob hpow g) :
    w462_BG hFrob hpow ξ G s u v =
      w461_dot hFrob (w459_sigma hFrob hpow ξ g)
        (u : Fin n → ↥(w404_Ksub hFrob)) := by
  have hsymm : w462_BG hFrob hpow ξ G s u v =
      w461_dot hFrob (w459_sigma hFrob hpow ξ (s u))
        (w459_tau hFrob hpow g) := by
    rw [w462_BG_symm hFrob hpow ξ G hGiso s hsτ hsG u v,
      w462_BG_apply, hv]
  have hΩ := hGiso (s u) (hsG u) g hg
  rw [w459_omega_apply, hsτ u] at hΩ
  have hdot : w461_dot hFrob (w459_sigma hFrob hpow ξ (s u))
        (w459_tau hFrob hpow g) =
      w461_dot hFrob (w459_sigma hFrob hpow ξ g)
        (u : Fin n → ↥(w404_Ksub hFrob)) := by
    simp only [w461_dot]
    exact sub_eq_zero.mp hΩ
  rw [hsymm, hdot]

theorem w463_weyl_psi00 {F : Type} [Field F] [Fintype F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (hGiso : ∀ x ∈ G, ∀ y ∈ G, w459_omega hFrob hpow ξ x y = 0)
    (s : ↥(w463_A hFrob hpow G) →ₗ[↥(w404_Ksub hFrob)] (Fin n → F))
    (hsτ : ∀ u, w459_tau hFrob hpow (s u) =
      (u : Fin n → ↥(w404_Ksub hFrob)))
    (hsG : ∀ u, s u ∈ G)
    (Γ : ↥(w463_A hFrob hpow G) → ℂ)
    (hΓnorm : ∀ u, ‖Γ u‖ = 1)
    (hΓ : ∀ u u', Γ (u + u') = Γ u * Γ u' *
      χ (w462_BG hFrob hpow ξ G s u u'))
    {g : Fin n → F} (hg : g ∈ G) :
    w461_weyl hFrob hpow ξ χ g (w463_psi00 hFrob hpow G Γ) =
      w463_lambda hFrob hpow ξ χ G Γ g hg •
        w463_psi00 hFrob hpow G Γ := by
  have hτg : w459_tau hFrob hpow g ∈ w463_A hFrob hpow G :=
    Submodule.mem_map.mpr ⟨g, hg, rfl⟩
  have hΓτ : Γ ⟨w459_tau hFrob hpow g, hτg⟩ ≠ 0 := by
    intro h
    have h1 := hΓnorm ⟨w459_tau hFrob hpow g, hτg⟩
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  funext x
  rw [w461_weyl_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hx : x - w459_tau hFrob hpow g ∈ w463_A hFrob hpow G
  · have hxA : x ∈ w463_A hFrob hpow G := by
      have h := (w463_A hFrob hpow G).add_mem hx hτg
      rwa [sub_add_cancel] at h
    have hsum : (⟨x - w459_tau hFrob hpow g, hx⟩ +
          ⟨w459_tau hFrob hpow g, hτg⟩ :
          ↥(w463_A hFrob hpow G)) = ⟨x, hxA⟩ := by
      apply Subtype.ext
      simp [sub_add_cancel]
    have hΓx : Γ ⟨x, hxA⟩ =
        Γ ⟨x - w459_tau hFrob hpow g, hx⟩ *
          Γ ⟨w459_tau hFrob hpow g, hτg⟩ *
          χ (w461_dot hFrob (w459_sigma hFrob hpow ξ g)
            (x - w459_tau hFrob hpow g)) := by
      have h := hΓ ⟨x - w459_tau hFrob hpow g, hx⟩
        ⟨w459_tau hFrob hpow g, hτg⟩
      rw [hsum, w463_BG_eq_dot_of_coe_eq_tau hFrob hpow ξ G hGiso s
        hsτ hsG _ _ hg rfl] at h
      exact h
    have hχ : χ (w461_dot hFrob (w459_sigma hFrob hpow ξ g) x) =
        χ (w461_dot hFrob (w459_sigma hFrob hpow ξ g)
            (w459_tau hFrob hpow g)) *
          χ (w461_dot hFrob (w459_sigma hFrob hpow ξ g)
            (x - w459_tau hFrob hpow g)) := by
      rw [← AddChar.map_add_eq_mul, ← w461_dot_add_right,
        add_sub_cancel]
    have hlam : w463_lambda hFrob hpow ξ χ G Γ g hg =
        χ (w461_dot hFrob (w459_sigma hFrob hpow ξ g)
            (w459_tau hFrob hpow g)) /
          Γ ⟨w459_tau hFrob hpow g, hτg⟩ := rfl
    rw [w463_psi00_apply_of_mem hFrob hpow G Γ hx,
      w463_psi00_apply_of_mem hFrob hpow G Γ hxA, hlam, hΓx, hχ]
    field_simp
  · have hxA : x ∉ w463_A hFrob hpow G := by
      intro hxA
      exact hx ((w463_A hFrob hpow G).sub_mem hxA hτg)
    rw [w463_psi00_apply_of_not_mem hFrob hpow G Γ hx,
      w463_psi00_apply_of_not_mem hFrob hpow G Γ hxA]
    simp

theorem w463_psi00_norm_sq {F : Type} [Field F] [Fintype F]
    {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (Γ : ↥(w463_A hFrob hpow G) → ℂ)
    (hΓnorm : ∀ u, ‖Γ u‖ = 1) :
    (∑ x, ‖w463_psi00 hFrob hpow G Γ x‖ ^ 2) = 1 := by
  have hcardpos : 0 < Fintype.card ↥(w463_A hFrob hpow G) :=
    Fintype.card_pos_iff.mpr ⟨⟨0, zero_mem _⟩⟩
  have hnormConst : ‖w463_normConst hFrob hpow G‖ ^ 2 =
      (Fintype.card ↥(w463_A hFrob hpow G) : ℝ)⁻¹ := by
    rw [w463_normConst, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  have hterm : ∀ u : ↥(w463_A hFrob hpow G),
      ‖w463_psi00 hFrob hpow G Γ
        (u : Fin n → ↥(w404_Ksub hFrob))‖ ^ 2 =
        ‖w463_normConst hFrob hpow G‖ ^ 2 := by
    intro u
    rw [w463_psi00_apply_of_mem hFrob hpow G Γ u.2, norm_mul,
      hΓnorm ⟨(u : Fin n → ↥(w404_Ksub hFrob)), u.2⟩, mul_one]
  rw [← Finset.sum_subset
      (Finset.subset_univ
        (Finset.univ.filter (fun x => x ∈ w463_A hFrob hpow G)))
      (fun x _ hx => by
        rw [w463_psi00_apply_of_not_mem hFrob hpow G Γ
          (fun hxA => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxA⟩))]
        simp)]
  rw [Finset.sum_congr rfl (fun x hx => hterm ⟨x,
      (Finset.mem_filter.mp hx).2⟩), Finset.sum_const,
    ← Fintype.card_subtype, nsmul_eq_mul, hnormConst]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hcardpos.ne')

theorem w463_inner_psi00_self {F : Type} [Field F] [Fintype F]
    {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (Γ : ↥(w463_A hFrob hpow G) → ℂ)
    (hΓnorm : ∀ u, ‖Γ u‖ = 1) :
    w461_inner hFrob (w463_psi00 hFrob hpow G Γ)
        (w463_psi00 hFrob hpow G Γ) = 1 := by
  rw [w461_inner]
  have hterm : ∀ x : Fin n → ↥(w404_Ksub hFrob),
      (starRingEnd ℂ) (w463_psi00 hFrob hpow G Γ x) *
          w463_psi00 hFrob hpow G Γ x =
        ((‖w463_psi00 hFrob hpow G Γ x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [Finset.sum_congr rfl (fun x _ => hterm x),
    ← Complex.ofReal_sum, w463_psi00_norm_sq hFrob hpow G Γ hΓnorm]
  simp

lemma w463_card_A {F : Type} [Field F] [Fintype F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (hcard : Fintype.card ↥(w404_Ksub hFrob) = q) :
    Fintype.card ↥(w463_A hFrob hpow G) =
      q ^ Module.finrank ↥(w404_Ksub hFrob) ↥(w463_A hFrob hpow G) := by
  rw [Module.card_eq_pow_finrank (K := ↥(w404_Ksub hFrob))
    (V := ↥(w463_A hFrob hpow G)), hcard]

noncomputable def w463_psi {F : Type} [Field F] [Fintype F]
    {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (Γ : ↥(w463_A hFrob hpow G) → ℂ)
    (θ : ((Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) → ℂ)
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (p : (Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) :
    (Fin n → ↥(w404_Ksub hFrob)) → ℂ :=
  θ p • w461_weyl hFrob hpow ξ χ (w462_t hFrob l' r' p)
    (w463_psi00 hFrob hpow G Γ)

noncomputable def w463_U {F : Type} [Field F] [Fintype F]
    {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (Γ : ↥(w463_A hFrob hpow G) → ℂ)
    (θ : ((Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) → ℂ)
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (i : Fin k → ↥(w404_Ksub hFrob))
    (z : Fin c → ↥(w404_Ksub hFrob)) :
    (Fin n → ↥(w404_Ksub hFrob)) → ℂ :=
  w463_psi hFrob hpow ξ χ G Γ θ l' r' (i, z)

lemma w463_U_apply {F : Type} [Field F] [Fintype F] {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (Γ : ↥(w463_A hFrob hpow G) → ℂ)
    (θ : ((Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) → ℂ)
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (i : Fin k → ↥(w404_Ksub hFrob))
    (z : Fin c → ↥(w404_Ksub hFrob))
    (x : Fin n → ↥(w404_Ksub hFrob)) :
    w463_U hFrob hpow ξ χ G Γ θ l' r' i z x =
      w463_normConst hFrob hpow G * θ (i, z) *
        χ (w461_dot hFrob
          (w459_sigma hFrob hpow ξ (w462_t hFrob l' r' (i, z))) x) *
        (if hx : x - w459_tau hFrob hpow (w462_t hFrob l' r' (i, z)) ∈
            w463_A hFrob hpow G then
          Γ ⟨x - w459_tau hFrob hpow (w462_t hFrob l' r' (i, z)), hx⟩
        else 0) := by
  by_cases hx : x - w459_tau hFrob hpow (w462_t hFrob l' r' (i, z)) ∈
      w463_A hFrob hpow G
  · simp only [w463_U, w463_psi, Pi.smul_apply, smul_eq_mul,
      w461_weyl_apply, w463_psi00_apply_of_mem hFrob hpow G Γ hx,
      dif_pos hx]
    ring
  · simp only [w463_U, w463_psi, Pi.smul_apply, smul_eq_mul,
      w461_weyl_apply, w463_psi00_apply_of_not_mem hFrob hpow G Γ hx,
      dif_neg hx]
    simp

theorem w463_weyl_psi {F : Type} [Field F] [Fintype F]
    {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (hGiso : ∀ x ∈ G, ∀ y ∈ G, w459_omega hFrob hpow ξ x y = 0)
    (s : ↥(w463_A hFrob hpow G) →ₗ[↥(w404_Ksub hFrob)] (Fin n → F))
    (hsτ : ∀ u, w459_tau hFrob hpow (s u) =
      (u : Fin n → ↥(w404_Ksub hFrob)))
    (hsG : ∀ u, s u ∈ G)
    (Γ : ↥(w463_A hFrob hpow G) → ℂ)
    (hΓnorm : ∀ u, ‖Γ u‖ = 1)
    (hΓ : ∀ u u', Γ (u + u') = Γ u * Γ u' *
      χ (w462_BG hFrob hpow ξ G s u u'))
    (θ : ((Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) → ℂ)
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (p : (Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob)))
    {w : Fin n → F} (hwG : w ∈ G) :
    w461_weyl hFrob hpow ξ χ w
        (w463_psi hFrob hpow ξ χ G Γ θ l' r' p) =
      (χ (w459_omega hFrob hpow ξ w (w462_t hFrob l' r' p)) *
        w463_lambda hFrob hpow ξ χ G Γ w hwG) •
        w463_psi hFrob hpow ξ χ G Γ θ l' r' p := by
  have hcomm := LinearMap.congr_fun
    (w461_weyl_comm hFrob hpow ξ χ w (w462_t hFrob l' r' p))
    (w463_psi00 hFrob hpow G Γ)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomm
  rw [w463_psi, map_smul, hcomm,
    w463_weyl_psi00 hFrob hpow ξ χ G hGiso s hsτ hsG Γ hΓnorm hΓ hwG,
    map_smul]
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  ring

lemma w463_mem_G_of_mem_Nsub {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (C : QCode F n)
    (L R : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    {δ : Fin n → F} (hδ : δ ∈ C ⊓ qHerm q C) :
    δ ∈ w462_G hFrob C L R := by
  show δ ∈ (C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob) ⊔ L ⊔ R
  exact Submodule.mem_sup_left (Submodule.mem_sup_left hδ)

lemma w463_mem_G_of_mem_L {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (C : QCode F n)
    (L R : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    {x : Fin n → F} (hx : x ∈ L) :
    x ∈ w462_G hFrob C L R := by
  show x ∈ (C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob) ⊔ L ⊔ R
  exact Submodule.mem_sup_left (Submodule.mem_sup_right hx)

lemma w463_mem_G_of_mem_R {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (C : QCode F n)
    (L R : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    {x : Fin n → F} (hx : x ∈ R) :
    x ∈ w462_G hFrob C L R := by
  show x ∈ (C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob) ⊔ L ⊔ R
  exact Submodule.mem_sup_right hx

lemma w463_omega_delta_t {F : Type} [Field F] {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (C : QCode F n)
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (hl'C : ∀ a, l' a ∈ C) (hr'B : ∀ b, r' b ∈ qHerm q C)
    {δ : Fin n → F} (hδ : δ ∈ C ⊓ qHerm q C)
    (p : (Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) :
    w459_omega hFrob hpow ξ δ (w462_t hFrob l' r' p) = 0 := by
  have h1 : w459_omega hFrob hpow ξ δ (l' p.1) = 0 := by
    rw [w459_omega_antisymm,
      w459_omega_eq_zero_of_mem_C_B hFrob hpow ξ C (hl'C p.1) hδ.2,
      neg_zero]
  have h2 : w459_omega hFrob hpow ξ δ (r' p.2) = 0 :=
    w459_omega_eq_zero_of_mem_C_B hFrob hpow ξ C hδ.1 (hr'B p.2)
  rw [w462_t_apply]
  simp only [map_add, LinearMap.add_apply, h1, h2, add_zero]

lemma w463_omega_l_t {F : Type} [Field F] {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (C : QCode F n)
    (l : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (hlC : ∀ a, l a ∈ C) (hr'B : ∀ b, r' b ∈ qHerm q C)
    (hpair : ∀ a b, w459_omega hFrob hpow ξ (l a) (l' b) =
      ∑ i, a i * b i)
    (i0 : Fin k → ↥(w404_Ksub hFrob))
    (p : (Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) :
    w459_omega hFrob hpow ξ (l i0) (w462_t hFrob l' r' p) =
      w461_dot hFrob i0 p.1 := by
  have h2 : w459_omega hFrob hpow ξ (l i0) (r' p.2) = 0 :=
    w459_omega_eq_zero_of_mem_C_B hFrob hpow ξ C (hlC i0) (hr'B p.2)
  rw [w462_t_apply]
  simp only [map_add, LinearMap.add_apply, hpair, h2, add_zero,
    w461_dot]

lemma w463_omega_r_t {F : Type} [Field F] {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (C : QCode F n)
    (r : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (hrB : ∀ a, r a ∈ qHerm q C) (hl'C : ∀ a, l' a ∈ C)
    (hpair : ∀ a b, w459_omega hFrob hpow ξ (r a) (r' b) =
      ∑ i, a i * b i)
    (z0 : Fin c → ↥(w404_Ksub hFrob))
    (p : (Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) :
    w459_omega hFrob hpow ξ (r z0) (w462_t hFrob l' r' p) =
      w461_dot hFrob z0 p.2 := by
  have h1 : w459_omega hFrob hpow ξ (r z0) (l' p.1) = 0 := by
    rw [w459_omega_antisymm,
      w459_omega_eq_zero_of_mem_C_B hFrob hpow ξ C (hl'C p.1)
        (hrB z0),
      neg_zero]
  rw [w462_t_apply]
  simp only [map_add, LinearMap.add_apply, h1, hpair, zero_add,
    w461_dot]

theorem w463_weyl_psi_delta {F : Type} [Field F] [Fintype F]
    {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (C : QCode F n)
    (L R : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (hGiso : ∀ x ∈ w462_G hFrob C L R,
      ∀ y ∈ w462_G hFrob C L R, w459_omega hFrob hpow ξ x y = 0)
    (s : ↥(w463_A hFrob hpow (w462_G hFrob C L R)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (hsτ : ∀ u, w459_tau hFrob hpow (s u) =
      (u : Fin n → ↥(w404_Ksub hFrob)))
    (hsG : ∀ u, s u ∈ w462_G hFrob C L R)
    (Γ : ↥(w463_A hFrob hpow (w462_G hFrob C L R)) → ℂ)
    (hΓnorm : ∀ u, ‖Γ u‖ = 1)
    (hΓ : ∀ u u', Γ (u + u') = Γ u * Γ u' *
      χ (w462_BG hFrob hpow ξ (w462_G hFrob C L R) s u u'))
    (θ : ((Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) → ℂ)
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (hl'C : ∀ a, l' a ∈ C) (hr'B : ∀ b, r' b ∈ qHerm q C)
    {δ : Fin n → F} (hδ : δ ∈ C ⊓ qHerm q C)
    (p : (Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) :
    w461_weyl hFrob hpow ξ χ δ
        (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p) =
      w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ δ
          (w463_mem_G_of_mem_Nsub hFrob C L R hδ) •
        w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p := by
  rw [w463_weyl_psi hFrob hpow ξ χ (w462_G hFrob C L R) hGiso s hsτ
      hsG Γ hΓnorm hΓ θ l' r' p
      (w463_mem_G_of_mem_Nsub hFrob C L R hδ),
    w463_omega_delta_t hFrob hpow ξ C l' r' hl'C hr'B hδ p]
  simp

theorem w463_weyl_psi_l {F : Type} [Field F] [Fintype F]
    {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (C : QCode F n)
    (L R : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (hGiso : ∀ x ∈ w462_G hFrob C L R,
      ∀ y ∈ w462_G hFrob C L R, w459_omega hFrob hpow ξ x y = 0)
    (s : ↥(w463_A hFrob hpow (w462_G hFrob C L R)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (hsτ : ∀ u, w459_tau hFrob hpow (s u) =
      (u : Fin n → ↥(w404_Ksub hFrob)))
    (hsG : ∀ u, s u ∈ w462_G hFrob C L R)
    (Γ : ↥(w463_A hFrob hpow (w462_G hFrob C L R)) → ℂ)
    (hΓnorm : ∀ u, ‖Γ u‖ = 1)
    (hΓ : ∀ u u', Γ (u + u') = Γ u * Γ u' *
      χ (w462_BG hFrob hpow ξ (w462_G hFrob C L R) s u u'))
    (θ : ((Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) → ℂ)
    (l : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (hlG : ∀ a, l a ∈ w462_G hFrob C L R)
    (hlC : ∀ a, l a ∈ C) (hr'B : ∀ b, r' b ∈ qHerm q C)
    (hpair : ∀ a b, w459_omega hFrob hpow ξ (l a) (l' b) =
      ∑ i, a i * b i)
    (i0 : Fin k → ↥(w404_Ksub hFrob))
    (p : (Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) :
    w461_weyl hFrob hpow ξ χ (l i0)
        (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p) =
      (χ (w461_dot hFrob i0 p.1) *
        w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ (l i0)
          (hlG i0)) •
        w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p := by
  rw [w463_weyl_psi hFrob hpow ξ χ (w462_G hFrob C L R) hGiso s hsτ
      hsG Γ hΓnorm hΓ θ l' r' p (hlG i0),
    w463_omega_l_t hFrob hpow ξ C l l' r' hlC hr'B hpair i0 p]

theorem w463_weyl_psi_r {F : Type} [Field F] [Fintype F]
    {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (C : QCode F n)
    (L R : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (hGiso : ∀ x ∈ w462_G hFrob C L R,
      ∀ y ∈ w462_G hFrob C L R, w459_omega hFrob hpow ξ x y = 0)
    (s : ↥(w463_A hFrob hpow (w462_G hFrob C L R)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (hsτ : ∀ u, w459_tau hFrob hpow (s u) =
      (u : Fin n → ↥(w404_Ksub hFrob)))
    (hsG : ∀ u, s u ∈ w462_G hFrob C L R)
    (Γ : ↥(w463_A hFrob hpow (w462_G hFrob C L R)) → ℂ)
    (hΓnorm : ∀ u, ‖Γ u‖ = 1)
    (hΓ : ∀ u u', Γ (u + u') = Γ u * Γ u' *
      χ (w462_BG hFrob hpow ξ (w462_G hFrob C L R) s u u'))
    (θ : ((Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) → ℂ)
    (r : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (hrG : ∀ a, r a ∈ w462_G hFrob C L R)
    (hrB : ∀ a, r a ∈ qHerm q C) (hl'C : ∀ a, l' a ∈ C)
    (hpair : ∀ a b, w459_omega hFrob hpow ξ (r a) (r' b) =
      ∑ i, a i * b i)
    (z0 : Fin c → ↥(w404_Ksub hFrob))
    (p : (Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) :
    w461_weyl hFrob hpow ξ χ (r z0)
        (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p) =
      (χ (w461_dot hFrob z0 p.2) *
        w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ (r z0)
          (hrG z0)) •
        w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p := by
  rw [w463_weyl_psi hFrob hpow ξ χ (w462_G hFrob C L R) hGiso s hsτ
      hsG Γ hΓnorm hΓ θ l' r' p (hrG z0),
    w463_omega_r_t hFrob hpow ξ C r l' r' hrB hl'C hpair z0 p]

noncomputable def w463_UQ {F : Type} [Field F] [Fintype F]
    {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (Γ : ↥(w463_A hFrob hpow G) → ℂ)
    (θ : ((Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) → ℂ)
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (e_q : w358_K F q ≃ Fin q) :
    QEncoder q n k c :=
  fun i z x => w463_U hFrob hpow ξ χ G Γ θ l' r'
    (w441_tilde hFrob e_q i) (w441_tilde hFrob e_q z)
    (w441_tilde hFrob e_q x)

lemma w463_UQ_apply {F : Type} [Field F] [Fintype F] {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (Γ : ↥(w463_A hFrob hpow G) → ℂ)
    (θ : ((Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) → ℂ)
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (e_q : w358_K F q ≃ Fin q)
    (i : QKet q k) (z : QKet q c) (x : QKet q n) :
    w463_UQ hFrob hpow ξ χ G Γ θ l' r' e_q i z x =
      w463_normConst hFrob hpow G *
        θ (w441_tilde hFrob e_q i, w441_tilde hFrob e_q z) *
        χ (w461_dot hFrob
          (w459_sigma hFrob hpow ξ
            (w462_t hFrob l' r'
              (w441_tilde hFrob e_q i, w441_tilde hFrob e_q z)))
          (w441_tilde hFrob e_q x)) *
        (if hx : w441_tilde hFrob e_q x -
            w459_tau hFrob hpow
              (w462_t hFrob l' r'
                (w441_tilde hFrob e_q i, w441_tilde hFrob e_q z)) ∈
            w463_A hFrob hpow G then
          Γ ⟨w441_tilde hFrob e_q x -
            w459_tau hFrob hpow
              (w462_t hFrob l' r'
                (w441_tilde hFrob e_q i, w441_tilde hFrob e_q z)), hx⟩
        else 0) :=
  w463_U_apply hFrob hpow ξ χ G Γ θ l' r'
    (w441_tilde hFrob e_q i) (w441_tilde hFrob e_q z)
    (w441_tilde hFrob e_q x)

lemma w464_inner_smul {F : Type} [Field F] [Fintype F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (c d : ℂ)
    (f g : (Fin n → ↥(w404_Ksub hFrob)) → ℂ) :
    w461_inner hFrob (c • f) (d • g) =
      (starRingEnd ℂ) c * d * w461_inner hFrob f g := by
  rw [w461_inner, w461_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  ring

lemma w464_lambda_norm {F : Type} [Field F] [Fintype F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (Γ : ↥(w463_A hFrob hpow G) → ℂ)
    (hΓnorm : ∀ u, ‖Γ u‖ = 1)
    {g : Fin n → F} (hg : g ∈ G) :
    ‖w463_lambda hFrob hpow ξ χ G Γ g hg‖ = 1 := by
  rw [w463_lambda, norm_div, AddChar.norm_apply, hΓnorm, div_one]

lemma w464_inner_eq_zero_of_eigen {F : Type} [Field F] [Fintype F]
    {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (w : Fin n → F)
    {f g : (Fin n → ↥(w404_Ksub hFrob)) → ℂ} {α β : ℂ}
    (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hαβ : α ≠ β)
    (hf : w461_weyl hFrob hpow ξ χ w f = α • f)
    (hg : w461_weyl hFrob hpow ξ χ w g = β • g) :
    w461_inner hFrob f g = 0 := by
  have hunit := w461_inner_weyl hFrob hpow ξ χ w f g
  rw [hf, hg, w464_inner_smul] at hunit
  by_contra hI
  have h1 : (starRingEnd ℂ) α * β = 1 :=
    mul_right_cancel₀ hI (by simpa using hunit)
  have hαc : α * (starRingEnd ℂ) α = 1 := by
    rw [mul_comm, Complex.conj_mul', hα]
    norm_num
  have hβα : β = α := by
    calc β = (α * (starRingEnd ℂ) α) * β := by rw [hαc, one_mul]
      _ = α * ((starRingEnd ℂ) α * β) := by ring
      _ = α := by rw [h1, mul_one]
  exact hαβ hβα.symm

lemma w464_exists_chi_dot_ne {F : Type} [Field F] [Fintype F]
    {q k : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (hχ : χ ≠ 1)
    {i j : Fin k → ↥(w404_Ksub hFrob)} (hij : i ≠ j) :
    ∃ i0 : Fin k → ↥(w404_Ksub hFrob),
      χ (w461_dot hFrob i0 i) ≠ χ (w461_dot hFrob i0 j) := by
  obtain ⟨t, ht⟩ : ∃ t, i t ≠ j t := by
    by_contra h
    push_neg at h
    exact hij (funext h)
  obtain ⟨a0, ha0⟩ : ∃ a0 : ↥(w404_Ksub hFrob), χ a0 ≠ 1 := by
    by_contra h
    push_neg at h
    apply hχ
    ext a
    simp [h a]
  set d : ↥(w404_Ksub hFrob) := i t - j t with hd_def
  have hd : d ≠ 0 := sub_ne_zero.mpr ht
  have hdot : ∀ (a : ↥(w404_Ksub hFrob))
      (u : Fin k → ↥(w404_Ksub hFrob)),
      w461_dot hFrob (Pi.single t a) u = a * u t := by
    intro a u
    rw [w461_dot, Finset.sum_eq_single t]
    · simp [Pi.single_apply]
    · intro b _ hb
      simp [Pi.single_apply, hb]
    · simp
  refine ⟨Pi.single t (a0 / d), ?_⟩
  rw [hdot, hdot]
  intro hEq
  have h1 : (a0 / d) * i t = (a0 / d) * j t + a0 := by
    have h2 : (a0 / d) * (i t - j t) = a0 := by
      rw [← hd_def]
      exact div_mul_cancel₀ a0 hd
    rw [mul_sub] at h2
    have h3 := eq_add_of_sub_eq h2
    rw [add_comm] at h3
    exact h3
  rw [h1, AddChar.map_add_eq_mul] at hEq
  have hχne : χ ((a0 / d) * j t) ≠ 0 := by
    intro hz
    have hnorm := AddChar.norm_apply χ ((a0 / d) * j t)
    rw [hz, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have h3 : χ a0 = 1 :=
    mul_left_cancel₀ hχne (by simpa using hEq)
  exact ha0 h3

lemma w464_inner_psi_self {F : Type} [Field F] [Fintype F]
    {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ)
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (Γ : ↥(w463_A hFrob hpow G) → ℂ)
    (hΓnorm : ∀ u, ‖Γ u‖ = 1)
    (θ : ((Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) → ℂ)
    (hθnorm : ∀ p, ‖θ p‖ = 1)
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (p : (Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) :
    w461_inner hFrob (w463_psi hFrob hpow ξ χ G Γ θ l' r' p)
        (w463_psi hFrob hpow ξ χ G Γ θ l' r' p) = 1 := by
  rw [w463_psi, w464_inner_smul, w461_inner_weyl,
    w463_inner_psi00_self hFrob hpow G Γ hΓnorm, mul_one,
    Complex.conj_mul', hθnorm p]
  norm_num

lemma w464_inner_psi_eq_zero_of_fst_ne {F : Type} [Field F]
    [Fintype F] {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (hχ : χ ≠ 1)
    (C : QCode F n)
    (L R : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (hGiso : ∀ x ∈ w462_G hFrob C L R,
      ∀ y ∈ w462_G hFrob C L R, w459_omega hFrob hpow ξ x y = 0)
    (s : ↥(w463_A hFrob hpow (w462_G hFrob C L R)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (hsτ : ∀ u, w459_tau hFrob hpow (s u) =
      (u : Fin n → ↥(w404_Ksub hFrob)))
    (hsG : ∀ u, s u ∈ w462_G hFrob C L R)
    (Γ : ↥(w463_A hFrob hpow (w462_G hFrob C L R)) → ℂ)
    (hΓnorm : ∀ u, ‖Γ u‖ = 1)
    (hΓ : ∀ u u', Γ (u + u') = Γ u * Γ u' *
      χ (w462_BG hFrob hpow ξ (w462_G hFrob C L R) s u u'))
    (θ : ((Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) → ℂ)
    (l : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (hlG : ∀ a, l a ∈ w462_G hFrob C L R)
    (hlC : ∀ a, l a ∈ C) (hr'B : ∀ b, r' b ∈ qHerm q C)
    (hpair : ∀ a b, w459_omega hFrob hpow ξ (l a) (l' b) =
      ∑ i, a i * b i)
    {p p' : (Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))}
    (hp : p.1 ≠ p'.1) :
    w461_inner hFrob
        (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p)
        (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p') =
      0 := by
  obtain ⟨i0, hi0⟩ := w464_exists_chi_dot_ne hFrob χ hχ hp
  have hlamNorm : ‖w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ
      (l i0) (hlG i0)‖ = 1 :=
    w464_lambda_norm hFrob hpow ξ χ (w462_G hFrob C L R) Γ hΓnorm
      (hlG i0)
  have hlamNe : w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ
      (l i0) (hlG i0) ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hlamNorm
    exact zero_ne_one hlamNorm
  refine w464_inner_eq_zero_of_eigen hFrob hpow ξ χ (l i0)
    (α := χ (w461_dot hFrob i0 p.1) *
      w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ (l i0)
        (hlG i0))
    (β := χ (w461_dot hFrob i0 p'.1) *
      w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ (l i0)
        (hlG i0))
    ?_ ?_ ?_
    (w463_weyl_psi_l hFrob hpow ξ χ C L R hGiso s hsτ hsG Γ hΓnorm
      hΓ θ l l' r' hlG hlC hr'B hpair i0 p)
    (w463_weyl_psi_l hFrob hpow ξ χ C L R hGiso s hsτ hsG Γ hΓnorm
      hΓ θ l l' r' hlG hlC hr'B hpair i0 p')
  · rw [norm_mul, AddChar.norm_apply, hlamNorm, mul_one]
  · rw [norm_mul, AddChar.norm_apply, hlamNorm, mul_one]
  · intro hEq
    exact hi0 (mul_right_cancel₀ hlamNe hEq)

lemma w464_inner_psi_eq_zero_of_snd_ne {F : Type} [Field F]
    [Fintype F] {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (hχ : χ ≠ 1)
    (C : QCode F n)
    (L R : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (hGiso : ∀ x ∈ w462_G hFrob C L R,
      ∀ y ∈ w462_G hFrob C L R, w459_omega hFrob hpow ξ x y = 0)
    (s : ↥(w463_A hFrob hpow (w462_G hFrob C L R)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (hsτ : ∀ u, w459_tau hFrob hpow (s u) =
      (u : Fin n → ↥(w404_Ksub hFrob)))
    (hsG : ∀ u, s u ∈ w462_G hFrob C L R)
    (Γ : ↥(w463_A hFrob hpow (w462_G hFrob C L R)) → ℂ)
    (hΓnorm : ∀ u, ‖Γ u‖ = 1)
    (hΓ : ∀ u u', Γ (u + u') = Γ u * Γ u' *
      χ (w462_BG hFrob hpow ξ (w462_G hFrob C L R) s u u'))
    (θ : ((Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) → ℂ)
    (r : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (hrG : ∀ a, r a ∈ w462_G hFrob C L R)
    (hrB : ∀ a, r a ∈ qHerm q C) (hl'C : ∀ a, l' a ∈ C)
    (hpair : ∀ a b, w459_omega hFrob hpow ξ (r a) (r' b) =
      ∑ i, a i * b i)
    {p p' : (Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))}
    (hp : p.2 ≠ p'.2) :
    w461_inner hFrob
        (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p)
        (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p') =
      0 := by
  obtain ⟨z0, hz0⟩ := w464_exists_chi_dot_ne hFrob χ hχ hp
  have hlamNorm : ‖w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ
      (r z0) (hrG z0)‖ = 1 :=
    w464_lambda_norm hFrob hpow ξ χ (w462_G hFrob C L R) Γ hΓnorm
      (hrG z0)
  have hlamNe : w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ
      (r z0) (hrG z0) ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hlamNorm
    exact zero_ne_one hlamNorm
  refine w464_inner_eq_zero_of_eigen hFrob hpow ξ χ (r z0)
    (α := χ (w461_dot hFrob z0 p.2) *
      w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ (r z0)
        (hrG z0))
    (β := χ (w461_dot hFrob z0 p'.2) *
      w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ (r z0)
        (hrG z0))
    ?_ ?_ ?_
    (w463_weyl_psi_r hFrob hpow ξ χ C L R hGiso s hsτ hsG Γ hΓnorm
      hΓ θ r l' r' hrG hrB hl'C hpair z0 p)
    (w463_weyl_psi_r hFrob hpow ξ χ C L R hGiso s hsτ hsG Γ hΓnorm
      hΓ θ r l' r' hrG hrB hl'C hpair z0 p')
  · rw [norm_mul, AddChar.norm_apply, hlamNorm, mul_one]
  · rw [norm_mul, AddChar.norm_apply, hlamNorm, mul_one]
  · intro hEq
    exact hz0 (mul_right_cancel₀ hlamNe hEq)

theorem w464_qIso_UQ {F : Type} [Field F] [Fintype F]
    {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (hχ : χ ≠ 1)
    (C : QCode F n)
    (L R : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (hGiso : ∀ x ∈ w462_G hFrob C L R,
      ∀ y ∈ w462_G hFrob C L R, w459_omega hFrob hpow ξ x y = 0)
    (s : ↥(w463_A hFrob hpow (w462_G hFrob C L R)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (hsτ : ∀ u, w459_tau hFrob hpow (s u) =
      (u : Fin n → ↥(w404_Ksub hFrob)))
    (hsG : ∀ u, s u ∈ w462_G hFrob C L R)
    (Γ : ↥(w463_A hFrob hpow (w462_G hFrob C L R)) → ℂ)
    (hΓnorm : ∀ u, ‖Γ u‖ = 1)
    (hΓ : ∀ u u', Γ (u + u') = Γ u * Γ u' *
      χ (w462_BG hFrob hpow ξ (w462_G hFrob C L R) s u u'))
    (θ : ((Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) → ℂ)
    (hθnorm : ∀ p, ‖θ p‖ = 1)
    (l : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (hlG : ∀ a, l a ∈ w462_G hFrob C L R)
    (hlC : ∀ a, l a ∈ C)
    (hrG : ∀ a, r a ∈ w462_G hFrob C L R)
    (hrB : ∀ a, r a ∈ qHerm q C)
    (hl'C : ∀ a, l' a ∈ C) (hr'B : ∀ b, r' b ∈ qHerm q C)
    (hpair_l : ∀ a b, w459_omega hFrob hpow ξ (l a) (l' b) =
      ∑ i, a i * b i)
    (hpair_r : ∀ a b, w459_omega hFrob hpow ξ (r a) (r' b) =
      ∑ i, a i * b i)
    (e_q : w358_K F q ≃ Fin q) :
    qIso (w463_UQ hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
      e_q) := by
  intro i a j b
  have hsum : (∑ x, star (w463_UQ hFrob hpow ξ χ
        (w462_G hFrob C L R) Γ θ l' r' e_q i a x) *
        w463_UQ hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' e_q
          j b x) =
      w461_inner hFrob
        (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
          (w441_tilde hFrob e_q i, w441_tilde hFrob e_q a))
        (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
          (w441_tilde hFrob e_q j, w441_tilde hFrob e_q b)) := by
    rw [w461_inner, ← Equiv.sum_comp (w441_qketEquiv hFrob e_q)
      (fun y => (starRingEnd ℂ)
        (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
          (w441_tilde hFrob e_q i, w441_tilde hFrob e_q a) y) *
        w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
          (w441_tilde hFrob e_q j, w441_tilde hFrob e_q b) y)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rfl
  rw [hsum]
  by_cases h : i = j ∧ a = b
  · rw [if_pos h, h.1, h.2]
    exact w464_inner_psi_self hFrob hpow ξ χ (w462_G hFrob C L R) Γ
      hΓnorm θ hθnorm l' r' _
  · rw [if_neg h]
    by_cases hi : i = j
    · have ha : a ≠ b := fun ha => h ⟨hi, ha⟩
      refine w464_inner_psi_eq_zero_of_snd_ne hFrob hpow ξ χ hχ C L R
        hGiso s hsτ hsG Γ hΓnorm hΓ θ r l' r' hrG hrB hl'C hpair_r ?_
      intro ht
      exact ha ((w441_qketEquiv hFrob e_q).injective ht)
    · refine w464_inner_psi_eq_zero_of_fst_ne hFrob hpow ξ χ hχ C L R
        hGiso s hsτ hsG Γ hΓnorm hΓ θ l l' r' hlG hlC hr'B hpair_l ?_
      intro ht
      exact hi ((w441_qketEquiv hFrob e_q).injective ht)

variable {F : Type} [Field F] [Fintype F] {q n : ℕ}
variable (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
variable (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F) (hξ : ξ ^ q ≠ ξ)
variable (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (hχ : χ ≠ 1)
variable (hcard : Fintype.card ↥(w404_Ksub hFrob) = q)

def w465_supp {F : Type} [Field F] {n : ℕ} (S : Finset (Fin n)) (w : Fin n → F) : Prop :=
  ∀ t ∉ S, w t = 0

noncomputable def w465_adj {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ) (w : Fin n → F) :
    ((Fin n → ↥(w404_Ksub hFrob)) → ℂ) →ₗ[ℂ]
      ((Fin n → ↥(w404_Ksub hFrob)) → ℂ) :=
  χ (-(w461_dot hFrob (w459_sigma hFrob hpow ξ w)
      (w459_tau hFrob hpow w))) •
    w461_weyl hFrob hpow ξ χ (-w)

noncomputable def w465_coeff {F : Type} [Field F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x) (ξ : F)
    (χ : AddChar ↥(w404_Ksub hFrob) ℂ)
    (T : ((Fin n → ↥(w404_Ksub hFrob)) → ℂ) →ₗ[ℂ]
      ((Fin n → ↥(w404_Ksub hFrob)) → ℂ)) (w : Fin n → F) : ℂ :=
  ((q : ℂ) ^ n)⁻¹ *
    LinearMap.trace ℂ ((Fin n → ↥(w404_Ksub hFrob)) → ℂ)
      (w465_adj hFrob hpow ξ χ w ∘ₗ T)

noncomputable def w465_E {F : Type} [Field F] [Fintype F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (S : Finset (Fin n))
    (A B : Fin n → ↥(w404_Ksub hFrob)) :
    ((Fin n → ↥(w404_Ksub hFrob)) → ℂ) →ₗ[ℂ]
      ((Fin n → ↥(w404_Ksub hFrob)) → ℂ) where
  toFun f x := ∑ y,
    if (∀ r ∈ S, x r = A r ∧ y r = B r) ∧ (∀ r ∉ S, x r = y r)
    then f y else 0
  map_add' f g := by
    funext x
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp [Pi.add_apply]
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp

lemma w465_E_apply {F : Type} [Field F] [Fintype F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (S : Finset (Fin n))
    (A B : Fin n → ↥(w404_Ksub hFrob))
    (f : (Fin n → ↥(w404_Ksub hFrob)) → ℂ)
    (x : Fin n → ↥(w404_Ksub hFrob)) :
    w465_E hFrob S A B f x = ∑ y,
      if (∀ r ∈ S, x r = A r ∧ y r = B r) ∧ (∀ r ∉ S, x r = y r)
      then f y else 0 := rfl

noncomputable def w465_state {F : Type} [Field F] {q n k c : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (e_q : w358_K F q ≃ Fin q) (U : QEncoder q n k c)
    (i : QKet q k) (z : QKet q c) :
    (Fin n → ↥(w404_Ksub hFrob)) → ℂ :=
  fun y => U i z ((w441_qketEquiv hFrob e_q).symm y)

lemma w465_comp_sum {ι M N P : Type}
    [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
    [Module ℂ M] [Module ℂ N] [Module ℂ P]
    (s : Finset ι) (f : N →ₗ[ℂ] P) (g : ι → M →ₗ[ℂ] N) :
    f ∘ₗ (∑ i ∈ s, g i) = ∑ i ∈ s, f ∘ₗ g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
      LinearMap.comp_add, ih]

include hFrob hpow ξ hξ χ hχ hcard in
lemma w465_q_pos : 0 < q := by
  have h : 0 < Fintype.card ↥(w404_Ksub hFrob) :=
    Fintype.card_pos_iff.mpr ⟨0⟩
  omega

include hFrob hpow ξ hξ χ hχ hcard in
lemma w465_qn_ne_zero : (q : ℂ) ^ n ≠ 0 := by
  apply pow_ne_zero
  exact_mod_cast (w465_q_pos hFrob hpow ξ hξ χ hχ hcard).ne'

include hFrob hpow ξ hξ χ hχ hcard in
lemma w465_card_F : Fintype.card F = q ^ 2 := by
  have h := Fintype.card_congr
    (w459_tauSigmaEquiv (n := 1) hFrob hpow ξ hξ).toEquiv
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
    pow_one] at h
  rw [hcard] at h
  rw [h, pow_two]

include hFrob hpow ξ hξ χ hχ hcard in
theorem w465_supp_card (S : Finset (Fin n)) :
    Fintype.card {w : Fin n → F // w465_supp S w} = q ^ (2 * S.card) := by
  classical
  let e : {w : Fin n → F // w465_supp S w} ≃ (↥S → F) :=
    { toFun := fun w t => w.1 t.1
      invFun := fun g => ⟨fun t => if h : t ∈ S then g ⟨t, h⟩ else 0,
        (fun t ht => dif_neg ht :
          ∀ t ∉ S, (if h : t ∈ S then g ⟨t, h⟩ else 0) = 0)⟩
      left_inv := fun w => by
        apply Subtype.ext
        funext t
        by_cases ht : t ∈ S
        · simp [ht]
        · have hw2 : ∀ t ∉ S, w.1 t = 0 := w.2
          simp [ht, hw2 t ht]
      right_inv := fun g => by
        funext t
        simp }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
    w465_card_F hFrob hpow ξ hξ χ hχ hcard, ← pow_mul, mul_comm]

include hFrob hpow ξ hξ χ hχ hcard in
lemma w465_trace_adj_sum {ι : Type} [Fintype ι]
    (v : ι → Fin n → F) (hv : Function.Injective v)
    (c : ι → ℂ) (i : ι) :
    LinearMap.trace ℂ ((Fin n → ↥(w404_Ksub hFrob)) → ℂ)
        (w465_adj hFrob hpow ξ χ (v i) ∘ₗ
          ∑ j, c j • w461_weyl hFrob hpow ξ χ (v j)) =
      c i * (q : ℂ) ^ n := by
  rw [w465_comp_sum, map_sum]
  have hterm : ∀ j : ι,
      LinearMap.trace ℂ ((Fin n → ↥(w404_Ksub hFrob)) → ℂ)
          (w465_adj hFrob hpow ξ χ (v i) ∘ₗ
            (c j • w461_weyl hFrob hpow ξ χ (v j))) =
        if j = i then c i * (q : ℂ) ^ n else 0 := by
    intro j
    rw [LinearMap.comp_smul, map_smul, smul_eq_mul, w465_adj,
      w461_trace_weyl_adjoint_mul hFrob hpow ξ hξ χ hχ hcard]
    by_cases hji : j = i
    · rw [if_pos hji, if_pos (by rw [hji]), hji]
    · rw [if_neg hji, if_neg (fun h => hji (hv h).symm), mul_zero]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  simp

include hFrob hpow ξ hξ χ hχ hcard in
theorem w465_weyl_linearIndependent {ι : Type} [Fintype ι]
    (v : ι → Fin n → F) (hv : Function.Injective v) :
    LinearIndependent ℂ (fun i => w461_weyl hFrob hpow ξ χ (v i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := w465_trace_adj_sum hFrob hpow ξ hξ χ hχ hcard v hv g i
  rw [hg] at h
  simp only [LinearMap.comp_zero, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_right
    (w465_qn_ne_zero hFrob hpow ξ hξ χ hχ hcard)

include hFrob hpow ξ hξ χ hχ hcard in
theorem w465_weyl_supp_linearIndependent (S : Finset (Fin n)) :
    LinearIndependent ℂ
      (fun w : {w : Fin n → F // w465_supp S w} =>
        w461_weyl hFrob hpow ξ χ w.1) :=
  w465_weyl_linearIndependent hFrob hpow ξ hξ χ hχ hcard _
    Subtype.val_injective

include hFrob hpow ξ hξ χ hχ hcard in
theorem w465_finrank_span_supp (S : Finset (Fin n)) :
    Module.finrank ℂ
        ↥(Submodule.span ℂ
          (Set.range (fun w : {w : Fin n → F // w465_supp S w} =>
            w461_weyl hFrob hpow ξ χ w.1))) =
      q ^ (2 * S.card) := by
  rw [Module.finrank_eq_card_basis
    (Module.Basis.span
      (w465_weyl_supp_linearIndependent hFrob hpow ξ hξ χ hχ hcard S)),
    w465_supp_card hFrob hpow ξ hξ χ hχ hcard S]

include hFrob hpow ξ hξ χ hχ hcard in
lemma w465_finrank_end :
    Module.finrank ℂ
        (((Fin n → ↥(w404_Ksub hFrob)) → ℂ) →ₗ[ℂ]
          ((Fin n → ↥(w404_Ksub hFrob)) → ℂ)) =
      q ^ (2 * n) := by
  rw [Module.finrank_linearMap ℂ ℂ _ _, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fun, Fintype.card_fin, hcard, ← pow_add]
  congr 1
  ring

include hFrob hpow ξ hξ χ hχ hcard in
theorem w465_pauli_expansion
    (T : ((Fin n → ↥(w404_Ksub hFrob)) → ℂ) →ₗ[ℂ]
      ((Fin n → ↥(w404_Ksub hFrob)) → ℂ)) :
    T = ∑ w, w465_coeff hFrob hpow ξ χ T w •
      w461_weyl hFrob hpow ξ χ w := by
  classical
  have hli := w465_weyl_linearIndependent hFrob hpow ξ hξ χ hχ hcard
    (fun w : Fin n → F => w) Function.injective_id
  have hcardι : Fintype.card (Fin n → F) =
      Module.finrank ℂ
        (((Fin n → ↥(w404_Ksub hFrob)) → ℂ) →ₗ[ℂ]
          ((Fin n → ↥(w404_Ksub hFrob)) → ℂ)) := by
    rw [w465_finrank_end (n := n) hFrob hpow ξ hξ χ hχ hcard, Fintype.card_fun, Fintype.card_fin,
      w465_card_F hFrob hpow ξ hξ χ hχ hcard, ← pow_mul, mul_comm]
  have hspan := hli.span_eq_top_of_card_eq_finrank hcardι
  have hmem : T ∈ Submodule.span ℂ
      (Set.range (fun w : Fin n → F => w461_weyl hFrob hpow ξ χ w)) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have hcoeff : ∀ v : Fin n → F,
      c v = w465_coeff hFrob hpow ξ χ T v := by
    intro v
    have h := w465_trace_adj_sum hFrob hpow ξ hξ χ hχ hcard
      (fun w : Fin n → F => w) Function.injective_id c v
    rw [hc] at h
    rw [w465_coeff, h, mul_comm (c v), ← mul_assoc,
      inv_mul_cancel₀ (w465_qn_ne_zero hFrob hpow ξ hξ χ hχ hcard), one_mul]
  calc T = ∑ w, c w • w461_weyl hFrob hpow ξ χ w := hc.symm
    _ = ∑ w, w465_coeff hFrob hpow ξ χ T w •
          w461_weyl hFrob hpow ξ χ w :=
        Finset.sum_congr rfl fun w _ => by rw [hcoeff w]

include hFrob hpow ξ hξ χ hχ hcard in
theorem w465_weyl_comp_E (S : Finset (Fin n))
    (A B : Fin n → ↥(w404_Ksub hFrob)) (v : Fin n → F)
    (hv : ∀ t ∈ S, v t = 0) :
    w461_weyl hFrob hpow ξ χ v ∘ₗ w465_E hFrob S A B =
      w465_E hFrob S A B ∘ₗ w461_weyl hFrob hpow ξ χ v := by
  classical
  have hτ : ∀ t ∈ S, w459_tau hFrob hpow v t = 0 := by
    intro t ht
    apply Subtype.ext
    show v t + (v t) ^ q = ((0 : ↥(w404_Ksub hFrob)) : F)
    rw [hv t ht]
    simp [w404_zero_pow hFrob]
  have hσ : ∀ t ∈ S, w459_sigma hFrob hpow ξ v t = 0 := by
    intro t ht
    apply Subtype.ext
    show ξ * v t + (ξ * v t) ^ q = ((0 : ↥(w404_Ksub hFrob)) : F)
    rw [hv t ht]
    simp [w404_zero_pow hFrob]
  apply LinearMap.ext
  intro f
  funext x
  simp only [LinearMap.comp_apply, w461_weyl_apply, w465_E_apply]
  rw [Finset.mul_sum]
  have hreindex : (∑ y, if (∀ r ∈ S, x r = A r ∧ y r = B r) ∧
        (∀ r ∉ S, x r = y r)
      then χ (w461_dot hFrob (w459_sigma hFrob hpow ξ v) y) *
        f (y - w459_tau hFrob hpow v) else 0) =
      ∑ z, if (∀ r ∈ S, x r = A r ∧ (z + w459_tau hFrob hpow v) r = B r) ∧
          (∀ r ∉ S, x r = (z + w459_tau hFrob hpow v) r)
        then χ (w461_dot hFrob (w459_sigma hFrob hpow ξ v)
            (z + w459_tau hFrob hpow v)) * f z else 0 := by
    rw [← Equiv.sum_comp (Equiv.addRight (w459_tau hFrob hpow v))
      (fun y => if (∀ r ∈ S, x r = A r ∧ y r = B r) ∧
          (∀ r ∉ S, x r = y r)
        then χ (w461_dot hFrob (w459_sigma hFrob hpow ξ v) y) *
          f (y - w459_tau hFrob hpow v) else 0)]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [hreindex]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hcond : ((∀ r ∈ S, x r = A r ∧
        (z + w459_tau hFrob hpow v) r = B r) ∧
      (∀ r ∉ S, x r = (z + w459_tau hFrob hpow v) r)) ↔
      (∀ r ∈ S, (x - w459_tau hFrob hpow v) r = A r ∧ z r = B r) ∧
        (∀ r ∉ S, (x - w459_tau hFrob hpow v) r = z r) := by
    constructor
    · rintro ⟨hS, hout⟩
      constructor
      · intro r hr
        obtain ⟨hxA, hzB⟩ := hS r hr
        refine ⟨?_, ?_⟩
        · rw [Pi.sub_apply, hτ r hr, sub_zero]; exact hxA
        · have := hzB
          rw [Pi.add_apply, hτ r hr, add_zero] at this
          exact this
      · intro r hr
        have h := hout r hr
        rw [Pi.add_apply] at h
        rw [Pi.sub_apply]
        linear_combination h
    · rintro ⟨hS, hout⟩
      constructor
      · intro r hr
        obtain ⟨hxA, hzB⟩ := hS r hr
        refine ⟨?_, ?_⟩
        · rw [Pi.sub_apply, hτ r hr, sub_zero] at hxA; exact hxA
        · rw [Pi.add_apply, hτ r hr, add_zero]; exact hzB
      · intro r hr
        have h := hout r hr
        rw [Pi.sub_apply] at h
        rw [Pi.add_apply]
        linear_combination h
  by_cases hc : (∀ r ∈ S, (x - w459_tau hFrob hpow v) r = A r ∧
        z r = B r) ∧ (∀ r ∉ S, (x - w459_tau hFrob hpow v) r = z r)
  · rw [if_pos (hcond.mpr hc), if_pos hc]
    have hdot : w461_dot hFrob (w459_sigma hFrob hpow ξ v)
          (z + w459_tau hFrob hpow v) =
        w461_dot hFrob (w459_sigma hFrob hpow ξ v) x := by
      rw [w461_dot, w461_dot]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : t ∈ S
      · rw [hσ t ht]; simp
      · have h := (hcond.mpr hc).2 t ht
        rw [← h]
    rw [hdot]
  · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc, mul_zero]

include hFrob hpow ξ hξ χ hχ hcard in
lemma w465_tau_sigma_ne (w : Fin n → F) (t : Fin n) (hwt : w t ≠ 0) :
    w459_tau hFrob hpow w t ≠ 0 ∨
      w459_sigma hFrob hpow ξ w t ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨hτ, hσ⟩ := h
  have hsingle : (Pi.single t (w t) : Fin n → F) = 0 := by
    have hinj := (w459_tauSigmaEquiv hFrob hpow ξ hξ).injective
      (a₁ := (Pi.single t (w t) : Fin n → F)) (a₂ := 0) (by
        show (w459_tau hFrob hpow (Pi.single t (w t) : Fin n → F),
            w459_sigma hFrob hpow ξ (Pi.single t (w t) : Fin n → F)) =
          (w459_tau hFrob hpow 0, w459_sigma hFrob hpow ξ 0)
        simp only [map_zero]
        apply Prod.ext <;> funext i <;> apply Subtype.ext
        · by_cases hi : i = t
          · rw [hi]
            show (Pi.single t (w t) : Fin n → F) t +
                ((Pi.single t (w t) : Fin n → F) t) ^ q =
              ((0 : Fin n → ↥(w404_Ksub hFrob)) t : F)
            rw [Pi.single_eq_same]
            have := congrArg (fun y : ↥(w404_Ksub hFrob) => (y : F)) hτ
            rw [w459_tau_apply_coe] at this
            exact this
          · show (Pi.single t (w t) : Fin n → F) i +
                ((Pi.single t (w t) : Fin n → F) i) ^ q =
              ((0 : Fin n → ↥(w404_Ksub hFrob)) i : F)
            rw [Pi.single_apply, if_neg hi]
            simp [w404_zero_pow hFrob]
        · by_cases hi : i = t
          · rw [hi]
            show ξ * (Pi.single t (w t) : Fin n → F) t +
                (ξ * (Pi.single t (w t) : Fin n → F) t) ^ q =
              ((0 : Fin n → ↥(w404_Ksub hFrob)) t : F)
            rw [Pi.single_eq_same]
            have := congrArg (fun y : ↥(w404_Ksub hFrob) => (y : F)) hσ
            rw [w459_sigma_apply_coe] at this
            exact this
          · show ξ * (Pi.single t (w t) : Fin n → F) i +
                (ξ * (Pi.single t (w t) : Fin n → F) i) ^ q =
              ((0 : Fin n → ↥(w404_Ksub hFrob)) i : F)
            rw [Pi.single_apply, if_neg hi]
            simp [w404_zero_pow hFrob])
    exact hinj
  exact hwt (by
    have := congrFun hsingle t
    rwa [Pi.single_eq_same, Pi.zero_apply] at this)

include hFrob hpow ξ hξ χ hχ hcard in
lemma w465_exists_v (S : Finset (Fin n)) (w : Fin n → F)
    (t : Fin n) (ht : t ∉ S) (hwt : w t ≠ 0) :
    ∃ v : Fin n → F, (∀ i ∈ S, v i = 0) ∧
      χ (w459_omega hFrob hpow ξ v w) ≠ 1 := by
  classical
  obtain ⟨a0, ha0⟩ : ∃ a, χ a ≠ 1 := by
    by_contra h
    push_neg at h
    exact hχ (by ext a; simp [h a])
  obtain hτ | hσ := w465_tau_sigma_ne hFrob hpow ξ hξ χ hχ hcard w t hwt
  ·
    set b : ↥(w404_Ksub hFrob) := a0 / w459_tau hFrob hpow w t with hb
    set u : Fin 1 → F :=
      (w459_tauSigmaEquiv (n := 1) hFrob hpow ξ hξ).symm
        (fun _ => 0, fun _ => b) with hu
    have huτ : w459_tau hFrob hpow u = fun _ => 0 := by
      have h := congrArg Prod.fst
        ((w459_tauSigmaEquiv (n := 1) hFrob hpow ξ hξ).right_inv
          (fun _ => 0, fun _ => b))
      exact h
    have huσ : w459_sigma hFrob hpow ξ u = fun _ => b := by
      have h := congrArg Prod.snd
        ((w459_tauSigmaEquiv (n := 1) hFrob hpow ξ hξ).right_inv
          (fun _ => 0, fun _ => b))
      exact h
    refine ⟨(Pi.single t (u 0) : Fin n → F), fun i hi => ?_, ?_⟩
    · show (Pi.single t (u 0) : Fin n → F) i = 0
      rw [Pi.single_apply, if_neg (show i ≠ t from fun h => ht (h ▸ hi))]
    · have hτv : ∀ i, w459_tau hFrob hpow (Pi.single t (u 0)) i =
          if i = t then 0 else 0 := by
        intro i
        by_cases hi : i = t
        · rw [hi, if_pos rfl]
          apply Subtype.ext
          show (Pi.single t (u 0) : Fin n → F) t +
              ((Pi.single t (u 0) : Fin n → F) t) ^ q =
            ((0 : ↥(w404_Ksub hFrob)) : F)
          rw [Pi.single_eq_same]
          have h0 := congrFun huτ 0
          have := congrArg (fun y : ↥(w404_Ksub hFrob) => (y : F)) h0
          rw [w459_tau_apply_coe] at this
          exact this
        · rw [if_neg hi]
          apply Subtype.ext
          show (Pi.single t (u 0) : Fin n → F) i +
              ((Pi.single t (u 0) : Fin n → F) i) ^ q =
            ((0 : ↥(w404_Ksub hFrob)) : F)
          rw [Pi.single_apply, if_neg hi]
          simp [w404_zero_pow hFrob]
      have hσv : ∀ i, w459_sigma hFrob hpow ξ (Pi.single t (u 0)) i =
          if i = t then b else 0 := by
        intro i
        by_cases hi : i = t
        · rw [hi, if_pos rfl]
          apply Subtype.ext
          show ξ * (Pi.single t (u 0) : Fin n → F) t +
              (ξ * (Pi.single t (u 0) : Fin n → F) t) ^ q = (b : F)
          rw [Pi.single_eq_same]
          have h0 := congrFun huσ 0
          have := congrArg (fun y : ↥(w404_Ksub hFrob) => (y : F)) h0
          rw [w459_sigma_apply_coe] at this
          exact this
        · rw [if_neg hi]
          apply Subtype.ext
          show ξ * (Pi.single t (u 0) : Fin n → F) i +
              (ξ * (Pi.single t (u 0) : Fin n → F) i) ^ q =
            ((0 : ↥(w404_Ksub hFrob)) : F)
          rw [Pi.single_apply, if_neg hi]
          simp [w404_zero_pow hFrob]
      have homega : w459_omega hFrob hpow ξ (Pi.single t (u 0)) w = a0 := by
        rw [w459_omega_apply]
        have h1 : (∑ i, w459_sigma hFrob hpow ξ (Pi.single t (u 0)) i *
              w459_tau hFrob hpow w i) = b * w459_tau hFrob hpow w t := by
          rw [Finset.sum_eq_single t]
          · rw [hσv t, if_pos rfl]
          · intro i _ hi
            rw [hσv i, if_neg hi, zero_mul]
          · simp
        have h2 : (∑ i, w459_sigma hFrob hpow ξ w i *
              w459_tau hFrob hpow (Pi.single t (u 0)) i) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hτv i]
          simp
        rw [h1, h2, sub_zero, hb]
        exact div_mul_cancel₀ a0 hτ
      rw [homega]; exact ha0
  ·
    set a : ↥(w404_Ksub hFrob) := -a0 / w459_sigma hFrob hpow ξ w t with ha
    set u : Fin 1 → F :=
      (w459_tauSigmaEquiv (n := 1) hFrob hpow ξ hξ).symm
        (fun _ => a, fun _ => 0) with hu
    have huτ : w459_tau hFrob hpow u = fun _ => a := by
      have h := congrArg Prod.fst
        ((w459_tauSigmaEquiv (n := 1) hFrob hpow ξ hξ).right_inv
          (fun _ => a, fun _ => 0))
      exact h
    have huσ : w459_sigma hFrob hpow ξ u = fun _ => 0 := by
      have h := congrArg Prod.snd
        ((w459_tauSigmaEquiv (n := 1) hFrob hpow ξ hξ).right_inv
          (fun _ => a, fun _ => 0))
      exact h
    refine ⟨(Pi.single t (u 0) : Fin n → F), fun i hi => ?_, ?_⟩
    · show (Pi.single t (u 0) : Fin n → F) i = 0
      rw [Pi.single_apply, if_neg (show i ≠ t from fun h => ht (h ▸ hi))]
    · have hτv : ∀ i, w459_tau hFrob hpow (Pi.single t (u 0)) i =
          if i = t then a else 0 := by
        intro i
        by_cases hi : i = t
        · rw [hi, if_pos rfl]
          apply Subtype.ext
          show (Pi.single t (u 0) : Fin n → F) t +
              ((Pi.single t (u 0) : Fin n → F) t) ^ q = (a : F)
          rw [Pi.single_eq_same]
          have h0 := congrFun huτ 0
          have := congrArg (fun y : ↥(w404_Ksub hFrob) => (y : F)) h0
          rw [w459_tau_apply_coe] at this
          exact this
        · rw [if_neg hi]
          apply Subtype.ext
          show (Pi.single t (u 0) : Fin n → F) i +
              ((Pi.single t (u 0) : Fin n → F) i) ^ q =
            ((0 : ↥(w404_Ksub hFrob)) : F)
          rw [Pi.single_apply, if_neg hi]
          simp [w404_zero_pow hFrob]
      have hσv : ∀ i, w459_sigma hFrob hpow ξ (Pi.single t (u 0)) i =
          if i = t then 0 else 0 := by
        intro i
        by_cases hi : i = t
        · rw [hi, if_pos rfl]
          apply Subtype.ext
          show ξ * (Pi.single t (u 0) : Fin n → F) t +
              (ξ * (Pi.single t (u 0) : Fin n → F) t) ^ q =
            ((0 : ↥(w404_Ksub hFrob)) : F)
          rw [Pi.single_eq_same]
          have h0 := congrFun huσ 0
          have := congrArg (fun y : ↥(w404_Ksub hFrob) => (y : F)) h0
          rw [w459_sigma_apply_coe] at this
          exact this
        · rw [if_neg hi]
          apply Subtype.ext
          show ξ * (Pi.single t (u 0) : Fin n → F) i +
              (ξ * (Pi.single t (u 0) : Fin n → F) i) ^ q =
            ((0 : ↥(w404_Ksub hFrob)) : F)
          rw [Pi.single_apply, if_neg hi]
          simp [w404_zero_pow hFrob]
      have homega : w459_omega hFrob hpow ξ (Pi.single t (u 0)) w = a0 := by
        rw [w459_omega_apply]
        have h1 : (∑ i, w459_sigma hFrob hpow ξ (Pi.single t (u 0)) i *
              w459_tau hFrob hpow w i) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hσv i]; simp
        have h2 : (∑ i, w459_sigma hFrob hpow ξ w i *
              w459_tau hFrob hpow (Pi.single t (u 0)) i) =
            w459_sigma hFrob hpow ξ w t * a := by
          rw [Finset.sum_eq_single t]
          · rw [hτv t, if_pos rfl]
          · intro i _ hi
            rw [hτv i, if_neg hi, mul_zero]
          · simp
        rw [h1, h2, zero_sub, ha]
        field_simp
      rw [homega]; exact ha0

include hFrob hpow ξ hξ χ hχ hcard in
theorem w465_coeff_E_eq_zero_of_not_supp (S : Finset (Fin n))
    (A B : Fin n → ↥(w404_Ksub hFrob)) (w : Fin n → F)
    (hw : ¬ w465_supp S w) :
    w465_coeff hFrob hpow ξ χ (w465_E hFrob S A B) w = 0 := by
  classical
  obtain ⟨t, ht, hwt⟩ : ∃ t ∉ S, w t ≠ 0 := by
    by_contra h
    push_neg at h
    exact hw (show w465_supp S w from h)
  obtain ⟨v, hvS, hχΩ⟩ := w465_exists_v hFrob hpow ξ hξ χ hχ hcard S w t ht hwt
  set D := w465_adj hFrob hpow ξ χ w with hD
  set E := w465_E hFrob S A B with hE
  set Wv := w461_weyl hFrob hpow ξ χ v with hWv
  set adjv := w465_adj hFrob hpow ξ χ v with hadjv
  have hcommE : Wv ∘ₗ E = E ∘ₗ Wv :=
    w465_weyl_comp_E hFrob hpow ξ hξ χ hχ hcard S A B v hvS
  have hcommD : Wv ∘ₗ D =
      χ (-(w459_omega hFrob hpow ξ v w)) • (D ∘ₗ Wv) := by
    rw [hD, w465_adj, LinearMap.comp_smul, w461_weyl_comm]
    have homega : w459_omega hFrob hpow ξ v (-w) =
        -(w459_omega hFrob hpow ξ v w) := by
      simp [map_neg]
    rw [homega, LinearMap.smul_comp, smul_smul, smul_smul]
    congr 1
    exact mul_comm _ _
  have hinv : adjv ∘ₗ Wv = LinearMap.id := by
    rw [hadjv, w465_adj]
    exact w461_weyl_inv_left hFrob hpow ξ χ v
  have hinv' : Wv ∘ₗ adjv = LinearMap.id := by
    rw [hadjv, w465_adj]
    exact w461_weyl_inv_right hFrob hpow ξ χ v
  have hconj : (Wv ∘ₗ (D ∘ₗ E)) ∘ₗ adjv =
      χ (-(w459_omega hFrob hpow ξ v w)) • (D ∘ₗ E) := by
    calc (Wv ∘ₗ (D ∘ₗ E)) ∘ₗ adjv
        = ((Wv ∘ₗ D) ∘ₗ E) ∘ₗ adjv := by
          simp only [LinearMap.comp_assoc]
      _ = χ (-(w459_omega hFrob hpow ξ v w)) •
            (((D ∘ₗ Wv) ∘ₗ E) ∘ₗ adjv) := by
          rw [hcommD, LinearMap.smul_comp, LinearMap.smul_comp]
      _ = χ (-(w459_omega hFrob hpow ξ v w)) •
            ((D ∘ₗ E) ∘ₗ (Wv ∘ₗ adjv)) := by
          congr 1
          calc ((D ∘ₗ Wv) ∘ₗ E) ∘ₗ adjv
              = (D ∘ₗ (Wv ∘ₗ E)) ∘ₗ adjv := by
                simp only [LinearMap.comp_assoc]
            _ = (D ∘ₗ (E ∘ₗ Wv)) ∘ₗ adjv := by rw [hcommE]
            _ = (D ∘ₗ E) ∘ₗ (Wv ∘ₗ adjv) := by
                simp only [LinearMap.comp_assoc]
      _ = χ (-(w459_omega hFrob hpow ξ v w)) • (D ∘ₗ E) := by
          rw [hinv', LinearMap.comp_id]
  have htrace : LinearMap.trace ℂ ((Fin n → ↥(w404_Ksub hFrob)) → ℂ)
        (D ∘ₗ E) =
      χ (-(w459_omega hFrob hpow ξ v w)) *
        LinearMap.trace ℂ ((Fin n → ↥(w404_Ksub hFrob)) → ℂ)
          (D ∘ₗ E) := by
    have hmul := LinearMap.trace_mul_comm ℂ (Wv ∘ₗ (D ∘ₗ E)) adjv
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp] at hmul
    calc LinearMap.trace ℂ ((Fin n → ↥(w404_Ksub hFrob)) → ℂ)
            (D ∘ₗ E)
        = LinearMap.trace ℂ ((Fin n → ↥(w404_Ksub hFrob)) → ℂ)
            (adjv ∘ₗ (Wv ∘ₗ (D ∘ₗ E))) := by
          rw [← LinearMap.comp_assoc, hinv, LinearMap.id_comp]
      _ = LinearMap.trace ℂ ((Fin n → ↥(w404_Ksub hFrob)) → ℂ)
            ((Wv ∘ₗ (D ∘ₗ E)) ∘ₗ adjv) := hmul.symm
      _ = χ (-(w459_omega hFrob hpow ξ v w)) *
            LinearMap.trace ℂ ((Fin n → ↥(w404_Ksub hFrob)) → ℂ)
              (D ∘ₗ E) := by
          rw [hconj, map_smul, smul_eq_mul]
  have hphase : χ (-(w459_omega hFrob hpow ξ v w)) ≠ 1 := by
    intro h
    apply hχΩ
    have h2 : χ (-(w459_omega hFrob hpow ξ v w)) *
        χ (w459_omega hFrob hpow ξ v w) = 1 := by
      rw [← AddChar.map_add_eq_mul, neg_add_cancel]
      simp
    rw [h, one_mul] at h2
    exact h2
  have htr0 : LinearMap.trace ℂ ((Fin n → ↥(w404_Ksub hFrob)) → ℂ)
      (D ∘ₗ E) = 0 := by
    have h0 : (1 - χ (-(w459_omega hFrob hpow ξ v w))) *
        LinearMap.trace ℂ ((Fin n → ↥(w404_Ksub hFrob)) → ℂ)
          (D ∘ₗ E) = 0 := by
      linear_combination htrace
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd (sub_eq_zero.mp h1).symm hphase
    · exact h1
  rw [w465_coeff]
  show ((q : ℂ) ^ n)⁻¹ *
      LinearMap.trace ℂ ((Fin n → ↥(w404_Ksub hFrob)) → ℂ) (D ∘ₗ E) = 0
  rw [htr0, mul_zero]

include hFrob hpow ξ hξ χ hχ hcard in
theorem w465_E_expansion (S : Finset (Fin n))
    (A B : Fin n → ↥(w404_Ksub hFrob)) :
    w465_E hFrob S A B =
      ∑ w : {w : Fin n → F // w465_supp S w},
        w465_coeff hFrob hpow ξ χ (w465_E hFrob S A B) w.1 •
          w461_weyl hFrob hpow ξ χ w.1 := by
  nth_rewrite 1 [w465_pauli_expansion hFrob hpow ξ hξ χ hχ hcard
    (w465_E hFrob S A B)]
  have hsplit := Fintype.sum_subtype_add_sum_subtype (w465_supp S)
    (fun w => w465_coeff hFrob hpow ξ χ (w465_E hFrob S A B) w •
      w461_weyl hFrob hpow ξ χ w)
  have hzero : (∑ w : {w : Fin n → F // ¬ w465_supp S w},
        w465_coeff hFrob hpow ξ χ (w465_E hFrob S A B) w.1 •
          w461_weyl hFrob hpow ξ χ w.1) = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [w465_coeff_E_eq_zero_of_not_supp hFrob hpow ξ hξ χ hχ hcard
      S A B w.1 w.2, zero_smul]
  calc (∑ w, w465_coeff hFrob hpow ξ χ (w465_E hFrob S A B) w •
          w461_weyl hFrob hpow ξ χ w)
      = (∑ w : {w : Fin n → F // w465_supp S w},
            w465_coeff hFrob hpow ξ χ (w465_E hFrob S A B) w.1 •
              w461_weyl hFrob hpow ξ χ w.1) +
          ∑ w : {w : Fin n → F // ¬ w465_supp S w},
            w465_coeff hFrob hpow ξ χ (w465_E hFrob S A B) w.1 •
              w461_weyl hFrob hpow ξ χ w.1 := hsplit.symm
    _ = ∑ w : {w : Fin n → F // w465_supp S w},
          w465_coeff hFrob hpow ξ χ (w465_E hFrob S A B) w.1 •
            w461_weyl hFrob hpow ξ χ w.1 := by
        rw [hzero, add_zero]

include hFrob hpow ξ hξ χ hχ hcard in
theorem w465_E_mem_span (S : Finset (Fin n))
    (A B : Fin n → ↥(w404_Ksub hFrob)) :
    w465_E hFrob S A B ∈ Submodule.span ℂ
      (Set.range (fun w : {w : Fin n → F // w465_supp S w} =>
        w461_weyl hFrob hpow ξ χ w.1)) := by
  rw [w465_E_expansion hFrob hpow ξ hξ χ hχ hcard S A B]
  refine Submodule.sum_mem _ fun w _ => ?_
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨w, rfl⟩)

include hFrob hpow ξ hξ χ hχ hcard in
theorem w465_trace_E (S : Finset (Fin n))
    (A B : Fin n → ↥(w404_Ksub hFrob)) :
    LinearMap.trace ℂ ((Fin n → ↥(w404_Ksub hFrob)) → ℂ)
        (w465_E hFrob S A B) =
      if (∀ r ∈ S, A r = B r) then (q : ℂ) ^ (n - S.card) else 0 := by
  classical
  have hdiag : LinearMap.trace ℂ ((Fin n → ↥(w404_Ksub hFrob)) → ℂ)
        (w465_E hFrob S A B) =
      ∑ x : Fin n → ↥(w404_Ksub hFrob),
        if (∀ r ∈ S, x r = A r ∧ x r = B r) then (1 : ℂ) else 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ
      (Pi.basisFun ℂ (Fin n → ↥(w404_Ksub hFrob)))]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
      Pi.basisFun_repr, Pi.basisFun_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [w465_E_apply]
    rw [Finset.sum_eq_single x]
    · by_cases hc : (∀ r ∈ S, x r = A r ∧ x r = B r) ∧
          (∀ r ∉ S, x r = x r)
      · rw [if_pos hc, if_pos hc.1]
        simp
      · rw [if_neg hc, if_neg (fun h => hc ⟨h, fun r _ => rfl⟩)]
    · intro y _ hyx
      by_cases hc : (∀ r ∈ S, x r = A r ∧ y r = B r) ∧
          (∀ r ∉ S, x r = y r)
      · rw [if_pos hc]
        simp only [Pi.single_apply, if_neg hyx]
      · rw [if_neg hc]
    · simp
  rw [hdiag]
  by_cases hAB : ∀ r ∈ S, A r = B r
  · rw [if_pos hAB]
    have hcond : ∀ x : Fin n → ↥(w404_Ksub hFrob),
        (∀ r ∈ S, x r = A r ∧ x r = B r) ↔ ∀ r ∈ S, x r = A r := by
      intro x
      constructor
      · intro h r hr; exact (h r hr).1
      · intro h r hr
        exact ⟨h r hr, by rw [h r hr, hAB r hr]⟩
    have hsum : (∑ x : Fin n → ↥(w404_Ksub hFrob),
          if (∀ r ∈ S, x r = A r ∧ x r = B r)
          then (1 : ℂ) else 0) =
        (Fintype.card {x : Fin n → ↥(w404_Ksub hFrob) //
          ∀ r ∈ S, x r = A r} : ℂ) := by
      have hfilter : Finset.univ.filter
            (fun x : Fin n → ↥(w404_Ksub hFrob) =>
              ∀ r ∈ S, x r = A r ∧ x r = B r) =
          Finset.univ.filter
            (fun x : Fin n → ↥(w404_Ksub hFrob) =>
              ∀ r ∈ S, x r = A r) :=
        Finset.filter_congr fun x _ => hcond x
      rw [Finset.sum_boole, Fintype.card_subtype, hfilter]
    rw [hsum]
    have e : {x : Fin n → ↥(w404_Ksub hFrob) // ∀ r ∈ S, x r = A r} ≃
        ({t : Fin n // t ∉ S} → ↥(w404_Ksub hFrob)) :=
      { toFun := fun x t => x.1 t.1
        invFun := fun g => ⟨fun t => if h : t ∈ S then A t else g ⟨t, h⟩,
          fun r hr => dif_pos hr⟩
        left_inv := fun x => by
          apply Subtype.ext
          funext t
          by_cases ht : t ∈ S
          · simp only [dif_pos ht]
            exact (x.2 t ht).symm
          · simp only [dif_neg ht]
        right_inv := fun g => by
          funext t
          simp only [dif_neg t.2] }
    rw [Fintype.card_congr e, Fintype.card_fun, hcard]
    congr 1
    have hcompl : Fintype.card {t : Fin n // t ∉ S} = n - S.card := by
      rw [Fintype.card_subtype_compl (· ∈ S), Fintype.card_fin,
        Fintype.card_coe]
    rw [hcompl]
    norm_cast
  · rw [if_neg hAB]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [if_neg]
    intro h
    exact hAB (fun r hr => by rw [← (h r hr).1, (h r hr).2])

include hFrob hpow ξ hξ χ hχ hcard in
theorem w465_coeff_E_zero (S : Finset (Fin n))
    (A B : Fin n → ↥(w404_Ksub hFrob)) :
    w465_coeff hFrob hpow ξ χ (w465_E hFrob S A B) 0 =
      ((q : ℂ) ^ S.card)⁻¹ *
        (if (∀ r ∈ S, A r = B r) then 1 else 0) := by
  classical
  have hadj0 : w465_adj hFrob hpow ξ χ (0 : Fin n → F) = LinearMap.id := by
    rw [w465_adj]
    simp [w461_weyl_zero, w461_dot_zero_left]
  rw [w465_coeff, hadj0, LinearMap.id_comp,
    w465_trace_E hFrob hpow ξ hξ χ hχ hcard S A B]
  by_cases hAB : ∀ r ∈ S, A r = B r
  · rw [if_pos hAB, if_pos hAB, mul_one]
    have hle : S.card ≤ n := by
      have := Finset.card_le_univ S
      simpa using this
    have hq0 : (q : ℂ) ≠ 0 := by
      exact_mod_cast (w465_q_pos hFrob hpow ξ hξ χ hχ hcard).ne'
    have hpow_eq : (q : ℂ) ^ n =
        (q : ℂ) ^ S.card * (q : ℂ) ^ (n - S.card) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hpow_eq, mul_inv_rev, mul_assoc,
      mul_comm ((q : ℂ) ^ S.card)⁻¹ ((q : ℂ) ^ (n - S.card)),
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero (n - S.card) hq0),
      one_mul]
  · rw [if_neg hAB, if_neg hAB, mul_zero, mul_zero]

include hFrob hpow ξ hξ χ hχ hcard in
lemma w465_inner_sum_smul {ι : Type} [Fintype ι]
    (f : (Fin n → ↥(w404_Ksub hFrob)) → ℂ) (c : ι → ℂ)
    (g : ι → (Fin n → ↥(w404_Ksub hFrob)) → ℂ) :
    w461_inner hFrob f (∑ i, c i • g i) =
      ∑ i, c i * w461_inner hFrob f (g i) := by
  rw [w461_inner]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w461_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

include hFrob hpow ξ hξ χ hχ hcard in
lemma w465_tilde_apply_eq_iff {m : ℕ}
    (e_q : w358_K F q ≃ Fin q) (a b : QKet q m) (r : Fin m) :
    w441_tilde hFrob e_q a r = w441_tilde hFrob e_q b r ↔ a r = b r := by
  constructor
  · intro h
    have h1 : e_q.symm (a r) = e_q.symm (b r) :=
      (w441_KEquiv hFrob).injective h
    exact e_q.symm.injective h1
  · intro h
    show w441_KEquiv hFrob (e_q.symm (a r)) =
      w441_KEquiv hFrob (e_q.symm (b r))
    rw [h]

include hFrob hpow ξ hξ χ hχ hcard in
theorem w465_qCompressed_eq_inner {k c : ℕ}
    (e_q : w358_K F q ≃ Fin q) (U : QEncoder q n k c)
    (S : Finset (Fin n)) (a b : QKet q n) (i j : QKet q k) :
    qCompressed U S a b i j =
      ∑ z, w461_inner hFrob (w465_state hFrob e_q U i z)
        (w465_E hFrob S (w441_tilde hFrob e_q a)
          (w441_tilde hFrob e_q b) (w465_state hFrob e_q U j z)) := by
  classical
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [w461_inner]
  rw [← Equiv.sum_comp (w441_qketEquiv hFrob e_q)
    (fun X => (starRingEnd ℂ) (w465_state hFrob e_q U i z X) *
      w465_E hFrob S (w441_tilde hFrob e_q a)
        (w441_tilde hFrob e_q b) (w465_state hFrob e_q U j z) X)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [w465_E_apply, Finset.mul_sum]
  rw [← Equiv.sum_comp (w441_qketEquiv hFrob e_q)
    (fun Y => (starRingEnd ℂ)
        (w465_state hFrob e_q U i z (w441_qketEquiv hFrob e_q x)) *
      (if (∀ r ∈ S, w441_qketEquiv hFrob e_q x r =
            w441_tilde hFrob e_q a r ∧ Y r = w441_tilde hFrob e_q b r) ∧
          (∀ r ∉ S, w441_qketEquiv hFrob e_q x r = Y r)
        then w465_state hFrob e_q U j z Y else 0))]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hcond : ((∀ r ∈ S, x r = a r ∧ y r = b r) ∧
        (∀ r ∉ S, x r = y r)) ↔
      (∀ r ∈ S, w441_qketEquiv hFrob e_q x r =
          w441_tilde hFrob e_q a r ∧
        w441_qketEquiv hFrob e_q y r = w441_tilde hFrob e_q b r) ∧
        (∀ r ∉ S, w441_qketEquiv hFrob e_q x r =
          w441_qketEquiv hFrob e_q y r) := by
    constructor
    · rintro ⟨hS, hout⟩
      refine ⟨fun r hr => ⟨?_, ?_⟩, fun r hr => ?_⟩
      · exact (w465_tilde_apply_eq_iff hFrob hpow ξ hξ χ hχ hcard e_q x a r).mpr (hS r hr).1
      · exact (w465_tilde_apply_eq_iff hFrob hpow ξ hξ χ hχ hcard e_q y b r).mpr (hS r hr).2
      · exact (w465_tilde_apply_eq_iff hFrob hpow ξ hξ χ hχ hcard e_q x y r).mpr (hout r hr)
    · rintro ⟨hS, hout⟩
      refine ⟨fun r hr => ⟨?_, ?_⟩, fun r hr => ?_⟩
      · exact (w465_tilde_apply_eq_iff hFrob hpow ξ hξ χ hχ hcard e_q x a r).mp (hS r hr).1
      · exact (w465_tilde_apply_eq_iff hFrob hpow ξ hξ χ hχ hcard e_q y b r).mp (hS r hr).2
      · exact (w465_tilde_apply_eq_iff hFrob hpow ξ hξ χ hχ hcard e_q x y r).mp (hout r hr)
  by_cases hc : (∀ r ∈ S, x r = a r ∧ y r = b r) ∧
      (∀ r ∉ S, x r = y r)
  · rw [if_pos hc, if_pos (hcond.mp hc)]
    simp [w465_state]
  · rw [if_neg hc, if_neg (fun h => hc (hcond.mpr h)), mul_zero]

include hFrob hpow ξ hξ χ hχ hcard in
theorem w465_qCompressed_expansion {k c : ℕ}
    (e_q : w358_K F q ≃ Fin q) (U : QEncoder q n k c)
    (S : Finset (Fin n)) (a b : QKet q n) (i j : QKet q k) :
    qCompressed U S a b i j =
      ∑ w : {w : Fin n → F // w465_supp S w},
        w465_coeff hFrob hpow ξ χ
            (w465_E hFrob S (w441_tilde hFrob e_q a)
              (w441_tilde hFrob e_q b)) w.1 *
          ∑ z, w461_inner hFrob (w465_state hFrob e_q U i z)
            (w461_weyl hFrob hpow ξ χ w.1
              (w465_state hFrob e_q U j z)) := by
  rw [w465_qCompressed_eq_inner hFrob hpow ξ hξ χ hχ hcard e_q U S a b i j]
  have hexp : ∀ z : QKet q c,
      w461_inner hFrob (w465_state hFrob e_q U i z)
          (w465_E hFrob S (w441_tilde hFrob e_q a)
            (w441_tilde hFrob e_q b) (w465_state hFrob e_q U j z)) =
        ∑ w : {w : Fin n → F // w465_supp S w},
          w465_coeff hFrob hpow ξ χ
              (w465_E hFrob S (w441_tilde hFrob e_q a)
                (w441_tilde hFrob e_q b)) w.1 *
            w461_inner hFrob (w465_state hFrob e_q U i z)
              (w461_weyl hFrob hpow ξ χ w.1
                (w465_state hFrob e_q U j z)) := by
    intro z
    conv_lhs => rw [w465_E_expansion hFrob hpow ξ hξ χ hχ hcard S
      (w441_tilde hFrob e_q a) (w441_tilde hFrob e_q b)]
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    exact w465_inner_sum_smul hFrob hpow ξ hξ χ hχ hcard _ _ _
  rw [Finset.sum_congr rfl (fun z _ => hexp z), Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]

include hFrob hpow ξ hξ χ hχ hcard in
theorem w465_coeff_E_zero_QKet (e_q : w358_K F q ≃ Fin q)
    (S : Finset (Fin n)) (a b : QKet q n) :
    w465_coeff hFrob hpow ξ χ
        (w465_E hFrob S (w441_tilde hFrob e_q a)
          (w441_tilde hFrob e_q b)) 0 =
      ((q : ℂ) ^ S.card)⁻¹ *
        (if (∀ r ∈ S, a r = b r) then 1 else 0) := by
  rw [w465_coeff_E_zero hFrob hpow ξ hξ χ hχ hcard S]
  congr 1
  by_cases h : ∀ r ∈ S, a r = b r
  · rw [if_pos h, if_pos (fun r hr =>
      (w465_tilde_apply_eq_iff hFrob hpow ξ hξ χ hχ hcard e_q a b r).mpr (h r hr))]
  · rw [if_neg h, if_neg (fun h' => h (fun r hr =>
      (w465_tilde_apply_eq_iff hFrob hpow ξ hξ χ hχ hcard e_q a b r).mp (h' r hr)))]

include hFrob hpow ξ hξ χ hχ hcard in
lemma w465_state_UQ {k c : ℕ}
    (G : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
    (Γ : ↥(w463_A hFrob hpow G) → ℂ)
    (θ : ((Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) → ℂ)
    (l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
      (Fin n → F))
    (e_q : w358_K F q ≃ Fin q) (i : QKet q k) (z : QKet q c) :
    w465_state hFrob e_q
        (w463_UQ hFrob hpow ξ χ G Γ θ l' r' e_q) i z =
      w463_psi hFrob hpow ξ χ G Γ θ l' r'
        (w441_tilde hFrob e_q i, w441_tilde hFrob e_q z) := by
  funext y
  show w463_UQ hFrob hpow ξ χ G Γ θ l' r' e_q i z
      ((w441_qketEquiv hFrob e_q).symm y) = _
  rw [w463_UQ, w463_U]
  simp [w441_tilde]

open Module

variable {k c d : ℕ}
variable (C : QCode F n)
variable (L R : Submodule ↥(w404_Ksub hFrob) (Fin n → F))
variable (l l' : (Fin k → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
  (Fin n → F))
variable (r r' : (Fin c → ↥(w404_Ksub hFrob)) →ₗ[↥(w404_Ksub hFrob)]
  (Fin n → F))
variable (hGiso : ∀ x ∈ w462_G hFrob C L R,
  ∀ y ∈ w462_G hFrob C L R, w459_omega hFrob hpow ξ x y = 0)
variable (s : ↥(w463_A hFrob hpow (w462_G hFrob C L R)) →ₗ[↥(w404_Ksub hFrob)]
  (Fin n → F))
variable (hsτ : ∀ u, w459_tau hFrob hpow (s u) =
  (u : Fin n → ↥(w404_Ksub hFrob)))
variable (hsG : ∀ u, s u ∈ w462_G hFrob C L R)
variable (Γ : ↥(w463_A hFrob hpow (w462_G hFrob C L R)) → ℂ)
variable (hΓnorm : ∀ u, ‖Γ u‖ = 1)
variable (hΓ : ∀ u u', Γ (u + u') = Γ u * Γ u' *
  χ (w462_BG hFrob hpow ξ (w462_G hFrob C L R) s u u'))
variable (θ : ((Fin k → ↥(w404_Ksub hFrob)) ×
  (Fin c → ↥(w404_Ksub hFrob))) → ℂ)
variable (hθnorm : ∀ p, ‖θ p‖ = 1)
variable (hθ : ∀ p p', θ (p + p') = θ p * θ p' *
  χ (w462_Btheta hFrob hpow ξ l' r' p p'))
variable (hlG : ∀ a, l a ∈ w462_G hFrob C L R) (hlC : ∀ a, l a ∈ C)
variable (hrG : ∀ a, r a ∈ w462_G hFrob C L R)
variable (hrB : ∀ a, r a ∈ qHerm q C)
variable (hl'C : ∀ a, l' a ∈ C) (hr'B : ∀ b, r' b ∈ qHerm q C)
variable (hpair_l : ∀ a b, w459_omega hFrob hpow ξ (l a) (l' b) =
  ∑ i, a i * b i)
variable (hpair_r : ∀ a b, w459_omega hFrob hpow ξ (r a) (r' b) =
  ∑ i, a i * b i)
variable (hiso_l' : ∀ a b, w459_omega hFrob hpow ξ (l' a) (l' b) = 0)
variable (hiso_r' : ∀ a b, w459_omega hFrob hpow ξ (r' a) (r' b) = 0)
variable (hspanC : ∀ x ∈ C.restrictScalars ↥(w404_Ksub hFrob),
  ∃ δ ∈ (C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob),
    ∃ a b, x = δ + l a + l' b)
variable (hspanB : ∀ x ∈ (qHerm q C).restrictScalars ↥(w404_Ksub hFrob),
  ∃ δ ∈ (C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob),
    ∃ a b, x = δ + r a + r' b)
variable (hdist : ∀ v ∈ C, v ≠ 0 → d ≤ qWeight v)

lemma w466_inner_smul_right (f : (Fin n → ↥(w404_Ksub hFrob)) → ℂ)
    (d : ℂ) (g : (Fin n → ↥(w404_Ksub hFrob)) → ℂ) :
    w461_inner hFrob f (d • g) = d * w461_inner hFrob f g := by
  have h := w464_inner_smul hFrob (1 : ℂ) d f g
  simpa using h

lemma w466_qWeight_le_card_of_supp (S : Finset (Fin n)) (w : Fin n → F)
    (hw : w465_supp S w) : qWeight w ≤ S.card := by
  classical
  unfold qWeight
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  by_contra htS
  exact ht (hw t htS)

include hFrob hpow ξ hξ χ hχ hcard C L R l l' r r' hGiso s hsτ hsG Γ
  hΓnorm hΓ θ hθnorm hθ hlG hlC hrG hrB hl'C hr'B hpair_l hpair_r
  hiso_l' hiso_r' hspanC hspanB hdist in

lemma w466_omega_decomp_t {δ : Fin n → F} (hδ : δ ∈ C ⊓ qHerm q C)
    (α : Fin k → ↥(w404_Ksub hFrob)) (β : Fin c → ↥(w404_Ksub hFrob))
    (Δ p : (Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) :
    w459_omega hFrob hpow ξ
        (δ + l α + r β + w462_t hFrob l' r' Δ)
        (w462_t hFrob l' r' p) =
      w461_dot hFrob α p.1 + w461_dot hFrob β p.2 := by
  have h1 : w459_omega hFrob hpow ξ δ (w462_t hFrob l' r' p) = 0 :=
    w463_omega_delta_t hFrob hpow ξ C l' r' hl'C hr'B hδ p
  have h2 : w459_omega hFrob hpow ξ (l α) (w462_t hFrob l' r' p) =
      w461_dot hFrob α p.1 :=
    w463_omega_l_t hFrob hpow ξ C l l' r' hlC hr'B hpair_l α p
  have h3 : w459_omega hFrob hpow ξ (r β) (w462_t hFrob l' r' p) =
      w461_dot hFrob β p.2 :=
    w463_omega_r_t hFrob hpow ξ C r l' r' hrB hl'C hpair_r β p
  have h4 : w459_omega hFrob hpow ξ (w462_t hFrob l' r' Δ)
      (w462_t hFrob l' r' p) = 0 := by
    rw [w462_t_apply, w462_t_apply]
    have hcross : w459_omega hFrob hpow ξ (l' Δ.1) (r' p.2) = 0 :=
      w459_omega_eq_zero_of_mem_C_B hFrob hpow ξ C (hl'C Δ.1) (hr'B p.2)
    have hcross' : w459_omega hFrob hpow ξ (r' Δ.2) (l' p.1) = 0 := by
      rw [w459_omega_antisymm,
        w459_omega_eq_zero_of_mem_C_B hFrob hpow ξ C (hl'C p.1)
          (hr'B Δ.2), neg_zero]
    simp only [map_add, LinearMap.add_apply, hiso_l', hiso_r', hcross,
      hcross', add_zero]
  simp only [map_add, LinearMap.add_apply, h1, h2, h3, h4, zero_add,
    add_zero]

include hFrob hpow ξ hξ χ hχ hcard C L R l l' r r' hGiso s hsτ hsG Γ
  hΓnorm hΓ θ hθnorm hθ hlG hlC hrG hrB hl'C hr'B hpair_l hpair_r
  hiso_l' hiso_r' hspanC hspanB hdist in

theorem w466_weyl_psi_decomp {δ : Fin n → F} (hδ : δ ∈ C ⊓ qHerm q C)
    (α : Fin k → ↥(w404_Ksub hFrob)) (β : Fin c → ↥(w404_Ksub hFrob))
    (Δ : (Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) :
    ∃ Cw : ℂ, ‖Cw‖ = 1 ∧ ∀ p : (Fin k → ↥(w404_Ksub hFrob)) ×
        (Fin c → ↥(w404_Ksub hFrob)),
      w461_weyl hFrob hpow ξ χ
          (δ + l α + r β + w462_t hFrob l' r' Δ)
          (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p) =
        (Cw * χ (w461_dot hFrob α p.1 + w461_dot hFrob β p.2)) •
          w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
            (p + Δ) := by
  have hgG : δ + l α + r β ∈ w462_G hFrob C L R :=
    (w462_G hFrob C L R).add_mem
      ((w462_G hFrob C L R).add_mem
        (w463_mem_G_of_mem_Nsub hFrob C L R hδ) (hlG α)) (hrG β)
  have hθΔ : θ Δ ≠ 0 := by
    intro h
    have h1 := hθnorm Δ
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  refine ⟨χ (w461_dot hFrob (w459_sigma hFrob hpow ξ (δ + l α + r β))
        (w459_tau hFrob hpow (w462_t hFrob l' r' Δ))) *
      w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ
        (δ + l α + r β) hgG / θ Δ, ?_, ?_⟩
  · rw [norm_div, norm_mul, AddChar.norm_apply,
      w464_lambda_norm hFrob hpow ξ χ (w462_G hFrob C L R) Γ hΓnorm hgG,
      hθnorm Δ]
    norm_num
  · intro p
    have hθp : θ p ≠ 0 := by
      intro h
      have h1 := hθnorm p
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
    have hψ00 : w461_weyl hFrob hpow ξ χ
          (δ + l α + r β + w462_t hFrob l' r' Δ)
          (w463_psi00 hFrob hpow (w462_G hFrob C L R) Γ) =
        (χ (w461_dot hFrob (w459_sigma hFrob hpow ξ (δ + l α + r β))
            (w459_tau hFrob hpow (w462_t hFrob l' r' Δ))) *
          w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ
            (δ + l α + r β) hgG / θ Δ) •
          w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' Δ := by
      have hmul := w461_weyl_mul hFrob hpow ξ χ (w462_t hFrob l' r' Δ)
        (δ + l α + r β)
      rw [add_comm (w462_t hFrob l' r' Δ) (δ + l α + r β)] at hmul
      have hop : w461_weyl hFrob hpow ξ χ
            (δ + l α + r β + w462_t hFrob l' r' Δ) =
          χ (w461_dot hFrob (w459_sigma hFrob hpow ξ (δ + l α + r β))
              (w459_tau hFrob hpow (w462_t hFrob l' r' Δ))) •
            ((w461_weyl hFrob hpow ξ χ (w462_t hFrob l' r' Δ)) ∘ₗ
              (w461_weyl hFrob hpow ξ χ (δ + l α + r β))) := by
        have h : χ (w461_dot hFrob
              (w459_sigma hFrob hpow ξ (δ + l α + r β))
              (w459_tau hFrob hpow (w462_t hFrob l' r' Δ))) •
            ((w461_weyl hFrob hpow ξ χ (w462_t hFrob l' r' Δ)) ∘ₗ
              (w461_weyl hFrob hpow ξ χ (δ + l α + r β))) =
            w461_weyl hFrob hpow ξ χ
              (δ + l α + r β + w462_t hFrob l' r' Δ) := by
          rw [hmul, smul_smul, ← AddChar.map_add_eq_mul, add_neg_cancel]
          simp
        exact h.symm
      have heig : w461_weyl hFrob hpow ξ χ (δ + l α + r β)
            (w463_psi00 hFrob hpow (w462_G hFrob C L R) Γ) =
          w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ
              (δ + l α + r β) hgG •
            w463_psi00 hFrob hpow (w462_G hFrob C L R) Γ :=
        w463_weyl_psi00 hFrob hpow ξ χ (w462_G hFrob C L R) hGiso s hsτ
          hsG Γ hΓnorm hΓ hgG
      have hΔeq : w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
            Δ =
          θ Δ • w461_weyl hFrob hpow ξ χ (w462_t hFrob l' r' Δ)
            (w463_psi00 hFrob hpow (w462_G hFrob C L R) Γ) := rfl
      have hinv : w461_weyl hFrob hpow ξ χ (w462_t hFrob l' r' Δ)
            (w463_psi00 hFrob hpow (w462_G hFrob C L R) Γ) =
          (θ Δ)⁻¹ • w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l'
            r' Δ := by
        rw [hΔeq, smul_smul, inv_mul_cancel₀ hθΔ, one_smul]
      calc w461_weyl hFrob hpow ξ χ
            (δ + l α + r β + w462_t hFrob l' r' Δ)
            (w463_psi00 hFrob hpow (w462_G hFrob C L R) Γ)
          = χ (w461_dot hFrob (w459_sigma hFrob hpow ξ (δ + l α + r β))
              (w459_tau hFrob hpow (w462_t hFrob l' r' Δ))) •
            w461_weyl hFrob hpow ξ χ (w462_t hFrob l' r' Δ)
              (w461_weyl hFrob hpow ξ χ (δ + l α + r β)
                (w463_psi00 hFrob hpow (w462_G hFrob C L R) Γ)) := by
            rw [hop]
            simp only [LinearMap.smul_apply, LinearMap.comp_apply]
        _ = (χ (w461_dot hFrob (w459_sigma hFrob hpow ξ (δ + l α + r β))
              (w459_tau hFrob hpow (w462_t hFrob l' r' Δ))) *
            w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ
              (δ + l α + r β) hgG) •
            w461_weyl hFrob hpow ξ χ (w462_t hFrob l' r' Δ)
              (w463_psi00 hFrob hpow (w462_G hFrob C L R) Γ) := by
            rw [heig, map_smul, smul_smul]
        _ = (χ (w461_dot hFrob (w459_sigma hFrob hpow ξ (δ + l α + r β))
              (w459_tau hFrob hpow (w462_t hFrob l' r' Δ))) *
            w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ
              (δ + l α + r β) hgG / θ Δ) •
            w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' Δ := by
            rw [hinv, smul_smul, div_eq_mul_inv]
    have hshift : w461_weyl hFrob hpow ξ χ (w462_t hFrob l' r' p)
          (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' Δ) =
        (θ p)⁻¹ • w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
          (p + Δ) := by
      have hΔeq : w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
            Δ =
          θ Δ • w461_weyl hFrob hpow ξ χ (w462_t hFrob l' r' Δ)
            (w463_psi00 hFrob hpow (w462_G hFrob C L R) Γ) := rfl
      have hpΔeq : w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
            (p + Δ) =
          θ (p + Δ) • w461_weyl hFrob hpow ξ χ
            (w462_t hFrob l' r' (p + Δ))
            (w463_psi00 hFrob hpow (w462_G hFrob C L R) Γ) := rfl
      have hmul := w461_weyl_mul hFrob hpow ξ χ (w462_t hFrob l' r' p)
        (w462_t hFrob l' r' Δ)
      rw [← map_add (w462_t hFrob l' r') p Δ] at hmul
      have hθpΔ := hθ p Δ
      rw [w462_Btheta_apply] at hθpΔ
      calc w461_weyl hFrob hpow ξ χ (w462_t hFrob l' r' p)
            (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' Δ)
          = (θ Δ * χ (-(w461_dot hFrob
              (w459_sigma hFrob hpow ξ (w462_t hFrob l' r' Δ))
              (w459_tau hFrob hpow (w462_t hFrob l' r' p))))) •
            w461_weyl hFrob hpow ξ χ (w462_t hFrob l' r' (p + Δ))
              (w463_psi00 hFrob hpow (w462_G hFrob C L R) Γ) := by
            rw [hΔeq, map_smul]
            have happ := LinearMap.congr_fun hmul
              (w463_psi00 hFrob hpow (w462_G hFrob C L R) Γ)
            simp only [LinearMap.comp_apply, LinearMap.smul_apply] at happ
            rw [happ, smul_smul]
        _ = (θ p)⁻¹ • w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ
              l' r' (p + Δ) := by
            rw [hpΔeq, smul_smul, hθpΔ, ← mul_assoc, ← mul_assoc,
              inv_mul_cancel₀ hθp, one_mul]
    have hpeq : w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p =
        θ p • w461_weyl hFrob hpow ξ χ (w462_t hFrob l' r' p)
          (w463_psi00 hFrob hpow (w462_G hFrob C L R) Γ) := rfl
    have hΩ : w459_omega hFrob hpow ξ
          (δ + l α + r β + w462_t hFrob l' r' Δ)
          (w462_t hFrob l' r' p) =
        w461_dot hFrob α p.1 + w461_dot hFrob β p.2 :=
      w466_omega_decomp_t hFrob hpow ξ hξ χ hχ hcard C L R l l' r r'
        hGiso s hsτ hsG Γ hΓnorm hΓ θ hθnorm hθ hlG hlC hrG hrB hl'C
        hr'B hpair_l hpair_r hiso_l' hiso_r' hspanC hspanB hdist hδ α β
        Δ p
    have hcomm := LinearMap.congr_fun
      (w461_weyl_comm hFrob hpow ξ χ
        (δ + l α + r β + w462_t hFrob l' r' Δ)
        (w462_t hFrob l' r' p))
      (w463_psi00 hFrob hpow (w462_G hFrob C L R) Γ)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomm
    rw [hΩ] at hcomm
    have key : w461_weyl hFrob hpow ξ χ
          (δ + l α + r β + w462_t hFrob l' r' Δ)
          (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p) =
        (θ p * χ (w461_dot hFrob α p.1 + w461_dot hFrob β p.2) *
          (χ (w461_dot hFrob (w459_sigma hFrob hpow ξ (δ + l α + r β))
              (w459_tau hFrob hpow (w462_t hFrob l' r' Δ))) *
            w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ
              (δ + l α + r β) hgG / θ Δ) * (θ p)⁻¹) •
          w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
            (p + Δ) := by
      rw [hpeq, map_smul, hcomm, hψ00, map_smul, hshift, smul_smul,
        smul_smul, smul_smul]
    rw [key]
    congr 1
    calc θ p * χ (w461_dot hFrob α p.1 + w461_dot hFrob β p.2) *
          (χ (w461_dot hFrob (w459_sigma hFrob hpow ξ (δ + l α + r β))
              (w459_tau hFrob hpow (w462_t hFrob l' r' Δ))) *
            w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ
              (δ + l α + r β) hgG / θ Δ) * (θ p)⁻¹
        = (χ (w461_dot hFrob (w459_sigma hFrob hpow ξ (δ + l α + r β))
              (w459_tau hFrob hpow (w462_t hFrob l' r' Δ))) *
            w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ
              (δ + l α + r β) hgG / θ Δ) *
            χ (w461_dot hFrob α p.1 + w461_dot hFrob β p.2) *
            (θ p * (θ p)⁻¹) := by ring
      _ = (χ (w461_dot hFrob (w459_sigma hFrob hpow ξ (δ + l α + r β))
              (w459_tau hFrob hpow (w462_t hFrob l' r' Δ))) *
            w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ
              (δ + l α + r β) hgG / θ Δ) *
            χ (w461_dot hFrob α p.1 + w461_dot hFrob β p.2) := by
          rw [mul_inv_cancel₀ hθp, mul_one]

include hFrob hpow ξ hξ χ hχ hcard C L R l l' r r' hGiso s hsτ hsG Γ
  hΓnorm hΓ θ hθnorm hθ hlG hlC hrG hrB hl'C hr'B hpair_l hpair_r
  hiso_l' hiso_r' hspanC hspanB hdist in

lemma w466_inner_weyl_eq_zero_of_not_mem {w : Fin n → F}
    (hw : w ∉ C ⊔ qHerm q C)
    (p p' : (Fin k → ↥(w404_Ksub hFrob)) ×
      (Fin c → ↥(w404_Ksub hFrob))) :
    w461_inner hFrob
        (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p)
        (w461_weyl hFrob hpow ξ χ w
          (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p')) =
      0 := by
  obtain ⟨δ, hδ, hΩδ⟩ : ∃ δ ∈ C ⊓ qHerm q C,
      w459_omega hFrob hpow ξ δ w ≠ 0 := by
    by_contra h
    push_neg at h
    apply hw
    apply (w459_omega_perp_Nsub hFrob hpow ξ hξ C w).mp
    intro δ hδ
    rw [w459_omega_antisymm, h δ hδ, neg_zero]
  obtain ⟨a0, ha0⟩ : ∃ a0 : ↥(w404_Ksub hFrob), χ a0 ≠ 1 := by
    by_contra h
    push_neg at h
    apply hχ
    ext a
    simp [h a]
  set δ' := (a0 / w459_omega hFrob hpow ξ δ w) • δ with hδ'def
  have hδ' : δ' ∈ (C ⊓ qHerm q C).restrictScalars ↥(w404_Ksub hFrob) :=
    Submodule.smul_mem _ _ hδ
  have hΩ' : w459_omega hFrob hpow ξ δ' w = a0 := by
    rw [hδ'def]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact div_mul_cancel₀ a0 hΩδ
  have heig : w461_weyl hFrob hpow ξ χ δ'
        (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p) =
      w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ δ'
          (w463_mem_G_of_mem_Nsub hFrob C L R hδ') •
        w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p :=
    w463_weyl_psi_delta hFrob hpow ξ χ C L R hGiso s hsτ hsG Γ hΓnorm hΓ
      θ l' r' hl'C hr'B hδ' p
  have heig' : w461_weyl hFrob hpow ξ χ δ'
        (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p') =
      w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ δ'
          (w463_mem_G_of_mem_Nsub hFrob C L R hδ') •
        w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p' :=
    w463_weyl_psi_delta hFrob hpow ξ χ C L R hGiso s hsτ hsG Γ hΓnorm hΓ
      θ l' r' hl'C hr'B hδ' p'
  have hlamnorm : ‖w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ δ'
        (w463_mem_G_of_mem_Nsub hFrob C L R hδ')‖ = 1 :=
    w464_lambda_norm hFrob hpow ξ χ (w462_G hFrob C L R) Γ hΓnorm
      (w463_mem_G_of_mem_Nsub hFrob C L R hδ')
  have hlamlam : (starRingEnd ℂ)
        (w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ δ'
          (w463_mem_G_of_mem_Nsub hFrob C L R hδ')) *
        w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ δ'
          (w463_mem_G_of_mem_Nsub hFrob C L R hδ') = 1 := by
    rw [Complex.conj_mul', hlamnorm]
    norm_num
  have hcomm := LinearMap.congr_fun
    (w461_weyl_comm hFrob hpow ξ χ δ' w)
    (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p')
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomm
  rw [hΩ'] at hcomm
  have hunit := w461_inner_weyl hFrob hpow ξ χ δ'
    (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p)
    (w461_weyl hFrob hpow ξ χ w
      (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p'))
  rw [heig, hcomm, heig', map_smul, smul_smul, w464_inner_smul] at hunit
  have h3 : (starRingEnd ℂ)
        (w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ δ'
          (w463_mem_G_of_mem_Nsub hFrob C L R hδ')) *
        (χ a0 * w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ δ'
          (w463_mem_G_of_mem_Nsub hFrob C L R hδ')) = χ a0 := by
    calc (starRingEnd ℂ)
          (w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ δ'
            (w463_mem_G_of_mem_Nsub hFrob C L R hδ')) *
          (χ a0 * w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ δ'
            (w463_mem_G_of_mem_Nsub hFrob C L R hδ'))
        = χ a0 * ((starRingEnd ℂ)
            (w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ δ'
              (w463_mem_G_of_mem_Nsub hFrob C L R hδ')) *
            w463_lambda hFrob hpow ξ χ (w462_G hFrob C L R) Γ δ'
              (w463_mem_G_of_mem_Nsub hFrob C L R hδ')) := by ring
      _ = χ a0 := by rw [hlamlam, mul_one]
  rw [h3] at hunit
  have hI : (1 - χ a0) * w461_inner hFrob
        (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p)
        (w461_weyl hFrob hpow ξ χ w
          (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' p')) =
      0 := by
    linear_combination -hunit
  rcases mul_eq_zero.mp hI with h | h
  · exact absurd (sub_eq_zero.mp h).symm ha0
  · exact h

include hFrob hpow ξ hξ χ hχ hcard C L R l l' r r' hGiso s hsτ hsG Γ
  hΓnorm hΓ θ hθnorm hθ hlG hlC hrG hrB hl'C hr'B hpair_l hpair_r
  hiso_l' hiso_r' hspanC hspanB hdist in

theorem w466_star (w : Fin n → F) (hwt : qWeight w < d)
    (i j : Fin k → ↥(w404_Ksub hFrob)) :
    (∑ z : Fin c → ↥(w404_Ksub hFrob),
      w461_inner hFrob
        (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' (i, z))
        (w461_weyl hFrob hpow ξ χ w
          (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
            (j, z)))) =
      if w = 0 then (q : ℂ) ^ c * (if i = j then 1 else 0) else 0 := by
  by_cases hw0 : w = 0
  · subst hw0
    rw [if_pos rfl, w461_weyl_zero]
    simp only [LinearMap.id_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, mul_one]
      rw [Finset.sum_congr rfl (fun z _ =>
        w464_inner_psi_self hFrob hpow ξ χ (w462_G hFrob C L R) Γ hΓnorm θ
          hθnorm l' r' (i, z))]
      simp [Fintype.card_fun, hcard]
    · rw [if_neg hij, mul_zero]
      refine Finset.sum_eq_zero fun z _ => ?_
      exact w464_inner_psi_eq_zero_of_fst_ne hFrob hpow ξ χ hχ C L R hGiso
        s hsτ hsG Γ hΓnorm hΓ θ l l' r' hlG hlC hr'B hpair_l hij
  · rw [if_neg hw0]
    by_cases hwCB : w ∈ C ⊔ qHerm q C
    · obtain ⟨u, huC, v, hvB, huv⟩ := Submodule.mem_sup.mp hwCB
      obtain ⟨δu, hδu, α, Δi, hu⟩ := hspanC u huC
      obtain ⟨δv, hδv, β, Δz, hv⟩ := hspanB v hvB
      have hδu' : δu ∈ C ⊓ qHerm q C := hδu
      have hδv' : δv ∈ C ⊓ qHerm q C := hδv
      have hδ : δu + δv ∈ C ⊓ qHerm q C := add_mem hδu' hδv'
      have hw_decomp : w = δu + δv + l α + r β +
          w462_t hFrob l' r' (Δi, Δz) := by
        rw [← huv, hu, hv, w462_t_apply]
        show (δu + l α + l' Δi) + (δv + r β + r' Δz) =
          δu + δv + l α + r β + (l' Δi + r' Δz)
        abel
      obtain ⟨Cw, hCw_norm, hact⟩ := w466_weyl_psi_decomp hFrob hpow ξ hξ
        χ hχ hcard C L R l l' r r' hGiso s hsτ hsG Γ hΓnorm hΓ θ hθnorm
        hθ hlG hlC hrG hrB hl'C hr'B hpair_l hpair_r hiso_l' hiso_r'
        hspanC hspanB hdist hδ α β (Δi, Δz)
      have hterm : ∀ z : Fin c → ↥(w404_Ksub hFrob),
          w461_inner hFrob
              (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
                (i, z))
              (w461_weyl hFrob hpow ξ χ w
                (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
                  (j, z))) =
            (Cw * χ (w461_dot hFrob α j + w461_dot hFrob β z)) *
              w461_inner hFrob
                (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
                  (i, z))
                (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
                  (j + Δi, z + Δz)) := by
        intro z
        rw [hw_decomp, hact (j, z), w466_inner_smul_right hFrob]
        rfl
      by_cases hΔz : Δz = 0
      · by_cases hβ : β = 0
        · exfalso
          have hv' : v = δv := by
            rw [hv, hβ, hΔz]
            simp
          have hwC : w ∈ C := by
            rw [← huv, hv']
            exact C.add_mem huC hδv'.1
          exact absurd (hdist w hwC hw0) (not_le.mpr hwt)
        · by_cases hi : i = j + Δi
          · have hinner : ∀ z : Fin c → ↥(w404_Ksub hFrob),
                w461_inner hFrob
                    (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l'
                      r' (i, z))
                    (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l'
                      r' (j + Δi, z + Δz)) = 1 := by
              intro z
              rw [hΔz, add_zero, ← hi]
              exact w464_inner_psi_self hFrob hpow ξ χ
                (w462_G hFrob C L R) Γ hΓnorm θ hθnorm l' r' (i, z)
            calc (∑ z : Fin c → ↥(w404_Ksub hFrob),
                  w461_inner hFrob
                    (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l'
                      r' (i, z))
                    (w461_weyl hFrob hpow ξ χ w
                      (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ
                        l' r' (j, z))))
                = (Cw * χ (w461_dot hFrob α j)) *
                  ∑ z : Fin c → ↥(w404_Ksub hFrob),
                    χ (w461_dot hFrob β z) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun z _ => ?_
                  rw [hterm z, hinner z, mul_one, AddChar.map_add_eq_mul]
                  ring
              _ = 0 := by
                  rw [w461_sum_chi_dot hFrob χ hχ β, if_neg hβ, mul_zero]
          · refine Finset.sum_eq_zero fun z _ => ?_
            rw [hterm z]
            have h0 : w461_inner hFrob
                  (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
                    (i, z))
                  (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
                    (j + Δi, z + Δz)) = 0 :=
              w464_inner_psi_eq_zero_of_fst_ne hFrob hpow ξ χ hχ C L R
                hGiso s hsτ hsG Γ hΓnorm hΓ θ l l' r' hlG hlC hr'B
                hpair_l hi
            rw [h0, mul_zero]
      · refine Finset.sum_eq_zero fun z _ => ?_
        rw [hterm z]
        have hne : z ≠ z + Δz := by
          intro h
          apply hΔz
          apply add_left_cancel (a := z)
          rw [add_zero]
          exact h.symm
        have h0 : w461_inner hFrob
              (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
                (i, z))
              (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
                (j + Δi, z + Δz)) = 0 :=
          w464_inner_psi_eq_zero_of_snd_ne hFrob hpow ξ χ hχ C L R hGiso s
            hsτ hsG Γ hΓnorm hΓ θ r l' r' hrG hrB hl'C hpair_r hne
        rw [h0, mul_zero]
    · refine Finset.sum_eq_zero fun z _ => ?_
      exact w466_inner_weyl_eq_zero_of_not_mem hFrob hpow ξ hξ χ hχ hcard
        C L R l l' r r' hGiso s hsτ hsG Γ hΓnorm hΓ θ hθnorm hθ hlG hlC
        hrG hrB hl'C hr'B hpair_l hpair_r hiso_l' hiso_r' hspanC hspanB
        hdist hwCB (i, z) (j, z)

include hFrob hpow ξ hξ χ hχ hcard C L R l l' r r' hGiso s hsτ hsG Γ
  hΓnorm hΓ θ hθnorm hθ hlG hlC hrG hrB hl'C hr'B hpair_l hpair_r
  hiso_l' hiso_r' hspanC hspanB hdist in

theorem w466_qCompressed_closed (e_q : w358_K F q ≃ Fin q)
    (S : Finset (Fin n)) (hS : S.card < d) (a b : QKet q n)
    (i j : QKet q k) :
    qCompressed (w463_UQ hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
        e_q) S a b i j =
      (q : ℂ) ^ ((c : ℤ) - (S.card : ℤ)) *
        (if (∀ r ∈ S, a r = b r) then 1 else 0) *
        (if i = j then 1 else 0) := by
  have hq0 : (q : ℂ) ≠ 0 := by
    exact_mod_cast (w465_q_pos hFrob hpow ξ hξ χ hχ hcard).ne'
  rw [w465_qCompressed_expansion hFrob hpow ξ hξ χ hχ hcard e_q _ S a b
    i j]
  have hterm : ∀ w : {w : Fin n → F // w465_supp S w},
      w465_coeff hFrob hpow ξ χ
          (w465_E hFrob S (w441_tilde hFrob e_q a)
            (w441_tilde hFrob e_q b)) w.1 *
        (∑ z, w461_inner hFrob
          (w465_state hFrob e_q
            (w463_UQ hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' e_q)
            i z)
          (w461_weyl hFrob hpow ξ χ w.1
            (w465_state hFrob e_q
              (w463_UQ hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
                e_q) j z))) =
        if w.1 = 0 then
          ((q : ℂ) ^ S.card)⁻¹ * (if (∀ r ∈ S, a r = b r) then 1 else 0) *
            ((q : ℂ) ^ c * (if i = j then 1 else 0))
        else 0 := by
    intro w
    have hwt : qWeight w.1 < d :=
      lt_of_le_of_lt (w466_qWeight_le_card_of_supp S w.1 w.2) hS
    have hsum : (∑ z, w461_inner hFrob
          (w465_state hFrob e_q
            (w463_UQ hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r' e_q)
            i z)
          (w461_weyl hFrob hpow ξ χ w.1
            (w465_state hFrob e_q
              (w463_UQ hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
                e_q) j z))) =
        if w.1 = 0 then (q : ℂ) ^ c * (if i = j then 1 else 0)
        else 0 := by
      have hstate : ∀ z : QKet q c,
          w461_inner hFrob
              (w465_state hFrob e_q
                (w463_UQ hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
                  e_q) i z)
              (w461_weyl hFrob hpow ξ χ w.1
                (w465_state hFrob e_q
                  (w463_UQ hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l'
                    r' e_q) j z)) =
            w461_inner hFrob
              (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
                (w441_tilde hFrob e_q i, w441_tilde hFrob e_q z))
              (w461_weyl hFrob hpow ξ χ w.1
                (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
                  (w441_tilde hFrob e_q j,
                    w441_tilde hFrob e_q z))) := by
        intro z
        rw [w465_state_UQ hFrob hpow ξ hξ χ hχ hcard
            (w462_G hFrob C L R) Γ θ l' r' e_q i z,
          w465_state_UQ hFrob hpow ξ hξ χ hχ hcard (w462_G hFrob C L R) Γ
            θ l' r' e_q j z]
      rw [Finset.sum_congr rfl (fun z _ => hstate z)]
      simp only [w441_tilde]
      rw [Equiv.sum_comp (w441_qketEquiv hFrob e_q)
        (fun z' : Fin c → ↥(w404_Ksub hFrob) =>
          w461_inner hFrob
            (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
              (w441_qketEquiv hFrob e_q i, z'))
            (w461_weyl hFrob hpow ξ χ w.1
              (w463_psi hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
                (w441_qketEquiv hFrob e_q j, z'))))]
      rw [w466_star hFrob hpow ξ hξ χ hχ hcard C L R l l' r r' hGiso s
        hsτ hsG Γ hΓnorm hΓ θ hθnorm hθ hlG hlC hrG hrB hl'C hr'B
        hpair_l hpair_r hiso_l' hiso_r' hspanC hspanB hdist w.1 hwt
        (w441_qketEquiv hFrob e_q i) (w441_qketEquiv hFrob e_q j)]
      by_cases hw0 : w.1 = 0
      · rw [if_pos hw0, if_pos hw0]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, if_pos rfl]
        · have hne : w441_qketEquiv hFrob e_q i ≠
              w441_qketEquiv hFrob e_q j :=
            fun h => hij ((w441_qketEquiv hFrob e_q).injective h)
          rw [if_neg hne, if_neg hij]
      · rw [if_neg hw0, if_neg hw0]
    by_cases hw0 : w.1 = 0
    · rw [if_pos hw0, hsum, if_pos hw0, hw0,
        w465_coeff_E_zero_QKet hFrob hpow ξ hξ χ hχ hcard e_q S a b]
    · rw [if_neg hw0, hsum, if_neg hw0, mul_zero]
  rw [Finset.sum_congr rfl (fun w _ => hterm w)]
  rw [Finset.sum_eq_single ⟨0, fun t _ => Pi.zero_apply t⟩]
  · rw [if_pos rfl, zpow_sub₀ hq0, zpow_natCast, zpow_natCast,
      div_eq_mul_inv]
    ring
  · intro w _ hwne
    rw [if_neg]
    intro hw0
    exact hwne (Subtype.ext hw0)
  · intro h
    exact absurd (Finset.mem_univ _) h

open Polynomial
lemma w445_add_pow_prime_pow {F : Type} [Field F] {p : ℕ}
    [Fact p.Prime] [CharP F p] (m : ℕ) (a b : F) :
    (a + b) ^ (p ^ m) = a ^ (p ^ m) + b ^ (p ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [pow_succ, pow_mul, ih, add_pow_char]

theorem w445_hFrob {F : Type} [Field F] [Fintype F] {q : ℕ}
    (hq : IsPrimePow q) (hc : Fintype.card F = q ^ 2) :
    ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q := by
  obtain ⟨p, m, hp, -, hpq⟩ := hq
  haveI : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  haveI : CharP F p := charP_of_card_eq_prime_pow (p := p) (f := 2 * m) (by
    rw [hc, ← hpq, ← pow_mul, mul_comm])
  intro a b
  rw [← hpq]
  exact w445_add_pow_prime_pow m a b

theorem w445_hpow {F : Type} [Field F] [Fintype F] {q : ℕ}
    (hc : Fintype.card F = q ^ 2) :
    ∀ x : F, x ^ (q ^ 2) = x := by
  intro x
  rw [← hc]
  exact FiniteField.pow_card x

theorem w445_card_K {F : Type} [Field F] [Fintype F] {q : ℕ}
    (hq : IsPrimePow q) (hc : Fintype.card F = q ^ 2) :
    Nat.card (w358_K F q) = q := by
  classical
  obtain ⟨p, m, hp, hm, hpq⟩ := hq
  haveI : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  haveI : CharP F p := charP_of_card_eq_prime_pow (p := p) (f := 2 * m) (by
    rw [hc, ← hpq, ← pow_mul, mul_comm])
  have hq1 : 1 < q := by
    rw [← hpq]
    exact Nat.one_lt_pow hm.ne' (Nat.prime_iff.mpr hp).one_lt
  have hq2 : 1 < q ^ 2 := by nlinarith
  have hf_ne : (X ^ q - X : F[X]) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero hq1
  have hg_ne : (X ^ (q ^ 2) - X : F[X]) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero hq2

  have hg_splits : (X ^ (q ^ 2) - X : F[X]).Splits := by
    rw [splits_iff_card_roots, ← hc, FiniteField.roots_X_pow_card_sub_X,
      natDegree_X_pow_sub_X (by rw [hc]; exact hq2)]
    simp

  have hdvd : (X ^ q - X : F[X]) ∣ (X ^ (q ^ 2) - X : F[X]) := by
    have h1 := sub_dvd_pow_sub_pow (X ^ q : F[X]) X q
    have h := dvd_add h1 (dvd_refl (X ^ q - X : F[X]))
    have heq : (X ^ q : F[X]) ^ q - X ^ q + (X ^ q - X) =
        X ^ (q ^ 2) - X := by
      rw [← pow_mul, ← pow_two q]
      ring
    rwa [heq] at h
  have hf_splits : (X ^ q - X : F[X]).Splits :=
    Splits.of_dvd hg_splits hg_ne hdvd

  have hsep : (X ^ q - X : F[X]).Separable := by
    have hq0 : (q : F) = 0 := by
      rw [CharP.cast_eq_zero_iff F p q, ← hpq]
      exact dvd_pow_self p hm.ne'
    have hder : derivative (X ^ q - X : F[X]) = -1 := by
      simp [derivative_sub, derivative_pow, derivative_X, hq0]
    rw [separable_def, hder]
    exact isCoprime_one_right.neg_right
  have hcard_root : Fintype.card ↥((X ^ q - X : F[X]).rootSet F) = q := by
    have h := (card_rootSet_eq_natDegree_iff_of_splits hf_ne
      (by simpa using hf_splits)).mpr hsep
    rwa [natDegree_X_pow_sub_X hq1] at h

  have e : w358_K F q ≃ ↥((X ^ q - X : F[X]).rootSet F) :=
  { toFun y := ⟨y.1, by
      rw [mem_rootSet]
      refine ⟨hf_ne, ?_⟩
      simp [sub_eq_zero.mpr y.2]⟩
    invFun y := ⟨y.1, by
      have h := (mem_rootSet.mp y.2).2
      simp only [map_sub, aeval_X_pow, aeval_X, sub_eq_zero] at h
      exact h⟩
    left_inv y := rfl
    right_inv y := rfl }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, hcard_root]

theorem w445_exists_e_q {F : Type} [Field F] [Fintype F] {q : ℕ}
    (hq : IsPrimePow q) (hc : Fintype.card F = q ^ 2) :
    Nonempty (w358_K F q ≃ Fin q) := by
  classical
  exact ⟨Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card]
    exact w445_card_K hq hc)⟩

theorem w445_premises {F : Type} [Field F] [Fintype F] {q : ℕ}
    (hq : IsPrimePow q) (hc : Fintype.card F = q ^ 2) :
    (∀ a b : F, (a + b) ^ q = a ^ q + b ^ q) ∧
    (∀ x : F, x ^ (q ^ 2) = x) ∧
    Nonempty (w358_K F q ≃ Fin q) :=
  ⟨w445_hFrob hq hc, w445_hpow hc, w445_exists_e_q hq hc⟩

open Matrix Module
open scoped Matrix

lemma w454_dot_ker {F : Type} [Field F] {n : ℕ} :
    LinearMap.ker (w397_dot (F := F) (n := n)) = ⊥ := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_bot]
  constructor
  · intro hx
    funext i
    have h := LinearMap.congr_fun hx (Pi.single i 1)
    rw [w397_dot_apply] at h
    have hsum : (∑ j, x j * (Pi.single i (1 : F) : Fin n → F) j) = x i := by
      simp [Pi.single_apply]
    rw [hsum] at h
    rw [h]
    rfl
  · intro hx
    rw [hx]
    exact map_zero _

lemma w454_finrank_add_orth {F : Type} [Field F] {n : ℕ}
    (W : Submodule F (Fin n → F)) :
    Module.finrank F ↥W +
        Module.finrank F ↥(w397_dot.orthogonal W) = n := by
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
    (B := w397_dot (F := F) (n := n)) W
  rw [w454_dot_ker, inf_bot_eq] at h
  simp only [finrank_bot, add_zero,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  exact h

lemma w454_finrank_frobSub {F : Type} [Field F] [Fintype F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x)
    (C : QCode F n) :
    Module.finrank F ↥(w397_frobSub hFrob C) = Module.finrank F ↥C := by
  have e : ↥(w397_frobSub hFrob C) ≃ ↥C :=
    { toFun := fun x => ⟨w397_frob q x.1, x.2⟩
      invFun := fun w => ⟨w397_frob q w.1, by
        show w397_frob q (w397_frob q w.1) ∈ C
        rw [w397_frob_frob hpow]
        exact w.2⟩
      left_inv := fun x => Subtype.ext (w397_frob_frob hpow x.1)
      right_inv := fun w => Subtype.ext (w397_frob_frob hpow w.1) }
  have hcard : Nat.card ↥(w397_frobSub hFrob C) = Nat.card ↥C :=
    Nat.card_congr e
  rw [Module.natCard_eq_pow_finrank (K := F)
      (V := ↥(w397_frobSub hFrob C)),
    Module.natCard_eq_pow_finrank (K := F) (V := ↥C)] at hcard
  have hbase : 2 ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  exact Nat.pow_right_injective hbase hcard

lemma w454_finrank_add_qHerm {F : Type} [Field F] [Fintype F] {q n : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x)
    (C : QCode F n) :
    Module.finrank F ↥C + Module.finrank F ↥(qHerm q C) = n := by
  rw [w397_qHerm_eq_orthogonal hFrob hpow]
  have h := w454_finrank_add_orth (w397_frobSub hFrob C)
  rwa [w454_finrank_frobSub hFrob hpow C] at h

lemma w454_qEuclid_eq_orth {F : Type} [Field F] {n : ℕ}
    (C : QCode F n) :
    qEuclid C = w397_dot.orthogonal C := by
  ext v
  constructor
  · intro hv
    have hv' : ∀ u ∈ C, ∑ i, u i * v i = 0 := hv
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro u hu
    rw [w397_dot_apply]
    exact hv' u hu
  · intro hv
    show ∀ u ∈ C, ∑ i, u i * v i = 0
    intro u hu
    have h := (LinearMap.BilinForm.mem_orthogonal_iff.mp hv) u hu
    rw [w397_dot_apply] at h
    exact h

theorem w454_rank_add_finrank_inf {F : Type} [Field F] [Fintype F]
    {q n k : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hpow : ∀ x : F, x ^ (q ^ 2) = x)
    (C : QCode F n) (hk : k ≤ n)
    (hCfin : Module.finrank F ↥C = k)
    (H : QMat F (n - k) n) (hcheck : qCheck C H) :
    (H * (H.map (fun z => z ^ q))ᵀ).rank +
        Module.finrank F ↥(C ⊓ qHerm q C) =
      Module.finrank F ↥(qHerm q C) := by
  obtain ⟨hkerH, hrows⟩ := hcheck
  have hfinB : Module.finrank F ↥(qHerm q C) + k = n := by
    have h := w454_finrank_add_qHerm hFrob hpow C
    omega
  have hfinEuclid : Module.finrank F ↥(qEuclid C) + k = n := by
    rw [w454_qEuclid_eq_orth, ← hCfin, add_comm]
    exact w454_finrank_add_orth C

  have hrangeHT : LinearMap.range Hᵀ.mulVecLin = qEuclid C := by
    rw [← hrows]
    rfl
  have hHTinj : Function.Injective Hᵀ.mulVecLin := by
    have h := LinearMap.finrank_range_add_finrank_ker Hᵀ.mulVecLin
    rw [hrangeHT] at h
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    have hfinEuclid' : Module.finrank F ↥(qEuclid C) = n - k := by omega
    rw [hfinEuclid'] at h
    have hker0 : Module.finrank F ↥(LinearMap.ker Hᵀ.mulVecLin) = 0 := by
      omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)

  have hfrob_inj : ∀ {m : ℕ},
      Function.Injective (w397_frob q (F := F) (n := m)) := by
    intro m a b hab
    have h := congrArg (w397_frob q) hab
    rwa [w397_frob_frob hpow, w397_frob_frob hpow] at h
  set G : Matrix (Fin n) (Fin (n - k)) F := (H.map (fun z => z ^ q))ᵀ with hG

  have hG_apply : ∀ x : Fin (n - k) → F,
      G.mulVecLin x = w397_frob q (Hᵀ.mulVecLin
        (w397_frob q (n := n - k) x)) := by
    intro x
    funext i
    have h1 : G.mulVecLin x i = ∑ j, (H j i) ^ q * x j := by
      simp only [hG, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.map_apply]
    have h2 : w397_frob q (Hᵀ.mulVecLin (w397_frob q (n := n - k) x)) i
        = (∑ j, H j i * (x j) ^ q) ^ q := rfl
    rw [h1, h2, w395_sum_pow hFrob]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_two, hpow]
  have hGinj : Function.Injective G.mulVecLin := by
    intro x y hxy
    rw [hG_apply, hG_apply] at hxy
    have h := hfrob_inj hxy
    have h' := hHTinj h
    exact hfrob_inj h'

  have hrangeG_le : LinearMap.range G.mulVecLin ≤ qHerm q C := by
    rintro y ⟨x, rfl⟩
    show ∀ w ∈ C, ∑ i, (w i) ^ q * G.mulVecLin x i = 0
    intro w hw
    have hwH : H.mulVecLin w = 0 := by
      have : w ∈ LinearMap.ker H.mulVecLin := by
        rw [hkerH]
        exact hw
      exact this
    have hrow : ∀ j, ∑ i, H j i * w i = 0 := by
      intro j
      have h : H.mulVecLin w j = 0 := by simp [hwH]
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h
    calc ∑ i, (w i) ^ q * G.mulVecLin x i
        = ∑ i, (w i) ^ q * ∑ j, (H j i) ^ q * x j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hG, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
            Matrix.transpose_apply, Matrix.map_apply]
      _ = ∑ j, ∑ i, (w i) ^ q * ((H j i) ^ q * x j) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
      _ = ∑ j, x j * (∑ i, H j i * w i) ^ q := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [w395_sum_pow hFrob, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow]
          ring
      _ = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hrow j, w404_zero_pow hFrob, mul_zero]
  have hfinrangeG : Module.finrank F ↥(LinearMap.range G.mulVecLin)
      = n - k := by
    have h := LinearEquiv.finrank_eq (LinearEquiv.ofInjective _ hGinj)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    exact h.symm
  have hfinB' : Module.finrank F ↥(qHerm q C) = n - k := by omega
  have hrangeG : LinearMap.range G.mulVecLin = qHerm q C :=
    Submodule.eq_of_le_of_finrank_eq hrangeG_le (by rw [hfinrangeG, hfinB'])

  have hrank : (H * G).rank
      = Module.finrank F ↥(Submodule.map H.mulVecLin (qHerm q C)) := by
    show Module.finrank F ↥(LinearMap.range (H * G).mulVecLin) = _
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, hrangeG]
  have hker_equiv : ↥(Submodule.comap (qHerm q C).subtype C) ≃ₗ[F]
      ↥(C ⊓ qHerm q C) :=
    { toFun := fun x => ⟨x.1.1, Submodule.mem_inf.mpr
        ⟨show x.1.1 ∈ C from x.2, x.1.2⟩⟩
      invFun := fun y => ⟨⟨y.1, (Submodule.mem_inf.mp y.2).2⟩,
        show y.1 ∈ C from (Submodule.mem_inf.mp y.2).1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := LinearMap.finrank_range_add_finrank_ker
    (H.mulVecLin ∘ₗ (qHerm q C).subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype,
    LinearMap.ker_comp, hkerH,
    LinearEquiv.finrank_eq hker_equiv] at h
  rw [hrank]
  omega

lemma w467_exists_xi {F : Type} [Field F] [Fintype F] {q : ℕ}
    (hq : IsPrimePow q) (hc : Fintype.card F = q ^ 2) :
    ∃ ξ : F, ξ ^ q ≠ ξ := by
  by_contra h
  push_neg at h
  have hq1 : 1 < q := hq.one_lt
  have hcard := w445_card_K hq hc
  have e : w358_K F q ≃ F :=
    ⟨fun y => y.1, fun x => ⟨x, h x⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, hc] at hcard
  nlinarith

lemma w467_card_Ksub {F : Type} [Field F] [Fintype F] {q : ℕ}
    (hFrob : ∀ a b : F, (a + b) ^ q = a ^ q + b ^ q)
    (hq : IsPrimePow q) (hc : Fintype.card F = q ^ 2) :
    Fintype.card ↥(w404_Ksub hFrob) = q := by
  have e : ↥(w404_Ksub hFrob) ≃ w358_K F q :=
    ⟨fun y => ⟨y.1, y.2⟩, fun y => ⟨y.1, y.2⟩, fun _ => rfl,
      fun _ => rfl⟩
  rw [Fintype.card_congr e, ← Nat.card_eq_fintype_card]
  exact w445_card_K hq hc

theorem w467_qCan {q : ℕ} (hq : IsPrimePow q)
    {F : Type} [Field F] [Fintype F] (hc : Fintype.card F = q ^ 2)
    {n k d : ℕ} {C : QCode F n} (hlin : qLinear C k d) :
    qCan q n (w460_kEnc q C) d (w460_cEnc q C) := by
  obtain ⟨-, -, hd0, -, hdist, -⟩ := hlin
  obtain ⟨hFrob, hpow, ⟨e_q⟩⟩ := w445_premises hq hc
  obtain ⟨ξ, hξ⟩ := w467_exists_xi hq hc
  obtain ⟨χ, hχ⟩ := w444_exists_chiK hFrob hq hc
  have hcard : Fintype.card ↥(w404_Ksub hFrob) = q :=
    w467_card_Ksub hFrob hq hc
  obtain ⟨L, L', R, R', l, l', r, r', hLle, hL'le, -, -, -, -, -,
    hisoL, hisoL', -, -, hrange_l, hrange_l', -, -,
    hpair_l, hiso_l, hiso_l', hspanC, -,
    hRle, hR'le, -, -, -, -, -,
    hisoR, hisoR', -, -, hrange_r, hrange_r', -, -,
    hpair_r, hiso_r, hiso_r', hspanB, -⟩ :=
    w460_lagrangian_splitting hFrob hpow ξ hξ C
  have hGiso : ∀ x ∈ w462_G hFrob C L R,
      ∀ y ∈ w462_G hFrob C L R, w459_omega hFrob hpow ξ x y = 0 :=
    fun x hx y hy =>
      w462_omega_G_eq_zero hFrob hpow ξ C hLle hRle hisoL hisoR hx hy
  obtain ⟨s, Γ, hsτ, hsG, hΓnorm, hΓ⟩ :=
    w462_exists_gamma hFrob hpow ξ (w462_G hFrob C L R) hGiso χ
  obtain ⟨θ, hθnorm, hθ⟩ :=
    w462_exists_theta hFrob hpow ξ C hrange_l' hL'le hrange_r' hR'le
      hiso_l' hiso_r' χ
  have hlL : ∀ a, l a ∈ L := by
    intro a
    have h : l a ∈ LinearMap.range l := ⟨a, rfl⟩
    rwa [hrange_l] at h
  have hl'L : ∀ a, l' a ∈ L' := by
    intro a
    have h : l' a ∈ LinearMap.range l' := ⟨a, rfl⟩
    rwa [hrange_l'] at h
  have hrR : ∀ a, r a ∈ R := by
    intro a
    have h : r a ∈ LinearMap.range r := ⟨a, rfl⟩
    rwa [hrange_r] at h
  have hr'R : ∀ a, r' a ∈ R' := by
    intro a
    have h : r' a ∈ LinearMap.range r' := ⟨a, rfl⟩
    rwa [hrange_r'] at h
  have hlG : ∀ a, l a ∈ w462_G hFrob C L R := fun a =>
    Submodule.mem_sup_left (Submodule.mem_sup_right (hlL a))
  have hrG : ∀ a, r a ∈ w462_G hFrob C L R := fun a =>
    Submodule.mem_sup_right (hrR a)
  have hlC : ∀ a, l a ∈ C := fun a => hLle (hlL a)
  have hl'C : ∀ a, l' a ∈ C := fun a => hL'le (hl'L a)
  have hrB : ∀ a, r a ∈ qHerm q C := fun a => hRle (hrR a)
  have hr'B : ∀ a, r' a ∈ qHerm q C := fun a => hR'le (hr'R a)
  refine ⟨hd0, w463_UQ hFrob hpow ξ χ (w462_G hFrob C L R) Γ θ l' r'
    e_q, ?_, ?_⟩
  · exact w464_qIso_UQ hFrob hpow ξ χ hχ C L R hGiso s hsτ hsG Γ
      hΓnorm hΓ θ hθnorm l l' r r' hlG hlC hrG hrB hl'C hr'B
      hpair_l hpair_r e_q
  · intro S hS a b
    refine ⟨(q : ℂ) ^ ((w460_cEnc q C : ℤ) - (S.card : ℤ)) *
      (if (∀ r ∈ S, a r = b r) then 1 else 0), ?_, ?_⟩
    · intro i j
      rw [w466_qCompressed_closed hFrob hpow ξ hξ χ hχ hcard C L R
        l l' r r' hGiso s hsτ hsG Γ hΓnorm hΓ θ hθnorm hθ hlG hlC
        hrG hrB hl'C hr'B hpair_l hpair_r hiso_l' hiso_r' hspanC
        hspanB hdist e_q S hS a b i j]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij]
    · intro _
      have hq1 : 1 < q := hq.one_lt
      have hq0 : (q : ℂ) ≠ 0 := by
        exact_mod_cast (by omega : q ≠ 0)
      by_cases hab : ∀ r ∈ S, a r = b r
      · rw [if_pos hab, if_pos hab, mul_one,
          ← zpow_natCast (q : ℂ) S.card, ← zpow_add₀ hq0,
          sub_add_cancel, zpow_natCast]
      · rw [if_neg hab, if_neg hab, mul_zero, zero_mul]

open Polynomial

def w474_eval {F : Type} [Field F] (q κ : ℕ) (ζ : F) :
    (Fin κ → F) →ₗ[F] (Fin (q+1) → F) where
  toFun c i := ∑ j, c j * (ζ ^ (i : ℕ)) ^ (j : ℕ)
  map_add' c c' := by
    funext i
    simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext i
    simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

noncomputable def w474_poly {F : Type} [Field F] {κ : ℕ} (c : Fin κ → F) : F[X] :=
  ∑ j, Polynomial.C (c j) * X ^ (j : ℕ)

lemma w474_coeff {F : Type} [Field F] {κ : ℕ} (c : Fin κ → F) (m : ℕ) :
    (w474_poly c).coeff m = if h : m < κ then c ⟨m, h⟩ else 0 := by
  unfold w474_poly
  rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  by_cases hm : m < κ
  · rw [dif_pos hm]
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro j _ hj
      rw [coeff_C_mul_X_pow]
      exact if_neg (fun h => hj (Fin.ext h.symm))
    · simp
  · rw [dif_neg hm]
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_C_mul_X_pow]
    exact if_neg (fun h => hm (by rw [h]; exact j.2))

lemma w474_natDegree_lt {F : Type} [Field F] {κ : ℕ} (c : Fin κ → F) :
    (w474_poly c).natDegree < κ ∨ w474_poly c = 0 := by
  by_cases hκ : κ = 0
  · subst hκ
    right
    simp [w474_poly]
  · left
    have hle : (w474_poly c).natDegree ≤ κ - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [w474_coeff]
      exact dif_neg (by omega)
    omega

lemma w474_eval_apply {F : Type} [Field F] {q κ : ℕ} (ζ : F)
    (c : Fin κ → F) (i : Fin (q+1)) :
    w474_eval q κ ζ c i = (w474_poly c).eval (ζ ^ (i : ℕ)) := by
  unfold w474_poly
  have hsum : (∑ j, Polynomial.C (c j) * X ^ (j : ℕ)).eval (ζ ^ (i : ℕ)) =
      ∑ j, (Polynomial.C (c j) * X ^ (j : ℕ)).eval (ζ ^ (i : ℕ)) :=
    map_sum (evalRingHom (ζ ^ (i : ℕ))) _ _
  rw [hsum]
  show (∑ j, c j * (ζ ^ (i : ℕ)) ^ (j : ℕ)) = _
  apply Finset.sum_congr rfl
  intro j _
  simp [w474_eval]

lemma w474_poly_eq_zero_iff {F : Type} [Field F] {κ : ℕ} (c : Fin κ → F) :
    w474_poly c = 0 ↔ c = 0 := by
  constructor
  · intro h
    funext j
    have := congrArg (fun p : F[X] => p.coeff (j : ℕ)) h
    rw [w474_coeff] at this
    simp at this
    exact this
  · intro h
    simp [w474_poly, h]

lemma w474_poly_coeff {F : Type} [Field F] {κ : ℕ} (f : F[X])
    (hf : f.natDegree < κ) :
    w474_poly (fun j : Fin κ => f.coeff (j : ℕ)) = f := by
  ext m
  rw [w474_coeff]
  by_cases hm : m < κ
  · rw [dif_pos hm]
  · rw [dif_neg hm]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma w474_eval_inj {F : Type} [Field F] {q κ : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ (q+1)) (hκ : κ ≤ q+1) :
    Function.Injective (w474_eval q κ ζ) := by
  rw [← LinearMap.ker_eq_bot]
  rw [LinearMap.ker_eq_bot']
  intro c hc
  have hroots : ∀ i : Fin (q+1), (w474_poly c).eval (ζ ^ (i : ℕ)) = 0 := by
    intro i
    rw [← w474_eval_apply]
    rw [hc]
    rfl
  have hinj : Function.Injective (fun i : Fin (q+1) => ζ ^ (i : ℕ)) := by
    intro i j hij
    exact Fin.ext (hζ.pow_inj i.2 j.2 hij)
  have hdeg : (w474_poly c).natDegree < q+1 ∨ w474_poly c = 0 := by
    rcases w474_natDegree_lt c with h | h
    · exact Or.inl (by omega)
    · exact Or.inr h
  rcases hdeg with h | h
  · have h0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (w474_poly c) hinj hroots (by simpa using h)
    exact (w474_poly_eq_zero_iff c).mp h0
  · exact (w474_poly_eq_zero_iff c).mp h

lemma w474_weight_ge {F : Type} [Field F] {q κ : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ (q+1)) (hκ : κ ≤ q+1) {c : Fin κ → F}
    (hc : c ≠ 0) : q + 2 - κ ≤ qWeight (w474_eval q κ ζ c) := by
  classical
  by_contra hlt
  push_neg at hlt
  set Z := Finset.univ.filter (fun i => ¬ w474_eval q κ ζ c i ≠ 0) with hZ
  have hcard : Z.card + qWeight (w474_eval q κ ζ c) = q + 1 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (q+1))))
      (p := fun i => w474_eval q κ ζ c i ≠ 0)
    unfold qWeight
    rw [hZ]
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega
  have hZcard : κ ≤ Z.card := by omega
  have hinj : Function.Injective (fun i : ↥Z => ζ ^ ((i : Fin (q+1)) : ℕ)) := by
    intro i j hij
    apply Subtype.ext
    exact Fin.ext (hζ.pow_inj i.1.2 j.1.2 hij)
  have hroots : ∀ i : ↥Z, (w474_poly c).eval (ζ ^ ((i : Fin (q+1)) : ℕ)) = 0 := by
    intro i
    rw [← w474_eval_apply]
    have hi : (i : Fin (q+1)) ∈ Z := i.2
    simp [hZ] at hi
    exact hi
  have h0 : w474_poly c = 0 := by
    rcases w474_natDegree_lt c with h | h
    · exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
        (w474_poly c) hinj hroots (by rw [Fintype.card_coe]; omega)
    · exact h
  exact hc ((w474_poly_eq_zero_iff c).mp h0)

lemma w474_weight_eq {F : Type} [Field F] {q κ : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ (q+1)) (hκ1 : 1 ≤ κ) (hκ : κ ≤ q+1) :
    ∃ c : Fin κ → F, c ≠ 0 ∧ qWeight (w474_eval q κ ζ c) = q + 2 - κ := by
  classical
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (q+1)))) (n := κ - 1) (by simp; omega)
  set f : F[X] := ∏ i ∈ S, (X - Polynomial.C (ζ ^ (i : ℕ))) with hf
  have hfdeg : f.natDegree < κ := by
    have h := natDegree_prod_le S (fun i => X - Polynomial.C (ζ ^ (i : ℕ)))
    rw [← hf] at h
    have hsum : (∑ i ∈ S, (X - Polynomial.C (ζ ^ (i : ℕ))).natDegree) = κ - 1 := by
      calc (∑ i ∈ S, (X - Polynomial.C (ζ ^ (i : ℕ))).natDegree)
          = ∑ _i ∈ S, 1 :=
            Finset.sum_congr rfl (fun i _ => natDegree_X_sub_C (ζ ^ (i : ℕ)))
        _ = κ - 1 := by simp [hScard]
    omega
  have hf0 : f ≠ 0 := by
    rw [hf, Finset.prod_ne_zero_iff]
    intro i _
    exact X_sub_C_ne_zero _
  refine ⟨fun j => f.coeff (j : ℕ), ?_, ?_⟩
  · intro hc
    apply hf0
    have h := w474_poly_coeff f hfdeg
    rw [hc] at h
    simp [w474_poly] at h
    exact h.symm
  · have hzero : ∀ i : Fin (q+1),
        w474_eval q κ ζ (fun j => f.coeff (j : ℕ)) i = 0 ↔ i ∈ S := by
      intro i
      rw [w474_eval_apply, w474_poly_coeff f hfdeg, hf, eval_prod,
        Finset.prod_eq_zero_iff]
      constructor
      · rintro ⟨j, hjS, hj⟩
        simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
        have : i = j := Fin.ext (hζ.pow_inj i.2 j.2 hj)
        rwa [this]
      · intro hi
        exact ⟨i, hi, by simp⟩
    unfold qWeight
    have hfilter : Finset.univ.filter
        (fun i => w474_eval q κ ζ (fun j => f.coeff (j : ℕ)) i ≠ 0) =
        Finset.univ \ S := by
      ext i
      simp [hzero i]
    rw [hfilter, Finset.card_sdiff]
    simp [hScard]
    omega

lemma w474_qLinear {F : Type} [Field F] {q κ : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ (q+1)) (hκ1 : 1 ≤ κ) (hκ : κ ≤ q+1) :
    qLinear (LinearMap.range (w474_eval q κ ζ)) κ (q + 2 - κ) := by
  have hinj := w474_eval_inj hζ hκ
  obtain ⟨c, hc0, hcwt⟩ := w474_weight_eq hζ hκ1 hκ
  refine ⟨hκ1, hκ, by omega, ?_, ?_, w474_eval q κ ζ c, ⟨c, rfl⟩, ?_, hcwt⟩
  · have h := (LinearEquiv.ofInjective (w474_eval q κ ζ) hinj).finrank_eq
    rw [Module.finrank_pi, Fintype.card_fin] at h
    exact h.symm
  · rintro _ ⟨c', rfl⟩ hne
    exact w474_weight_ge hζ hκ (fun h => hne (by rw [h, map_zero]))
  · exact fun h => hc0 (hinj (by rw [h, map_zero]))

lemma w474_gram {F : Type} [Field F] {q κ : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ (q+1)) (hq : 0 < q) (hκ : κ ≤ q+1)
    (hq0 : (q : F) = 0) (c : Fin κ → F) (j : Fin κ) :
    ∑ i, (w474_eval q κ ζ (Pi.single j 1) i) ^ q * w474_eval q κ ζ c i = c j := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hζq : ζ ^ q = ζ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact hζ.pow_eq_one
  have hsingle : ∀ i : Fin (q+1),
      w474_eval q κ ζ (Pi.single j 1) i = (ζ ^ (i : ℕ)) ^ (j : ℕ) := by
    intro i
    show (∑ t, (Pi.single j (1 : F) : Fin κ → F) t * (ζ ^ (i : ℕ)) ^ (t : ℕ)) = _
    rw [Finset.sum_eq_single j]
    · simp
    · intro t _ ht
      simp [Pi.single_eq_of_ne ht]
    · simp
  have hterm : ∀ (i : Fin (q+1)) (t : Fin κ),
      ((ζ ^ (i : ℕ)) ^ (j : ℕ)) ^ q * (c t * (ζ ^ (i : ℕ)) ^ (t : ℕ)) =
        c t * (ζ ^ (t : ℕ) / ζ ^ (j : ℕ)) ^ (i : ℕ) := by
    intro i t
    have h1 : ((ζ ^ (i : ℕ)) ^ (j : ℕ)) ^ q = ((ζ ^ (j : ℕ))⁻¹) ^ (i : ℕ) := by
      rw [pow_right_comm ζ (i : ℕ) (j : ℕ),
        pow_right_comm (ζ ^ (j : ℕ)) (i : ℕ) q,
        pow_right_comm ζ (j : ℕ) q, hζq, inv_pow]
    rw [h1, pow_right_comm ζ (i : ℕ) (t : ℕ)]
    rw [show c t * (ζ ^ (t : ℕ) / ζ ^ (j : ℕ)) ^ (i : ℕ) =
        c t * (((ζ ^ (j : ℕ))⁻¹) ^ (i : ℕ) * (ζ ^ (t : ℕ)) ^ (i : ℕ)) by
      rw [← mul_pow]
      congr 2
      rw [div_eq_mul_inv, mul_comm]]
    ring
  have hgeom : ∀ t : Fin κ,
      ∑ i : Fin (q+1), (ζ ^ (t : ℕ) / ζ ^ (j : ℕ)) ^ (i : ℕ) =
        if t = j then 1 else 0 := by
    intro t
    by_cases htj : t = j
    · subst htj
      rw [if_pos rfl]
      simp [div_self (pow_ne_zero _ hζ0), hq0]
    · rw [if_neg htj]
      set ω := ζ ^ (t : ℕ) / ζ ^ (j : ℕ) with hω
      have hω1 : ω ≠ 1 := by
        intro hωeq
        rw [hω] at hωeq
        have h : ζ ^ (t : ℕ) = ζ ^ (j : ℕ) :=
          (div_eq_one_iff_eq (pow_ne_zero _ hζ0)).mp hωeq
        exact htj (Fin.ext (hζ.pow_inj (by omega) (by omega) h))
      have hωpow : ω ^ (q+1) = 1 := by
        rw [hω, div_pow, ← pow_mul, ← pow_mul, mul_comm (t : ℕ) (q+1),
          mul_comm (j : ℕ) (q+1), pow_mul, pow_mul, hζ.pow_eq_one]
        simp
      have hsum : (∑ i : Fin (q+1), ω ^ (i : ℕ)) * (ω - 1) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun i => ω ^ i) (q+1), geom_sum_mul,
          hωpow, sub_self]
      rcases mul_eq_zero.mp hsum with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) hω1
  calc ∑ i, (w474_eval q κ ζ (Pi.single j 1) i) ^ q * w474_eval q κ ζ c i
      = ∑ i : Fin (q+1), ∑ t : Fin κ, c t * (ζ ^ (t : ℕ) / ζ ^ (j : ℕ)) ^ (i : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hsingle i]
        show ((ζ ^ (i : ℕ)) ^ (j : ℕ)) ^ q *
            (∑ t, c t * (ζ ^ (i : ℕ)) ^ (t : ℕ)) = _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        exact hterm i t
    _ = ∑ t : Fin κ, c t * ∑ i : Fin (q+1), (ζ ^ (t : ℕ) / ζ ^ (j : ℕ)) ^ (i : ℕ) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.mul_sum]
    _ = c j := by
        rw [Finset.sum_eq_single j]
        · rw [hgeom j, if_pos rfl, mul_one]
        · intro t _ ht
          rw [hgeom t, if_neg ht, mul_zero]
        · simp

lemma w474_hull_eq_bot {F : Type} [Field F] {q κ : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ (q+1)) (hq : 0 < q) (hκ : κ ≤ q+1)
    (hq0 : (q : F) = 0) :
    LinearMap.range (w474_eval q κ ζ) ⊓
      qHerm q (LinearMap.range (w474_eval q κ ζ)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨⟨c, rfl⟩, hherm⟩
  have hc : c = 0 := by
    funext j
    have h := hherm (w474_eval q κ ζ (Pi.single j 1)) ⟨Pi.single j 1, rfl⟩
    rw [w474_gram hζ hq hκ hq0 c j] at h
    rw [h]
    rfl
  rw [hc, map_zero]

theorem w474_claim24 : claim_24 := by
  intro q hq κ hκ1 hκ _
  have hq1 : 1 < q := hq.one_lt
  obtain ⟨p, m, hp, hm, hpq⟩ := hq
  haveI : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  have hex : ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = q ^ 2 := by
    letI : Fintype (GaloisField p (2 * m)) := Fintype.ofFinite _
    refine ⟨GaloisField p (2 * m), inferInstance, inferInstance, ?_⟩
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (2 * m) (by omega),
      ← hpq, ← pow_mul, mul_comm]
  obtain ⟨F, instField, instFintype, hc⟩ := hex
  letI := instField
  letI := instFintype
  have hqpos : 0 < q := by omega
  have hq0 : (q : F) = 0 := by
    haveI : CharP F p := charP_of_card_eq_prime_pow (p := p) (f := 2 * m) (by
      rw [hc, ← hpq, ← pow_mul, mul_comm])
    rw [CharP.cast_eq_zero_iff F p q, ← hpq]
    exact dvd_pow_self p hm.ne'
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hcardu : Nat.card Fˣ = q ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hc]
  have hfact : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    cases q with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      have h : (n + 1) ^ 2 = n * (n + 1 + 1) + 1 := by ring
      omega
  have hord : orderOf (g ^ (q - 1)) = q + 1 := by
    rw [orderOf_pow, hg, hcardu, Nat.gcd_eq_right ⟨q + 1, hfact⟩, hfact,
      Nat.mul_div_cancel_left _ (by omega)]
  set ζ : F := ((g ^ (q - 1) : Fˣ) : F) with hζdef
  have hζ : IsPrimitiveRoot ζ (q + 1) := by
    rw [hζdef, IsPrimitiveRoot.iff_orderOf, orderOf_units]
    exact hord
  set C := LinearMap.range (w474_eval q κ ζ) with hCdef
  have hlin : qLinear C κ (q + 2 - κ) := w474_qLinear hζ hκ1 hκ
  have hcan := w467_qCan (by exact ⟨p, m, hp, hm, hpq⟩) hc hlin
  have hhull : Module.finrank F ↥(C ⊓ qHerm q C) = 0 := by
    rw [hCdef, w474_hull_eq_bot hζ hqpos hκ hq0]
    simp
  have hfinC : Module.finrank F ↥C = κ := hlin.2.2.2.1
  have hkEnc : w460_kEnc q C = κ := by
    unfold w460_kEnc
    rw [hfinC, hhull, Nat.sub_zero]
  have hcEnc : w460_cEnc q C = q + 1 - κ := by
    unfold w460_cEnc
    rw [hfinC, hhull, Nat.sub_zero]
  rw [hkEnc, hcEnc] at hcan
  unfold qMDS qEA
  refine ⟨⟨by exact_mod_cast Nat.zero_le κ, by omega, by omega, ?_⟩, by push_cast; ring⟩
  have e1 : ((κ : ℤ)).toNat = κ := Int.toNat_natCast κ
  have e2 : ((q : ℤ) - κ + 2).toNat = q + 2 - κ := by omega
  have e3 : ((q : ℤ) + 1 - κ).toNat = q + 1 - κ := by omega
  rw [e1, e2, e3]
  exact hcan

theorem prove_claim_24 :
    ∀ q : ℕ, IsPrimePow q → ∀ k : ℕ, 1 ≤ k → k ≤ q+1 →
    (Even q ∨ (Odd q ∧ Odd k)) → qMDS q (q+1) k ((q:ℤ)-k+2) ((q:ℤ)+1-k) :=
  w474_claim24

end Sub.S9292
