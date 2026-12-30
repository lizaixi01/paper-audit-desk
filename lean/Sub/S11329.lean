import Audit.A3370

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11329

open Audit.A3370 Finset
open scoped Classical
/- A dimension-free concentration estimate will be obtained by averaging a
   smooth exponential over one Bernoulli choice at a time. -/
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E]

noncomputable def radF (x : E) := Real.sqrt (1 + ‖x‖ ^ 2)

lemma radF_sq (x : E) : radF x ^ 2 = 1 + ‖x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma radF_pos (x : E) : 0 < radF x :=
  Real.sqrt_pos.2 (by positivity)

lemma radF_large (x : E) : 1 ≤ radF x := by
  nlinarith [radF_sq x, radF_pos x, sq_nonneg ‖x‖]

lemma radF_norm (x : E) : ‖x‖ ≤ radF x := by
  nlinarith [radF_sq x, radF_pos x]

lemma radF_forward (x y : E) : radF (x+y) ≤ radF x + ‖y‖ := by
  have ha := mul_le_mul_of_nonneg_right (radF_norm x) (norm_nonneg y)
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [radF_sq x,radF_sq (x+y),radF_pos x, norm_nonneg y]

lemma radF_diff (x y : E) : |radF (x+y) - radF x| ≤ ‖y‖ := by
  have h := radF_forward (x+y) (-y)
  rw [add_neg_cancel_right,norm_neg] at h
  exact abs_sub_le_iff.mpr ⟨by linarith [radF_forward x y],by linarith⟩

variable [InnerProductSpace ℝ E]

lemma radF_tangent (x y : E) :
    radF (x+y) - radF x ≤ ⟪x, y⟫ / radF x + ‖y‖ ^ 2 := by
  apply sub_le_iff_le_add.mp
  rw [le_div_iff₀ (radF_pos x)]
  have he := radF_sq (x+y)
  rw [norm_add_sq_real] at he
  nlinarith [radF_sq x,sq_nonneg (radF (x+y)-radF x),
    mul_le_mul_of_nonneg_right (radF_large x) (sq_nonneg ‖y‖)]

lemma radF_exp_bound (x y : E) (hy : ‖y‖ ≤ 1) :
    Real.exp (radF (x+y)) ≤ Real.exp (radF x) *
      (1 + ⟪x, y⟫ / radF x + 2 * ‖y‖ ^ 2) := by
  have h := radF_diff x y
  have he := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (h.trans hy))
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  rw [show radF (x+y) = radF x + (radF (x+y) - radF x) by ring,
    Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [radF_tangent x y]) (Real.exp_pos _).le

lemma radF_step (x y : E) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hy : ‖y‖ ≤ 1) :
    (1-p) * Real.exp (radF (x + (-p) • y)) +
    p * Real.exp (radF (x + (1-p) • y)) ≤
    Real.exp (radF x) * Real.exp (2*p*‖y‖^2) := by
  have hq := sub_nonneg.mpr hu
  have h1 : ‖(-p) • y‖ = p * ‖y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hp]
  have h2 : ‖(1-p) • y‖ = (1-p)*‖y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hq]
  have hh := radF_exp_bound x ((-p) • y) (by rw [h1]; nlinarith [norm_nonneg y])
  have hg := radF_exp_bound x ((1-p) • y) (by rw [h2]; nlinarith [norm_nonneg y])
  rw [h1,real_inner_smul_right] at hh
  rw [h2,real_inner_smul_right] at hg
  refine (add_le_add (mul_le_mul_of_nonneg_left hh hq)
    (mul_le_mul_of_nonneg_left hg hp)).trans ?_
  calc
    _ = Real.exp (radF x) * (2*p*‖y‖^2 + 1 - 2*(p*‖y‖)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sub_le_self _ (by positivity)).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le

/- The law of a random subset is handled by its exact finite sum. -/
variable {G : Type}

noncomputable def roll (p : ℝ) (A : Finset G) (f : Finset G → ℝ) : ℝ :=
  ∑ S ∈ A.powerset, p^S.card * (1-p)^(A.card-S.card) * f S

lemma roll_empty (p : ℝ) (f : Finset G → ℝ) : roll p ∅ f = f ∅ := by
  simp [roll]

lemma roll_linear (p : ℝ) (A : Finset G) (a b : ℝ) (f g : Finset G → ℝ) :
    roll p A (fun S => a*f S + b*g S) = a*roll p A f + b*roll p A g := by
  unfold roll
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun S _ => by ring

lemma roll_mono {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (A : Finset G)
    {f g : Finset G → ℝ} (h : ∀ S, S ⊆ A → f S ≤ g S) : roll p A f ≤ roll p A g :=
  sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (h S (mem_powerset.mp hS))
    (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hu) _))

lemma roll_const (p c : ℝ) (A : Finset G) : roll p A (fun _ => c) = c := by
  rw [roll,← sum_mul, sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow, one_mul]

variable [DecidableEq G]

lemma roll_insert (p : ℝ) (A : Finset G) {x : G} (hx : x ∉ A) (f : Finset G → ℝ) :
    roll p (insert x A) f =
    (1-p) * roll p A f + p * roll p A (fun S => f (insert x S)) := by
  unfold roll
  rw [sum_powerset_insert hx, mul_sum, mul_sum, card_insert_of_notMem hx]
  refine congrArg₂ (·+·) (sum_congr rfl fun S hS => ?_) (sum_congr rfl fun S hS => ?_)
  · have hs := card_le_card (mem_powerset.mp hS)
    rw [show A.card+1-S.card=A.card-S.card+1 by omega,pow_succ]
    ring
  · have hs := notMem_mono (mem_powerset.mp hS) hx
    rw [card_insert_of_notMem hs,Nat.add_sub_add_right,pow_succ]
    ring

lemma roll_join (p q : ℝ) (A : Finset G) (f : Finset G → ℝ) :
    roll p A (fun S => roll q A (fun R => f (S ∪ R))) =
    roll (p+(1-p)*q) A f := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [roll_empty]
  | @insert x A hx ih =>
    rw [roll_insert p A hx,roll_insert (p+(1-p)*q) A hx]
    simp_rw [roll_insert q A hx,union_insert,insert_union,insert_idem]
    rw [roll_linear,roll_linear,ih f,ih (fun S => f (insert x S))]
    ring

variable [Fintype G]

noncomputable def flagF (P : Prop) : ℝ := if P then 1 else 0

noncomputable def probF (p : ℝ) (E : Finset G → Prop) :=
  roll p univ (fun S => flagF (E S))

omit [DecidableEq G] in
lemma probF_eq (p : ℝ) (E : Finset G → Prop) :
    probF p E = bernoulliProbabilityGeneric p E := by
  simp [probF,roll,powerset_univ,bernoulliProbabilityGeneric,flagF]

omit [DecidableEq G] in
lemma probF_mono {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    {E F : Finset G → Prop} (h : ∀ S, E S → F S) :
    probF p E ≤ probF p F := by
  refine roll_mono hp hu _ (fun S _ => ?_)
  unfold flagF
  by_cases hS : E S
  · simp [hS,h S hS]
  · simp [hS]; split <;> norm_num

omit [DecidableEq G] in
lemma probF_le_one {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (E : Finset G → Prop) :
    probF p E ≤ 1 := by
  calc
    _ ≤ roll p univ (fun _ : Finset G => 1) := roll_mono hp hu _ (fun _ _ => by
      unfold flagF; split <;> norm_num)
    _ = _ := roll_const p _ _

omit [DecidableEq G] in
lemma probF_union {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (E F : Finset G → Prop) :
    probF p (fun S => E S ∨ F S) ≤ probF p E + probF p F := by
  calc
    _ ≤ roll p univ (fun S => 1*flagF (E S) + 1*flagF (F S)) :=
      roll_mono hp hu _ fun S _ => by
        by_cases a : E S <;> by_cases b : F S <;> norm_num [flagF,a,b]
    _ = _ := by rw [roll_linear,one_mul,one_mul]; rfl

omit [DecidableEq G] in
lemma probF_union_bound {I : Type} {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (U : Finset I) (E : I → Finset G → Prop) {b : ℝ}
    (h : ∀ i ∈ U, probF p (E i) ≤ b) :
    probF p (fun S => ∃ i ∈ U, E i S) ≤ U.card * b := by
  induction U using Finset.induction_on with
  | empty => simp [probF,roll,flagF]
  | @insert i U hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    have eq : (fun S => ∃ j ∈ insert i U, E j S) =
        (fun S => (∃ j ∈ U, E j S) ∨ E i S) := by ext; simp [or_comm]
    rw [eq]
    exact (probF_union hp hu _ _).trans (add_le_add
      (ih fun j hj => h _ (mem_insert_of_mem hj)) (h i (mem_insert_self _ _)))

omit [DecidableEq G] in
lemma probF_compl (p : ℝ) (E : Finset G → Prop) :
    probF p E + probF p (fun S => ¬ E S) = 1 := by
  unfold probF
  rw [← one_mul (roll _ _ _),← one_mul (roll p univ (fun S => flagF (¬ E S))),
    ← roll_linear]
  have he : (fun S => (1:ℝ)*flagF (E S)+1*flagF (¬ E S)) =
      (fun _ => (1:ℝ)) := by funext S; by_cases h : E S <;> simp [flagF,h]
  rw [he,roll_const]

lemma probF_join_bound {p q : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (E B D : Finset G → Prop) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : ∀ S, probF q (fun R => E (S∪R)) ≤ a+b)
    (h₂ : ∀ S, ¬ B S → ¬ D S → probF q (fun R => E (S∪R)) ≤ b)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    probF (p+(1-p)*q) E ≤ a*probF p B + (probF p D + b) := by
  unfold probF
  rw [← roll_join]
  calc
    _ ≤ roll p univ (fun S => a * flagF (B S) + 1*(1*flagF (D S)+1*b)) :=
      roll_mono hp hu _ (fun S _ => by
        change probF q (fun R => E (S∪R)) ≤ _
        have h0 := probF_le_one hq hq' (fun R => E (S∪R))
        by_cases hS : B S <;> by_cases hD : D S <;>
          simp [flagF,hS,hD] <;> first | exact h₁ S | exact h₂ S hS hD | linarith)
    _ = _ := by rw [roll_linear,roll_linear,roll_const,one_mul,one_mul,one_mul]

noncomputable def swingF (p : ℝ) (u : G → E) (A S : Finset G) :=
  (∑ x ∈ S, u x) - p • (∑ x ∈ A, u x)

omit [Fintype G] in
lemma roll_radF {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (u : G → E)
    (h : ∀ x, ‖u x‖ ≤ 1) (A : Finset G) (z : E) :
    roll p A (fun S => Real.exp (radF (z + swingF p u A S))) ≤
    Real.exp (radF z) * Real.exp (2*p*(∑ x ∈ A, ‖u x‖^2)) := by
  induction A using Finset.induction_on generalizing z with
  | empty => simp [swingF,roll_empty]
  | @insert x A hx ih =>
    rw [roll_insert p A hx]
    have h0 : roll p A (fun S => Real.exp (radF (z + swingF p u (insert x A) S))) ≤
        Real.exp (radF (z + (-p) • u x)) * Real.exp (2*p*(∑ y ∈ A, ‖u y‖^2)) := by
      refine le_trans (roll_mono hp hu _ ?_) (ih (z + (-p) • u x))
      intro S _
      dsimp only [swingF]
      rw [sum_insert hx,smul_add,neg_smul]; apply le_of_eq; congr 2; abel
    have h1 : roll p A (fun S => Real.exp (radF (z +
        swingF p u (insert x A) (insert x S)))) ≤
        Real.exp (radF (z + (1-p) • u x)) * Real.exp (2*p*(∑ y ∈ A, ‖u y‖^2)) := by
      refine le_trans (roll_mono hp hu _ ?_) (ih (z + (1-p) • u x))
      intro S hS
      dsimp only [swingF]
      rw [sum_insert (notMem_mono hS hx),sum_insert hx,smul_add,sub_smul,one_smul]
      apply le_of_eq; congr 2; abel
    refine (add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hu))
      (mul_le_mul_of_nonneg_left h1 hp)).trans ?_
    rw [← mul_assoc,← mul_assoc,← add_mul,sum_insert hx,mul_add,Real.exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (radF_step z (u x) hp hu (h x)) (Real.exp_pos _).le

lemma tail_radF {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (u : G → E)
    (h : ∀ x, ‖u x‖ ≤ 1) (r : ℝ) :
    probF p (fun S => r < ‖swingF p u univ S‖) ≤
      Real.exp (1 + 2*p*(∑ x, ‖u x‖^2) - r) := by
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos r),mul_comm]
  have hr : radF (0:E) = 1 := by simp [radF]
  rw [← hr,Real.exp_add]
  refine le_trans ?_ (roll_radF hp hu u h univ 0)
  unfold probF roll
  rw [mul_sum]
  refine sum_le_sum fun S _ => ?_
  dsimp only
  rw [mul_left_comm,zero_add]
  unfold flagF
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hp _)
    (pow_nonneg (sub_nonneg.mpr hu) _))
  split
  · rename_i hS
    rw [mul_one]
    exact Real.exp_le_exp.mpr (hS.le.trans (radF_norm _))
  · rw [mul_zero]
    exact (Real.exp_pos _).le

omit [Fintype G] [DecidableEq G] in
lemma swingF_smul (p l : ℝ) (u : G → E) (A S : Finset G) :
    swingF p (fun i => l • u i) A S = l • swingF p u A S := by
  rw [swingF,swingF,← smul_sum,← smul_sum,smul_sub,smul_comm p l]

lemma scaled_tail {p l r R : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hl : 0 < l)
    (u : G → E) (h : ∀ x, l * ‖u x‖ ≤ 1)
    (hv : 1 + 2*p*l^2*(∑ x, ‖u x‖^2) - l*r ≤ R) :
    probF p (fun S => r < ‖swingF p u univ S‖) ≤ Real.exp R := by
  have h' : ∀ x, ‖l • u x‖ ≤ 1 := fun x => by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hl]; exact h x
  refine le_trans (probF_mono hp hu ?_)
    ((tail_radF hp hu (fun x => l • u x) h' (l*r)).trans (Real.exp_le_exp.mpr ?_))
  · intro S hs
    rw [swingF_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hl]
    exact mul_lt_mul_of_pos_left hs hl
  · simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hl,mul_pow,← mul_sum,mul_assoc] using hv

/- Only orthogonality of the columns and unit-modulus entries are used.
   In particular, the two-dimensional transform is not cyclic of order n². -/
open scoped ComplexConjugate

def flatF (U : G → G → ℂ) : Prop :=
  (∀ w t, ‖U w t‖ = 1) ∧
  ∀ t s, (∑ w, U w t * conj (U w s)) = if t=s then (Fintype.card G : ℂ) else 0

lemma flatF_tensor {U : G → G → ℂ} (h : flatF U) :
    flatF (fun w t : G × G => U w.1 t.1 * U w.2 t.2) := by
  constructor
  · intro w t; rw [norm_mul,h.1,h.1,one_mul]
  · intro t s
    rw [Fintype.sum_prod_type]
    calc
      _ = (∑ x, U x t.1 * conj (U x s.1)) * (∑ y, U y t.2 * conj (U y s.2)) := by
        rw [sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [map_mul]; ring
      _ = _ := by
        rw [h.2,h.2,Fintype.card_prod,Nat.cast_mul]
        by_cases h1 : t.1=s.1 <;> by_cases h2 : t.2=s.2 <;> simp [Prod.ext_iff,h1,h2]

variable {n : ℕ} [NeZero n]

noncomputable def phaseF (n : ℕ) :=
  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))

noncomputable def rowF (w t : ZMod n) := (phaseF n ^ t.val) ^ w.val

lemma phaseF_norm (n : ℕ) : ‖phaseF n‖ = 1 := by
  unfold phaseF
  rw [Complex.norm_exp]
  simp [Complex.div_re,Complex.mul_re]

lemma rowF_shift (w t : ZMod n) :
    rowF (w+1) t = rowF w t * phaseF n ^ t.val := by
  have h : IsPrimitiveRoot (phaseF n) n := audit_fourier_primitive_neg
  have per (k : ℕ) : phaseF n ^ (k%n) = phaseF n ^ k := by
    simpa only [← h.eq_orderOf] using pow_mod_orderOf (phaseF n) k
  rw [← Nat.cast_one (R:=ZMod n)]
  unfold rowF
  rw [ZMod.val_add,ZMod.val_natCast,← pow_mul,Nat.mul_comm, pow_mul,per,
    pow_add,per,pow_one,mul_pow,← pow_mul (phaseF n) w.val,Nat.mul_comm,pow_mul]

lemma rowF_flat (n : ℕ) [NeZero n] : flatF (rowF (n:=n)) := by
  have hn (w t : ZMod n) : ‖rowF w t‖ = 1 := by
    simp [rowF,norm_pow,phaseF_norm]
  refine ⟨hn,?_⟩
  intro t s
  by_cases he : t=s
  · subst s; simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
  rw [ite_eq_right he]
  let z := phaseF n ^ t.val * conj (phaseF n ^ s.val)
  have hz : z ≠ 1 := by
    intro hz
    apply he
    apply ZMod.val_injective n
    apply (audit_fourier_primitive_neg (p:=n)).pow_inj t.val_lt s.val_lt
    change phaseF n ^ t.val = phaseF n ^ s.val
    have ha := congrArg (fun a => a * phaseF n ^ s.val) hz
    dsimp [z] at ha
    rwa [mul_assoc,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,
      norm_pow,phaseF_norm,one_pow,one_pow,Complex.ofReal_one,mul_one,one_mul] at ha
  let f := fun w => rowF w t * conj (rowF w s)
  have hh : (∑ w, f w) * (z-1) = 0 := by
    rw [mul_sub,mul_one,sub_eq_zero,sum_mul]
    calc
      _ = ∑ w, f (w+1) := by
        refine sum_congr rfl fun w _ => ?_
        dsimp [f,z]
        rw [rowF_shift,rowF_shift,map_mul]; ring
      _ = ∑ w, f w := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) f
  exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hz)

noncomputable def planeF (w t : ZMod n × ZMod n) := rowF w.1 t.1 * rowF w.2 t.2

lemma planeF_flat (n : ℕ) [NeZero n] : flatF (planeF (n:=n)) :=
  flatF_tensor (rowF_flat n)

lemma planeF_dft (f : ZMod n × ZMod n → ℂ) (w : ZMod n × ZMod n) :
    dft2 n f w = ∑ t, f t * planeF w t := by
  refine sum_congr rfl fun t _ => ?_
  unfold planeF rowF phaseF
  rw [← pow_mul,← pow_mul,Nat.mul_comm t.1.val,Nat.mul_comm t.2.val,
    ← audit_exp_kernel _ n w.1 t.1, ← audit_exp_kernel _ n w.2 t.2,
    ← Complex.exp_add]
  congr 2; ring

/- The rows indexed by a fresh batch produce one step of the certificate. -/
variable {U : G → G → ℂ}
variable {T : Finset G}

noncomputable def energyF {I : Type} [Fintype I] (z : I → ℂ) :=
  ∑ i, ‖z i‖ ^ 2

noncomputable def coefF (U : G → G → ℂ) (z : T → ℂ) (w : G) :=
  ∑ i : T, z i * U w i

noncomputable def inkF (U : G → G → ℂ) (z : T → ℂ) (t w : G) :=
  coefF U z w * conj (U w t)

noncomputable def vecF (U : G → G → ℂ) (z : T → ℂ) (w : G) :
    EuclideanSpace ℂ T := WithLp.toLp 2 (fun i : T => inkF U z i w)

lemma energyF_real {I : Type} [Fintype I] (z : I → ℂ) :
    (energyF z : ℂ) = ∑ i, z i * conj (z i) := by
  simp [energyF,Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma coefF_parseval (h : flatF U) (z : T → ℂ) :
    energyF (coefF U z) = Fintype.card G * energyF z := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,energyF_real,energyF_real]
  simp only [coefF,map_sum,map_mul]
  calc
    _ = ∑ i : T, ∑ j : T, z i * conj (z j) * ∑ w, U w i * conj (U w j) := by
      simp_rw [sum_mul,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun w _ => by ring
    _ = _ := by
      simp_rw [h.2]
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hij
        rw [ite_eq_right (fun eq => hij (Subtype.ext eq.symm)),mul_zero]
      · simp

lemma coefF_bound (h : flatF U) (z : T → ℂ) (w : G) :
    ‖coefF U z w‖^2 ≤ T.card * energyF z := by
  have h' : ‖coefF U z w‖ ≤ ∑ i, ‖z i‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp [h.1]
  refine (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans ?_
  simpa [energyF] using sum_mul_sq_le_sq_mul_sq univ (fun _ : T => (1:ℝ)) (fun i => ‖z i‖)

lemma inkF_norm (h : flatF U) (z : T → ℂ) (t w : G) :
    ‖inkF U z t w‖ = ‖coefF U z w‖ := by
  simp [inkF,h.1]

lemma inkF_mean (h : flatF U) (z : T → ℂ) (t : G) :
    (∑ w, inkF U z t w) = ∑ i : T, z i * (if (i:G)=t then (Fintype.card G : ℂ) else 0) := by
  simp only [inkF,coefF,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,h.2]

lemma inkF_zero (h : flatF U) (z : T → ℂ) (t : G) (ht : t ∉ T) :
    (∑ w, inkF U z t w) = 0 := by
  rw [inkF_mean h]
  exact sum_eq_zero fun i _ => by rw [ite_eq_right (show (i:G) ≠ t from fun eq => ht (eq ▸ i.property)),mul_zero]

lemma inkF_exact (h : flatF U) (z : T → ℂ) (i : T) :
    (∑ w, inkF U z i w) = (Fintype.card G : ℂ) * z i := by
  rw [inkF_mean h,sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hji
    rw [ite_eq_right (fun he => hji (Subtype.ext he)),mul_zero]
  · simp

lemma vecF_norm (h : flatF U) (z : T → ℂ) (w : G) :
    ‖vecF U z w‖^2 = T.card * ‖coefF U z w‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ i : T, ‖inkF U z i w‖ ^ 2) = _
  simp [inkF_norm h]

lemma vecF_sum (h : flatF U) (z : T → ℂ) :
    (∑ w, ‖vecF U z w‖^2) = T.card * (Fintype.card G * energyF z) := by
  simp_rw [vecF_norm h,← mul_sum]
  exact congrArg (fun a : ℝ => T.card*a) (coefF_parseval h z)

omit [Fintype G] [DecidableEq G] in
lemma vecF_proj (z : T → ℂ) (A : Finset G) (i : T) :
    (∑ w ∈ A, vecF U z w).ofLp i = ∑ w ∈ A, inkF U z i w := by
  exact map_sum (PiLp.projₗ 2 (𝕜 := ℂ) (fun _ : T => ℂ) i) (fun w => vecF U z w) A

/- Each successful batch halves the off-support allowance and reduces the
   residual norm by a factor at least four. Its cost is measured in multiples
   of the support cardinality. -/

lemma batch_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p t b R L : ℝ} (hp : 0 < p) (hu : p ≤ 1)
    (ht : 0 < t) (hb : 1 ≤ b) (hR : 0 < R) (hL : 1 ≤ L)
    (hc : p * Fintype.card G = 2048*t*b)
    (u : G → E) (hr : ∀ x, ‖u x‖ ≤ R)
    (hv : (∑ x, ‖u x‖^2) ≤ Fintype.card G * R^2 / t) :
    probF p (fun S => p * Fintype.card G * R * L / (8*t) <
      ‖swingF p u univ S‖) ≤ Real.exp (-(2*b*L)) := by
  have hl : (0:ℝ) < 1/(32*R) := by positivity
  refine scaled_tail hp.le hu hl u (fun x => ?_) ?_
  · rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < 32*R),mul_one]
    linarith [hr x]
  · calc
      _ ≤ 1 + 2*p*(1/(32*R))^2 * (Fintype.card G * R^2 / t) -
          1/(32*R)*(p * Fintype.card G * R * L/(8*t)) := by
        gcongr
      _ = 1 + 4*b - 8*b*L := by
        have hd : p = 2048*t*b / Fintype.card G :=
          (eq_div_iff (by
            intro hx
            rw [hx,mul_zero] at hc
            have : 0 < 2048*t*b := by positivity
            linarith)).mpr hc
        have hG : (0:ℝ) < Fintype.card G := by
          by_contra! hG
          have h0 : 0 < 2048*t*b := by positivity
          nlinarith
        rw [hd]
        field_simp
        ring
      _ ≤ _ := by nlinarith

def fitsF (z : T → ℂ) (r : ℝ) : Prop := energyF z ≤ T.card / r^4

omit [Fintype G] [DecidableEq G] in
lemma cardF_pos (hT : T.Nonempty) : (0:ℝ) < T.card := by
  exact_mod_cast card_pos.mpr hT

lemma fits_inkF (h : flatF U) {z : T → ℂ} {r : ℝ} (hr : 0 < r) (hz : fitsF z r)
    (w : G) : ‖coefF U z w‖ ≤ T.card / r^2 := by
  have hh := (coefF_bound h z w).trans (mul_le_mul_of_nonneg_left hz
    (Nat.cast_nonneg _))
  have he : (T.card:ℝ) * (T.card / r^4) = ((T.card:ℝ) / r^2)^2 := by
    rw [div_pow,← pow_mul,show 2*2=4 by rfl]
    ring
  rw [he] at hh
  exact le_of_sq_le_sq hh (by positivity)

lemma off_batch (h : flatF U) (hT : T.Nonempty)
    {p b r : ℝ} (hp : 0 < p) (hu : p ≤ 1) (hb : 1 ≤ b) (hr : 1 ≤ r)
    (hc : p * Fintype.card G = 2048*T.card*b)
    {z : T → ℂ} (hz : fitsF z r) (x : G) :
    probF p (fun S => p * Fintype.card G / (8*r) <
      ‖swingF p (inkF U z x) univ S‖) ≤ Real.exp (-(2*b*r)) := by
  have htt := cardF_pos hT
  have hr0 : 0 < r := by linarith
  have he : p * Fintype.card G / (8*r) =
      p * Fintype.card G * (T.card/r^2) * r / (8*T.card) := by field_simp
  rw [he]
  refine batch_bound hp hu htt hb (by positivity) hr hc _ (fun w => ?_) ?_
  · rw [inkF_norm h]; exact fits_inkF h hr0 hz w
  · simp_rw [inkF_norm h]
    change energyF (coefF U z) ≤ _
    rw [coefF_parseval h]
    refine (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans ?_
    apply le_of_eq; field_simp

lemma on_batch (h : flatF U) (hT : T.Nonempty)
    {p b r : ℝ} (hp : 0 < p) (hu : p ≤ 1) (hb : 1 ≤ b) (hr : 1 ≤ r)
    (hc : p * Fintype.card G = 2048*T.card*b)
    {z : T → ℂ} (hz : fitsF z r) :
    probF p (fun S => p * Fintype.card G * Real.sqrt T.card / (8*r^2) <
      ‖swingF p (vecF U z) univ S‖) ≤ Real.exp (-(2*b)) := by
  have htt := cardF_pos hT
  have hr0 : 0 < r := by linarith
  have he : p * Fintype.card G * Real.sqrt T.card / (8*r^2) =
      p * Fintype.card G * (Real.sqrt T.card * (T.card/r^2)) * 1 / (8*T.card) := by
    field_simp
  have hn := Real.sq_sqrt htt.le
  rw [he,← mul_one (2*b)]
  refine batch_bound hp hu htt hb (by positivity) le_rfl hc _ (fun w => ?_) ?_
  · apply le_of_sq_le_sq _ (by positivity)
    rw [vecF_norm h,mul_pow,hn]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (fits_inkF h hr0 hz _) 2)
      htt.le
  · rw [vecF_sum h,mul_pow,hn]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _))
      htt.le).trans ?_
    apply le_of_eq; field_simp

/- A certificate can be expressed just by an inequality for vectors that
   vanish in frequency on the sampled rows. This avoids matrix inverses. -/

noncomputable def massF (A : Finset G) (v : G → ℂ) := ∑ i ∈ A, ‖v i‖

omit [Fintype G] [DecidableEq G] in
lemma massF_nonneg (A : Finset G) (v : G → ℂ) : 0 ≤ massF A v :=
  sum_nonneg fun _ _ => norm_nonneg _

noncomputable def coupleF (z : T → ℂ) (v : G → ℂ) := ∑ i : T, v i * conj (z i)

def vanishF (U : G → G → ℂ) (S : Finset G) (v : G → ℂ) : Prop :=
  ∀ w ∈ S, (∑ x, v x * U w x) = 0

def tubeF (U : G → G → ℂ) (z : T → ℂ) (r : ℝ) (S : Finset G) : Prop :=
  ∀ v, vanishF U S v → ‖coupleF z v‖ ≤
    massF Tᶜ v / (4*r) + massF T v / (8*Fintype.card G)

lemma tubeF_mono {z : T → ℂ} {r : ℝ} {R S : Finset G}
    (h : tubeF U z r R) (hsub : R ⊆ S) : tubeF U z r S :=
  fun v hv => h v (fun _ hw => hv _ (hsub hw))

omit [Fintype G] [DecidableEq G] in
lemma massF_sub (T : Finset G) (v : G → ℂ) : (∑ i : T, ‖v i‖) = massF T v := by
  exact sum_attach T (fun i => ‖v i‖)

lemma tubeF_small (hT : T.Nonempty) {r : ℝ} {z : T → ℂ} (hz : fitsF z r)
    (hr : 4 * Fintype.card G ≤ r) (S : Finset G) : tubeF U z r S := by
  have ht : (T.card:ℝ) ≤ Fintype.card G := by exact_mod_cast T.card_le_univ
  have ht0 := cardF_pos hT
  have hG : (1:ℝ) ≤ Fintype.card G := by
    exact_mod_cast (card_pos.mpr hT).trans_le T.card_le_univ
  have hG0 : (0:ℝ) < Fintype.card G := by linarith
  have hr0 : 0 < r := by linarith
  have hz' (i : T) : ‖z i‖ ≤ 1/(8*Fintype.card G) := by
    apply le_of_sq_le_sq _ (by positivity)
    have hi : ‖z i‖^2 ≤ energyF z :=
      single_le_sum (f:=fun j => ‖z j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    calc
      _ ≤ T.card / r^4 := hi.trans hz
      _ ≤ (Fintype.card G:ℝ) / (4*(Fintype.card G:ℝ))^4 := by gcongr
      _ ≤ _ := by
        field_simp
        nlinarith
  intro v _
  apply le_add_of_nonneg_of_le (div_nonneg (massF_nonneg _ _) (by positivity))
  refine (norm_sum_le _ _).trans ?_
  rw [← massF_sub,← mul_one (∑ i : T, ‖v i‖),mul_div_assoc,sum_mul]
  exact sum_le_sum fun i _ => by
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hz' _) (norm_nonneg _)

noncomputable def liftF (U : G → G → ℂ) (z : T → ℂ) (S : Finset G) (m : ℝ)
    (x : G) : ℂ := (∑ w ∈ S, inkF U z x w) / (m:ℂ)

noncomputable def restF (U : G → G → ℂ) (z : T → ℂ) (S : Finset G) (m : ℝ) :=
  fun i : T => z i - liftF U z S m i

omit [DecidableEq G] in
lemma liftF_vanish (z : T → ℂ) (S : Finset G) (m : ℝ) {v : G → ℂ}
    (hv : vanishF U S v) : ∑ x, v x * conj (liftF U z S m x) = 0 := by
  simp only [liftF,inkF,map_div₀,map_sum,map_mul,starRingEnd_apply,star_star,
    ← mul_div_assoc,← sum_div,mul_sum]
  apply div_eq_zero_iff.mpr
  left
  rw [sum_comm]
  refine sum_eq_zero fun w hw => ?_
  calc
    _ = star (coefF U z w) * ∑ x, v x * U w x := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    _ = 0 := by rw [hv w hw,mul_zero]

lemma restF_fits (h : flatF U) {z : T → ℂ} {r p : ℝ} (S : Finset G)
    (hr : 0 < r) (hm : 0 < p * Fintype.card G)
    (hok : ‖swingF p (vecF U z) univ S‖ ≤ p * Fintype.card G * Real.sqrt T.card / (8*r^2)) :
    fitsF (restF U z S (p*Fintype.card G)) (2*r) := by
  let m := p*(Fintype.card G:ℝ)
  let V := swingF p (vecF U z) univ S
  have hi (i : T) : V.ofLp i = - (m:ℂ) * restF U z S m i := by
    change (∑ w ∈ S,vecF U z w).ofLp i - p • (∑ w,vecF U z w).ofLp i = _
    rw [vecF_proj,vecF_proj,inkF_exact h,Complex.real_smul,restF,liftF]
    have hm' : (m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    have he : (m:ℂ) = (p:ℂ)*Fintype.card G := by simp [m]
    rw [← mul_assoc,← he]
    field_simp
    ring
  have he : ‖V‖^2 = m^2 * energyF (restF U z S m) := by
    rw [EuclideanSpace.norm_sq_eq,energyF,mul_sum]
    exact sum_congr rfl fun i _ => by
      rw [hi,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm,mul_pow]
  have hs := pow_le_pow_left₀ (norm_nonneg V) hok 2
  rw [he,div_pow,mul_pow _ (Real.sqrt T.card),Real.sq_sqrt (Nat.cast_nonneg _)] at hs
  apply le_of_mul_le_mul_left _ (show 0 < m^2 by exact pow_pos hm _)
  refine hs.trans ?_
  change m^2 * T.card / (8*r^2)^2 ≤ m^2 * (T.card / (2*r)^4)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by gcongr; nlinarith [show 0 ≤ r^4 by positivity])
    (sq_nonneg m)

lemma liftF_off {z : T → ℂ} {r p : ℝ} (h : flatF U) (S : Finset G)
    (hm : 0 < p * Fintype.card G)
    (hok : ∀ x, ‖swingF p (inkF U z x) univ S‖ ≤ p * Fintype.card G / (8*r)) :
    ∀ x ∉ T, ‖liftF U z S (p * Fintype.card G) x‖ ≤ 1/(8*r) := by
  intro x hx
  have hs := hok x
  rw [swingF,inkF_zero h _ _ hx,smul_zero,sub_zero] at hs
  rw [liftF,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm,div_le_iff₀ hm]
  convert hs using 1
  ring

lemma tubeF_step {z : T → ℂ} {r m : ℝ} {S R : Finset G}
    (ho : ∀ x ∉ T, ‖liftF U z S m x‖ ≤ 1/(8*r))
    (h : tubeF U (restF U z S m) (2*r) R) :
    tubeF U z r (S∪R) := by
  intro v hv
  let f := fun x => v x * conj (liftF U z S m x)
  have hs : (∑ x ∈ T, f x) + (∑ x ∈ Tᶜ, f x) = 0 :=
    (sum_add_sum_compl T f).trans (liftF_vanish z S m (fun w hw => hv _ (mem_union_left _ hw)))
  have he : coupleF z v = coupleF (restF U z S m) v - ∑ x ∈ Tᶜ, f x := by
    simp only [coupleF,restF,map_sub,mul_sub,sum_sub_distrib]
    have hh : (∑ i : T, f i) = ∑ i ∈ T, f i := sum_attach T f
    change _ = _ - (∑ i : T, f i) - _
    rw [hh]; linear_combination hs
  have hrow : ‖∑ x ∈ Tᶜ, f x‖ ≤ massF Tᶜ v / (8*r) := by
    refine (norm_sum_le _ _).trans ?_
    rw [massF,sum_div]
    refine sum_le_sum fun x hx => ?_
    unfold f
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_left (ho x (mem_compl.mp hx)) (norm_nonneg _)).trans_eq
      (by ring)
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add
    (h v (fun w hw => hv _ (mem_union_right _ hw))) hrow).trans_eq ?_)
  ring

/- Allocate an integer number of units.  Each unit costs 2048 |T|
   expected rows.  A failed contraction can be retried, while the much
   smaller probability of a large exterior coordinate is charged directly. -/

noncomputable def remF (a r : ℝ) (l k : ℕ) :=
  Real.exp (2*l + 4*a/r - k)

lemma remF_pos (a r : ℝ) (l k : ℕ) : 0 < remF a r l k := Real.exp_pos _

lemma remF_small {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {k : ℕ} (l : ℕ)
    (hk : k < ⌈a/r⌉₊) : 1 ≤ remF a r (l+1) k := by
  have h0 : 0 < a/r := by positivity
  have hh : (k:ℝ) < a/r := Nat.lt_ceil.mp hk
  rw [remF,Real.one_le_exp_iff]
  push_cast
  rw [mul_div_assoc]
  linarith [Nat.cast_nonneg (α:=ℝ) l]

lemma remF_rec {a r : ℝ} {b k : ℕ} (l : ℕ) (hb : 1 ≤ b)
    (hb' : (b:ℝ) ≤ a/r + 1) (hk : b ≤ k) :
    remF a r (l+1) (k-b) * Real.exp (-(2*b)) +
    remF a (2*r) l (k-b) ≤ remF a r (l+1) k := by
  have hb0 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hhalf : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have he (x y : ℝ) (h : x+1 ≤ y) : Real.exp x ≤ Real.exp y / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul_of_nonneg_left hhalf (Real.exp_pos x).le).trans
      (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr h)
  unfold remF
  rw [← Real.exp_add,Nat.cast_sub hk]
  push_cast
  have hf : 4*a/(2*r) = 2*(a/r) := by ring
  rw [hf,mul_div_assoc]
  let y := 2*((l:ℝ)+1) + 4*(a/r) - k
  exact (add_le_add (he _ y (by unfold y;linarith)) (he _ y (by unfold y;linarith))).trans_eq
    (by unfold y; ring)

lemma budgetF_split {q t n : ℝ} {b k : ℕ}
    (ht : 0 < t) (hn : 0 < n) (hq : q < 1)
    (hc : 2048*t*k ≤ q*n) (hb : 1 ≤ b) (hk : b ≤ k) :
    ∃ p u : ℝ, 0 < p ∧ p ≤ 1 ∧ 0 ≤ u ∧ u < 1 ∧
      p*n = 2048*t*b ∧ 2048*t*((k-b:ℕ):ℝ) ≤ u*n ∧ q = p+(1-p)*u := by
  let p := 2048*t*b/n
  have hp : 0 < p := by unfold p; positivity
  have hpq : p ≤ q := (div_le_iff₀ hn).mpr
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by positivity : 0 ≤ 2048*t)).trans hc)
  have hd : 0 < 1-p := by linarith
  have he : p*n = 2048*t*b := div_mul_cancel₀ _ hn.ne'
  let u := (q-p)/(1-p)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hpq) hd.le
  have hu1 : u < 1 := (div_lt_one hd).mpr (by linarith)
  have hqu : q = p+(1-p)*u := by
    unfold u
    rw [mul_div_cancel₀ _ hd.ne']; ring
  refine ⟨p,u,hp,(hpq.trans hq.le),hu,hu1,he,?_,hqu⟩
  have hm : q-p ≤ u := by nlinarith
  rw [Nat.cast_sub hk]
  nlinarith [mul_le_mul_of_nonneg_right hm hn.le]

lemma expF_cover {X a : ℝ} (hx : 2 ≤ X)
    (ha : 3 * Real.log X ≤ a) : 4*X ≤ 2^(⌈2*a⌉₊) := by
  have hxp : 0 < X := by linarith
  have h1 : 1 ≤ 2*Real.log 2 := by
    apply Real.exp_le_exp.mp
    rw [two_mul,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
    linarith [Real.exp_one_lt_d9]
  calc
    _ ≤ X^3 := by nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ X^2 by nlinarith) hxp.le]
    _ = Real.exp (3*Real.log X) := by
      rw [show (3:ℝ)=(↑(3:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hxp]
    _ ≤ Real.exp ((⌈2*a⌉₊:ℝ) * Real.log 2) := by
      apply Real.exp_le_exp.mpr
      refine ha.trans ?_
      have hm := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) ⌈2*a⌉₊)
      linarith [Nat.le_ceil (2*a)]
    _ = _ := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]

lemma budgetF_end {X a : ℝ} (hx : 2 ≤ X) (ha : 1 ≤ a) :
    remF a 1 ⌈2*a⌉₊ ⌈12*a⌉₊ + (⌈12*a⌉₊:ℝ) * (X*Real.exp (-(2*a))) ≤
      14 * X * Real.exp (-a) := by
  have h1 : 0 < a := by linarith
  have hL := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*a)
  have hk := Nat.le_ceil (12*a)
  have hk' : (⌈12*a⌉₊:ℝ) ≤ 13*a := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 12*a)]
  have he : remF a 1 ⌈2*a⌉₊ ⌈12*a⌉₊ ≤ Real.exp (-a) := by
    rw [remF,div_one,Real.exp_le_exp]
    linarith
  have h2 : (⌈12*a⌉₊:ℝ) * (X*Real.exp (-(2*a))) ≤ 13*Real.exp a * (X*Real.exp (-(2*a))) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp a]) (by positivity)
  rw [show 13*Real.exp a * (X*Real.exp (-(2*a))) =
      13*X*(Real.exp a * Real.exp (-(2*a))) by ring,← Real.exp_add,
    show a + -(2*a) = -a by ring] at h2
  nlinarith [Real.exp_pos (-a)]

lemma budgetF_prob {M X : ℝ} (hx : 2 ≤ X) :
    (1+X) * (14*X * Real.exp (-((M+10)*Real.log X))) ≤ X^(-M) := by
  have h0 : 0 < X := by linarith
  have h8 : (2:ℝ)^8 ≤ X^8 := pow_le_pow_left₀ (by norm_num) hx _
  have h10 : (1+X)*(14*X) ≤ X^10 := by
    rw [show X^10 = X^8 * X^2 by ring]
    nlinarith [mul_le_mul_of_nonneg_right h8 (sq_nonneg X)]
  rw [Real.rpow_def_of_pos h0,← mul_assoc,← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub,
    show Real.log X * -M - -((M+10)*Real.log X) = (↑(10:ℕ):ℝ)*Real.log X by push_cast;ring,
    Real.exp_nat_mul,Real.exp_log h0]
  exact h10

/-- Golfing with a deterministic budget and retries. The union of the new
batch with an independent remainder has exactly the required Bernoulli law.
There is no conditioning on its cardinality. -/
lemma tubeF_probability (h : flatF U) (hT : T.Nonempty)
    {a : ℝ} (ha : 1 ≤ a) (k l : ℕ) {r q : ℝ} (hr : 1 ≤ r) (hq : 0 ≤ q) (hu : q < 1)
    (hc : 2048*T.card*k ≤ q*Fintype.card G)
    (hl : 4*Fintype.card G ≤ (2:ℝ)^l * r)
    {z : T → ℂ} (hz : fitsF z r) :
    probF q (fun S => ¬ tubeF U z r S) ≤
      remF a r l k + k*(Fintype.card G * Real.exp (-(2*a))) := by
  have ha0 : 0 < a := by linarith
  have ht := cardF_pos hT
  have hG : (0:ℝ) < Fintype.card G := ht.trans_le (by exact_mod_cast T.card_le_univ)
  induction k using Nat.strong_induction_on generalizing q l r z with
  | ind k ih =>
    have hr0 : 0 < r := by linarith
    cases l with
    | zero =>
      rw [pow_zero,one_mul] at hl
      have he : (fun S => ¬ tubeF U z r S) = (fun _ => False) :=
        funext fun S => propext (iff_false_intro (not_not.mpr (tubeF_small hT hz hl S)))
      rw [he]
      simp [probF,roll,flagF]
      exact add_nonneg (remF_pos _ _ _ _).le (by positivity)
    | succ l =>
      let b := ⌈a/r⌉₊
      have hb : 1 ≤ b := Nat.ceil_pos.mpr (by positivity)
      have hb' : (b:ℝ) ≤ a/r+1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hba : a ≤ b*r := (div_le_iff₀ hr0).mp (Nat.le_ceil _)
      by_cases hk : b ≤ k
      · obtain ⟨p,u,hp,hp',hu0,hu1,hpN,huN,hqu⟩ :=
          budgetF_split ht hG hu hc hb hk
        have hm : 0 < p * Fintype.card G := mul_pos hp hG
        let B := fun S => p * Fintype.card G * Real.sqrt T.card / (8*r^2) <
          ‖swingF p (vecF U z) univ S‖
        let D := fun S => ∃ x ∈ (univ : Finset G), p * Fintype.card G / (8*r) <
          ‖swingF p (inkF U z x) univ S‖
        let c := Fintype.card G * Real.exp (-(2*a))
        have hc0 : 0 ≤ c := by unfold c; positivity
        have hB : probF p B ≤ Real.exp (-(2*b)) :=
          on_batch h hT hp hp' (by exact_mod_cast hb) hr hpN hz
        have hD : probF p D ≤ c := by
          unfold c
          rw [← card_univ]
          refine probF_union_bound hp.le hp' univ
            (fun x S => p * Fintype.card G / (8*r) < ‖swingF p (inkF U z x) univ S‖)
            (fun x _ => ?_)
          exact (off_batch h hT hp hp' (by exact_mod_cast hb) hr hpN hz x).trans
            (Real.exp_le_exp.mpr (by linarith))
        have hnext : 4*Fintype.card G ≤ (2:ℝ)^l * (2*r) := by
          rwa [pow_succ,mul_assoc] at hl
        have hst : k-b < k := by omega
        have hpr := remF_pos a r (l+1) (k-b)
        have hnx := remF_pos a (2*r) l (k-b)
        rw [hqu]
        refine le_trans (probF_join_bound hp.le hp' _ B D (remF a r (l+1) (k-b))
          (remF a (2*r) l (k-b) + (↑(k-b:ℕ):ℝ)*c) hpr.le (by positivity)
          ?_ ?_ hu0 hu1.le) ?_
        · intro S
          refine (probF_mono hu0 hu1.le (E:=_) (F:=fun R => ¬ tubeF U z r R)
            (fun R bad ok => bad (tubeF_mono ok subset_union_right))).trans ?_
          exact (ih (k-b) hst (l+1) hr hu0 hu1 huN hl hz).trans
            (add_le_add le_rfl (le_add_of_nonneg_left hnx.le))
        · intro S hS hD'
          have hoff := liftF_off h S hm (z:=z) (r:=r)
            (fun x => le_of_not_gt fun hx => hD' ⟨x,mem_univ _,hx⟩)
          have hz' := restF_fits h S hr0 hm (z:=z) (le_of_not_gt hS)
          refine (probF_mono hu0 hu1.le (F:=fun R =>
            ¬ tubeF U (restF U z S (p*Fintype.card G)) (2*r) R)
            (fun R bad ok => bad (tubeF_step hoff ok))).trans ?_
          exact ih (k-b) hst l (by linarith : 1 ≤ 2*r) hu0 hu1 huN hnext hz'
        · have hm' := mul_le_mul_of_nonneg_left hB hpr.le
          have hr' := remF_rec l hb hb' hk
          have hk' : (1:ℝ) + (↑(k-b:ℕ):ℝ) ≤ k := by exact_mod_cast (show 1+(k-b) ≤ k by omega)
          change _ ≤ remF a r (l+1) k + k*c
          linarith [mul_le_mul_of_nonneg_right hk' hc0]
      · exact (probF_le_one hq hu.le _).trans
          ((remF_small ha0 hr0 l (lt_of_not_ge hk)).trans (le_add_of_nonneg_right (by positivity)))

lemma tubeF_confidence (h : flatF U) (hT : T.Nonempty)
    {a q : ℝ} (ha : 1 ≤ a) (hN : (2:ℝ) ≤ Fintype.card G)
    (hA : 3*Real.log (Fintype.card G) ≤ a) (hq : 0 ≤ q) (hu : q < 1)
    (hc : 32768*T.card*a ≤ q*Fintype.card G)
    {z : T → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    probF q (fun S => ¬ tubeF U z 1 S) ≤ 14*Fintype.card G*Real.exp (-a) := by
  have hf : fitsF z 1 := by
    simp only [fitsF,energyF,one_pow,div_one]
    calc
      _ ≤ ∑ _ : T, (1:ℝ) := sum_le_sum fun i _ => pow_le_one₀ (norm_nonneg _) (hz _)
      _ = _ := by simp
  have hb : 2048*T.card*(⌈12*a⌉₊:ℝ) ≤ q*Fintype.card G := by
    refine le_trans ?_ hc
    have hk : (⌈12*a⌉₊:ℝ) ≤ 16*a := by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 12*a)]
    nlinarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) T.card)]
  exact (tubeF_probability h hT ha ⌈12*a⌉₊ ⌈2*a⌉₊ le_rfl hq hu hb
    (by rw [mul_one]; exact expF_cover hN hA) hf).trans (budgetF_end hN ha)

variable {S : Finset G}

noncomputable def signF (f : G → ℂ) (i : T) : ℂ := f i / (‖f i‖:ℂ)

noncomputable def axisF (i j : T) : ℂ := if j=i then 1 else 0

omit [Fintype G] [DecidableEq G] in
lemma signF_le (f : G → ℂ) (i : T) : ‖signF f i‖ ≤ 1 := by
  by_cases he : f i = 0
  · simp [signF,he]
  rw [signF,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr he)]

omit [Fintype G] [DecidableEq G] in
lemma coupleF_sign (T : Finset G) (f : G → ℂ) :
    coupleF (signF (T:=T) f) f = (massF T f:ℂ) := by
  rw [coupleF,← massF_sub,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases he : f i = 0
  · simp [he]
  rw [signF,map_div₀,Complex.conj_ofReal,← mul_div_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_pow,sq,mul_div_cancel_right₀]
  exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr he)

lemma axisF_bound (v : G → ℂ) (hv : vanishF U S v)
    (h : ∀ i : T, tubeF U (axisF i) 1 S)
    (hG : (0:ℝ) < Fintype.card G) :
    massF T v / (8*Fintype.card G) ≤ massF Tᶜ v / 4 := by
  have h0 := massF_nonneg T v
  have h1 := massF_nonneg Tᶜ v
  let c := massF Tᶜ v / 4 + massF T v / (8*Fintype.card G)
  have hc : 0 ≤ c := by unfold c; positivity
  have hs (i : T) : ‖v i‖ ≤ c := by
    have hi := h i v hv
    have he : coupleF (axisF i) v = v i := by simp [coupleF,axisF]
    rw [he,mul_one] at hi
    exact hi
  have he : massF T v ≤ Fintype.card G * c := by
    rw [← massF_sub]
    calc
      _ ≤ ∑ _ : T, c := sum_le_sum fun i _ => hs i
      _ = T.card * c := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast T.card_le_univ) hc
  have hh : massF T v / (8*Fintype.card G) ≤ c/8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  unfold c at hh
  linarith

omit [DecidableEq G] in
lemma massF_vanish (v : G → ℂ) (h : (∑ i, ‖v i‖) ≤ 0) : v = 0 := by
  funext i
  exact norm_le_zero_iff.mp ((single_le_sum (f:=fun j => ‖v j‖)
    (fun _ _ => norm_nonneg _) (mem_univ i)).trans h)

lemma recoverF_eq {f g : G → ℂ} (hs : ∀ i ∉ T, f i = 0)
    (hG : (0:ℝ) < Fintype.card G)
    (hc : tubeF U (signF (T:=T) f) 1 S)
    (he : ∀ i : T, tubeF U (axisF i) 1 S)
    (hv : vanishF U S (f-g)) (hle : (∑ i, ‖g i‖) ≤ ∑ i, ‖f i‖) : g=f := by
  let v := f-g
  have h1 : massF Tᶜ v = massF Tᶜ g := by
    exact sum_congr rfl fun i hi => by simp [v,hs i (mem_compl.mp hi)]
  have h2 : massF Tᶜ f = 0 :=
    sum_eq_zero fun i hi => by simp [hs i (mem_compl.mp hi)]
  have h3 : massF T g + massF Tᶜ g ≤ massF T f + massF Tᶜ f := by
    unfold massF
    rw [sum_add_sum_compl,sum_add_sum_compl]
    exact hle
  have hv' := axisF_bound v hv he hG
  have hb : ‖coupleF (signF (T:=T) f) v‖ ≤ massF Tᶜ v / 2 := by
    have hj := hc v hv
    rw [mul_one] at hj
    linarith
  have hg : ‖coupleF (signF (T:=T) f) g‖ ≤ massF T g := by
    rw [← massF_sub]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) (signF_le f i)
  have hsum : coupleF (signF (T:=T) f) v + coupleF (signF (T:=T) f) g =
      (massF T f : ℂ) := by
    rw [← coupleF_sign]
    simp [coupleF,v,sub_mul,sum_sub_distrib]
  have htriangle := norm_add_le (coupleF (signF (T:=T) f) v) (coupleF (signF (T:=T) f) g)
  rw [hsum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (massF_nonneg _ _)] at htriangle
  have hout : massF Tᶜ v ≤ 0 := by linarith
  have hin : massF T v ≤ 0 := by
    have hi : massF T v / (8*Fintype.card G) ≤ 0 := by linarith
    simpa using (div_le_iff₀ (by positivity : (0:ℝ) < 8*Fintype.card G)).mp hi
  have zero : v=0 := massF_vanish _ (by
    rw [← sum_add_sum_compl T]
    exact add_nonpos hin hout)
  exact (sub_eq_zero.mp zero).symm

lemma tubeF_all_probability (h : flatF U) (hT : T.Nonempty) (f : G → ℂ)
    {a q : ℝ} (ha : 1 ≤ a) (hN : (2:ℝ) ≤ Fintype.card G)
    (hA : 3*Real.log (Fintype.card G) ≤ a) (hq : 0 ≤ q) (hu : q < 1)
    (hc : 32768*T.card*a ≤ q*Fintype.card G) :
    probF q (fun S => ¬ (tubeF U (signF (T:=T) f) 1 S ∧
      ∀ i : T, tubeF U (axisF i) 1 S)) ≤
      (1+Fintype.card G) * (14*Fintype.card G * Real.exp (-a)) := by
  let B := 14*Fintype.card G * Real.exp (-a)
  let E := fun S => ¬ tubeF U (signF (T:=T) f) 1 S
  let F := fun (i : T) S => ¬ tubeF U (axisF i) 1 S
  have hE : probF q E ≤ B := tubeF_confidence h hT ha hN hA hq hu hc (signF_le _)
  have hF : probF q (fun S => ∃ i ∈ (univ : Finset T), F i S) ≤ Fintype.card G * B := by
    refine (probF_union_bound hq hu.le univ F (b:=B) (fun i _ => ?_)).trans ?_
    · exact tubeF_confidence h hT ha hN hA hq hu hc (fun j => by
        by_cases hji : j=i <;> simp [axisF,hji])
    · rw [card_univ,Fintype.card_coe]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast T.card_le_univ) (by unfold B;positivity)
  rw [add_mul,one_mul]
  refine le_trans (probF_mono hq hu.le ?_) ((probF_union hq hu.le _ _).trans (add_le_add hE hF))
  intro S hS
  by_cases he : E S
  · exact Or.inl he
  · right
    have hb : ¬ ∀ i : T, tubeF U (axisF i) 1 S := fun hh => hS ⟨not_not.mp he,hh⟩
    obtain ⟨i,hi⟩ := not_forall.mp hb
    exact ⟨i,mem_univ _,hi⟩

lemma planeF_recover {n : ℕ} [NeZero n] {f : ZMod n × ZMod n → ℂ}
    {S : Finset (ZMod n × ZMod n)}
    (hG : (0:ℝ) < Fintype.card (ZMod n × ZMod n))
    (hc : tubeF planeF (signF (T:=supp2 f) f) 1 S)
    (he : ∀ i : supp2 f, tubeF planeF (axisF i) 1 S) :
    isUniqueL1Minimizer2 n S f := by
  intro g hg
  have hz : vanishF planeF S (f-g) := by
    intro w hw
    have heq := hg w hw
    rw [planeF_dft,planeF_dft] at heq
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,heq,sub_self]
  have hs : ∀ i ∉ supp2 f, f i = 0 := by
    intro i hi
    simpa [supp2] using hi
  have himp := recoverF_eq hs hG hc he hz
  constructor
  · by_contra! hlt
    exact hlt.ne (by rw [himp hlt.le])
  · exact fun hh => himp hh.le

lemma planeF_empty {n : ℕ} [NeZero n] {f : ZMod n × ZMod n → ℂ}
    (ht : ¬ (supp2 f).Nonempty) (S : Finset (ZMod n × ZMod n)) :
    isUniqueL1Minimizer2 n S f := by
  have hf : f = 0 := by
    funext i
    by_contra hi
    exact ht ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  subst f
  intro g _
  simp only [Pi.zero_apply,norm_zero,sum_const_zero]
  exact ⟨sum_nonneg fun _ _ => norm_nonneg _,fun he => massF_vanish g he.le⟩

/-- Theorem 1.5 for the genuine two-dimensional transform.
    One permitted sparsity constant is 1/(32768 (M+10)), with C=1. -/
theorem prove_claim_17 : Audit.A3370.claim_17 := by
  -- [REPAIR] For N = n² the inverse log in L526, invoked at L650, needs n ≥ 2. The frozen statement is unchanged.
  -- [REPAIR] M > 0 is the decaying error regime in L651. For M ≤ 0 the lower bound with C = 1 is nonpositive, hence trivial.
  -- [REPAIR] C = 1 and α = 1/(32768(M+10)) work for all n ≥ 2, strengthening the asymptotic bound. They depend at most on M.
  -- [REPAIR] L650 refers to L526. This α has order 1/(M+1) for M > 0 since M+1 ≤ M+10 ≤ 10(M+1). The one-dimensional numerical estimate at L537-538 is outside the claim.
  intro M hM
  refine ⟨1/(32768*(M+10)),by positivity,1,by norm_num,?_⟩
  intro n inst hn q hq hu f hc
  let G := ZMod n × ZMod n
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hcard : (Fintype.card G:ℝ) = (n:ℝ)^2 := by
    simp [G,Fintype.card_prod,ZMod.card,sq]
  have hN : (2:ℝ) ≤ Fintype.card G := by rw [hcard]; nlinarith
  have hx : 1 < (Fintype.card G:ℝ) := by linarith
  have hp := Real.log_pos hx
  rw [← probF_eq,one_mul,← hcard]
  by_cases hT : (supp2 f).Nonempty
  · let a := (M+10)*Real.log (Fintype.card G)
    have hA : 3*Real.log (Fintype.card G) ≤ a := by
      unfold a; nlinarith
    have ha : 1 ≤ a := by
      have he := Real.log_le_log (by norm_num : (0:ℝ) < 2) hN
      have hl : 1 ≤ 3 * Real.log 2 := by
        apply Real.exp_le_exp.mp
        rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num, Real.exp_nat_mul,
          Real.exp_log (by norm_num : (0:ℝ)<2)]
        linarith [Real.exp_one_lt_d9]
      linarith
    rw [← hcard] at hc
    have hcost : 32768*(supp2 f).card*a ≤ q*Fintype.card G := by
      unfold a
      field_simp at hc
      nlinarith
    have he := (tubeF_all_probability (planeF_flat n) hT f ha hN hA hq.le hu hcost).trans
      (budgetF_prob (M:=M) hN)
    have hs := probF_compl q (fun S =>
      tubeF planeF (signF (T:=supp2 f) f) 1 S ∧
      ∀ i : supp2 f, tubeF planeF (axisF i) 1 S)
    refine le_trans ?_ (probF_mono hq.le hu.le
      (E:=fun S => tubeF planeF (signF (T:=supp2 f) f) 1 S ∧
        ∀ i : supp2 f, tubeF planeF (axisF i) 1 S)
      (fun S h => planeF_recover (by change 0 < (Fintype.card G:ℝ);linarith) h.1 h.2))
    linarith
  · have he : (fun S => isUniqueL1Minimizer2 n S f) = (fun _ => True) :=
      funext fun S => propext (iff_true_intro (planeF_empty hT S))
    rw [he]
    simp only [probF,flagF,ite_true,roll_const]
    exact sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end Sub.S11329
