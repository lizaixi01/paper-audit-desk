import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7651

open scoped BigOperators Matrix

structure TabularMDP (S A : Type) [Fintype S] [Fintype A] where
  reward : S → A → ℝ
  trans : S → A → S → ℝ
  trans_nonneg : ∀ s a s', 0 ≤ trans s a s'
  trans_sum : ∀ s a, ∑ s', trans s a s' = 1

def IsPolicy {A : Type} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def PolicyExp {A : Type} [Fintype A] (p : A → ℝ) (f : A → ℝ) : ℝ :=
  ∑ a, p a * f a

def BellmanOp {S A : Type} [Fintype S] [Fintype A]
    (M : TabularMDP S A) (π : S → A → ℝ) (γ : ℝ) (q : S → A → ℝ) : S → A → ℝ :=
  fun s a => M.reward s a + γ * ∑ s', M.trans s a s' * PolicyExp (π s') (q s')

def StateTransition {S A : Type} [Fintype S] [Fintype A]
    (M : TabularMDP S A) (π : S → A → ℝ) : Matrix S S ℝ :=
  fun s s' => ∑ a, π s a * M.trans s a s'

def SATransition {S A : Type} [Fintype S] [Fintype A]
    (M : TabularMDP S A) (π : S → A → ℝ) : Matrix (S × A) (S × A) ℝ :=
  fun p p' => M.trans p.1 p.2 p'.1 * π p'.1 p'.2

noncomputable def CQLDiv {A : Type} [Fintype A] (p β : A → ℝ) : ℝ :=
  ∑ a, p a * (p a / β a - 1)

private theorem m_matrix_nonneg_of_mulVec_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j, P i j = 1)
    (z : ι → ℝ) (hz : ∀ i, 0 ≤ ((1 - γ • P).mulVec z) i) : ∀ i, 0 ≤ z i := by
  by_contra h
  push_neg at h
  obtain ⟨i0, hi0⟩ := h
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i0, Finset.mem_univ i0⟩
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ z hne
  have hm_neg : z m < 0 := lt_of_le_of_lt (hm i0 (Finset.mem_univ i0)) hi0
  have hsum : z m ≤ ∑ j, P m j * z j := by
    calc z m = ∑ j, P m j * z m := by rw [← Finset.sum_mul, hP1 m, one_mul]
      _ ≤ ∑ j, P m j * z j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hm j (Finset.mem_univ j)) (hP0 m j)
  have hrow := hz m
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum] at hrow
  nlinarith

private theorem m_matrix_isUnit {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j, P i j = 1) :
    IsUnit (1 - γ • P).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨z, hz_ne, hz_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h1 : ∀ i, 0 ≤ z i := m_matrix_nonneg_of_mulVec_nonneg P γ hγ0 hγ1 hP0 hP1 z (fun i => by
    have := congr_fun hz_eq i; simp only [Pi.zero_apply] at this; linarith)
  have h2 : ∀ i, 0 ≤ (-z) i := m_matrix_nonneg_of_mulVec_nonneg P γ hγ0 hγ1 hP0 hP1 (-z) (fun i => by
    rw [Matrix.mulVec_neg, Pi.neg_apply, congr_fun hz_eq i, Pi.zero_apply, neg_zero])
  apply hz_ne
  ext i
  have ha := h1 i
  have hb := h2 i
  simp only [Pi.neg_apply, Pi.zero_apply] at hb ⊢
  linarith

private theorem m_matrix_inv_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j, P i j = 1)
    (x y : ι → ℝ) (hxy : ∀ i, y i ≤ ((1 - γ • P).mulVec x) i) :
    ∀ i, (((1 - γ • P)⁻¹).mulVec y) i ≤ x i := by
  have hu := m_matrix_isUnit P γ hγ0 hγ1 hP0 hP1
  have hmul : (1 - γ • P) * (1 - γ • P)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hnonneg : ∀ i, 0 ≤ (x - ((1 - γ • P)⁻¹).mulVec y) i := by
    apply m_matrix_nonneg_of_mulVec_nonneg P γ hγ0 hγ1 hP0 hP1
    intro i
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    simp only [Pi.sub_apply]
    linarith [hxy i]
  intro i
  have := hnonneg i
  simp only [Pi.sub_apply] at this
  linarith

private theorem cqlDiv_eq_chi2 {A : Type} [Fintype A] (p β : A → ℝ)
    (hp : IsPolicy p) (hβ : IsPolicy β) (hβpos : ∀ a, 0 < β a) :
    CQLDiv p β = ∑ a, (p a - β a) ^ 2 / β a := by
  unfold CQLDiv
  have h0 : ∑ a, (p a - β a) = 0 := by
    rw [Finset.sum_sub_distrib, hp.2, hβ.2, sub_self]
  have hterm : ∀ a, p a * (p a / β a - 1) - (p a - β a) ^ 2 / β a = p a - β a := by
    intro a
    have hb : β a ≠ 0 := ne_of_gt (hβpos a)
    field_simp [hb]
    ring
  have hdiff : (∑ a, p a * (p a / β a - 1)) - (∑ a, (p a - β a) ^ 2 / β a) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hterm]
    exact h0
  linarith

private theorem cqlDiv_nonneg {A : Type} [Fintype A] (p β : A → ℝ)
    (hp : IsPolicy p) (hβ : IsPolicy β) (hβpos : ∀ a, 0 < β a) :
    0 ≤ CQLDiv p β := by
  rw [cqlDiv_eq_chi2 p β hp hβ hβpos]
  exact Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (hβpos a).le

private theorem cqlDiv_pos_of_ne {A : Type} [Fintype A] (p β : A → ℝ)
    (hp : IsPolicy p) (hβ : IsPolicy β) (hβpos : ∀ a, 0 < β a) (hne : p ≠ β) :
    0 < CQLDiv p β := by
  rw [cqlDiv_eq_chi2 p β hp hβ hβpos]
  have hex : ∃ a, p a ≠ β a := by
    by_contra hall
    push_neg at hall
    exact hne (funext hall)
  obtain ⟨a0, ha0⟩ := hex
  apply Finset.sum_pos' (fun a _ => div_nonneg (sq_nonneg _) (hβpos a).le)
  exact ⟨a0, Finset.mem_univ a0, div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ha0)) (hβpos a0)⟩

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [Nonempty S] [Nonempty A]
    (M : TabularMDP S A) (π β : S → A → ℝ) (γ α C Rmax : ℝ)
    (Dcount : S → ℝ) (Bhat : (S → A → ℝ) → S → A → ℝ)
    (Q Qhat : S → A → ℝ),
    (∀ s, IsPolicy (π s)) →
    (∀ s, IsPolicy (β s)) →
    (∀ s a, 0 < β s a) →
    0 ≤ γ → γ < 1 → 0 ≤ α → 0 ≤ C → 0 ≤ Rmax →
    (∀ s, 0 < Dcount s) →
    (∀ s a, Q s a = BellmanOp M π γ Q s a) →
    (∀ s a, Qhat s a = Bhat Qhat s a - α * (π s a / β s a - 1)) →
    (∀ s a, |Bhat Qhat s a - BellmanOp M π γ Qhat s a| ≤
      C * Rmax / ((1 - γ) * Real.sqrt (Dcount s))) →
    let V : S → ℝ := fun s => PolicyExp (π s) (Q s)
    let Vhat : S → ℝ := fun s => PolicyExp (π s) (Qhat s)
    let Pπ : Matrix S S ℝ := StateTransition M π
    let dCQL : S → ℝ := fun s => CQLDiv (π s) (β s)
    let err : S → ℝ := fun s => C * Rmax / ((1 - γ) * Real.sqrt (Dcount s))
    (∀ s, Vhat s ≤ V s - α * (((1 - γ • Pπ)⁻¹).mulVec dCQL) s +
      (((1 - γ • Pπ)⁻¹).mulVec err) s) ∧
    ((∀ s, π s ≠ β s) → (∀ s, err s / dCQL s < α) → ∀ s, Vhat s ≤ V s) ∧
    ((∀ s a, Bhat Qhat s a = BellmanOp M π γ Qhat s a) → 0 < α → ∀ s, Vhat s ≤ V s)

theorem prove_claim_1 : claim_1 := by
  intro S A _ _ _ _ _ M π β γ α C Rmax Dcount Bhat Q Qhat
    hπ hβ hβpos hγ0 hγ1 hα0 hC0 hR0 hDpos hQ hQhat herr
  dsimp only
  set V : S → ℝ := fun s => PolicyExp (π s) (Q s)
  set Vhat : S → ℝ := fun s => PolicyExp (π s) (Qhat s)
  set Pπ : Matrix S S ℝ := StateTransition M π
  set dCQL : S → ℝ := fun s => CQLDiv (π s) (β s)
  set err : S → ℝ := fun s => C * Rmax / ((1 - γ) * Real.sqrt (Dcount s))
  have hP0 : ∀ s s', 0 ≤ Pπ s s' := fun s s' =>
    Finset.sum_nonneg fun a _ => mul_nonneg ((hπ s).1 a) (M.trans_nonneg s a s')
  have hP1 : ∀ s, ∑ s', Pπ s s' = 1 := by
    intro s
    simp only [Pπ, StateTransition]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, M.trans_sum, mul_one]
    exact (hπ s).2
  have hV_eq : ∀ s, V s = (∑ a, π s a * M.reward s a) + γ * (Pπ.mulVec V) s := by
    intro s
    have h1 : V s = ∑ a, π s a * BellmanOp M π γ Q s a := by
      simp only [V, PolicyExp]
      apply Finset.sum_congr rfl; intro a _; rw [hQ s a]
    rw [h1]
    simp only [BellmanOp, mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [Pπ, StateTransition, Matrix.mulVec, dotProduct, V]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s' _
    apply Finset.sum_congr rfl; intro a _
    ring
  have hVhat_le : ∀ (evec : S → ℝ),
      (∀ s a, Bhat Qhat s a - BellmanOp M π γ Qhat s a ≤ evec s) →
      ∀ s, (α • dCQL - evec) s ≤ ((1 - γ • Pπ).mulVec (V - Vhat)) s := by
    intro evec he s
    have h1 : Vhat s ≤ (∑ a, π s a * M.reward s a) + γ * (Pπ.mulVec Vhat) s + evec s - α * dCQL s := by
      have hbd : ∀ a, π s a * Qhat s a ≤
          π s a * (BellmanOp M π γ Qhat s a + evec s) - π s a * (α * (π s a / β s a - 1)) := by
        intro a
        rw [hQhat s a, mul_sub]
        have := mul_le_mul_of_nonneg_left (he s a) ((hπ s).1 a)
        linarith
      have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hbd a
      have hrhs : ∑ a, (π s a * (BellmanOp M π γ Qhat s a + evec s) -
          π s a * (α * (π s a / β s a - 1))) =
          (∑ a, π s a * M.reward s a) + γ * (Pπ.mulVec Vhat) s + evec s - α * dCQL s := by
        simp only [Finset.sum_sub_distrib, BellmanOp, mul_add, Finset.sum_add_distrib,
          ← Finset.sum_mul, (hπ s).2, one_mul, dCQL, CQLDiv]
        have h1' : ∑ a, π s a * (γ * ∑ s', M.trans s a s' * PolicyExp (π s') (Qhat s')) =
            γ * (Pπ.mulVec Vhat) s := by
          simp only [Pπ, StateTransition, Matrix.mulVec, dotProduct, Vhat]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro s' _
          apply Finset.sum_congr rfl; intro a _
          ring
        have h2' : ∑ a, π s a * (α * (π s a / β s a - 1)) =
            α * ∑ a, π s a * (π s a / β s a - 1) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a _; ring
        rw [h1', h2']
      change ∑ a, π s a * Qhat s a ≤ _
      linarith
    have hrow : ((1 - γ • Pπ).mulVec (V - Vhat)) s =
        (V s - Vhat s) - γ * ((Pπ.mulVec V) s - (Pπ.mulVec Vhat) s) := by
      simp only [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hrow, hV_eq s]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hmain : ∀ s, (((1 - γ • Pπ)⁻¹).mulVec (α • dCQL - err)) s ≤ (V - Vhat) s :=
    m_matrix_inv_le Pπ γ hγ0 hγ1 hP0 hP1 (V - Vhat) (α • dCQL - err)
      (hVhat_le err fun s a => (abs_le.mp (herr s a)).2)
  refine ⟨?_, ?_, ?_⟩
  · intro s
    have hs := hmain s
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul] at hs
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hs
    linarith
  · intro hne hα s
    have h0 : ∀ t, 0 ≤ ((1 - γ • Pπ).mulVec (V - Vhat)) t := by
      intro t
      have h1 := hVhat_le err (fun u a => (abs_le.mp (herr u a)).2) t
      have hdpos : 0 < dCQL t := cqlDiv_pos_of_ne (π t) (β t) (hπ t) (hβ t) (hβpos t) (hne t)
      have h2 : err t < α * dCQL t := (div_lt_iff₀ hdpos).mp (hα t)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
      linarith
    have := m_matrix_nonneg_of_mulVec_nonneg Pπ γ hγ0 hγ1 hP0 hP1 (V - Vhat) h0 s
    simp only [Pi.sub_apply] at this
    linarith
  · intro hexact hαpos s
    have h0 : ∀ t, 0 ≤ ((1 - γ • Pπ).mulVec (V - Vhat)) t := by
      intro t
      have h1 := hVhat_le (fun _ => 0) (fun u a => by rw [hexact u a, sub_self]) t
      have hdnn : 0 ≤ dCQL t := cqlDiv_nonneg (π t) (β t) (hπ t) (hβ t) (hβpos t)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_zero] at h1
      nlinarith
    have := m_matrix_nonneg_of_mulVec_nonneg Pπ γ hγ0 hγ1 hP0 hP1 (V - Vhat) h0 s
    simp only [Pi.sub_apply] at this
    linarith

def claim_2 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [Nonempty S] [Nonempty A]
    (M : TabularMDP S A) (π μ β : S → A → ℝ) (γ α C Rmax : ℝ)
    (Dcount : S × A → ℝ) (Bhat : (S → A → ℝ) → S → A → ℝ)
    (Q Qhat : S → A → ℝ),
    (∀ s, IsPolicy (π s)) →
    (∀ s, IsPolicy (μ s)) →
    (∀ s, IsPolicy (β s)) →
    (∀ s a, 0 < β s a) →
    0 ≤ γ → γ < 1 → 0 ≤ α → 0 ≤ C → 0 ≤ Rmax →
    (∀ p, 0 < Dcount p) →
    (∀ s a, Q s a = BellmanOp M π γ Q s a) →
    (∀ s a, Qhat s a = Bhat Qhat s a - α * (μ s a / β s a)) →
    (∀ s a, |Bhat Qhat s a - BellmanOp M π γ Qhat s a| ≤
      C * Rmax / ((1 - γ) * Real.sqrt (Dcount (s, a)))) →
    let Psa : Matrix (S × A) (S × A) ℝ := SATransition M π
    let ratio : S × A → ℝ := fun p => μ p.1 p.2 / β p.1 p.2
    let err : S × A → ℝ := fun p => C * Rmax / ((1 - γ) * Real.sqrt (Dcount p))
    (∀ s a, Qhat s a ≤ Q s a - α * (((1 - γ • Psa)⁻¹).mulVec ratio) (s, a) +
      (((1 - γ • Psa)⁻¹).mulVec err) (s, a)) ∧
    ((∀ s a, Bhat Qhat s a = BellmanOp M π γ Qhat s a) → 0 < α → ∀ s a, Qhat s a ≤ Q s a)

theorem prove_claim_2 : claim_2 := by
  intro S A _ _ _ _ _ _ M π μ β γ α C Rmax Dcount Bhat Q Qhat
    hπ hμ hβ hβpos hγ0 hγ1 hα0 hC0 hR0 hDpos hQ hQhat herr
  dsimp only
  set Psa : Matrix (S × A) (S × A) ℝ := SATransition M π
  set ratio : S × A → ℝ := fun p => μ p.1 p.2 / β p.1 p.2
  set err : S × A → ℝ := fun p => C * Rmax / ((1 - γ) * Real.sqrt (Dcount p))
  set qv : S × A → ℝ := fun p => Q p.1 p.2
  set qhv : S × A → ℝ := fun p => Qhat p.1 p.2
  have hP0 : ∀ p p', 0 ≤ Psa p p' := fun p p' =>
    mul_nonneg (M.trans_nonneg p.1 p.2 p'.1) ((hπ p'.1).1 p'.2)
  have hP1 : ∀ p, ∑ p', Psa p p' = 1 := by
    intro p
    simp only [Psa, SATransition, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (hπ _).2, mul_one]
    exact M.trans_sum p.1 p.2
  have hB : ∀ (f : S → A → ℝ) (p : S × A),
      BellmanOp M π γ f p.1 p.2 = M.reward p.1 p.2 + γ * (Psa.mulVec (fun x => f x.1 x.2)) p := by
    intro f p
    simp only [BellmanOp, PolicyExp, Psa, SATransition, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    congr 1; congr 1
    apply Finset.sum_congr rfl; intro s' _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a' _
    ring
  have hle : ∀ (evec : S × A → ℝ),
      (∀ s a, Bhat Qhat s a - BellmanOp M π γ Qhat s a ≤ evec (s, a)) →
      ∀ p, (α • ratio - evec) p ≤ ((1 - γ • Psa).mulVec (qv - qhv)) p := by
    intro evec he p
    have hq := hQ p.1 p.2
    have hqh := hQhat p.1 p.2
    rw [hB Q p] at hq
    have hbh := he p.1 p.2
    rw [hB Qhat p] at hbh
    have hrow : ((1 - γ • Psa).mulVec (qv - qhv)) p =
        (qv p - qhv p) - γ * ((Psa.mulVec qv) p - (Psa.mulVec qhv) p) := by
      simp only [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hrow]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, qv, qhv, ratio] at hq hqh hbh ⊢
    linarith
  have hmain := m_matrix_inv_le Psa γ hγ0 hγ1 hP0 hP1 (qv - qhv) (α • ratio - err)
    (hle err fun s a => (abs_le.mp (herr s a)).2)
  refine ⟨?_, ?_⟩
  · intro s a
    have hs := hmain (s, a)
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul] at hs
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, qv, qhv] at hs
    linarith
  · intro hexact hαpos s a
    have h0 : ∀ p, 0 ≤ ((1 - γ • Psa).mulVec (qv - qhv)) p := by
      intro p
      have h1 := hle (fun _ => 0) (fun u b => by rw [hexact u b, sub_self]) p
      have hr : 0 ≤ ratio p := div_nonneg ((hμ p.1).1 p.2) (hβpos p.1 p.2).le
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_zero] at h1
      nlinarith
    have := m_matrix_nonneg_of_mulVec_nonneg Psa γ hγ0 hγ1 hP0 hP1 (qv - qhv) h0 (s, a)
    simp only [Pi.sub_apply, qv, qhv] at this
    linarith

end Audit.A7651
