import Mathlib
import Audit.A10232
import Audit.A10232s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s17

open Finset Matrix

private lemma onSet_of_support {p : ℕ} (T : Finset (Fin p)) (c : {j : Fin p // j ∈ T} → ℝ) :
    Audit.A10232.onSet (fun j => if hj : j ∈ T then c ⟨j, hj⟩ else 0) T :=
  fun j hj => by simp [hj]

private lemma sum_eq_sum_coe {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α) (f : α → ℝ)
    (hz : ∀ x, x ∉ T → f x = 0) :
    ∑ x : α, f x = ∑ x : {k : α // k ∈ T}, f x.1 := by
  rw [← Finset.sum_subset (Finset.subset_univ T) (fun x _ hx => hz x hx)]
  exact (Finset.sum_coe_sort T f).symm

private lemma restrictedVector_eq_mulVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (T : Finset (Fin p)) (c : {j : Fin p // j ∈ T} → ℝ) :
    Audit.A10232s17.restrictedVector X T c =
      X.mulVec (fun j => if hj : j ∈ T then c ⟨j, hj⟩ else 0) := by
  ext i
  simp only [Audit.A10232s17.restrictedVector, Matrix.mulVec, dotProduct]
  rw [sum_eq_sum_coe T _ fun j hj => by simp [hj]]
  refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ => by simp [hj]

private lemma l2sq_eq_e2_ext {p : ℕ} (T : Finset (Fin p)) (c : {j : Fin p // j ∈ T} → ℝ) :
    Audit.A10232s17.l2sq c =
      Audit.A10232.e2 (fun j => if hj : j ∈ T then c ⟨j, hj⟩ else 0) := by
  unfold Audit.A10232s17.l2sq Audit.A10232.e2 dotProduct
  rw [sum_eq_sum_coe T _ fun j hj => by simp [hj]]
  refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ => by simp [hj, sq]

private lemma rip_set_eq {n p S : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    {d : ℝ | Audit.A10232.rip X S d} = {d : ℝ | Audit.A10232s17.IsRestrictedIsometry X S d} := by
  ext d
  constructor
  · rintro ⟨hd0, hd⟩
    refine ⟨hd0, fun T hT c => ?_⟩
    have hv := hd (fun j => if hj : j ∈ T then c ⟨j, hj⟩ else 0) ⟨T, hT, onSet_of_support T c⟩
    rw [← restrictedVector_eq_mulVec, ← l2sq_eq_e2_ext] at hv
    simpa [Audit.A10232s17.l2sq, Audit.A10232.e2, dotProduct, sq] using hv
  · rintro ⟨hd0, hd⟩
    refine ⟨hd0, fun v ⟨T, hT, hv⟩ => ?_⟩
    let c : {j : Fin p // j ∈ T} → ℝ := fun j => v j.1
    have hv_eq : (fun j => if hj : j ∈ T then c ⟨j, hj⟩ else 0) = v := by
      ext j; by_cases hj : j ∈ T
      · simp [c, hj]
      · simp [hj, hv j hj]
    have hres := hd T hT c
    rw [restrictedVector_eq_mulVec, l2sq_eq_e2_ext, hv_eq] at hres
    simpa [Audit.A10232s17.l2sq, Audit.A10232.e2, dotProduct, sq] using hres

private lemma ro_set_eq {n p S T : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    {t : ℝ | Audit.A10232.ro X S T t} = {t : ℝ | Audit.A10232s17.IsRestrictedOrthogonality X S T t} := by
  ext t
  constructor
  · rintro ⟨ht0, ht⟩
    refine ⟨ht0, fun U W hUW hU hW c d => ?_⟩
    let x := fun j => if hj : j ∈ U then c ⟨j, hj⟩ else 0
    let y := fun j => if hj : j ∈ W then d ⟨j, hj⟩ else 0
    have hres := ht U W hU hW hUW x y (onSet_of_support U c) (onSet_of_support W d)
    have hdot : (X.mulVec x) ⬝ᵥ (X.mulVec y) =
        ∑ i : Fin n, Audit.A10232s17.restrictedVector X U c i * Audit.A10232s17.restrictedVector X W d i := by
      rw [restrictedVector_eq_mulVec, restrictedVector_eq_mulVec]; rfl
    have hsq1 : Audit.A10232.e2 x = Audit.A10232s17.l2sq c := (l2sq_eq_e2_ext U c).symm
    have hsq2 : Audit.A10232.e2 y = Audit.A10232s17.l2sq d := (l2sq_eq_e2_ext W d).symm
    rw [hdot] at hres
    simpa [Audit.A10232.len, hsq1, hsq2] using hres
  · rintro ⟨ht0, ht⟩
    refine ⟨ht0, fun U W hU hW hUW x y hx hy => ?_⟩
    let c : {j : Fin p // j ∈ U} → ℝ := fun j => x j.1
    let d : {j : Fin p // j ∈ W} → ℝ := fun j => y j.1
    have hx_eq : (fun j => if hj : j ∈ U then c ⟨j, hj⟩ else 0) = x := by
      ext j; by_cases hj : j ∈ U
      · simp [c, hj]
      · simp [hj, hx j hj]
    have hy_eq : (fun j => if hj : j ∈ W then d ⟨j, hj⟩ else 0) = y := by
      ext j; by_cases hj : j ∈ W
      · simp [d, hj]
      · simp [hj, hy j hj]
    have hres := ht U W hUW hU hW c d
    have hsq1 : Audit.A10232s17.l2sq c = Audit.A10232.e2 x := by rw [l2sq_eq_e2_ext U c, hx_eq]
    have hsq2 : Audit.A10232s17.l2sq d = Audit.A10232.e2 y := by rw [l2sq_eq_e2_ext W d, hy_eq]
    have hdot : ∑ i : Fin n, Audit.A10232s17.restrictedVector X U c i * Audit.A10232s17.restrictedVector X W d i =
        (X.mulVec x) ⬝ᵥ (X.mulVec y) := by
      rw [restrictedVector_eq_mulVec, restrictedVector_eq_mulVec, hx_eq, hy_eq]; rfl
    rw [hdot, hsq1, hsq2] at hres
    simpa [Audit.A10232.len] using hres

private lemma e2_nonneg17 {m : ℕ} (v : Fin m → ℝ) : 0 ≤ Audit.A10232.e2 v := by
  unfold Audit.A10232.e2 dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma e2_mulVec_le17 {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (v : Fin p → ℝ) :
    Audit.A10232.e2 (X.mulVec v) ≤ (∑ i : Fin n, ∑ j : Fin p, (X i j) ^ 2) * Audit.A10232.e2 v := by
  unfold Audit.A10232.e2 dotProduct; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p)) (fun j => X i j) v
  have h2 : (X.mulVec v) i * (X.mulVec v) i = (∑ j : Fin p, X i j * v j) ^ 2 := by
    simp [Matrix.mulVec, dotProduct, sq]
  have h3 : (∑ j : Fin p, v j ^ 2) = ∑ j : Fin p, v j * v j := Finset.sum_congr rfl fun j _ => sq (v j)
  rw [h2, ← h3]; exact h1

private lemma isLeast_sInf_rip17 {n p S : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Audit.A10232.delta X S (Audit.A10232s17.restrictedIsometryConstant X S) := by
  have hbdd : BddBelow {a : ℝ | Audit.A10232.rip X S a} := ⟨0, fun a ha => ha.1⟩
  let B : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin p, (X i j) ^ 2
  have hBnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin p, (X i j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hne : {a : ℝ | Audit.A10232.rip X S a}.Nonempty := by
    refine ⟨B, by positivity, fun v _ => ⟨?_, ?_⟩⟩
    · have hv := e2_nonneg17 v
      have hXv := e2_nonneg17 (X.mulVec v)
      nlinarith
    · have hcs := e2_mulVec_le17 X v
      have hv := e2_nonneg17 v
      nlinarith
  have hseq : Audit.A10232s17.restrictedIsometryConstant X S = sInf {a : ℝ | Audit.A10232.rip X S a} := by
    unfold Audit.A10232s17.restrictedIsometryConstant
    rw [← rip_set_eq (S := S) X]
  rw [hseq]
  refine ⟨⟨le_csInf hne fun a ha => ha.1, fun v hv => ⟨?_, ?_⟩⟩, fun b hb => csInf_le hbdd hb⟩
  · by_cases hv0 : Audit.A10232.e2 v = 0
    · rw [hv0, mul_zero]; exact e2_nonneg17 (X.mulVec v)
    · have hvpos : 0 < Audit.A10232.e2 v := lt_of_le_of_ne (e2_nonneg17 v) (Ne.symm hv0)
      have hbd : 1 - Audit.A10232.e2 (X.mulVec v) / Audit.A10232.e2 v ≤
          sInf {a : ℝ | Audit.A10232.rip X S a} :=
        le_csInf hne fun a ha => by
          have := (le_div_iff₀ hvpos).mpr (ha.2 v hv).1; linarith
      exact (le_div_iff₀ hvpos).mp (by linarith)
  · by_cases hv0 : Audit.A10232.e2 v = 0
    · rw [hv0, mul_zero]
      obtain ⟨a, ha⟩ := hne; have := (ha.2 v hv).2; rwa [hv0, mul_zero] at this
    · have hvpos : 0 < Audit.A10232.e2 v := lt_of_le_of_ne (e2_nonneg17 v) (Ne.symm hv0)
      have hbd : Audit.A10232.e2 (X.mulVec v) / Audit.A10232.e2 v - 1 ≤
          sInf {a : ℝ | Audit.A10232.rip X S a} :=
        le_csInf hne fun a ha => by
          have := (div_le_iff₀ hvpos).mpr (ha.2 v hv).2; linarith
      exact (div_le_iff₀ hvpos).mp (by linarith)

private lemma isLeast_sInf_ro17 {n p S T : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Audit.A10232.theta X S T (Audit.A10232s17.restrictedOrthogonalityConstant X S T) := by
  have hbdd : BddBelow {a : ℝ | Audit.A10232.ro X S T a} := ⟨0, fun a ha => ha.1⟩
  let B : ℝ := ∑ i : Fin n, ∑ j : Fin p, (X i j) ^ 2
  have hBnn : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hne : {a : ℝ | Audit.A10232.ro X S T a}.Nonempty := by
    refine ⟨B, hBnn, fun _ _ _ _ _ x y _ _ => ?_⟩
    have hcs1 := e2_mulVec_le17 X x
    have hcs2 := e2_mulVec_le17 X y
    have hdot : |(X.mulVec x) ⬝ᵥ (X.mulVec y)| ≤
        Audit.A10232.len (X.mulVec x) * Audit.A10232.len (X.mulVec y) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (X.mulVec x) (X.mulVec y)
      have h1 : (∑ i : Fin n, (X.mulVec x) i ^ 2) = Audit.A10232.e2 (X.mulVec x) := Finset.sum_congr rfl fun i _ => sq _
      have h2 : (∑ i : Fin n, (X.mulVec y) i ^ 2) = Audit.A10232.e2 (X.mulVec y) := Finset.sum_congr rfl fun i _ => sq _
      rw [h1, h2] at hsq
      have hB := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (e2_nonneg17 (X.mulVec x))] at hB
    calc |(X.mulVec x) ⬝ᵥ (X.mulVec y)|
        ≤ Audit.A10232.len (X.mulVec x) * Audit.A10232.len (X.mulVec y) := hdot
      _ ≤ (Real.sqrt B * Audit.A10232.len x) * (Real.sqrt B * Audit.A10232.len y) :=
          mul_le_mul
            (by have h := Real.sqrt_le_sqrt hcs1; rwa [Real.sqrt_mul hBnn] at h)
            (by have h := Real.sqrt_le_sqrt hcs2; rwa [Real.sqrt_mul hBnn] at h)
            (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = B * Audit.A10232.len x * Audit.A10232.len y := by
          have hsqB := Real.mul_self_sqrt hBnn
          calc Real.sqrt B * Audit.A10232.len x * (Real.sqrt B * Audit.A10232.len y)
              = (Real.sqrt B * Real.sqrt B) * Audit.A10232.len x * Audit.A10232.len y := by ring
            _ = B * Audit.A10232.len x * Audit.A10232.len y := by rw [hsqB]
  have hseq : Audit.A10232s17.restrictedOrthogonalityConstant X S T =
      sInf {a : ℝ | Audit.A10232.ro X S T a} := by
    unfold Audit.A10232s17.restrictedOrthogonalityConstant
    rw [ro_set_eq]
  rw [hseq]
  refine ⟨⟨le_csInf hne fun a ha => ha.1, fun U W hU hW hUW x y hx hy => ?_⟩, fun b hb => csInf_le hbdd hb⟩
  by_cases hxy0 : Audit.A10232.len x * Audit.A10232.len y = 0
  · obtain ⟨a, ha⟩ := hne
    have := ha.2 U W hU hW hUW x y hx hy
    rw [mul_assoc, hxy0, mul_zero] at this ⊢; exact this
  · have hpos : 0 < Audit.A10232.len x * Audit.A10232.len y :=
      lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hxy0)
    have := (div_le_iff₀ hpos).mp (le_csInf hne fun a ha => by
      rw [div_le_iff₀ hpos]; simpa [mul_assoc] using ha.2 U W hU hW hUW x y hx hy)
    simpa [mul_assoc] using this

private lemma ds_zero_iff_selector {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (b w : Fin p → ℝ) :
    Audit.A10232.ds X (X.mulVec b) 0 w ↔ Audit.A10232s17.IsNoiselessSelector X b w := by
  have hfe : ∀ v : Fin p → ℝ,
      Audit.A10232.feasible X (X.mulVec b) 0 v ↔ Audit.A10232s17.NoiselessFeasible X b v := by
    intro v
    unfold Audit.A10232.feasible Audit.A10232.cap Audit.A10232s17.NoiselessFeasible
    refine forall_congr' fun j => ?_
    rw [abs_nonpos_iff]
    have : (Xᵀ.mulVec (X.mulVec b - X.mulVec v)) j =
        ∑ i : Fin n, X i j * ∑ k : Fin p, X i k * (b k - v k) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [this]
  unfold Audit.A10232.ds Audit.A10232s17.IsNoiselessSelector
  simp only [hfe, Audit.A10232.mass, Audit.A10232s17.l1norm]

theorem solution : Audit.A10232.claim_17 ↔ Audit.A10232s17.claim_1 := by
  constructor
  · intro h n p S X hunit h3S
    by_cases hp0 : p = 0
    · subst hp0
      have hS0 : S = 0 := by omega
      subst hS0
      refine ⟨fun β _ _ γ _ => funext fun j => Fin.elim0 j, fun _ => ?_⟩
      unfold Audit.A10232s17.mainCondition
      have hd0 := isLeast_sInf_rip17 (S := 0) X
      have hq0 := isLeast_sInf_ro17 (S := 0) (T := 0) X
      have hrip0 : Audit.A10232.rip X 0 0 := ⟨le_rfl, fun v _ => by
        have hv : v = 0 := funext fun j => Fin.elim0 j; subst hv; simp [Audit.A10232.e2]⟩
      have hro0 : Audit.A10232.ro X 0 0 0 := ⟨le_rfl, fun _ _ _ _ _ x y _ _ => by
        have hx : x = 0 := funext fun j => Fin.elim0 j; subst hx; simp [Audit.A10232.len]⟩
      have := hd0.2 hrip0
      have := hq0.2 hro0
      simp only [mul_zero] at *; linarith
    · have hp : 0 < p := Nat.pos_of_ne_zero hp0
      have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 => by
        subst hn0; have := hunit ⟨0, hp⟩; simp at this
      by_cases hS0 : S = 0
      · subst hS0
        refine ⟨fun β ⟨T, hT, hβ⟩ _ γ ⟨hγf, hγm⟩ => ?_, fun _ => ?_⟩
        · have hβ0 : β = 0 := funext fun j => hβ j (by
            have : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT); simp [this])
          subst hβ0
          have h0f : Audit.A10232s17.NoiselessFeasible X 0 0 := fun j => by simp
          have hle : ∑ j : Fin p, |γ j| ≤ 0 := by simpa [Audit.A10232s17.l1norm] using hγm 0 h0f
          have hge : 0 ≤ ∑ j : Fin p, |γ j| := Finset.sum_nonneg fun j _ => abs_nonneg _
          have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (γ j))).mp (le_antisymm hle hge)
          exact funext fun j => abs_eq_zero.mp (hall j (Finset.mem_univ j))
        · unfold Audit.A10232s17.mainCondition
          have hd0 := isLeast_sInf_rip17 (S := 0) X
          have hq0 := isLeast_sInf_ro17 (S := 0) (T := 0) X
          have hrip0 : Audit.A10232.rip X 0 0 := ⟨le_rfl, fun v ⟨T, hT, hv⟩ => by
            have : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
            have hv0 : v = 0 := funext fun j => hv j (by simp [this])
            subst hv0; simp [Audit.A10232.e2]⟩
          have hro0 : Audit.A10232.ro X 0 0 0 := ⟨le_rfl, fun U W hU hW _ x y hx hy => by
            have : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
            have hx0 : x = 0 := funext fun j => hx j (by simp [this])
            subst hx0; simp [Audit.A10232.len]⟩
          have := hd0.2 hrip0
          have := hq0.2 hro0
          simp only [mul_zero] at *; linarith
      · have hS : 0 < S := Nat.pos_of_ne_zero hS0
        have hunit' : Audit.A10232.unitCols X := fun j => by
          simpa [Audit.A10232.e2, dotProduct, Matrix.col, sq] using hunit j
        have hd := isLeast_sInf_rip17 (S := 2 * S) X
        have hq := isLeast_sInf_ro17 (S := S) (T := 2 * S) X
        have hdes : Audit.A10232.design X S
            (Audit.A10232s17.restrictedIsometryConstant X (2 * S))
            (Audit.A10232s17.restrictedOrthogonalityConstant X S (2 * S)) :=
          ⟨hn, hS, h3S, hunit', hd, hq⟩
        have hres := h X S _ _ hdes
        refine ⟨fun β hβ hmain γ hγ => ?_, fun hprior => ?_⟩
        · exact hres.2 hmain β γ hβ ((ds_zero_iff_selector X β γ).mpr hγ)
        · exact hres.1 _ _ (isLeast_sInf_rip17 (S := S) X) (isLeast_sInf_ro17 (S := S) (T := S) X) hprior
  · intro h n p X S d q hdes
    rcases hdes with ⟨hn, hS, h3S, hunit, hd, hq⟩
    have hunit' : ∀ j : Fin p, ∑ i : Fin n, (X i j) ^ 2 = 1 := fun j => by
      simpa [Audit.A10232.e2, dotProduct, Matrix.col, sq] using hunit j
    have hd_eq : Audit.A10232s17.restrictedIsometryConstant X (2 * S) = d := by
      unfold Audit.A10232s17.restrictedIsometryConstant
      rw [← rip_set_eq (S := 2 * S) X]; exact hd.csInf_eq
    have hq_eq : Audit.A10232s17.restrictedOrthogonalityConstant X S (2 * S) = q := by
      unfold Audit.A10232s17.restrictedOrthogonalityConstant
      rw [← ro_set_eq]; exact hq.csInf_eq
    have hres := h n p S X hunit' h3S
    refine ⟨fun ds0 qs hds0 hqs hsum => ?_, fun hdq b w hb hw => ?_⟩
    · have hds0_eq : Audit.A10232s17.restrictedIsometryConstant X S = ds0 := by
        unfold Audit.A10232s17.restrictedIsometryConstant
        rw [← rip_set_eq (S := S) X]; exact hds0.csInf_eq
      have hqs_eq : Audit.A10232s17.restrictedOrthogonalityConstant X S S = qs := by
        unfold Audit.A10232s17.restrictedOrthogonalityConstant
        rw [← ro_set_eq]; exact hqs.csInf_eq
      have hm := hres.2 (by unfold Audit.A10232s17.priorCondition; rwa [hds0_eq, hqs_eq, hq_eq])
      unfold Audit.A10232s17.mainCondition at hm
      rwa [hd_eq, hq_eq] at hm
    · exact hres.1 b hb (by unfold Audit.A10232s17.mainCondition; rwa [hd_eq, hq_eq])
        w ((ds_zero_iff_selector X b w).mp hw)

end Sub.S10232s17
