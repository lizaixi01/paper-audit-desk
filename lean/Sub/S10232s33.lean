import Mathlib
import Audit.A10232
import Audit.A10232s33

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s33

open Matrix

private lemma cone_ineq {p : ℕ} (b w : Fin p → ℝ) (T : Finset (Fin p))
    (hT : ∀ i, i ∈ T ↔ b i ≠ 0) (hmass : ∑ i : Fin p, |w i| ≤ ∑ i : Fin p, |b i|) :
    ∑ i ∈ Tᶜ, |(w - b) i| ≤ ∑ i ∈ T, |(w - b) i| := by
  have hsplit_w := (Finset.sum_add_sum_compl T (fun i => |w i|)).symm
  have hsplit_b := (Finset.sum_add_sum_compl T (fun i => |b i|)).symm
  have hb_compl : ∑ i ∈ Tᶜ, |b i| = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have : b i = 0 := by
      by_contra hne
      exact (Finset.mem_compl.mp hi) ((hT i).mpr hne)
    simp [this]
  have hw_compl : ∑ i ∈ Tᶜ, |(w - b) i| = ∑ i ∈ Tᶜ, |w i| := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have : b i = 0 := by
      by_contra hne
      exact (Finset.mem_compl.mp hi) ((hT i).mpr hne)
    simp [this]
  have htri : ∑ i ∈ T, |b i| ≤ ∑ i ∈ T, |w i| + ∑ i ∈ T, |(w - b) i| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have : b i = w i - (w i - b i) := by ring
    conv_lhs => rw [this]
    simpa [abs_sub_comm] using abs_sub (w i) (w i - b i)
  linarith

private lemma slab_ineq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (b w : Fin p → ℝ)
    (z : Fin n → ℝ) (l : ℝ)
    (hz : ∀ j, |(Xᵀ.mulVec z) j| ≤ l)
    (hw : ∀ j, |(Xᵀ.mulVec (X.mulVec b + z - X.mulVec w)) j| ≤ l) :
    ∀ j, |(Xᵀ.mulVec (X.mulVec (w - b))) j| ≤ 2 * l := by
  intro j
  have hdecomp : (Xᵀ.mulVec (X.mulVec (w - b))) j =
      (Xᵀ.mulVec z) j - (Xᵀ.mulVec (X.mulVec b + z - X.mulVec w)) j := by
    rw [Matrix.mulVec_sub X w b, Matrix.mulVec_sub Xᵀ (X.mulVec w) (X.mulVec b),
      Matrix.mulVec_sub Xᵀ (X.mulVec b + z) (X.mulVec w), Matrix.mulVec_add Xᵀ (X.mulVec b) z]
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [hdecomp]
  calc |(Xᵀ.mulVec z) j - (Xᵀ.mulVec (X.mulVec b + z - X.mulVec w)) j|
      ≤ |(Xᵀ.mulVec z) j| + |(Xᵀ.mulVec (X.mulVec b + z - X.mulVec w)) j| := abs_sub _ _
    _ ≤ l + l := add_le_add (hz j) (hw j)
    _ = 2 * l := by ring

theorem solution : Audit.A10232.claim_33 ↔ Audit.A10232s33.claim_1 := by
  constructor
  · intro h n p hn hp X b z y l hl hunit hy hz w hwf hwmin
    subst hy
    let T : Finset (Fin p) := Finset.univ.filter fun i => b i ≠ 0
    have hT : ∀ i, i ∈ T ↔ b i ≠ 0 := by intro i; simp [T]
    have hunit' : Audit.A10232.unitCols X := fun j => by
      simpa [Audit.A10232.e2, dotProduct, Matrix.col, sq] using hunit j
    have hds : Audit.A10232.ds X (X.mulVec b + z) l w :=
      ⟨hwf, fun v hv => hwmin v hv⟩
    have hres := h X b w z l T hl hunit' hT hz hds
    refine ⟨?_, fun j => hres.2.2.2 j⟩
    have h1 : ∑ i : Fin p, (if b i = 0 then |w i - b i| else 0) =
        ∑ i ∈ Tᶜ, |w i - b i| := by
      rw [← Finset.sum_filter]
      congr 1; ext i; simp [T]
    have h2 : ∑ i : Fin p, (if b i = 0 then 0 else |w i - b i|) =
        ∑ i ∈ T, |w i - b i| := by
      calc ∑ i : Fin p, (if b i = 0 then 0 else |w i - b i|)
          = ∑ i : Fin p, (if i ∈ T then |w i - b i| else 0) :=
            Finset.sum_congr rfl fun i _ => by
              by_cases hbi : b i = 0
              · have : i ∉ T := fun hi => (hT i).mp hi hbi
                simp [hbi, this]
              · have : i ∈ T := (hT i).mpr hbi
                simp [hbi, this]
        _ = ∑ i ∈ T, |w i - b i| := by rw [← Finset.sum_filter]; congr 1; ext i; simp
    rw [h1, h2]
    have hcone := hres.2.2.1
    have hmc : ∀ S : Finset (Fin p),
        Audit.A10232.mass (Audit.A10232.cut (w - b) S) = ∑ i ∈ S, |w i - b i| := by
      intro S; unfold Audit.A10232.mass Audit.A10232.cut
      simp [apply_ite abs, Finset.sum_ite_mem]
    rwa [hmc, hmc] at hcone
  · intro h n p X b w z l T hl hunit hT hz hds
    have hfeas_b : Audit.A10232.feasible X (X.mulVec b + z) l b := by
      intro j
      have : X.mulVec b + z - X.mulVec b = z := by ext i; simp
      rw [this]; exact hz j
    have hmass_wb : Audit.A10232.mass w ≤ Audit.A10232.mass b := hds.2 b hfeas_b
    refine ⟨hfeas_b, hmass_wb, ?_, ?_⟩
    · by_cases hnp : 0 < n ∧ 0 < p
      · have hunit' : ∀ j : Fin p, (∑ i : Fin n, (X i j) ^ 2) = 1 := fun j => by
          simpa [Audit.A10232.e2, dotProduct, Matrix.col, sq] using hunit j
        have hres := h n p hnp.1 hnp.2 X b z (X.mulVec b + z) l hl hunit' rfl hz w hds.1 hds.2
        have h1 : Audit.A10232.mass (Audit.A10232.cut (w - b) Tᶜ) =
            ∑ i : Fin p, if b i = 0 then |w i - b i| else 0 := by
          unfold Audit.A10232.mass Audit.A10232.cut
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hbi : b i = 0
          · have : i ∈ Tᶜ := Finset.mem_compl.mpr fun hi => (hT i).mp hi hbi
            simp [this, hbi]
          · have : i ∉ Tᶜ := Finset.mem_compl.not.mpr fun hc => hc ((hT i).mpr hbi)
            simp [this, hbi]
        have h2 : Audit.A10232.mass (Audit.A10232.cut (w - b) T) =
            ∑ i : Fin p, if b i = 0 then 0 else |w i - b i| := by
          unfold Audit.A10232.mass Audit.A10232.cut
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hbi : b i = 0
          · have : i ∉ T := fun hi => (hT i).mp hi hbi
            simp [this, hbi]
          · have : i ∈ T := (hT i).mpr hbi
            simp [this, hbi]
        rw [h1, h2]
        exact hres.1
      · have hcut : ∀ (S : Finset (Fin p)), Audit.A10232.mass (Audit.A10232.cut (w - b) S) =
            ∑ i ∈ S, |(w - b) i| := by
          intro S; unfold Audit.A10232.mass Audit.A10232.cut
          simp [apply_ite abs, Finset.sum_ite_mem]
        rw [hcut, hcut]
        exact cone_ineq b w T hT hmass_wb
    · by_cases hnp : 0 < n ∧ 0 < p
      · have hunit' : ∀ j : Fin p, (∑ i : Fin n, (X i j) ^ 2) = 1 := fun j => by
          simpa [Audit.A10232.e2, dotProduct, Matrix.col, sq] using hunit j
        have hres := h n p hnp.1 hnp.2 X b z (X.mulVec b + z) l hl hunit' rfl hz w hds.1 hds.2
        intro j
        have hj := hres.2 j
        rw [Matrix.mulVec_mulVec]
        simpa [show (fun i => w i - b i) = w - b from rfl] using hj
      · exact slab_ineq X b w z l hz hds.1

end Sub.S10232s33
