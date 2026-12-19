import Mathlib
import Audit.A3109

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7675

open Audit.A3109

-- The scalar estimate is Corollary 3.3 in the same file.
def ScalarYoung : Prop := ∀ v t r : ℝ, 0 ≤ v → v ≤ 1 → 0 < t → 0 < r → r ≤ 1 →
    ((1-v)+v*t)/t^v ≤ (1+r*(v*(1-v)*(t-1)^2/t))^(1/r)

theorem scalar_envelope (h : ScalarYoung) (v r t s : ℝ)
    (v0 : 0 ≤ v) (v1 : v ≤ 1) (r0 : 0 < r) (r1 : r ≤ 1)
    (hs : 0 < s) (lo : 1/s ≤ t) (hi : t ≤ s) :
    (1-v)+v*t ≤ (1+r*(4*v*(1-v)*((s+1)^2/(4*s)-1)))^(1/r)*t^v := by
  have pt := lt_of_lt_of_le (one_div_pos.mpr hs) lo
  have le : (t-1)^2/t ≤ (s-1)^2/s := by
    rw [div_le_div_iff₀ pt hs]
    have l := (div_le_iff₀ hs).mp lo
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr l)]
  have mul : v*(1-v)*(t-1)^2/t ≤ 4*v*(1-v)*((s+1)^2/(4*s)-1) := by
    rw [mul_div_assoc]
    apply (mul_le_mul_of_nonneg_left le (mul_nonneg v0 (sub_nonneg.mpr v1))).trans_eq
    field_simp
    ring
  have nn : 0 ≤ v*(1-v)*(t-1)^2/t :=
    div_nonneg (mul_nonneg (mul_nonneg v0 (sub_nonneg.mpr v1)) (sq_nonneg _)) pt.le
  apply (div_le_iff₀ (Real.rpow_pos_of_pos pt _)).mp
  apply (h v t r v0 v1 pt r0 r1).trans
  exact Real.rpow_le_rpow (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_left mul r0.le) _) (by positivity)

variable {D : Type} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

theorem young_transfer (T : D) (v c : ℝ) (non : 0 ≤ T)
    (pos : ∀ t ∈ spectrum ℝ T, 0 < t)
    (bd : ∀ t ∈ spectrum ℝ T, (1-v)+v*t ≤ c*t^v) :
    (1-v) • (1:D) + v • T ≤ c • T^v := by
  have sa := IsSelfAdjoint.of_nonneg non
  have cont : ContinuousOn (fun t : ℝ => t ^ v) (spectrum ℝ T) :=
    continuousOn_id.rpow_const fun x hx => Or.inl (pos x hx).ne'
  have m : cfc (fun t : ℝ => (1-v)+v*t) T ≤ cfc (fun t : ℝ => c*t^v) T :=
    (cfc_le_iff _ _ _ (by fun_prop) (continuousOn_const.mul cont) sa).mpr bd
  rw [cfc_add T (fun _ : ℝ => 1-v) (fun t => v*t),
    cfc_const (1-v) T sa,cfc_const_mul v (fun t => t) T,cfc_id' ℝ T sa,cfc_const_mul c _ T cont,
    Algebra.algebraMap_eq_smul_one,← CFC.rpow_eq_cfc_real non] at m
  exact m

theorem normaliseYoung (h : ScalarYoung) : claim_14 := by
  intro D cstar ord ordered A B m l u M v ha hb hm sep v0 v1 bounds r r0 r1
  rcases subsingleton_or_nontrivial D with t|t
  · exact (Subsingleton.elim _ _).le
  have mid : l • (1:D) ≤ u • (1:D) :=
    smul_le_smul_of_nonneg_right sep.le zero_le_one
  obtain ⟨ma,mb,aM,bM⟩ :
      m • (1:D) ≤ A ∧ m • (1:D) ≤ B ∧ A ≤ M • (1:D) ∧ B ≤ M • (1:D) := by
    rcases bounds with ⟨i,j,k,w⟩|⟨i,j,k,w⟩
    · exact ⟨i,i.trans (j.trans (mid.trans k)),j.trans (mid.trans (k.trans w)),w⟩
    exact ⟨i.trans (j.trans (mid.trans k)),i,w,j.trans (mid.trans (k.trans w))⟩
  have mM : m ≤ M := (smul_le_smul_iff_of_pos_right (show (0:D) < 1 from zero_lt_one)).mp (ma.trans aM)
  have pos := hm.trans_le mM
  let s := M/m
  have hs : 0 < s := div_pos pos hm
  have cap : B ≤ s • A := calc
    _ ≤ M • (1:D) := bM
    _ = s • (m • (1:D)) := by rw [smul_smul,show s*m=M from div_mul_cancel₀ _ hm.ne']
    _ ≤ _ := smul_le_smul_of_nonneg_left ma hs.le
  have low : (1/s) • A ≤ B := calc
    _ ≤ (1/s) • (M • (1:D)) := smul_le_smul_of_nonneg_left aM (by positivity)
    _ = m • (1:D) := by rw [smul_smul,show 1/s*M=m by unfold s;field_simp]
    _ ≤ _ := mb
  let U := A ^ (-(1/2):ℝ)
  let V := A ^ (1/2:ℝ)
  let T := U * B * U
  have sym : IsSelfAdjoint U := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have tpos : 0 ≤ T := sym.conjugate_nonneg hb.nonneg
  have ts := IsSelfAdjoint.of_nonneg tpos
  have eq : U * A * U = 1 := CFC.conjugate_rpow_neg_one_half A ha
  have up : T ≤ algebraMap ℝ D s := by
    have b := sym.conjugate_le_conjugate cap
    rwa [mul_smul_comm,smul_mul_assoc,eq,← Algebra.algebraMap_eq_smul_one] at b
  have lb : algebraMap ℝ D (1/s) ≤ T := by
    have b := sym.conjugate_le_conjugate low
    rwa [mul_smul_comm,smul_mul_assoc,eq,← Algebra.algebraMap_eq_smul_one] at b
  let c := (1+r*(4*v*(1-v)*((s+1)^2/(4*s)-1)))^(1/r)
  have lowT := (algebraMap_le_iff_le_spectrum ts).mp lb
  have highT := (le_algebraMap_iff_spectrum_le ts).mp up
  have pre := young_transfer T v c tpos (fun z hz => (one_div_pos.mpr hs).trans_le (lowT z hz))
    (fun z hz => scalar_envelope h v r z s v0 v1 r0 r1 hs (lowT z hz) (highT z hz))
  have hV : IsSelfAdjoint V := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have vu : V*U = 1 := CFC.rpow_mul_rpow_neg _ ha
  have uv : U*V = 1 := CFC.rpow_neg_mul_rpow _ ha
  have vv : V*V = A := by
    unfold V
    rw [← CFC.rpow_add ha.isUnit,show (1/2:ℝ)+1/2=1 by norm_num,CFC.rpow_one _ ha.nonneg]
  have vt : V*T*V = B := by
    unfold T
    rw [← mul_assoc,← mul_assoc,vu,one_mul,mul_assoc,uv,mul_one]
  have res := hV.conjugate_le_conjugate pre
  rw [mul_add,add_mul,mul_smul_comm,mul_smul_comm,mul_smul_comm,mul_one,
    smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,vv,vt] at res
  exact res

theorem prove_claim_14 : Audit.A3109.claim_14 := normaliseYoung yCor33

end Sub.S7675
