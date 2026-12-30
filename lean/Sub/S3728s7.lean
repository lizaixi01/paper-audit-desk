import Mathlib
import Audit.A3728
import Audit.A3728s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3728s7

open Audit.A3728 Audit.A3728s7

set_option maxHeartbeats 4400000 in
theorem solution : Audit.A3728.claim_7 ↔ Audit.A3728s7.claim_1 := by
  classical
  have same {d : ℕ} {H : ClientVector d → ℝ} (D : FedAlgLosses d H)
      (η : ℝ) (x : ClientVector d) (s : ℕ → FedAlgEpoch D.count) (m : ℕ) :
      fedAlgLocalSGD D η 0 x s m = fedAlgAvgSGD D η x s m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have eq : (fun j => fedProxGrad (fedAlgMiniGrad D ((s m).batch j)) 0 x) =
          (fun j => fedAlgMiniGrad D ((s m).batch j)) := by
        funext j y
        rw [fedProxGrad, zero_smul, add_zero]
      rw [fedAlgLocalSGD, fedAlgAvgSGD, ih, eq]
  have test {d : ℕ} (F : ClientVector d → ℝ) (g : ClientVector d → ClientVector d)
      (x y : ClientVector d) (γ : ℝ)
      (hx : ‖g x‖ = gradNorm F x) (hy : ‖g y‖ = gradNorm F y) :
      fedInexact g 0 γ x y ↔ Inexact F 0 x y γ := by
    have h : (fun z => localObjective F 0 z x) = F := by
      funext z
      simp [localObjective]
    unfold Inexact fedInexact fedProxGrad
    rw [h]
    simp only [zero_smul, add_zero, hx, hy]
  have agg {d N K : ℕ} (S : Finset (Fin N)) (u : Fin N → ClientVector d) :
      fedSubAverage (K := K) S u = aggregate K S u := by
    simp only [fedSubAverage, aggregate, one_div]
  have next {d T : ℕ} (x : ClientVector d) (step : Fin T → ClientVector d → ClientVector d)
      (t : Fin T) :
      fedAlgRun T x step (t.val+1) = step t (fedAlgRun T x step t.val) := by
    rw [fedAlgRun, dif_pos t.isLt]
  constructor
  · intro h d N K T E p n η w0 S grad F w γ hK hKN hp hγ hg havg hin
    have fit (f : ClientVector d → ℝ) (x y : ClientVector d) :
        ∃ H : ClientVector d → ℝ, ∃ g : ClientVector d → ClientVector d,
          fedGradient H g ∧ ‖g x‖ = gradNorm f x ∧ ‖g y‖ = gradNorm f y := by
      by_cases he : x = y
      · subst y
        let b := (InnerProductSpace.toDual ℝ (ClientVector d)).symm (fderiv ℝ f x)
        have hb : ‖b‖ = gradNorm f x := by
          unfold b gradNorm
          rw [LinearIsometryEquiv.norm_map]
        exact ⟨innerSL ℝ b, fun _ => b, fun _ => (innerSL ℝ b).hasFDerivAt, hb, hb⟩
      let a := gradNorm f x
      let b := gradNorm f y
      let r := ‖x-y‖
      have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      have ha : 0 ≤ a := norm_nonneg _
      have hb : 0 ≤ b := norm_nonneg _
      let c := (a-b)/r
      let v := (b/r) • (x-y)
      let g := fun z => c • (z-y) + v
      let H := fun z => c/2 * ‖z-y‖^2 + inner ℝ v z
      refine ⟨H, g, ?_, ?_, ?_⟩
      · intro z
        have ht : HasFDerivAt (fun u => u-y) (ContinuousLinearMap.id ℝ (ClientVector d)) z :=
          (hasFDerivAt_id z).sub_const y
        have hq : HasFDerivAt (fun u => c/2 * ‖u-y‖^2) (innerSL ℝ (c • (z-y))) z := by
          convert ht.norm_sq.const_mul (c/2) using 1
          ext u
          simp [two_smul, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_smul_left] <;> ring
        unfold g
        rw [map_add]
        exact hq.add (innerSL ℝ v).hasFDerivAt
      · change ‖((a-b)/r) • (x-y) + (b/r) • (x-y)‖ = a
        rw [← add_smul, ← add_div, sub_add_cancel, norm_smul,
          Real.norm_of_nonneg (div_nonneg ha hr.le)]
        exact div_mul_cancel₀ _ hr.ne'
      · change ‖c • (y-y) + (b/r) • (x-y)‖ = b
        rw [sub_self, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg (div_nonneg hb hr.le)]
        exact div_mul_cancel₀ _ hr.ne'
    refine ⟨havg.1, ?_⟩
    intro t
    let x := w t.val
    let U := fun k => sgdEpochsUpdate η (n k) E (grad t k) x
    have hcard := (havg.2 t).1
    let s : FedAlgSelected N K := ⟨S t, hcard⟩
    let P : FedWeights (Fin N) := {
      weight := fun i => if i ∈ S t then (K:ℝ)⁻¹ else 0
      nonnegative := by intro i; split <;> positivity
      total := by
        have hk : (K:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
        rw [← Finset.sum_filter, show Finset.univ.filter (fun i => i ∈ S t) = S t by ext; simp]
        rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_inv_cancel₀ hk] }
    have pointMass {I : Type} [Fintype I] [DecidableEq I] (j : I) (v : I → ℝ) :
        (∑ i, (if i = j then (1:ℝ) else 0) * v i) = v j := by
      rw [Finset.sum_eq_single j]
      · rw [if_pos rfl, one_mul]
      · intro i _ hij
        rw [if_neg hij, zero_mul]
      · simp
    let q : FedAlgSampling P K := {
      positive := hK
      law := ⟨fun u => if u = s then 1 else 0,
        by intro u; split <;> norm_num, by simp⟩
      marginal := by
        intro i
        exact pointMass s (fun u => if i ∈ u.val then (K:ℝ)⁻¹ else 0) }
    choose H g hH hx hy using fun k => fit (F k) x (U k)
    let p₂ : FedWeights (Fin 2) := {
      weight := fun j => if j = 0 then 1 else 0
      nonnegative := by intro j; split <;> norm_num
      total := by simp }
    let data : ∀ k, FedAlgLosses d (H k) := fun k => {
      count := 2
      weight := p₂
      loss := fun j => if j = 0 then H k else (fun z => inner ℝ (x-U k) z)
      gradient := fun j => if j = 0 then g k else (fun _ => x-U k)
      objective := by
        funext z
        let f := fun j : Fin 2 => if j = 0 then H k else (fun z => inner ℝ (x-U k) z)
        change H k z = ∑ j, (if j = 0 then (1:ℝ) else 0) * f j z
        rw [pointMass 0 (fun j => f j z)]
        simp [f]
      differentiable := by
        intro j
        by_cases hj : j = 0
        · simp only [if_pos hj]
          exact hH k
        · simp only [if_neg hj]
          exact fun _ => (innerSL ℝ (x-U k)).hasFDerivAt }
    let sched : ∀ (_ : Fin 1) (k : Fin N), ℕ → FedAlgEpoch (data k).count :=
      fun _ _ _ => ⟨1, fun _ => ⟨{(1:Fin 2)}, Finset.singleton_nonempty _⟩⟩
    let localU := fun i z k => fedAlgAvgSGD (data k) 1 z (sched i k) 1
    have hu (k : Fin N) : localU 0 x k = U k := by
      have hm : fedAlgMiniGrad (data k) ((sched 0 k 0).batch 0) x = x-U k := by
        simp [fedAlgMiniGrad, sched, data]
      unfold localU
      rw [fedAlgAvgSGD, fedAlgAvgSGD]
      change x - (1:ℝ) • fedAlgMiniGrad (data k) ((sched 0 k 0).batch 0) x = U k
      rw [hm, one_smul, sub_sub_cancel]
    let step := fun (i : Fin 1) z => fedSubAverage (K := K) s.val (localU i z)
    let av := fedAlgRun 1 x step
    have hav0 : av 0 = x := by unfold av; rw [fedAlgRun]
    have hi (i : Fin 1) (k : Fin N) (hk : k ∈ s.val) :
        fedInexact (g k) 0 γ (av i.val) (localU i (av i.val) k) := by
      rw [Subsingleton.elim i 0]
      change fedInexact (g k) 0 γ (av 0) (localU 0 (av 0) k)
      rw [hav0, hu]
      exact (test (F k) (g k) x (U k) γ (hx k) (hy k)).mpr (hin t k hk)
    obtain ⟨v,hv0,hv,heq⟩ := h N K 1 d P (fun _ => q) (fun _ => s) H g data sched
      1 γ 1 x hK hKN (by intro i; simp [q]) hH hi
    obtain ⟨u,huk,hstep⟩ := hv 0
    have he (k : Fin N) (hk : k ∈ S t) :
        u k = U k ∧ Inexact (F k) 0 x (U k) γ := by
      obtain ⟨h₁,h₂⟩ := huk k hk
      change u k = fedAlgLocalSGD (data k) 1 0 (v 0) (sched 0 k) 1 at h₁
      rw [hv0, same] at h₁
      have he' : u k = U k := h₁.trans (hu k)
      change fedInexact (g k) 0 γ (v 0) (u k) at h₂
      rw [hv0, he'] at h₂
      exact ⟨he', (test (F k) (g k) x (U k) γ (hx k) (hy k)).mp h₂⟩
    refine ⟨hcard, fun k hk => (he k hk).2, ?_⟩
    change w (t.val+1) = aggregate K (S t) U
    have ha : av 1 = aggregate K (S t) U := by
      change fedAlgRun 1 x step ((0 : Fin 1).val+1) = _
      rw [next]
      change fedSubAverage (K := K) (S t) (localU 0 (av 0)) = _
      rw [hav0, funext hu, agg]
    calc
      w (t.val+1) = av 1 := (havg.2 t).2.trans ha.symm
      _ = v 1 := (heq 1 le_rfl).symm
      _ = fedSubAverage (K := K) (S t) u := hstep
      _ = aggregate K (S t) U := by
        rw [agg]
        unfold aggregate
        exact congrArg (fun z => (1/(K:ℝ)) • z)
          (Finset.sum_congr rfl (fun k hk => (he k hk).1))
  · intro h N K T d p q selected F g data sched η γ E w0 hK hKN hq hg
    let S := fun i => (selected i).val
    let U := fun i x k => fedAlgAvgSGD (data k) η x (sched i k) E
    let step := fun i x => fedSubAverage (K := K) (S i) (U i x)
    let av := fedAlgRun T w0 step
    dsimp only
    intro hin
    change ∀ i : Fin T, ∀ k ∈ S i, fedInexact (g k) 0 γ (av i.val) (U i (av i.val) k) at hin
    let grad := fun (i : Fin T) (k : Fin N) (_ : ℕ) (z : ClientVector d) => z - U i z k
    have hu (i : Fin T) (k : Fin N) (z : ClientVector d) :
        sgdEpochsUpdate 1 1 1 (grad i k) z = U i z k := by
      simp [sgdEpochsUpdate, sgdSteps, grad]
    have normEq (k : Fin N) (x : ClientVector d) : ‖g k x‖ = gradNorm (F k) x := by
      rw [gradNorm, (hg k x).fderiv, innerSL_apply_norm]
    let a := if 0 ≤ γ ∧ γ ≤ 1 then γ else 0
    have ha : 0 ≤ a ∧ a ≤ 1 := by
      unfold a
      split
      · assumption
      · exact ⟨le_rfl, zero_le_one⟩
    have ha' (i : Fin T) (k : Fin N) (hk : k ∈ S i) : a = γ :=
      if_pos ⟨(hin i k hk).1, (hin i k hk).2.1⟩
    have havg : FedAvgRun d N K T 1 (fun _ => 1) 1 w0 S grad av := by
      refine ⟨?_, fun i => ⟨(selected i).property, ?_⟩⟩
      · unfold av; rw [fedAlgRun]
      · change fedAlgRun T w0 step (i.val+1) = _
        rw [next]
        change fedSubAverage (K := K) (S i) (U i (av i.val)) = _
        simp only [agg, hu]
    have hi (i : Fin T) (k : Fin N) (hk : k ∈ S i) :
        Inexact (F k) 0 (av i.val) (sgdEpochsUpdate 1 1 1 (grad i k) (av i.val)) a := by
      rw [hu, ha' i k hk]
      exact (test (F k) (g k) _ _ γ (normEq k _) (normEq k _)).mp (hin i k hk)
    have hr := h (d := d) (N := N) (K := K) (T := T) (E := 1)
      p.weight (fun _ => 1) 1 w0 S grad F av a hK hKN ⟨p.nonnegative, p.total⟩
      ha.1 ha.2 havg hi
    refine ⟨av, hr.1, ?_, fun _ _ => rfl⟩
    intro i
    obtain ⟨_,hi',hs⟩ := hr.2 i
    refine ⟨U i (av i.val), ?_, ?_⟩
    · intro k hk
      have hk' := hi' k hk
      change Inexact (F k) 0 (av i.val) (sgdEpochsUpdate 1 1 1 (grad i k) (av i.val)) a at hk'
      rw [hu, ha' i k hk] at hk'
      exact ⟨(same (data k) η (av i.val) (sched i k) E).symm,
        (test (F k) (g k) _ _ γ (normEq k _) (normEq k _)).mpr hk'⟩
    · change av (i.val+1) = fedSubAverage (K := K) (S i) (U i (av i.val))
      simpa only [agg, hu] using hs

end Sub.S3728s7
