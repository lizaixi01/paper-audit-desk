import Mathlib
import Audit.A8707

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11067

open Audit.A8707 Finset Filter Topology
open scoped Classical

def kjOne (n : ℕ) : Fin n → ℝ := fun _ => 1

noncomputable def kjCost {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ k : Fin n, ((n - k.val : ℕ) : ℝ) * x (σ k)

noncomputable def kjMoment {n : ℕ} (w : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ k : Fin n, (k.val : ℝ) * w (π k)

noncomputable def kjTime {n : ℕ} [NeZero n] (alg : NCSchedAlg n) (π : Equiv.Perm (Fin n)) :=
  alg.comp (kjOne n) (kjOne n) (π 0)

noncomputable def kjWork {n : ℕ} [NeZero n] (alg : NCSchedAlg n) (π : Equiv.Perm (Fin n)) :=
  alg.work (kjOne n) (kjOne n) (kjTime alg π)

def kjSorted {n : ℕ} (alg : NCSchedAlg n) (π : Equiv.Perm (Fin n)) : Prop :=
  Monotone (fun k => alg.comp (kjOne n) (kjOne n) (π k))

theorem kjBTri (n : ℕ) : (∑ k : Fin n, ((n - k.val : ℕ) : ℝ)) = n * (n + 1 : ℝ) / 2 := by
  let f := fun k : Fin n => ((n - k.val : ℕ) : ℝ)
  have hp (k : Fin n) : f k + f (Fin.revPerm k) = n + (1 : ℝ) := by
    unfold f
    rw [← Nat.cast_add, ← Nat.cast_one (R := ℝ), ← Nat.cast_add]
    congr 1
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  have hs : (∑ k, f k) + (∑ k, f k) = n * (n+1 : ℝ) := by
    calc
      _ = (∑ k, f k) + ∑ k, f (Fin.revPerm k) := by rw [Equiv.sum_comp Fin.revPerm f]
      _ = _ := by
        rw [← sum_add_distrib]
        simp_rw [hp]
        simp [mul_add]
  change ∑ k, f k = _
  linarith

theorem kjBCol {n : ℕ} (k : Fin n) (w : ℝ) :
    (∑ j : Fin n, if k ≤ j then (1 : ℝ) else w) =
      ((n - k.val : ℕ) : ℝ) + (k.val : ℝ) * w := by
  have he (j : Fin n) : (if k ≤ j then (1 : ℝ) else w) =
      (if k ≤ j then (1 : ℝ) else 0) + (if j < k then w else 0) := by
    rcases le_or_gt k j with h | h
    · simp [h, not_lt.mpr h]
    · simp [h, not_le.mpr h]
  simp_rw [he]
  have h₁ : univ.filter (fun j => k ≤ j) = Ici k := by ext; simp
  have h₂ : univ.filter (fun j => j < k) = Iio k := by ext; simp
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, h₁, h₂]
  simp [Fin.card_Ici, Fin.card_Iio]

theorem kjBRow {n : ℕ} [NeZero n] {alg : NCSchedAlg n}
    (π : Equiv.Perm (Fin n)) (hs : kjSorted alg π) (j : Fin n) :
    (∑ k : Fin n, if k ≤ j then (1 : ℝ) else kjWork alg π (π k)) ≤
      alg.comp (kjOne n) (kjOne n) (π j) := by
  let y := kjOne n
  let t := alg.comp y y (π j)
  have hy (i : Fin n) : 0 < y i := zero_lt_one
  have ht : 0 ≤ t := alg.comp_nonneg y y _ hy hy
  calc
    _ ≤ ∑ k : Fin n, alg.work y y t (π k) := by
      apply sum_le_sum
      intro k _
      split
      · rename_i h
        have he : alg.work y y (alg.comp y y (π k)) (π k) = 1 := alg.comp_eq y y _ hy hy
        exact he.ge.trans (alg.work_mono y y _ _ _ hy hy (alg.comp_nonneg y y _ hy hy) (hs h))
      · exact alg.work_mono y y _ _ _ hy hy (alg.comp_nonneg y y _ hy hy)
          (hs (Fin.zero_le j))
    _ = ∑ i : Fin n, alg.work y y t i := Equiv.sum_comp π _
    _ ≤ t := by
      simpa only [fun i => alg.work_zero y y i hy hy, sub_zero] using
        alg.rate_le_one y y 0 t hy hy le_rfl ht

theorem kjBudget {n : ℕ} [NeZero n] {lam : ℝ} (hl : 0 ≤ lam) {alg : NCSchedAlg n}
    (hc : NCConsistent alg (1+lam)) (π : Equiv.Perm (Fin n)) (hs : kjSorted alg π) :
    kjMoment (kjWork alg π) π ≤ lam * n * (n+1 : ℝ) / 2 := by
  have hopt : ncOpt (kjOne n) ≤ n * (n+1 : ℝ) / 2 := by
    unfold ncOpt
    refine le_trans (inf'_le _ (mem_univ π)) ?_
    simp only [kjOne, mul_one, kjBTri]
    exact le_rfl
  have hu := (hc (kjOne n) (fun _ => zero_lt_one)).trans
    (mul_le_mul_of_nonneg_left hopt (by positivity))
  have hlo := sum_le_sum (s := univ) (fun j _ => kjBRow π hs j)
  rw [sum_comm, Equiv.sum_comp π] at hlo
  simp_rw [kjBCol] at hlo
  rw [sum_add_distrib, kjBTri] at hlo
  unfold ncAlgCost at hu
  unfold kjMoment
  linarith

theorem kjRNonneg {n : ℕ} [NeZero n] {γ : ℝ} {alg : NCSchedAlg n}
    (hr : NCRobust alg γ) : 0 ≤ γ := by
  have hy : ∀ i, 0 < kjOne n i := fun _ => zero_lt_one
  have hcost : 0 < ncAlgCost alg (kjOne n) (kjOne n) := by
    apply sum_pos _ univ_nonempty
    intro i _
    refine lt_of_le_of_ne (alg.comp_nonneg _ _ i hy hy) ?_
    intro h
    have he := alg.comp_eq _ _ i hy hy
    rw [← h, alg.work_zero _ _ i hy hy] at he
    exact (hy i).ne he
  have hopt : 0 ≤ ncOpt (kjOne n) := by
    apply le_inf'
    intro σ _
    exact sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hy (σ i)).le)
  exact (pos_of_mul_pos_left (hcost.trans_le (hr _ _ hy hy)) hopt).le

theorem kjRInput {n : ℕ} [NeZero n] {alg : NCSchedAlg n} {π : Equiv.Perm (Fin n)}
    (hs : kjSorted alg π) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ (∀ i, x i ≤ kjWork alg π i + ε) ∧
      n * (∑ i, kjWork alg π i) ≤ ncAlgCost alg (kjOne n) x := by
  let y := kjOne n
  let T := kjTime alg π
  let w := kjWork alg π
  have hy : ∀ i, 0 < y i := fun _ => zero_lt_one
  have hT : 0 ≤ T := alg.comp_nonneg y y (π 0) hy hy
  have hfirst (i : Fin n) : T ≤ alg.comp y y i := by
    obtain ⟨k, rfl⟩ := π.surjective i
    exact hs (Fin.zero_le k)
  have hw (i : Fin n) : 0 ≤ w i := by
    have h := alg.work_mono y y i 0 T hy hy le_rfl hT
    rw [alg.work_zero y y i hy hy] at h
    exact h
  have htotal : ∑ i, w i ≤ T := by
    have h := alg.rate_le_one y y 0 T hy hy le_rfl hT
    simp only [fun i => alg.work_zero y y i hy hy, sub_zero] at h
    exact h
  let x : Fin n → ℝ := fun i => if y i ≤ w i then y i else w i + ε
  have hx : ∀ i, 0 < x i := by
    intro i
    unfold x
    split
    · exact hy i
    · exact add_pos_of_nonneg_of_pos (hw i) hε
  refine ⟨x, hx, ?_, ?_⟩
  · intro i
    change x i ≤ w i + ε
    unfold x
    split
    · exact le_trans (by assumption : y i ≤ w i) (le_add_of_nonneg_right hε.le)
    · exact le_rfl
  have hsame : ∀ t, 0 ≤ t → t ≤ T → ∀ i, alg.work y x t i = alg.work y y t i := by
    apply alg.nonclairvoyant y y x T hy hy hx hT
    intro i
    change (w i ≥ y i → x i = y i) ∧ (w i < y i → w i < x i)
    refine ⟨fun h => ite_eq_left h, fun h => ?_⟩
    unfold x
    rw [ite_eq_right h.not_ge]
    exact lt_add_of_pos_right _ hε
  have hcomp (i : Fin n) : T ≤ alg.comp y x i := by
    by_contra! h
    have ht := alg.comp_nonneg y x i hy hx
    have he := alg.comp_eq y x i hy hx
    rw [hsame _ ht h.le i] at he
    have hmin := alg.comp_minimal y y i _ hy hy ht (h.trans_le (hfirst i))
    have hmono := alg.work_mono y y i _ _ hy hy ht h.le
    rw [he] at hmin hmono
    change x i ≤ w i at hmono
    unfold x at hmin hmono
    split at hmin
    · exact (lt_irrefl _ hmin)
    · rename_i hlt
      rw [ite_eq_right hlt] at hmono
      exact (lt_add_of_pos_right _ hε).not_ge hmono
  calc
    _ ≤ (n : ℝ) * T := mul_le_mul_of_nonneg_left htotal (Nat.cast_nonneg _)
    _ = ∑ _i : Fin n, T := by simp
    _ ≤ _ := sum_le_sum (fun i _ => hcomp i)

theorem kjRob {n : ℕ} [NeZero n] {γ : ℝ} {alg : NCSchedAlg n}
    (hr : NCRobust alg γ) (π : Equiv.Perm (Fin n)) (hs : kjSorted alg π) :
    0 ≤ γ ∧ ∀ σ : Equiv.Perm (Fin n),
      n * (∑ i, kjWork alg π i) ≤ γ * kjCost (kjWork alg π) σ := by
  have hγ := kjRNonneg hr
  refine ⟨hγ, ?_⟩
  intro σ
  have hlim : Tendsto (fun ε : ℝ => γ * kjCost (fun i => kjWork alg π i + ε) σ)
      (𝓝[>] 0) (𝓝 (γ * kjCost (kjWork alg π) σ)) := by
    have h : Continuous (fun ε : ℝ => γ * kjCost (fun i => kjWork alg π i + ε) σ) := by
      unfold kjCost
      fun_prop
    simpa only [add_zero] using (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨x, hx, hxw, hcost⟩ := kjRInput hs (show 0 < ε from hε)
  have hy : ∀ i, 0 < kjOne n i := fun _ => zero_lt_one
  refine hcost.trans ((hr _ _ hy hx).trans (mul_le_mul_of_nonneg_left ?_ hγ))
  calc
    ncOpt x ≤ kjCost x σ := inf'_le _ (mem_univ σ)
    _ ≤ _ := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hxw (σ i)) (Nat.cast_nonneg _))

theorem kjPerms {n : ℕ} [NeZero n] (w : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (h : w (π 0) = 1) :
    ∃ σ τ : Equiv.Perm (Fin n), kjCost w σ = (∑ i, w i) + kjMoment w π ∧
      kjCost w σ + kjCost w τ = 2 + ((n:ℝ)+2) * ((∑ i, w i)-1) := by
  let ρ : Equiv.Perm (Fin n) := Fin.revPerm
  let α : Equiv.Perm (Fin n) := Equiv.addRight 1
  have hσ : kjCost w (ρ.trans π) = ∑ k : Fin n, ((k.val : ℝ) + 1) * w (π k) := by
    unfold kjCost
    rw [← Equiv.sum_comp ρ]
    refine sum_congr rfl (fun k _ => ?_)
    simp only [ρ, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
    rw [show n - (n - (k.val + 1)) = k.val + 1 by omega]
    push_cast
    rfl
  refine ⟨ρ.trans π, α.trans π, ?_, ?_⟩
  · rw [hσ, ← Equiv.sum_comp π w]
    unfold kjMoment
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rw [hσ, ← Equiv.sum_comp α]
  unfold kjCost
  rw [← sum_add_distrib]
  have H (k : Fin n) :
      (((α k).val : ℝ) + 1) * w (π (α k)) + ((n - k.val : ℕ) : ℝ) * w ((α.trans π) k) =
        ((n : ℝ)+2) * w (π (α k)) - (if α k = 0 then (n:ℝ) else 0) := by
    rw [Equiv.trans_apply, Nat.cast_sub k.isLt.le]
    change (((k+1 : Fin n).val : ℝ) + 1) * w (π (k+1)) + ((n:ℝ) - k.val) * w (π (k+1)) =
      ((n : ℝ)+2) * w (π (k+1)) - (if k+1 = 0 then (n:ℝ) else 0)
    by_cases hv : k.val + 1 < n
    · have he := Fin.val_add_one_of_lt' hv
      have ht : k + 1 ≠ 0 := by
        intro e
        rw [e, Fin.val_zero] at he
        omega
      rw [ite_eq_right ht, he]
      push_cast
      ring
    · have he : k + 1 = 0 := by
        cases n with
        | zero => omega
        | succ m =>
          rw [show k = Fin.last m by apply Fin.ext; simp; omega]
          simp
      have hk : (k.val : ℝ) + 1 = n := by
        exact_mod_cast (show k.val + 1 = n by omega)
      rw [ite_eq_left he, he, Fin.val_zero, h]
      push_cast
      linarith
  simp_rw [H]
  rw [sum_sub_distrib, ← mul_sum, Equiv.sum_comp α (fun k => w (π k)), Equiv.sum_comp π w,
    Equiv.sum_comp α (fun k => if k = 0 then (n:ℝ) else 0)]
  simp
  ring

-- [REPAIR] L83-90 model positive job lengths and predictions, n ≥ 1 and nonnegative consistency slack. The unit-rate constraint permits preemption, sharing and idle time as in L217-221.
-- [REPAIR] L232-238 uses a snapshot at the first completion. We order jobs by actual completion and sum lower bounds on work at each completion, allowing ties and idle time.
-- [REPAIR] L240-243 requires the same observed history. Jobs already finished at the snapshot retain length one. Only unfinished jobs receive epsilon, and ALG is bounded below by n times the original total work.
-- [REPAIR] L245-255 is replaced by a weighted sum of two feasible ordering bounds. This avoids the LP optimizer and any restriction on the sign of n-3, and covers n=1 and zero slack as well.
theorem klLower : claim_3 := by
  intro n hn lam hl alg hc γ hr
  have : NeZero n := NeZero.of_pos hn
  let π := Tuple.sort (alg.comp (kjOne n) (kjOne n))
  have hs : kjSorted alg π := Tuple.monotone_sort _
  have ho : ∀ i, 0 < kjOne n i := fun _ => zero_lt_one
  have he : kjWork alg π (π 0) = 1 := alg.comp_eq _ _ _ ho ho
  have ht : 0 ≤ kjTime alg π := alg.comp_nonneg _ _ _ ho ho
  have hw (i : Fin n) (_ : i ∈ univ) : 0 ≤ kjWork alg π i := by
    have h := alg.work_mono _ _ i _ _ ho ho le_rfl ht
    rw [alg.work_zero _ _ _ ho ho] at h
    exact h
  let A := ∑ i, kjWork alg π i
  have hA : 0 < A := sum_pos' hw ⟨π 0, mem_univ _, he.symm ▸ zero_lt_one⟩
  have hm := kjBudget hl hc π hs
  obtain ⟨hg, hall⟩ := kjRob hr π hs
  obtain ⟨σ, τ, hσ, hστ⟩ := kjPerms _ π he
  have h₁ : n * A ≤ γ * (A + lam * n * (n+1 : ℝ) / 2) := by
    refine (hall σ).trans (mul_le_mul_of_nonneg_left ?_ hg)
    rw [hσ]
    exact add_le_add_right hm _
  have h₂ : n * A + n * A ≤ γ * (2 + ((n:ℝ)+2)*(A-1)) := by
    rw [show 2 + ((n:ℝ)+2)*(A-1) = _ from hστ.symm, mul_add]
    exact add_le_add (hall σ) (hall τ)
  rw [ge_iff_le, div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_of_pos_left hA).mp
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (show 0 ≤ lam * ((n:ℝ)+1) / 2 by positivity)]

noncomputable def klF (u w t : ℝ) :=
  if u ≤ w ∨ t ≤ 2*w then t/2 else if t ≤ u+w then t-w else u+(t-(u+w))/2

noncomputable def klG (u w t : ℝ) := t - klF u w t

noncomputable def klClip (x z r t : ℝ) := min x (max r (t-z))

theorem klARaw {x z t f g : ℝ} (he : f + g = t) (hf : f ≤ x) (hg : g ≤ z) :
    (f, g) = (klClip x z f t, klClip z x g t) := by
  unfold klClip
  rw [max_eq_left (by linarith : t-z ≤ f), max_eq_left (by linarith : t-x ≤ g),
    min_eq_right hf, min_eq_right hg]

theorem klADone {x z t f g : ℝ} (he : f + g = t) (hf : x ≤ f) :
    (x, min z (t-x)) = (klClip x z f t, klClip z x g t) := by
  unfold klClip
  rw [min_eq_left (hf.trans (le_max_left _ _)), max_eq_right (by linarith : g ≤ t-x)]

theorem klAOther {x z t f g : ℝ} (he : f + g = t) (hg : z ≤ g) :
    (min x (t-z), z) = (klClip x z f t, klClip z x g t) := by
  unfold klClip
  rw [min_eq_left (hg.trans (le_max_left _ _)), max_eq_right (by linarith : f ≤ t-z)]

theorem klARR (x z t : ℝ) :
    rrWork2 x z t = (klClip x z (t/2) t, klClip z x (t/2) t) := by
  have he : t/2 + t/2 = t := by ring
  unfold rrWork2
  dsimp only
  split
  · rename_i h
    exact klARaw he (by linarith [min_le_left x z]) (by linarith [min_le_right x z])
  · rename_i h
    split
    · rename_i hx
      rw [min_eq_left hx] at h
      exact klADone he (by linarith)
    · rename_i hx
      rw [min_eq_right (le_of_not_ge hx)] at h
      exact klAOther he (by linarith)

theorem klAOffset (x z t u w f : ℝ) :
    u + klClip (x-u) (z-w) f (t-(u+w)) = klClip x z (u+f) t := by
  unfold klClip
  rw [add_min, add_max, add_sub_cancel, show u + (t - (u+w) - (z-w)) = t-z by ring]

theorem klAAfter (x z t u w : ℝ) :
    let r := rrWork2 (x-u) (z-w) (t-(u+w))
    (u+r.1, w+r.2) =
    (klClip x z (u+(t-(u+w))/2) t, klClip z x (t-(u+(t-(u+w))/2)) t) := by
  rw [klARR]
  dsimp only
  rw [klAOffset, show t-(u+(t-(u+w))/2) = w+(t-(u+w))/2 by ring]
  rw [add_comm u w, klAOffset]

theorem klGraph {l u v x z : ℝ} (_hu : 0 < u) (_hx : 0 < x) (_hz : 0 < z)
    (_hw : 0 < l*(2*u+v)) (t : ℝ) :
    twoStageOrderedWork l u v x z t =
      (klClip x z (klF u (l*(2*u+v)) t) t, klClip z x (klG u (l*(2*u+v)) t) t) := by
  unfold twoStageOrderedWork klG
  dsimp only
  generalize l * (2 * u + v) = w
  have he : klF u w t + (t - klF u w t) = t := by ring
  split
  · rename_i h
    rw [klARR]
    by_cases ht : u ≤ w ∨ t ≤ 2*w
    · rw [klF, ite_eq_left ht, show t - t/2 = t/2 by ring]
    have hwf : w ≤ klF u w t := by
      rw [klF, ite_eq_right ht]
      push Not at ht
      split <;> linarith
    have hwg : w ≤ t - klF u w t := by
      rw [klF, ite_eq_right ht]
      push Not at ht
      split <;> linarith
    have hhalf : w ≤ t/2 := by push Not at ht; linarith
    have he' : t/2 + t/2 = t := by ring
    rcases h with h | h | h
    · exact (ht (.inl h)).elim
    · exact (klADone he' (h.trans hhalf)).symm.trans (klADone he (h.trans hwf))
    · exact (klAOther he' (h.trans hhalf)).symm.trans (klAOther he (h.trans hwg))
  · rename_i h
    push Not at h
    split
    · rename_i ht
      rw [klF, ite_eq_left (Or.inr ht), show t - t/2 = t/2 by ring]
      exact klARaw (by ring) (by linarith) (by linarith)
    · rename_i ht
      have hf : ¬ (u ≤ w ∨ t ≤ 2*w) := not_or.mpr ⟨not_le.mpr h.1, ht⟩
      have hmid (h₁ : t ≤ x+w) (h₂ : t ≤ u+w) :
          (t-w,w) = (klClip x z (klF u w t) t, klClip z x (t - klF u w t) t) := by
        rw [klF, ite_eq_right hf, ite_eq_left h₂, sub_sub_cancel]
        exact klARaw (by ring) (by linarith) h.2.2.le
      split
      · split
        · exact hmid (by assumption) (by linarith)
        · apply klADone he
          rw [klF, ite_eq_right hf]
          split <;> linarith
      · split
        · exact hmid (by linarith) (by assumption)
        · rename_i ht'
          rw [klF, ite_eq_right hf, ite_eq_right ht']
          exact klAAfter x z t u w

theorem klBCrit (l u v x z t : ℝ) :
    let w := l * (2*u + v)
    let c := twoStageOrderedComp l u v x z
    ((klF u w t < x ∧ t-z < x) ↔ t < c.1) ∧
    ((klG u w t < z ∧ t-x < z) ↔ t < c.2) := by
  dsimp only [twoStageOrderedComp, klG, klF]
  generalize l * (2*u + v) = w
  split_ifs <;> grind only

theorem klBClip {f : ℝ → ℝ} {x z c : ℝ}
    (hx : 0 < x) (hz : 0 < z) (hf : f 0 = 0)
    (h : ∀ t, (f t < x ∧ t-z < x) ↔ t < c) :
    0 ≤ c ∧ klClip x z (f c) c = x ∧ ∀ t, 0 ≤ t → t < c → klClip x z (f t) t < x := by
  have hh (t : ℝ) : klClip x z (f t) t < x ↔ t < c := by
    simpa only [klClip, min_lt_iff, max_lt_iff, lt_self_iff_false, false_or] using h t
  refine ⟨((h 0).mp ⟨by rwa [hf], by linarith⟩).le, ?_, fun t _ => (hh t).mpr⟩
  exact le_antisymm (min_le_left _ _) (le_of_not_gt fun hlt => lt_irrefl c ((hh c).mp hlt))

theorem klDone {l u v x z : ℝ} (hu : 0 < u) (hx : 0 < x) (hz : 0 < z)
    (hw : 0 < l*(2*u+v)) :
    let c := twoStageOrderedComp l u v x z
    let W := twoStageOrderedWork l u v x z
    (0 ≤ c.1 ∧ (W c.1).1 = x ∧ ∀ t, 0 ≤ t → t < c.1 → (W t).1 < x) ∧
    (0 ≤ c.2 ∧ (W c.2).2 = z ∧ ∀ t, 0 ≤ t → t < c.2 → (W t).2 < z) := by
  dsimp only
  simp only [klGraph hu hx hz hw]
  have hf : klF u (l*(2*u+v)) 0 = 0 := by
    have h : 0 ≤ 2*(l*(2*u+v)) := by linarith
    simp [klF, h]
  have hg : klG u (l*(2*u+v)) 0 = 0 := by simp [klG, hf]
  exact ⟨klBClip hx hz hf (fun t => (klBCrit l u v x z t).1),
    klBClip hz hx hg (fun t => (klBCrit l u v x z t).2)⟩

theorem klCBound {l x z c : ℝ} (hl : 0 < l) (hl' : l < 1/3) (hx : 0 < x)
    (d : ℝ) (h₀ : c ≤ x+z+2*x) (h₁ : c ≤ x+z+z+d) (hd : d ≤ x) (hd' : 3*l*d ≤ z) :
    c ≤ (1 + 1/(1+6*l)) * (x + z + min x z) := by
  have hp : 0 < 1+6*l := by positivity
  rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul, ← sub_le_iff_le_add', le_div_iff₀ hp]
  rcases le_total x z with h|h
  · rw [min_eq_left h]
    have he : 3*l*x ≤ x := by nlinarith
    have hc : c - (x+z+x) ≤ x := by linarith
    linarith only [h, he, mul_le_mul_of_nonneg_right hc hp.le]
  · rw [min_eq_right h]
    have hc : c - (x+z+z) ≤ d := by linarith
    linarith only [hd, hd', mul_le_mul_of_nonneg_right hc hp.le]

theorem klEst {l u v x z : ℝ} (hl : 0 < l) (hl' : l < 1/3) (hu : 0 < u)
    (huv : u ≤ v) (hx : 0 < x) (hz : 0 < z) :
    let c := twoStageOrderedComp l u v x z
    (x = u → z = v → c.1 + c.2 ≤ (1 + l) * (2*x+z)) ∧
    c.1 + c.2 ≤ (1 + 1/(1+6*l)) * (x + z + min x z) := by
  dsimp only [twoStageOrderedComp]
  constructor
  · rintro rfl rfl
    split_ifs with h h' <;> simp only
    · rcases h with h|h|h <;> linarith
    all_goals linarith
  set w := l * (2*u+v)
  have hw : 3*l*u ≤ w := by
    rw [show w = l*(2*u+v) from rfl]
    nlinarith
  have hb (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ z-w) : 3*l*(u+r) ≤ z := by
    have : 3*l*r ≤ r := by nlinarith
    linarith
  split_ifs with h h₀ h₁ h₂
  · apply klCBound hl hl' hx x <;> nlinarith
  · apply klCBound hl hl' hx z <;> nlinarith
  · push Not at h
    have hd : 3*l*x ≤ w :=
      (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 3*l)).trans hw
    apply klCBound hl hl' hx x <;> linarith
  · push Not at h
    apply klCBound hl hl' hx (u+(x-u))
    · linarith
    · linarith
    · linarith
    · exact hb _ (by linarith) h₂
  · push Not at h
    apply klCBound hl hl' hx (u+(z-w))
    · linarith
    · linarith
    · linarith
    · exact hb _ (by linarith) le_rfl

theorem klFG {u w : ℝ} (_hw : 0 < w) {s t : ℝ} (h : s ≤ t) :
    klF u w s ≤ klF u w t ∧ klG u w s ≤ klG u w t := by
  unfold klG klF
  split_ifs <;> grind only

theorem klSum (x z r t : ℝ) :
    klClip x z r t + klClip z x (t-r) t = min t (x+z) := by
  unfold klClip
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem klInc {x z s t r R : ℝ} (hr : r ≤ R) (hst : s ≤ t) :
    klClip x z r s ≤ klClip x z R t :=
  min_le_min le_rfl (max_le_max hr (by linarith))

def klObserved (x y a : ℝ) := (a ≥ x → y = x) ∧ (a < x → a < y)

theorem klHidden {x z x' z' r R g G s t : ℝ} (hr : r ≤ R) (hg : g ≤ G) (h : s ≤ t)
    (he : r + g = s)
    (ha : klObserved x x' (klClip x z R t)) (hb : klObserved z z' (klClip z x G t)) :
    klClip x' z' r s = klClip x z r s := by
  have hz : max r (s-z') = max r (s-z) := by
    by_cases hzb : z ≤ klClip z x G t
    · rw [hb.1 hzb]
    · have h₁ := lt_of_not_ge hzb
      have h₂ := hb.2 h₁
      unfold klClip at h₁ h₂
      have hzz : max G (t-x) ≤ z := le_of_not_ge (fun hh => by
        rw [min_eq_left hh] at h₁
        exact lt_irrefl _ h₁)
      rw [min_eq_right hzz] at h₁ h₂
      have := le_max_left G (t-x)
      rw [max_eq_left (by linarith : s-z' ≤ r), max_eq_left (by linarith : s-z ≤ r)]
  unfold klClip
  rw [hz]
  by_cases hxb : x ≤ klClip x z R t
  · rw [ha.1 hxb]
  · have h₁ := lt_of_not_ge hxb
    have h₂ := ha.2 h₁
    unfold klClip at h₁ h₂
    have hx : max R (t-z) ≤ x := le_of_not_ge (fun hh => by
      rw [min_eq_left hh] at h₁
      exact lt_irrefl _ h₁)
    rw [min_eq_right hx] at h₂
    have hl : max r (s-z) ≤ max R (t-z) := max_le_max hr (by linarith)
    rw [min_eq_right (hl.trans h₂.le), min_eq_right (hl.trans hx)]

theorem klContinuous (f g : ℝ → ℝ) (X : ℝ) (hf : Monotone f) (hg : Monotone g)
    (hs : ∀ t, f t + g t = min t X) : Continuous f := by
  have hb (s t : ℝ) (hle : s ≤ t) : dist (f s) (f t) ≤ dist s t := by
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hf hle)),
      abs_of_nonpos (sub_nonpos.mpr hle)]
    have h₁ := hs s
    have h₂ := hs t
    have h₃ := hg hle
    simp only [min_def] at h₁ h₂
    split_ifs at h₁ h₂ <;> linarith
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simp only [NNReal.coe_one, one_mul]
  rcases le_total s t with h|h
  · exact hb _ _ h
  · rw [dist_comm, dist_comm s t]
    exact hb _ _ h

def klJob (x c : ℝ) (f : ℝ → ℝ) : Prop :=
  f 0 = 0 ∧ Continuous f ∧ Monotone f ∧ 0 ≤ c ∧ f c = x ∧ ∀ t, 0 ≤ t → t < c → f t < x

theorem klPair {l u v x z : ℝ} (hl : 0 < l) (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) (hz : 0 < z) :
    let c := twoStageOrderedComp l u v x z
    let W := twoStageOrderedWork l u v x z
    klJob x c.1 (fun t => (W t).1) ∧ klJob z c.2 (fun t => (W t).2) ∧
      ∀ t, (W t).1 + (W t).2 = min t (x+z) := by
  let w := l*(2*u+v)
  have hw : 0 < w := by unfold w; positivity
  let W := twoStageOrderedWork l u v x z
  let f (t : ℝ) := (W t).1
  let g (t : ℝ) := (W t).2
  have hf : Monotone f := by
    intro s t h
    unfold f W
    rw [klGraph hu hx hz hw, klGraph hu hx hz hw]
    exact klInc (klFG hw h).1 h
  have hg : Monotone g := by
    intro s t h
    unfold g W
    rw [klGraph hu hx hz hw, klGraph hu hx hz hw]
    exact klInc (klFG hw h).2 h
  have hs (t : ℝ) : f t + g t = min t (x+z) := by
    unfold f g W
    rw [klGraph hu hx hz hw]
    exact klSum x z (klF u w t) t
  have hs' (t : ℝ) : g t + f t = min t (x+z) := by rw [add_comm, hs]
  have hz₀ : W 0 = (0,0) := by
    unfold W
    rw [klGraph hu hx hz hw]
    have hl' : 0 ≤ 2 * (l*(2*u+v)) := by positivity
    simp [klClip, klG, klF, hl', min_eq_right hx.le, min_eq_right hz.le,
      max_eq_left (neg_nonpos.mpr hx.le), max_eq_left (neg_nonpos.mpr hz.le)]
  obtain ⟨ha, hb⟩ := klDone hu hx hz hw
  exact ⟨⟨congrArg Prod.fst hz₀, klContinuous f g _ hf hg hs, hf, ha⟩,
    ⟨congrArg Prod.snd hz₀, klContinuous g f _ hg hf hs', hg, hb⟩, hs⟩

theorem klPairSame {l u v x z x' z' s t : ℝ} (hl : 0 < l) (hu : 0 < u) (hv : 0 < v)
    (hx : 0 < x) (hz : 0 < z) (hx' : 0 < x') (hz' : 0 < z') (hst : s ≤ t)
    (ha : klObserved x x' (twoStageOrderedWork l u v x z t).1)
    (hb : klObserved z z' (twoStageOrderedWork l u v x z t).2) :
    twoStageOrderedWork l u v x' z' s = twoStageOrderedWork l u v x z s := by
  have hw : 0 < l*(2*u+v) := by positivity
  rw [klGraph hu hx hz hw] at ha hb
  rw [klGraph hu hx' hz' hw, klGraph hu hx hz hw]
  obtain ⟨hf,hg⟩ := klFG (u := u) hw hst
  exact Prod.ext (klHidden hf hg hst (by unfold klG; ring) ha hb)
    (klHidden hg hf hst (by unfold klG; ring) hb ha)

theorem klEach {l : ℝ} (hl : 0 < l) {y x : Fin 2 → ℝ}
    (hy : ∀ i, 0 < y i) (hx : ∀ i, 0 < x i) :
    (∀ i, klJob (x i) (twoStageComp l y x i) (fun t => twoStageWork l y x t i)) ∧
    ∀ t, twoStageWork l y x t 0 + twoStageWork l y x t 1 = min t (x 0 + x 1) := by
  by_cases h : y 0 ≤ y 1
  · obtain ⟨ha,hb,hc⟩ := klPair hl (hy 0) (hy 1) (hx 0) (hx 1)
    constructor
    · intro i
      fin_cases i
      · simpa [twoStageComp, twoStageWork, h] using ha
      · simpa [twoStageComp, twoStageWork, h] using hb
    · simpa [twoStageWork, h] using hc
  · obtain ⟨ha,hb,hc⟩ := klPair hl (hy 1) (hy 0) (hx 1) (hx 0)
    constructor
    · intro i
      fin_cases i
      · simpa [twoStageComp, twoStageWork, h] using hb
      · simpa [twoStageComp, twoStageWork, h] using ha
    · intro t
      rw [add_comm, add_comm (x 0)]
      simpa [twoStageWork, h] using hc t

noncomputable def klAlg (l : ℝ) (hl : 0 < l) : NCSchedAlg 2 where
  work := twoStageWork l
  comp := twoStageComp l
  work_zero _ _ i hy hx := ((klEach hl hy hx).1 i).1
  work_cont _ _ i hy hx := ((klEach hl hy hx).1 i).2.1
  work_mono _ _ i _ _ hy hx _ h := ((klEach hl hy hx).1 i).2.2.1 h
  rate_le_one y x s t hy hx _ h := by
    have hs := (klEach hl hy hx).2
    rw [sum_sub_distrib, Fin.sum_univ_two, Fin.sum_univ_two, hs, hs]
    simp only [min_def]
    split_ifs <;> linarith
  comp_nonneg _ _ i hy hx := ((klEach hl hy hx).1 i).2.2.2.1
  comp_eq _ _ i hy hx := ((klEach hl hy hx).1 i).2.2.2.2.1
  comp_minimal _ _ i t hy hx := ((klEach hl hy hx).1 i).2.2.2.2.2 t
  nonclairvoyant y x x' T hy hx hx' _ hh s _ hst i := by
    change ∀ j, klObserved (x j) (x' j) (twoStageWork l y x T j) at hh
    have ha := hh 0
    have hb := hh 1
    by_cases h : y 0 ≤ y 1
    · simp [twoStageWork, h] at ha hb
      have he := klPairSame hl (hy 0) (hy 1) (hx 0) (hx 1) (hx' 0) (hx' 1) hst ha hb
      simp [twoStageWork, h, he]
    · simp [twoStageWork, h] at ha hb
      have he := klPairSame hl (hy 1) (hy 0) (hx 1) (hx 0) (hx' 1) (hx' 0) hst hb ha
      simp [twoStageWork, h, he]

theorem klOpt (x : Fin 2 → ℝ) : ncOpt x = x 0 + x 1 + min (x 0) (x 1) := by
  unfold ncOpt
  apply le_antisymm
  · rw [add_min]
    apply le_min
    · apply inf'_le_of_le _ (mem_univ (Equiv.refl (Fin 2)))
      norm_num [Fin.sum_univ_two]
      linarith
    · apply inf'_le_of_le _ (mem_univ (Equiv.swap (0 : Fin 2) 1))
      norm_num [Fin.sum_univ_two]
      linarith
  · apply le_inf'
    intro σ _
    have h : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    norm_num [Fin.sum_univ_two]
    have e : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
      omega
    rcases e with ⟨he,hf⟩|⟨he,hf⟩
    · rw [he, hf]
      linarith [min_le_left (x 0) (x 1)]
    · rw [he, hf]
      linarith [min_le_right (x 0) (x 1)]

theorem klProof {l : ℝ} (hl : 0 < l) (hl' : l < 1/3) :
    NCConsistent (klAlg l hl) (1+l) ∧ NCRobust (klAlg l hl) (1 + 1/(1+6*l)) := by
  constructor
  · intro y hy
    change (∑ i, twoStageComp l y y i) ≤ _
    rw [Fin.sum_univ_two, klOpt]
    by_cases h : y 0 ≤ y 1
    · have ha := (klEst hl hl' (hy 0) h (hy 0) (hy 1)).1 rfl rfl
      rw [min_eq_left h, show y 0 + y 1 + y 0 = 2*y 0 + y 1 by ring]
      simpa [twoStageComp, h] using ha
    · have ha := (klEst hl hl' (hy 1) (le_of_not_ge h) (hy 1) (hy 0)).1 rfl rfl
      rw [min_eq_right (le_of_not_ge h), show y 0 + y 1 + y 1 = 2*y 1 + y 0 by ring, add_comm]
      simpa [twoStageComp, h] using ha
  · intro y x hy hx
    change (∑ i, twoStageComp l y x i) ≤ _
    rw [Fin.sum_univ_two, klOpt]
    by_cases h : y 0 ≤ y 1
    · simpa [twoStageComp, h] using (klEst hl hl' (hy 0) h (hx 0) (hx 1)).2
    · rw [add_comm, add_comm (x 0), min_comm]
      simpa [twoStageComp, h] using (klEst hl hl' (hy 1) (le_of_not_ge h) (hx 1) (hx 0)).2

-- [REPAIR] L483 and L534 detect overruns as soon as a job has received its predicted length without finishing. This makes the fallback observable even though L488 mentions completion.
-- [REPAIR] L484 writes increasing weights. For ascending predictions we use 2*y₁+y₂ from L511 as the predicted optimum, and break equal predictions by index. Stage one can stop at the first completion.
-- [REPAIR] L217-221 is the preemptive unit-rate model with positive lengths and predictions. The work functions above satisfy its continuity and information restrictions, including simultaneous completions.
theorem prove_claim_8 : claim_8 := by
  intro l hl hl'
  exact ⟨klAlg l hl, rfl, rfl, klProof hl hl'⟩

-- [REPAIR] L100-101 includes tightness. The lower bound is derived for two jobs from the general result proved here, without introducing dummy jobs of length zero.
theorem prove_claim_4 : claim_4 := by
  intro l hl hl'
  refine ⟨⟨klAlg l hl, klProof hl hl'⟩, ?_⟩
  intro alg hc γ hr
  have h := klLower 2 (by decide) l hl.le alg hc γ hr
  norm_num at h
  refine le_trans (le_of_eq ?_) h
  field_simp
  ring

end Sub.S11067
