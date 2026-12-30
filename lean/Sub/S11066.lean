import Mathlib
import Audit.A8707

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11066

open Audit.A8707 Finset Filter Topology
open scoped Classical

noncomputable def kkF (p : ℕ → ℝ) (x : ℕ) := ∑ i ∈ Icc 1 x, p i

noncomputable def kkWait (p : ℕ → ℝ) (k : ℕ) := ∑ t ∈ range k, (1 - kkF p t)

theorem kkASucc (f : ℕ → ℝ) (x : ℕ) :
    ∑ i ∈ Icc 1 (x+1), f i = (∑ i ∈ Icc 1 x, f i) + f (x+1) := by
  have he : Icc 1 (x+1) = insert (x+1) (Icc 1 x) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  rw [he, sum_insert (by simp), add_comm]

theorem kkId (M x : ℕ) (p : ℕ → ℝ) :
    randSkiCost (M+1) x p = kkWait p x + (M : ℝ) * kkF p x := by
  induction x with
  | zero => simp [randSkiCost, kkWait, kkF]
  | succ x ih =>
    unfold randSkiCost kkWait kkF at ih ⊢
    rw [sum_range_succ]
    simp_rw [kkASucc _ x]
    push_cast at ih ⊢
    linarith only [ih]

theorem kkAMono {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) : Monotone (kkF p) := by
  intro x y hxy
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans hxy⟩
  · exact fun i _ _ => hp i

theorem kkLong (M k : ℕ) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (M : ℝ) + kkWait p k ≤ randSkiCost (M+1) (k+M) p := by
  have htail : (M : ℝ) * (1 - kkF p (k+M)) ≤
      ∑ i ∈ range M, (1 - kkF p (k+i)) := by
    calc
      _ = ∑ _ ∈ range M, (1 - kkF p (k+M)) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        exact sub_le_sub_left (kkAMono hp (Nat.add_le_add_left (mem_range.mp hi).le k)) 1
  rw [kkId, kkWait, kkWait, sum_range_add]
  linarith only [htail]

theorem kkPrefix {M : ℕ} (hm : 0 < M) (p : ℕ → ℝ) (γ : ℝ)
    (hr : ∀ t : ℕ, kkWait p t + (M : ℝ) * kkF p t ≤ γ * t) (k : ℕ) :
    γ * k - (γ-1) * M * ((1 + 1/(M:ℝ))^k - 1) ≤ kkWait p k := by
  have hM : (0 : ℝ) < M := by exact_mod_cast hm
  induction k with
  | zero => simp [kkWait]
  | succ k ih =>
    have hs : kkWait p (k+1) = kkWait p k + (1 - kkF p k) := by
      simp only [kkWait, sum_range_succ]
    rw [hs, Nat.cast_succ, pow_succ]
    apply le_of_mul_le_mul_left _ hM
    have hq : (M:ℝ) * (γ * ((k:ℝ)+1) -
        (γ-1) * M * ((1 + 1/(M:ℝ))^k * (1 + 1/(M:ℝ)) - 1)) =
        ((M:ℝ)+1) * (γ * k - (γ-1) * M * ((1 + 1/(M:ℝ))^k - 1)) + M - γ * k := by
      field_simp
      ring
    rw [hq]
    linarith only [hr k, mul_le_mul_of_nonneg_left ih
      (show 0 ≤ (M:ℝ)+1 by positivity)]

theorem kkLimit {β γ : ℝ} (hg : 1 ≤ γ)
    (h : ∀ M : ℕ, 0 < M → ∀ k : ℕ,
      (M : ℝ) + γ * k - (γ-1) * M * ((1 + 1/(M:ℝ))^k - 1) ≤ β * ((M : ℝ)+1))
    (t : ℝ) (ht : 0 ≤ t) :
    1 + γ * t - (γ-1) * (Real.exp t - 1) ≤ β := by
  by_contra! hbad
  let d := 1 + γ * t - (γ-1) * (Real.exp t - 1) - β
  have hd : 0 < d := sub_pos.mpr hbad
  obtain ⟨M, hM⟩ := exists_nat_gt (max 0 ((β + γ) / d))
  have hM' : (0 : ℝ) < M := (le_max_left _ _).trans_lt hM
  have hbig : β + γ < M * d :=
    (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hM)
  let k := ⌊(M : ℝ) * t⌋₊
  have hkt : k / (M : ℝ) ≤ t := by
    rw [div_le_iff₀ hM', mul_comm t]
    exact Nat.floor_le (mul_nonneg hM'.le ht)
  have hpow : (1 + 1 / (M : ℝ)) ^ k ≤ Real.exp t := by
    calc
      _ ≤ (Real.exp (1 / (M : ℝ))) ^ k := by
        apply pow_le_pow_left₀ (by positivity)
        rw [add_comm]
        exact Real.add_one_le_exp _
      _ = Real.exp (k / (M : ℝ)) := by rw [← Real.exp_nat_mul, ← mul_div_assoc, mul_one]
      _ ≤ _ := Real.exp_le_exp.mpr hkt
  have hk : (M : ℝ) * t - 1 ≤ k := by
    rw [sub_le_iff_le_add]
    exact (Nat.lt_floor_add_one _).le
  have ha := mul_le_mul_of_nonneg_left hk (show 0 ≤ γ by linarith)
  have hb := mul_le_mul_of_nonneg_left (sub_le_sub hpow (le_refl (1 : ℝ)))
    (mul_nonneg (sub_nonneg.mpr hg) hM'.le)
  have hc := h M (by exact_mod_cast hM') k
  unfold d at hbig
  linarith only [ha, hb, hc, hbig]

theorem kkBasic {alg : RandSkiAlg} {γ : ℝ} (hr : RandSkiRobust alg γ) : 1 ≤ γ := by
  have h := hr 1 1 1 le_rfl le_rfl le_rfl
  simp [randSkiCost, skiOpt] at h
  linarith

theorem kkDual {alg : RandSkiAlg} (hv : ValidRandSkiAlg alg) {γ β : ℝ}
    (hr : RandSkiRobust alg γ) (hc : RandSkiConsistent alg β)
    (t : ℝ) (ht : 0 ≤ t) :
    1 + γ * t - (γ-1) * (Real.exp t - 1) ≤ β := by
  have hg := kkBasic hr
  have hg0 : 0 ≤ γ := le_trans zero_le_one hg
  have hb : 1 ≤ β := by
    have h := hc 1 1 le_rfl le_rfl
    simp [randSkiCost, skiOpt] at h
    linarith
  refine kkLimit hg ?_ t ht
  intro M hm k
  let p := alg (M+1) (k+M)
  have hp : ∀ i, 0 ≤ p i := (hv (M+1) (k+M) (by omega) (by omega)).1
  have hall (j : ℕ) : kkWait p j + (M : ℝ)*kkF p j ≤ γ*j := by
    rw [← kkId]
    rcases j with _|j
    · simp [randSkiCost]
    · exact (hr (M+1) (j+1) (k+M) (by omega) (by omega) (by omega)).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hg0)
  have hk := kkPrefix hm p γ hall k
  have hlong := kkLong M k p hp
  have hlast : randSkiCost (M+1) (k+M) p ≤ β * ((M : ℝ)+1) := by
    have h := (hc (M+1) (k+M) (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (zero_le_one.trans hb))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  linarith only [hk, hlong, hlast]

-- [REPAIR] L432 assumes robustness greater than one. We derive the strict inequality from the uniform bounds, so the logarithm and its denominator in L72 are valid.
-- [REPAIR] L434-476 invokes LP support and limiting estimates. We use every prediction k+B-1 with B≥2 and a direct recurrence for cumulative costs. No LP support, rounding inequality or one-sided limit direction is needed.
-- [REPAIR] L190-200 describes probability on days starting at one. The value at zero is unused. The second bound at L73 holds for every positive lambda, keeping its denominator positive.
theorem prove_claim_2 : claim_2 := by
  constructor
  · intro alg hv γ β hr hc
    have hg : 1 < γ := by
      refine lt_of_le_of_ne (kkBasic hr) ?_
      intro h
      have hx := kkDual hv hr hc |β| (abs_nonneg _)
      rw [← h] at hx
      linarith [le_abs_self β]
    have hgp : 0 < γ-1 := by linarith
    have hx := kkDual hv hr hc (Real.log (1 + 1 / (γ-1))) (Real.log_nonneg (by
      exact le_add_of_nonneg_right (by positivity)))
    rw [Real.exp_log (by positivity), add_sub_cancel_left, mul_one_div_cancel hgp.ne'] at hx
    linarith
  · intro lam hl alg hv γ β hr hg hc
    have hx := kkDual hv hr hc lam hl.le
    have he : 0 < 1 - Real.exp (-lam) := by
      rw [sub_pos, Real.exp_lt_one_iff]
      linarith
    have hmono := mul_le_mul_of_nonneg_right hg
      (show 0 ≤ Real.exp lam - 1 - lam by linarith [Real.add_one_le_exp lam])
    have hid : 1 + (1 / (1 - Real.exp (-lam))) * lam -
        (1 / (1 - Real.exp (-lam)) - 1) * (Real.exp lam - 1) =
          lam / (1 - Real.exp (-lam)) := by
      field_simp
      have h := Real.exp_add lam (-lam)
      rw [add_neg_cancel, Real.exp_zero] at h
      linarith
    rw [← hid]
    linarith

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
theorem prove_claim_3 : claim_3 := by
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

end Sub.S11066
