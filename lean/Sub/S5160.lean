import Mathlib
import Audit.A4427

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5160

-- Frozen task A4427: proofs for claim_4 and refutation of claim_10.

open scoped BigOperators
open Audit.A4427

lemma dutyB_avg_indicator_eq (n s : Nat) (hsn : s <= n) (j : Fin n) :
    avgPerm n (fun sigma : Equiv.Perm (Fin n) =>
      if (sigma.symm j).val < s then (1 : Real) else 0) = (s : Real) / (n : Real) := by
  classical
  let I : Fin n -> Equiv.Perm (Fin n) -> Real := fun j sigma =>
    if (sigma.symm j).val < s then (1 : Real) else 0
  have hsym : forall j k : Fin n, (∑ sigma : Equiv.Perm (Fin n), I j sigma) = ∑ sigma : Equiv.Perm (Fin n), I k sigma := by
    intro j k
    by_cases hjk : j = k
    · subst hjk; rfl
    · let tau : Equiv.Perm (Fin n) := Equiv.swap j k
      have hcomp : forall sigma : Equiv.Perm (Fin n), I j (tau * sigma) = I k sigma := by
        intro sigma
        have harg : (tau * sigma).symm j = sigma.symm k := by
          change sigma.symm (Equiv.swap j k j) = sigma.symm k
          rw [Equiv.swap_apply_left]
        simp [I, harg]
      calc (∑ sigma : Equiv.Perm (Fin n), I j sigma)
          = ∑ sigma : Equiv.Perm (Fin n), I j ((Equiv.mulLeft tau) sigma) := by
              exact (Equiv.sum_comp (Equiv.mulLeft tau) (fun sigma => I j sigma)).symm
        _ = ∑ sigma : Equiv.Perm (Fin n), I k sigma := by
              apply Finset.sum_congr rfl
              intro sigma hsigma
              exact hcomp sigma
  have hinner : forall sigma : Equiv.Perm (Fin n), (∑ j : Fin n, I j sigma) = (s : Real) := by
    intro sigma
    have hrel : (∑ j : Fin n, I j sigma) = ∑ u : Fin n, (if u.val < s then (1 : Real) else 0) := by
      simpa [I] using (Equiv.sum_comp sigma.symm (fun u : Fin n => if u.val < s then (1 : Real) else 0))
    rw [hrel]
    rw [Fin.sum_univ_eq_sum_range (fun i : Nat => if i < s then (1 : Real) else 0) n]
    have hsplit := Finset.sum_range_add (fun i : Nat => if i < s then (1 : Real) else 0) s (n - s)
    rw [Nat.add_sub_of_le hsn] at hsplit
    rw [hsplit]
    have hfirst : (∑ i ∈ Finset.range s, (if i < s then (1 : Real) else 0)) = (s : Real) := by
      have h1 : ∀ i, i ∈ Finset.range s → (if i < s then (1 : Real) else 0) = 1 := by
        intro i hi
        simp [Finset.mem_range.mp hi]
      rw [Finset.sum_congr rfl h1]
      simp
    have hsecond : (∑ i ∈ Finset.range (n - s), (if s + i < s then (1 : Real) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hnot : ¬ s + i < s := by omega
      simp [hnot]
    rw [hfirst, hsecond, add_zero]
  have htot : (∑ j : Fin n, ∑ sigma : Equiv.Perm (Fin n), I j sigma) = (Nat.factorial n : Real) * (s : Real) := by
    calc (∑ j : Fin n, ∑ sigma : Equiv.Perm (Fin n), I j sigma)
        = ∑ sigma : Equiv.Perm (Fin n), ∑ j : Fin n, I j sigma := Finset.sum_comm
      _ = ∑ sigma : Equiv.Perm (Fin n), (s : Real) := by
            apply Finset.sum_congr rfl
            intro sigma hsigma
            exact hinner sigma
      _ = (Nat.factorial n : Real) * (s : Real) := by
            simp [Fintype.card_perm]
  have hsame : (∑ k : Fin n, ∑ sigma : Equiv.Perm (Fin n), I j sigma) = (Nat.factorial n : Real) * (s : Real) := by
    calc (∑ k : Fin n, ∑ sigma : Equiv.Perm (Fin n), I j sigma)
        = ∑ k : Fin n, ∑ sigma : Equiv.Perm (Fin n), I k sigma := by
            apply Finset.sum_congr rfl
            intro k hk
            exact hsym j k
      _ = ∑ sigma : Equiv.Perm (Fin n), ∑ k : Fin n, I k sigma := Finset.sum_comm
      _ = (Nat.factorial n : Real) * (s : Real) := by
            calc (∑ sigma : Equiv.Perm (Fin n), ∑ k : Fin n, I k sigma)
                = ∑ k : Fin n, ∑ sigma : Equiv.Perm (Fin n), I k sigma := Finset.sum_comm
              _ = (Nat.factorial n : Real) * (s : Real) := htot
  have hconst : (∑ k : Fin n, ∑ sigma : Equiv.Perm (Fin n), I j sigma) = (n : Real) * (∑ sigma : Equiv.Perm (Fin n), I j sigma) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hnR : (n : Real) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (fun hn0 => by subst hn0; exact Fin.elim0 j)).ne'
  have hfac : (Nat.factorial n : Real) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero n)
  have hmul : (n : Real) * (∑ sigma : Equiv.Perm (Fin n), I j sigma) = (Nat.factorial n : Real) * (s : Real) := by
    rw [← hconst]
    exact hsame
  have hS : (∑ sigma : Equiv.Perm (Fin n), I j sigma) = (Nat.factorial n : Real) * ((s : Real) / (n : Real)) := by
    field_simp [hnR]
    simpa only [mul_comm] using hmul
  unfold avgPerm
  rw [hS]
  field_simp [hfac]

lemma avgPerm_nonneg (n : Nat) (F : Equiv.Perm (Fin n) -> Real)
    (h : forall sigma, 0 <= F sigma) : 0 <= avgPerm n F := by
  unfold avgPerm
  exact div_nonneg (Finset.sum_nonneg (fun sigma hsigma => h sigma)) (Nat.cast_nonneg (Nat.factorial n))

lemma avgPerm_le_avgPerm (n : Nat) (F G : Equiv.Perm (Fin n) -> Real)
    (h : forall sigma, F sigma <= G sigma) : avgPerm n F <= avgPerm n G := by
  unfold avgPerm
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun sigma hsigma => h sigma)) (Nat.cast_nonneg (Nat.factorial n))

lemma avgPerm_weighted_sum {iota : Type} [Fintype iota] (n : Nat) (w : iota -> Real)
    (F : iota -> Equiv.Perm (Fin n) -> Real) :
    avgPerm n (fun sigma => ∑ i : iota, w i * F i sigma) =
      ∑ i : iota, w i * avgPerm n (F i) := by
  classical
  unfold avgPerm
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_sum]
  ring

def embedFin (s n : Nat) (hsn : s <= n) (t : Fin s) : Fin n :=
  ⟨t.val, lt_of_lt_of_le t.isLt hsn⟩

lemma prefixA_apply (m n s : Nat) (hsn : s <= n) (a : Fin m -> Fin n -> Real)
    (sigma : Equiv.Perm (Fin n)) (i : Fin m) (t : Fin s) :
    prefixA m n s a sigma i t = a i (sigma (embedFin s n hsn t)) := by
  unfold prefixA embedFin
  rw [dif_pos (lt_of_lt_of_le t.isLt hsn)]

lemma prefixPi_apply (n s : Nat) (hsn : s <= n) (pi : Fin n -> Real)
    (sigma : Equiv.Perm (Fin n)) (t : Fin s) :
    prefixPi n s pi sigma t = pi (sigma (embedFin s n hsn t)) := by
  unfold prefixPi embedFin
  rw [dif_pos (lt_of_lt_of_le t.isLt hsn)]

lemma pull_fin_sum (n s : Nat) (hsn : s <= n) (w : Fin n -> Real)
    (sigma : Equiv.Perm (Fin n)) (y : Fin s -> Real) :
    (∑ j : Fin n, w j * (∑ t : Fin s, if sigma (embedFin s n hsn t) = j then y t else 0)) =
      ∑ t : Fin s, w (sigma (embedFin s n hsn t)) * y t := by
  classical
  calc
    (∑ j : Fin n, w j * (∑ t : Fin s, if sigma (embedFin s n hsn t) = j then y t else 0))
        = ∑ j : Fin n, ∑ t : Fin s, w j * (if sigma (embedFin s n hsn t) = j then y t else 0) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mul_sum]
    _ = ∑ t : Fin s, ∑ j : Fin n, w j * (if sigma (embedFin s n hsn t) = j then y t else 0) := by
          exact Finset.sum_comm
    _ = ∑ t : Fin s, w (sigma (embedFin s n hsn t)) * y t := by
          apply Finset.sum_congr rfl
          intro t ht
          rw [Finset.sum_eq_single (sigma (embedFin s n hsn t))]
          · simp
          · intro j hj hne
            have hne' : sigma (embedFin s n hsn t) ≠ j := fun h => hne h.symm
            simp [hne']
          · intro hnot
            exact absurd (Finset.mem_univ _) hnot

lemma inner_nonneg (n s : Nat) (hsn : s <= n) (sigma : Equiv.Perm (Fin n))
    (j : Fin n) (y : Fin s -> Real) (hy : forall t, 0 <= y t) :
    0 <= ∑ t : Fin s, if sigma (embedFin s n hsn t) = j then y t else 0 := by
  classical
  apply Finset.sum_nonneg
  intro t ht
  by_cases h : sigma (embedFin s n hsn t) = j
  · simp [h, hy t]
  · simp [h]

lemma inner_ones_eq_indicator (n s : Nat) (hsn : s <= n) (sigma : Equiv.Perm (Fin n))
    (j : Fin n) :
    (∑ t : Fin s, if sigma (embedFin s n hsn t) = j then (1 : Real) else 0) =
      if (sigma.symm j).val < s then (1 : Real) else 0 := by
  classical
  by_cases hlt : (sigma.symm j).val < s
  · rw [if_pos hlt]
    let t0 : Fin s := ⟨(sigma.symm j).val, hlt⟩
    have he : embedFin s n hsn t0 = sigma.symm j := by
      apply Fin.ext
      rfl
    have hsig : sigma (embedFin s n hsn t0) = j := by
      rw [he, Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single t0]
    · simp [hsig]
    · intro t ht hne
      have hneq : sigma (embedFin s n hsn t) ≠ j := by
        intro heq
        have hts : embedFin s n hsn t = embedFin s n hsn t0 := by
          calc embedFin s n hsn t = sigma.symm (sigma (embedFin s n hsn t)) := (Equiv.symm_apply_apply sigma _).symm
            _ = sigma.symm j := by rw [heq]
            _ = embedFin s n hsn t0 := he.symm
        have hv : t.val = t0.val := congrArg (fun z : Fin n => z.val) hts
        exact hne (Fin.ext hv)
      simp [hneq]
    · intro hnot
      exact absurd (Finset.mem_univ t0) hnot
  · rw [if_neg hlt]
    apply Finset.sum_eq_zero
    intro t ht
    have hneq : sigma (embedFin s n hsn t) ≠ j := by
      intro heq
      have hv : (embedFin s n hsn t).val = (sigma.symm j).val := by
        have hc := congrArg (fun z : Fin n => (sigma.symm z).val) heq
        simpa only [Equiv.symm_apply_apply] using hc
      have hlt' : t.val < s := t.isLt
      have : t.val = (sigma.symm j).val := hv
      omega
    simp [hneq]

lemma inner_le_indicator (n s : Nat) (hsn : s <= n) (sigma : Equiv.Perm (Fin n))
    (j : Fin n) (y : Fin s -> Real) (hy : forall t, y t <= 1) :
    (∑ t : Fin s, if sigma (embedFin s n hsn t) = j then y t else 0) <=
      if (sigma.symm j).val < s then (1 : Real) else 0 := by
  classical
  rw [← inner_ones_eq_indicator n s hsn sigma j]
  apply Finset.sum_le_sum
  intro t ht
  by_cases h : sigma (embedFin s n hsn t) = j
  · simp [h, hy t]
  · simp [h]

noncomputable def BatchedAlloc (n s : Nat) (hsn : s <= n) (eps : Real)
    (y : Equiv.Perm (Fin n) -> Fin s -> Real) : Fin n -> Real :=
  fun j => (1 / eps) * avgPerm n (fun sigma =>
    ∑ t : Fin s, if sigma (embedFin s n hsn t) = j then y sigma t else 0)

lemma batched_nonneg (n s : Nat) (hsn : s <= n) (eps : Real) (heps : 0 < eps)
    (y : Equiv.Perm (Fin n) -> Fin s -> Real) (hy : forall sigma t, 0 <= y sigma t)
    (j : Fin n) : 0 <= BatchedAlloc n s hsn eps y j := by
  classical
  unfold BatchedAlloc
  apply mul_nonneg
  · positivity
  · exact avgPerm_nonneg n _ (fun sigma => inner_nonneg n s hsn sigma j (y sigma) (fun t => hy sigma t))

lemma batched_le_one (n s : Nat) (hsn : s <= n) (eps : Real) (hn : 0 < n) (heps0 : 0 < eps)
    (hs : (s : Real) = eps * (n : Real))
    (y : Equiv.Perm (Fin n) -> Fin s -> Real) (hy : forall sigma t, y sigma t <= 1)
    (j : Fin n) : BatchedAlloc n s hsn eps y j <= 1 := by
  classical
  unfold BatchedAlloc
  have hpoint : forall sigma : Equiv.Perm (Fin n),
      (∑ t : Fin s, if sigma (embedFin s n hsn t) = j then y sigma t else 0) <=
        (if (sigma.symm j).val < s then (1 : Real) else 0) := by
    intro sigma
    exact inner_le_indicator n s hsn sigma j (y sigma) (fun t => hy sigma t)
  have havg := avgPerm_le_avgPerm n _ _ hpoint
  rw [dutyB_avg_indicator_eq n s hsn j] at havg
  have hnpos : 0 < (n : Real) := by exact_mod_cast hn
  have hnR : (n : Real) ≠ 0 := ne_of_gt hnpos
  have hinv : 0 <= 1 / eps := by positivity
  calc
    (1 / eps) * avgPerm n (fun sigma =>
        ∑ t : Fin s, if sigma (embedFin s n hsn t) = j then y sigma t else 0)
      <= (1 / eps) * ((s : Real) / (n : Real)) := by
        exact mul_le_mul_of_nonneg_left havg hinv
    _ = (1 / eps) * ((eps * (n : Real)) / (n : Real)) := by rw [hs]
    _ = (1 / eps) * eps := by field_simp [hnR]
    _ = 1 := by field_simp

lemma row_batched_eq (n s : Nat) (hsn : s <= n) (eps : Real) (w : Fin n -> Real)
    (y : Equiv.Perm (Fin n) -> Fin s -> Real) :
    (∑ j : Fin n, w j * BatchedAlloc n s hsn eps y j) =
      (1 / eps) * avgPerm n (fun sigma => ∑ t : Fin s, w (sigma (embedFin s n hsn t)) * y sigma t) := by
  classical
  have h1 : (∑ j : Fin n, w j * BatchedAlloc n s hsn eps y j) =
      (1 / eps) * (∑ j : Fin n, w j * avgPerm n (fun sigma =>
        ∑ t : Fin s, if sigma (embedFin s n hsn t) = j then y sigma t else 0)) := by
    unfold BatchedAlloc
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [h1]
  have h2 : (∑ j : Fin n, w j * avgPerm n (fun sigma =>
        ∑ t : Fin s, if sigma (embedFin s n hsn t) = j then y sigma t else 0)) =
      avgPerm n (fun sigma => ∑ j : Fin n, w j *
        (∑ t : Fin s, if sigma (embedFin s n hsn t) = j then y sigma t else 0)) := by
    exact (avgPerm_weighted_sum n w (fun j sigma =>
      ∑ t : Fin s, if sigma (embedFin s n hsn t) = j then y sigma t else 0)).symm
  rw [h2]
  congr 1
  unfold avgPerm
  congr 1
  apply Finset.sum_congr rfl
  intro sigma hsigma
  exact pull_fin_sum n s hsn w sigma (y sigma)

lemma opt_bddAbove (m n : Nat) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real)
    (b : Fin m -> Real) (hpi : forall t, 0 <= pi t) :
    BddAbove {v : Real | ∃ x : Fin n -> Real,
      PrimalFeasible m n a b x ∧ v = PrimalObjective n pi x} := by
  classical
  refine ⟨∑ t : Fin n, pi t, ?_⟩
  rintro v ⟨x, hx, rfl⟩
  unfold PrimalObjective
  apply Finset.sum_le_sum
  intro t ht
  calc pi t * x t <= pi t * 1 :=
        mul_le_mul_of_nonneg_left (hx.2 t).2 (hpi t)
    _ = pi t := mul_one (pi t)

lemma opt_nonempty (m n : Nat) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real)
    (b : Fin m -> Real) (hvalid : ValidInput m n pi a) (hbudget : BudgetLower m b 0) :
    ∃ x : Fin n -> Real, PrimalFeasible m n a b x := by
  classical
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro i
    simp only [mul_zero, Finset.sum_const_zero]
    exact hbudget i
  · intro t
    simp

lemma le_optValue (m n : Nat) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real)
    (b : Fin m -> Real) (hvalid : ValidInput m n pi a) (hbudget : BudgetLower m b 0)
    (x : Fin n -> Real) (hx : PrimalFeasible m n a b x) :
    PrimalObjective n pi x <= OptValue m n pi a b := by
  unfold OptValue
  apply le_csSup
  · exact opt_bddAbove m n pi a b hvalid.1
  · exact ⟨x, hx, rfl⟩

lemma optValue_le (m n : Nat) (pi : Fin n -> Real) (a : Fin m -> Fin n -> Real)
    (b : Fin m -> Real) (hvalid : ValidInput m n pi a) (hbudget : BudgetLower m b 0)
    (M : Real) (hM : forall x : Fin n -> Real, PrimalFeasible m n a b x ->
      PrimalObjective n pi x <= M) :
    OptValue m n pi a b <= M := by
  unfold OptValue
  apply csSup_le
  · obtain ⟨x, hx⟩ := opt_nonempty m n pi a b hvalid hbudget
    exact ⟨PrimalObjective n pi x, x, hx, rfl⟩
  · rintro v ⟨x, hx, rfl⟩
    exact hM x hx

lemma avgPerm_const (n : Nat) (c : Real) : avgPerm n (fun _ : Equiv.Perm (Fin n) => c) = c := by
  unfold avgPerm
  have hfac : (Nat.factorial n : Real) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma row_batched_prefixA (m n s : Nat) (hsn : s <= n) (eps : Real)
    (a : Fin m -> Fin n -> Real) (i : Fin m) (y : Equiv.Perm (Fin n) -> Fin s -> Real) :
    (∑ j : Fin n, a i j * BatchedAlloc n s hsn eps y j) =
      (1 / eps) * avgPerm n (fun sigma =>
        ∑ t : Fin s, prefixA m n s a sigma i t * y sigma t) := by
  classical
  rw [row_batched_eq n s hsn eps (a i) y]
  congr 1
  unfold avgPerm
  congr 1
  apply Finset.sum_congr rfl
  intro sigma hsigma
  apply Finset.sum_congr rfl
  intro t ht
  rw [prefixA_apply m n s hsn a sigma i t]

lemma batched_feasible (m n s : Nat) (eps : Real) (heps : 0 < eps) (heps1 : eps < 1)
    (hsn : s <= n) (hn : 0 < n) (hs : (s : Real) = eps * (n : Real))
    (a : Fin m -> Fin n -> Real) (b : Fin m -> Real)
    (hbudget : BudgetLower m b 0)
    (y : Equiv.Perm (Fin n) -> Fin s -> Real)
    (hy : forall sigma, PrimalFeasible m s (prefixA m n s a sigma)
      (SampleCapacity m n s eps b) (y sigma)) :
    PrimalFeasible m n a b (BatchedAlloc n s hsn eps y) := by
  classical
  have hnpos : 0 < (n : Real) := by exact_mod_cast hn
  have hnR : (n : Real) ≠ 0 := ne_of_gt hnpos
  have hsdiv : (s : Real) / (n : Real) = eps := by
    rw [hs]
    field_simp
  refine ⟨?_, ?_⟩
  · intro i
    rw [row_batched_prefixA m n s hsn eps a i y]
    have hpoint : forall sigma : Equiv.Perm (Fin n),
        (∑ t : Fin s, prefixA m n s a sigma i t * y sigma t) <=
          SampleCapacity m n s eps b i := by
      intro sigma
      exact (hy sigma).1 i
    have havg := avgPerm_le_avgPerm n _ _ hpoint
    rw [avgPerm_const] at havg
    have hstep1 : (1 / eps) * avgPerm n (fun sigma =>
          ∑ t : Fin s, prefixA m n s a sigma i t * y sigma t) <=
        (1 / eps) * SampleCapacity m n s eps b i := by
      exact mul_le_mul_of_nonneg_left havg (by positivity)
    have hcap : (1 / eps) * SampleCapacity m n s eps b i <= b i := by
      unfold SampleCapacity
      rw [hsdiv]
      have hcalc : (1 / eps) * ((1 - eps) * eps * b i) = (1 - eps) * b i := by
        field_simp
      rw [hcalc]
      have hb : 0 <= b i := hbudget i
      calc (1 - eps) * b i <= 1 * b i :=
            mul_le_mul_of_nonneg_right (by linarith) hb
        _ = b i := one_mul (b i)
    exact le_trans hstep1 hcap
  · intro j
    have hy0 : forall sigma t, 0 <= y sigma t := by
      intro sigma t
      exact ((hy sigma).2 t).1
    have hy1 : forall sigma t, y sigma t <= 1 := by
      intro sigma t
      exact ((hy sigma).2 t).2
    constructor
    · exact batched_nonneg n s hsn eps heps y hy0 j
    · exact batched_le_one n s hsn eps hn heps hs y hy1 j

lemma batched_objective_eq (m n s : Nat) (hsn : s <= n) (eps : Real)
    (pi : Fin n -> Real) (y : Equiv.Perm (Fin n) -> Fin s -> Real) :
    PrimalObjective n pi (BatchedAlloc n s hsn eps y) =
      (1 / eps) * avgPerm n (fun sigma =>
        PrimalObjective s (prefixPi n s pi sigma) (y sigma)) := by
  classical
  unfold PrimalObjective
  rw [row_batched_eq n s hsn eps pi y]
  congr 1
  unfold avgPerm
  congr 1
  apply Finset.sum_congr rfl
  intro sigma hsigma
  apply Finset.sum_congr rfl
  intro t ht
  rw [prefixPi_apply n s hsn pi sigma t]

lemma avgPerm_sub_const (n : Nat) (F : Equiv.Perm (Fin n) -> Real) (c : Real) :
    avgPerm n (fun sigma => F sigma - c) = avgPerm n F - c := by
  unfold avgPerm
  have hfac : (Nat.factorial n : Real) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm]
  simp only [Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma sampleCapacity_nonneg (m n s : Nat) (eps : Real) (hn : 0 < n) (heps1 : eps < 1)
    (b : Fin m -> Real) (hbudget : BudgetLower m b 0) (i : Fin m) :
    0 <= SampleCapacity m n s eps b i := by
  unfold SampleCapacity
  have h1 : 0 <= 1 - eps := by linarith
  have h2 : 0 <= (s : Real) / (n : Real) := by
    apply div_nonneg
    · exact Nat.cast_nonneg s
    · exact Nat.cast_nonneg n
  have h3 : 0 <= b i := hbudget i
  exact mul_nonneg (mul_nonneg h1 h2) h3

lemma prefix_valid (m n s : Nat) (hsn : s <= n) (pi : Fin n -> Real)
    (a : Fin m -> Fin n -> Real) (hvalid : ValidInput m n pi a)
    (sigma : Equiv.Perm (Fin n)) :
    ValidInput m s (prefixPi n s pi sigma) (prefixA m n s a sigma) := by
  classical
  constructor
  · intro t
    rw [prefixPi_apply n s hsn pi sigma t]
    exact hvalid.1 _
  · intro i t
    rw [prefixA_apply m n s hsn a sigma i t]
    exact hvalid.2 _ _

lemma claim4_symmetrization (m n s : Nat) (eps : Real) (pi : Fin n -> Real)
    (a : Fin m -> Fin n -> Real) (b : Fin m -> Real)
    (hm : 0 < m) (hn : 0 < n) (heps : 0 < eps) (heps1 : eps < 1)
    (hsn : s <= n) (hs : (s : Real) = eps * (n : Real))
    (hvalid : ValidInput m n pi a) (hbudget : BudgetLower m b 0) :
    avgPerm n (fun sigma : Equiv.Perm (Fin n) =>
      OptValue m s (prefixPi n s pi sigma) (prefixA m n s a sigma)
        (SampleCapacity m n s eps b)) <=
      eps * OptValue m n pi a b := by
  classical
  have hprefix_valid : forall sigma : Equiv.Perm (Fin n),
      ValidInput m s (prefixPi n s pi sigma) (prefixA m n s a sigma) := by
    intro sigma
    exact prefix_valid m n s hsn pi a hvalid sigma
  have hcap_budget : BudgetLower m (SampleCapacity m n s eps b) 0 := by
    intro i
    exact sampleCapacity_nonneg m n s eps hn heps1 b hbudget i
  let F : Equiv.Perm (Fin n) -> Real := fun sigma =>
    OptValue m s (prefixPi n s pi sigma) (prefixA m n s a sigma)
      (SampleCapacity m n s eps b)
  change avgPerm n F <= eps * OptValue m n pi a b
  have key : forall delta : Real, 0 < delta ->
      avgPerm n F <= eps * OptValue m n pi a b + delta := by
    intro delta hdelta
    have hnear : forall sigma : Equiv.Perm (Fin n),
        ∃ y : Fin s -> Real,
          PrimalFeasible m s (prefixA m n s a sigma)
              (SampleCapacity m n s eps b) y ∧
            F sigma - delta < PrimalObjective s (prefixPi n s pi sigma) y := by
      intro sigma
      have hne : ({v : Real | ∃ x : Fin s -> Real,
          PrimalFeasible m s (prefixA m n s a sigma)
            (SampleCapacity m n s eps b) x ∧
            v = PrimalObjective s (prefixPi n s pi sigma) x}).Nonempty := by
        obtain ⟨x, hx⟩ := opt_nonempty m s (prefixPi n s pi sigma)
          (prefixA m n s a sigma) (SampleCapacity m n s eps b)
          (hprefix_valid sigma) hcap_budget
        exact ⟨PrimalObjective s (prefixPi n s pi sigma) x, x, hx, rfl⟩
      have hlt : F sigma - delta < F sigma := by linarith
      obtain ⟨v, hv, hlv⟩ := exists_lt_of_lt_csSup hne hlt
      rcases hv with ⟨y, hyfeas, rfl⟩
      exact ⟨y, hyfeas, hlv⟩
    let y : Equiv.Perm (Fin n) -> Fin s -> Real := fun sigma =>
      Classical.choose (hnear sigma)
    have hyfeas : forall sigma : Equiv.Perm (Fin n),
        PrimalFeasible m s (prefixA m n s a sigma)
          (SampleCapacity m n s eps b) (y sigma) := by
      intro sigma
      exact (Classical.choose_spec (hnear sigma)).1
    have hyopt : forall sigma : Equiv.Perm (Fin n),
        F sigma - delta < PrimalObjective s (prefixPi n s pi sigma) (y sigma) := by
      intro sigma
      exact (Classical.choose_spec (hnear sigma)).2
    have hbatched_feas : PrimalFeasible m n a b (BatchedAlloc n s hsn eps y) := by
      exact batched_feasible m n s eps heps heps1 hsn hn hs a b hbudget y hyfeas
    have hobjle : PrimalObjective n pi (BatchedAlloc n s hsn eps y) <=
        OptValue m n pi a b := by
      exact le_optValue m n pi a b hvalid hbudget _ hbatched_feas
    have hobj_eq : PrimalObjective n pi (BatchedAlloc n s hsn eps y) =
        (1 / eps) * avgPerm n (fun sigma =>
          PrimalObjective s (prefixPi n s pi sigma) (y sigma)) := by
      exact batched_objective_eq m n s hsn eps pi y
    have havg_ge : avgPerm n F - delta <=
        avgPerm n (fun sigma =>
          PrimalObjective s (prefixPi n s pi sigma) (y sigma)) := by
      have hmono := avgPerm_le_avgPerm n (fun sigma => F sigma - delta)
        (fun sigma => PrimalObjective s (prefixPi n s pi sigma) (y sigma))
        (fun sigma => le_of_lt (hyopt sigma))
      rw [avgPerm_sub_const] at hmono
      exact hmono
    have hstep : (1 / eps) * (avgPerm n F - delta) <=
        (1 / eps) * avgPerm n (fun sigma =>
          PrimalObjective s (prefixPi n s pi sigma) (y sigma)) := by
      exact mul_le_mul_of_nonneg_left havg_ge (by positivity)
    rw [← hobj_eq] at hstep
    have hbound : (1 / eps) * (avgPerm n F - delta) <= OptValue m n pi a b :=
      le_trans hstep hobjle
    have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt heps)
    have hsimp : eps * ((1 / eps) * (avgPerm n F - delta)) =
        avgPerm n F - delta := by
      field_simp
    rw [hsimp] at hmul
    linarith
  by_contra hcontra
  push_neg at hcontra
  let delta : Real := (avgPerm n F - eps * OptValue m n pi a b) / 2
  have hdelta : 0 < delta := by
    dsimp [delta]
    linarith
  have hk := key delta hdelta
  dsimp [delta] at hk
  linarith






theorem prove_claim_4 : Audit.A4427.claim_4 := by
  intro m n s eps pi a b hm hn heps heps1 hsn hs hvalid hbudget
  exact claim4_symmetrization m n s eps pi a b hm hn heps heps1 hsn hs hvalid hbudget

theorem refute_claim_10 : ¬ Audit.A4427.claim_10 := by
  intro h
  classical
  let f : Fin 1 -> Fin 1 -> Real := fun _ _ => 1
  let g : Fin 1 -> Fin 1 -> Fin 1 -> Real := fun _ _ _ => 1
  have hvalid : ValidConvexInput 1 1 1 f g := by
    constructor
    · intro t j
      norm_num [f]
    · intro i t j
      norm_num [g]
  let code : (Fin 1 -> Real) -> Fin 1 -> Fin 1 -> Real :=
    fun p _ _ => if (0 : Real) < 1 - p 0 then 1 else 0
  have hcode : ∀ p : Fin 1 -> Real, IsConvexAlloc 1 1 1 f g p (code p) := by
    intro p
    intro t
    by_cases hg : (0 : Real) < 1 - p 0
    · right
      refine ⟨0, ?_, ?_, ?_⟩
      · simpa [ConvexGain, f, g] using hg
      · intro j
        simp [ConvexGain, f, g]
      · intro j
        fin_cases j
        simp [code]
        linarith
    · left
      intro j
      constructor
      · simp [ConvexGain, f, g]
        linarith
      · simp [code]
        linarith
  let p0 : {p : Fin 1 -> Real // forall i : Fin 1, 0 <= p i} :=
    ⟨fun _ => 0, by intro i; norm_num⟩
  let p1 : {p : Fin 1 -> Real // forall i : Fin 1, 0 <= p i} :=
    ⟨fun _ => 1, by intro i; norm_num⟩
  have hpne : p0 ≠ p1 := by
    intro he
    have hv := congrArg (fun z : {p : Fin 1 -> Real // forall i : Fin 1, 0 <= p i} => z.val 0) he
    norm_num [p0, p1] at hv
  let S : Finset {p : Fin 1 -> Real // forall i : Fin 1, 0 <= p i} := {p0, p1}
  have hsep : forall p : {p : Fin 1 -> Real // forall i : Fin 1, 0 <= p i}, p ∈ S ->
      forall q : {p : Fin 1 -> Real // forall i : Fin 1, 0 <= p i}, q ∈ S -> p ≠ q ->
        exists t : Fin 1, code p.val t ≠ code q.val t := by
    intro p hp q hq hpq
    simp [S] at hp hq
    have hzero : code p0.val 0 0 = 1 := by norm_num [code, p0]
    have hone : code p1.val 0 0 = 0 := by norm_num [code, p1]
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact (hpq rfl).elim
    · refine ⟨0, ?_⟩
      intro he
      have hv := congrFun he 0
      rw [hzero, hone] at hv
      norm_num at hv
    · refine ⟨0, ?_⟩
      intro he
      have hv := congrFun he 0
      rw [hzero, hone] at hv
      norm_num at hv
    · exact (hpq rfl).elim
  have hc := h 1 1 1 f g (by norm_num) (by norm_num) (by norm_num) hvalid code hcode S hsep
  have hcard : S.card = 2 := by
    simp [S, hpne]
  simp [hcard] at hc

end Sub.S5160
