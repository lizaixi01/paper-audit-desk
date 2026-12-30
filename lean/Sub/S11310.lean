import Audit.A8991
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11310

open Audit.A8991 Finset Filter Topology
open scoped BigOperators
variable {m n : ℕ}
abbrev Arm (m : ℕ) := Fin m
abbrev Obs (m : ℕ) := Fin m → Bool
abbrev Acts (m n : ℕ) := Fin n → Arm m
abbrev DataRows (m n : ℕ) := Fin n → Obs m
abbrev Hist (m n : ℕ) := Fin n → Fin m × Bool
def pathHist (a : Acts m n) (z : DataRows m n) : Hist m n :=
  fun t => (a t,z t (a t))

noncomputable def trial (μ : Fin m → ℝ) (u : Obs m) : ℝ :=
  ∏ i, bern (μ i) (u i)

theorem integrateRow (μ : Fin m → ℝ) (j : Fin m) (f : Bool → ℝ) :
    ∑ z : Obs m, trial μ z * f (z j) = ∑ b : Bool, bern (μ j) b * f b := by
  let g (i : Fin m) (b : Bool) := bern (μ i) b * (if j = i then f b else 1)
  have e : (∑ z : Obs m, trial μ z * f (z j)) = ∏ i, ∑ b, g i b := by
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro z _
    simp only [g,prod_mul_distrib,trial];simp
  rw [e, prod_eq_single j]
  · simp [g]
  · intro i _ h
    simp [g,Ne.symm h,bern]
  · simp

theorem rowOne (μ : Fin m → ℝ) : ∑ z, trial μ z = 1 := by
  have h := Fintype.prod_sum (fun (i : Fin m) b => bern (μ i) b)
  unfold trial
  rw [← h]
  simp [bern]

def push899 {α : Type} (v : Fin n → α) (x : α) : Fin (n+1) → α :=
  Fin.snoc (α:=fun _ => α) v x

theorem atCast899 {α : Type} (v : Fin n → α) (x : α) (t : Fin n) :
    push899 v x t.castSucc = v t := Fin.snoc_castSucc _ _ _

theorem atLast899 {α : Type} (v : Fin n → α) (x : α) :
    push899 v x (Fin.last n) = x := Fin.snoc_last _ _

theorem expSnoc {α : Type} [Fintype α] (f : (Fin (n+1) → α) → ℝ) :
    ∑ a, f a = ∑ a : Fin n → α, ∑ j : α, f (push899 a j) := by
  let e := Fin.snocEquiv (n:=n) (fun _ => α)
  rw [← e.sum_comp f,Fintype.sum_prod_type,sum_comm]
  rfl

theorem split899 (μ : Fin m → ℝ) (π : PathPolicy m) (a : Acts m n) (z : DataRows m n)
    (j : Fin m) (u : Obs m) :
    pathJoint μ π (n+1) (push899 a j) (push899 z u) =
    pathJoint μ π n a z * π.prob n (pathHist a z) j * trial μ u := by
  unfold pathJoint
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc (fun t : Fin (n+1) =>
    π.prob t.val (fun s : Fin t.val =>
      (push899 a j ⟨s.val, lt_trans s.isLt t.isLt⟩, push899 z u ⟨s.val, lt_trans s.isLt t.isLt⟩
        (push899 a j ⟨s.val, lt_trans s.isLt t.isLt⟩))) (push899 a j t))]
  have g (t : Fin n) (s : Fin t.val) :
      (⟨s.val,lt_trans s.isLt t.castSucc.isLt⟩ : Fin (n+1)) =
      (⟨s.val,lt_trans s.isLt t.isLt⟩ : Fin n).castSucc := rfl
  have h (s : Fin n) :
      (⟨s.val,lt_trans s.isLt (Fin.last n).isLt⟩ : Fin (n+1)) = s.castSucc := rfl
  simp only [Fin.val_last,Fin.val_castSucc,g,h,atCast899,atLast899]
  unfold trial pathHist
  ring

noncomputable def ev (μ : Fin m → ℝ) (π : PathPolicy m) (n : ℕ) :
    (Acts m n → DataRows m n → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ a, ∑ z, pathJoint μ π n a z * f a z
  map_add' f g := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

private lemma advance (μ : Fin m → ℝ) (π : PathPolicy m)
    (f : Acts m (n+1) → DataRows m (n+1) → ℝ) :
    ev μ π (n+1) f = ev μ π n (fun a z =>
      ∑ j, π.prob n (pathHist a z) j * ∑ u, trial μ u * f (push899 a j) (push899 z u)) := by
  change (∑ a, ∑ z, pathJoint μ π (n+1) a z * f a z) = ∑ a, ∑ z,
    pathJoint μ π n a z * ∑ j, π.prob n (pathHist a z) j *
      ∑ u, trial μ u * f (push899 a j) (push899 z u)
  rw [expSnoc]
  apply sum_congr rfl
  intro a _
  simp_rw [expSnoc (α := Obs m),mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    by rw [split899]; ring

private lemma zero_time (μ : Fin m → ℝ) (π : PathPolicy m)
    (f : Acts m 0 → DataRows m 0 → ℝ) :
    ev μ π 0 f = f (fun x => x.elim0) (fun x => x.elim0) := by
  change (∑ a, ∑ z, pathJoint μ π 0 a z * f a z) = _
  simp only [Fintype.sum_unique,pathJoint,prod_of_isEmpty,mul_one,one_mul]
  congr 1

private lemma ev_const (μ : Fin m → ℝ) (π : PathPolicy m) (n : ℕ) (c : ℝ) :
    ev μ π n (fun _ _ => c) = c := by
  induction n with
  | zero => exact zero_time μ π _
  | succ n ih =>
    rw [advance]
    simpa only [← sum_mul,rowOne,one_mul,π.sum_one] using ih

private lemma centered (μ : Fin m → ℝ) (π : PathPolicy m) (n : ℕ)
    (w : Fin m → Obs m → ℝ) (hw : ∀ j, ∑ u, trial μ u * w j u = 0) :
    ev μ π n (fun a z => ∑ t, w (a t) (z t)) = 0 := by
  induction n with
  | zero => rw [zero_time];simp
  | succ n ih =>
    rw [advance]
    simp only [Fin.sum_univ_castSucc,atCast899,atLast899,mul_add,sum_add_distrib,
      hw,add_zero,← sum_mul,rowOne,one_mul,π.sum_one]
    exact ih

def innerMeans (μ : Fin m → ℝ) := ∀ j, 0 < μ j ∧ μ j < 1

private lemma goodCoin {μ : Fin m → ℝ} (hm : innerMeans μ) (j : Fin m) (u : Bool) :
    0 < bern (μ j) u := by
  cases u <;> simp [bern,(hm j).1,(hm j).2]

private lemma ev_mono {μ : Fin m → ℝ} (hm : innerMeans μ) (π : PathPolicy m)
    {f g : Acts m n → DataRows m n → ℝ} (h : ∀ a z, f a z ≤ g a z) :
    ev μ π n f ≤ ev μ π n g := by
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro z _
  exact mul_le_mul_of_nonneg_left (h a z)
    (mul_nonneg (prod_nonneg fun _ _ => prod_nonneg fun i _ => (goodCoin hm i _).le)
    (prod_nonneg fun _ _ => π.nonneg _ _ _))

noncomputable def ratio (μ ν : Fin m → ℝ) (a : Acts m n) (z : DataRows m n) : ℝ :=
  ∏ t : Fin n, bern (ν (a t)) (z t (a t)) / bern (μ (a t)) (z t (a t))

private lemma shiftRow (μ ν : Fin m → ℝ) (hm : innerMeans μ)
    (j : Fin m) (f : Bool → ℝ) :
    (∑ u, trial μ u * ((bern (ν j) (u j) / bern (μ j) (u j)) * f (u j))) =
      ∑ u, trial ν u * f (u j) := by
  rw [integrateRow μ j (fun b => (bern (ν j) b / bern (μ j) b) * f b),integrateRow]
  apply sum_congr rfl
  intro b _
  rw [← mul_assoc,mul_div_cancel₀ _ (goodCoin hm j b).ne']

private lemma tilted (μ ν : Fin m → ℝ) (hm : innerMeans μ) (π : PathPolicy m)
    (n : ℕ) (f : Hist m n → ℝ) :
    ev μ π n (fun a z => ratio μ ν a z * f (pathHist a z)) =
      ev ν π n (fun a z => f (pathHist a z)) := by
  induction n with
  | zero => rw [zero_time,zero_time]; simp [ratio]
  | succ n ih =>
    have idx (a : Acts m n) (z : DataRows m n) (j : Fin m) (u : Obs m) :
        pathHist (push899 a j) (push899 z u) = push899 (pathHist a z) (j,u j) := by
      funext t
      refine Fin.lastCases ?_ (fun i => ?_) t <;> simp only [pathHist,atCast899,atLast899]
    have recZ (a : Acts m n) (z : DataRows m n) (j : Fin m) (u : Obs m) :
        ratio μ ν (push899 a j) (push899 z u) =
          ratio μ ν a z * (bern (ν j) (u j) / bern (μ j) (u j)) := by
      unfold ratio
      rw [Fin.prod_univ_castSucc]
      simp only [atCast899,atLast899]
    rw [advance,advance]
    simp only [idx]
    refine Eq.trans ?_ (ih (fun h => ∑ j, π.prob n h j *
      ∑ u, trial ν u * f (push899 h (j,u j))))
    congr 1
    funext a z
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← shiftRow μ ν hm j (fun b => f (push899 (pathHist a z) (j,b)))]
    simp only [mul_sum,recZ]
    exact sum_congr rfl fun _ _ => by ring

noncomputable def entropy (p q : ℝ) :=
  p * Real.log (p/q) + (1-p) * Real.log ((1-p)/(1-q))

private lemma nearbyBetterMean {δ : ℝ} (hp : 0 < δ) (hs : δ < 1/2) :
    ∃ q : ℝ, 1/2 < q ∧ q < 1 ∧ entropy (1/2-δ) q < 4*δ^2 := by
  let p : ℝ := 1/2 - δ
  have a : 0 < p := sub_pos.mpr hs
  have b : 0 < 1-p := by unfold p;linarith
  have g : entropy p (1/2) < 4*δ^2 := by
    have h1 := Real.log_lt_sub_one_of_pos (by positivity : 0 < p/(1/2))
      (by unfold p;linarith)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < (1-p)/(1-1/2) by
      exact div_pos b (by norm_num))
    unfold entropy
    have cmp := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 a)
      (mul_le_mul_of_nonneg_left h2 b.le)
    apply cmp.trans_eq
    unfold p
    norm_num
    ring
  have c : ContinuousAt (entropy p) (1/2) := by
    unfold entropy
    have hd : ContinuousAt (fun y : ℝ => p/y) (1/2) :=
      continuousAt_const.div continuousAt_id (show (1/2:ℝ) ≠ 0 by norm_num)
    have he : ContinuousAt (fun y : ℝ => (1-p)/(1-y)) (1/2) :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id)
        (show (1:ℝ)-1/2 ≠ 0 by norm_num)
    exact (continuousAt_const.mul (hd.log (div_ne_zero a.ne' (show (1/2:ℝ) ≠ 0 by norm_num)))).add
      (continuousAt_const.mul (he.log (div_ne_zero b.ne' (show (1:ℝ)-1/2 ≠ 0 by norm_num))))
  have e : ∀ᶠ q in 𝓝[>] (1/2 : ℝ), 1/2 < q ∧ q < 1 ∧ entropy p q < 4*δ^2 := by
    have hq : ∀ᶠ q in 𝓝 (1/2 : ℝ), q < 1 := Iio_mem_nhds (by norm_num)
    have hs' : ∀ᶠ q in 𝓝[>] (1/2 : ℝ), 1/2 < q := self_mem_nhdsWithin
    exact hs'.and ((hq.and (c.tendsto.eventually_lt_const g)).filter_mono nhdsWithin_le_nhds)
  exact e.exists

noncomputable def picks (j : Fin m) (a : Acts m n) : ℝ :=
  ∑ t : Fin n, if a t = j then 1 else 0

private lemma ev_picks (μ : Fin m → ℝ) (π : PathPolicy m) (n : ℕ) (j : Fin m) :
    ev μ π n (fun a _ => picks j a) = pathCount μ π n j := by
  simp only [picks, sum_boole]
  rfl

private lemma pick_nonneg (a : Acts m n) (j : Fin m) : 0 ≤ picks j a :=
  sum_nonneg fun _ _ => by split <;> simp

private lemma picks_total (a : Acts m n) : ∑ j, picks j a = n := by
  unfold picks
  rw [sum_comm]
  simp

private lemma picks_le (a : Acts m n) (j : Fin m) : picks j a ≤ n := by
  rw [← picks_total a]
  exact single_le_sum (fun j _ => pick_nonneg a j) (mem_univ _)

private lemma count_nonneg {μ : Fin m → ℝ} (hm : innerMeans μ) (π : PathPolicy m)
    (n : ℕ) (j : Fin m) : 0 ≤ pathCount μ π n j := by
  rw [← ev_picks]
  exact (ev_const μ π n 0).symm.le.trans (ev_mono hm π fun a _ => pick_nonneg a j)

private lemma positiveRatio {μ ν : Fin m → ℝ} (hm : innerMeans μ) (hn : innerMeans ν)
    (a : Acts m n) (z : DataRows m n) : 0 < ratio μ ν a z :=
  prod_pos fun _ _ => div_pos (goodCoin hn _ _) (goodCoin hm _ _)

private lemma logMean {μ ν : Fin m → ℝ} (hm : innerMeans μ) (hn : innerMeans ν)
    (π : PathPolicy m) (n : ℕ) (j : Fin m) (same : ∀ i, i ≠ j → ν i = μ i) :
    ev μ π n (fun a z => Real.log (ratio μ ν a z)) =
      -(entropy (μ j) (ν j) * pathCount μ π n j) := by
  let D := entropy (μ j) (ν j)
  let w (i : Fin m) (u : Obs m) :=
    Real.log (bern (ν i) (u i) / bern (μ i) (u i)) + D * (if i = j then 1 else 0)
  have hw (i : Fin m) : ∑ u, trial μ u * w i u = 0 := by
    by_cases h : i = j
    · subst i
      unfold w
      rw [integrateRow μ j (fun b =>
        Real.log (bern (ν j) b / bern (μ j) b) + D * (if j = j then 1 else 0))]
      simp only [Fintype.sum_bool,bern,ite_true,Bool.false_eq_true,ite_false,mul_one,D,entropy]
      have a := (hm j).1.ne'
      have b := (hn j).1.ne'
      have c := (sub_pos.mpr (hm j).2).ne'
      have d := (sub_pos.mpr (hn j).2).ne'
      rw [Real.log_div b a,Real.log_div d c,Real.log_div a b,Real.log_div c d]
      ring
    · have h0 (u : Obs m) : w i u = 0 := by
        simp [w,h,same i h,div_self (goodCoin hm i (u i)).ne']
      simp [h0]
  have hc := centered μ π n w hw
  have decomp : (fun (a : Acts m n) (z : DataRows m n) => ∑ t, w (a t) (z t)) =
      (fun a z => Real.log (ratio μ ν a z)) + D •
        (fun (a : Acts m n) (_ : DataRows m n) => picks j a) := by
    funext a z
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,ratio,picks,mul_sum]
    rw [Real.log_prod (fun i _ => (div_pos (goodCoin hn _ _) (goodCoin hm _ _)).ne')]
    simp only [w,sum_add_distrib]
  rw [decomp, map_add, map_smul, ev_picks,smul_eq_mul] at hc
  exact eq_neg_of_add_eq_zero_left hc

private lemma total_counts (μ : Fin m → ℝ) (π : PathPolicy m) (n : ℕ) :
    ∑ i, pathCount μ π n i = (n:ℝ) := by
  simp_rw [← ev_picks]
  rw [← map_sum]
  have eq : (∑ j : Fin m, fun (a : Acts m n) (_ : DataRows m n) => picks j a) =
      (fun _ _ => (n:ℝ)) := by
    funext a z
    rw [Finset.sum_apply,Finset.sum_apply,picks_total]
  rw [eq,ev_const]

private lemma tangentBound (r c t α : ℝ) (hr : 0 < r)
    (ht : 0 < t) (hc : 0 ≤ c) (hct : c ≤ t) :
    Real.log r ≤ (α - 1) * Real.log t +
      ((1 - α) * Real.log t / t) * c + (1/t^α) * (r * (t - c)) + r := by
  have hp := Real.rpow_pos_of_pos ht α
  have u := Real.log_le_sub_one_of_pos (div_pos (mul_pos hr ht) hp)
  rw [Real.log_div (mul_pos hr ht).ne' hp.ne',Real.log_mul hr.ne' ht.ne',Real.log_rpow ht] at u
  have v := Real.log_le_sub_one_of_pos hr
  have l := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr hct)
  have q := mul_le_mul_of_nonneg_left v hc
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,mul_add,mul_add]
  rw [← mul_assoc t (_ / t) c,mul_div_cancel₀ _ ht.ne']
  have hrc : c*r ≤ t*r := mul_le_mul_of_nonneg_right hct hr.le
  simp only [div_eq_mul_inv] at l ⊢
  linarith

private lemma changeBound {μ ν : Fin m → ℝ} (hm : innerMeans μ) (hn : innerMeans ν)
    (π : PathPolicy m) (j : Fin m) (same : ∀ i, i ≠ j → ν i = μ i)
    (n : ℕ) (ht : 0 < (n:ℝ)) (α : ℝ) :
    -(entropy (μ j) (ν j) * pathCount μ π n j) ≤ (α-1)*Real.log n +
      ((1-α)*Real.log n / n) * pathCount μ π n j +
      (1/(n:ℝ)^α) * ((n:ℝ) - pathCount ν π n j) + 1 := by
  have miss : ev μ π n (fun (a : Acts m n) (z : DataRows m n) => ratio μ ν a z * ((n:ℝ)-picks j a)) =
      (n:ℝ) - pathCount ν π n j := by
    have eq := tilted μ ν hm π n (fun h => (n:ℝ) - picks j (fun t => (h t).1))
    refine eq.trans ?_
    conv_rhs => rw [← ev_picks,← ev_const ν π n (n:ℝ),← map_sub]
    rfl
  have unit : ev μ π n (fun (a : Acts m n) (z : DataRows m n) => ratio μ ν a z) = 1 := by
    simpa only [mul_one,ev_const] using tilted μ ν hm π n (fun _ => 1)
  let g : Acts m n → DataRows m n → ℝ :=
    (fun (_ : Acts m n) (_ : DataRows m n) => (α-1)*Real.log n) +
    ((1-α)*Real.log n / n) • (fun (a : Acts m n) (_ : DataRows m n) => picks j a) +
    (1/(n:ℝ)^α) • (fun (a : Acts m n) (z : DataRows m n) => ratio μ ν a z * ((n:ℝ)-picks j a)) +
    (fun (a : Acts m n) (z : DataRows m n) => ratio μ ν a z)
  rw [← logMean hm hn π n j same]
  refine le_trans (ev_mono hm π (g := g) (fun a z =>
    tangentBound _ _ _ _ (positiveRatio hm hn a z) ht (pick_nonneg a j) (picks_le a j))) ?_
  unfold g
  rw [map_add,map_add,map_add,map_smul,map_smul,ev_const,ev_picks,miss,unit]
  exact le_rfl

private lemma miss_small {ν : Fin m → ℝ} (hn : innerMeans ν)
    {π : PathPolicy m} (hp : IsConsistent π) (j : Fin m)
    (higher : ∀ i, i ≠ j → ν i < ν j) {α : ℝ} (ha : 0 < α) :
    Tendsto (fun n : ℕ => ((n:ℝ) - pathCount ν π n j)/(n:ℝ)^α) atTop (𝓝 0) := by
  have aux := tendsto_finsetSum (f:=fun i n => pathCount ν π n i/(n:ℝ)^α)
    (a := fun _ => (0:ℝ)) (univ.erase j) (fun i hi =>
      hp ν (fun k => ⟨(hn k).1.le,(hn k).2.le⟩) i
        ⟨j,higher i (mem_erase.mp hi).1⟩ α ha)
  simpa only [sum_erase_eq_sub (mem_univ j),← sum_div,total_counts,sum_const_zero,sub_zero,sub_div] using aux

private lemma force_count (d D c t u R α : ℝ)
    (hc : 0 ≤ c) (_ht : 0 < t) (hu : 0 < u) (hd : 0 < d)
    (hs : max D 0 < d * ((1-α) * (1-c/t) - (R+1)/u))
    (ineq : -(D*c) ≤ (α-1)*u + ((1-α)*u/t)*c + R + 1) :
    u/d ≤ c := by
  have hR : (1-α) * (1-c/t) - (R+1)/u ≤ D*c/u := by
    rw [sub_le_iff_le_add]
    rw [← add_div,le_div_iff₀ hu]
    simp only [div_eq_mul_inv] at ineq ⊢
    linarith
  have hdD : max D 0 < d*(D*c/u) := hs.trans_le (mul_le_mul_of_nonneg_left hR hd.le)
  rw [← mul_div_assoc,lt_div_iff₀ hu] at hdD
  have hD : 0 < D := by
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos hd.le (mul_nonpos_of_nonpos_of_nonneg hn hc)
    exact (not_lt_of_ge h) ((mul_nonneg (le_max_right _ _) hu.le).trans_lt hdD)
  rw [max_eq_left hD.le] at hdD
  rw [div_le_iff₀ hd]
  apply le_of_mul_le_mul_left _ hD
  linarith

private lemma one_arm {μ ν : Fin m → ℝ} (hm : innerMeans μ) (hn : innerMeans ν)
    {π : PathPolicy m} (hp : IsConsistent π) (j : Fin m)
    (poor : ∃ i, μ j < μ i) (higher : ∀ i, i ≠ j → ν i < ν j)
    (same : ∀ i, i ≠ j → ν i = μ i)
    {d : ℝ} (hd : 0 < d) (gap : entropy (μ j) (ν j) < d) :
    ∀ᶠ (n : ℕ) in atTop, Real.log n / d ≤ pathCount μ π n j := by
  let D := entropy (μ j) (ν j)
  obtain ⟨s,ns,ls⟩ := exists_between
    (show max D 0 / d < 1 by rw [div_lt_iff₀ hd,one_mul]; exact max_lt gap hd)
  let α := 1-s
  have ha : 0 < α := sub_pos.mpr ls
  have bound : max D 0 < d * (1-α) := by
    rw [mul_comm,show 1-α = s by unfold α;ring]
    exact (div_lt_iff₀ hd).mp ns
  have base : Tendsto (fun n : ℕ => pathCount μ π n j / (n:ℝ)) atTop (𝓝 0) := by
    simpa using hp μ (fun i => ⟨(hm i).1.le,(hm i).2.le⟩) j poor 1 one_pos
  have logGrow : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let R (n : ℕ) := ((n:ℝ) - pathCount ν π n j)/(n:ℝ)^α
  have miss : Tendsto R atTop (𝓝 0) := miss_small hn hp j higher ha
  have lower : Tendsto (fun n : ℕ => d * ((1-α)*(1-pathCount μ π n j/(n:ℝ)) -
        (R n+1)/Real.log n)) atTop (𝓝 (d*(1-α))) := by
    have a := (miss.add_const 1).div_atTop logGrow
    simpa only [sub_zero,mul_one] using
      (((base.const_sub 1).const_mul (1-α)).sub a).const_mul d
  filter_upwards [lower.eventually_const_lt bound, logGrow.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop 0] with n hs hu ht
  have ht' : 0 < (n:ℝ) := by exact_mod_cast ht
  apply force_count d D _ (n:ℝ) _ (R n) α (count_nonneg hm π n j) ht' hu hd hs
  simpa only [D,R,one_div,div_eq_mul_inv,mul_comm,one_mul] using changeBound hm hn π j same n ht' α

private lemma meanPay (μ : Fin m → ℝ) (i : Fin m) :
    (∑ u, trial μ u * (if u i then (1:ℝ) else 0)) = μ i := by
  rw [integrateRow μ i (fun b => if b then (1:ℝ) else 0)]
  simp [bern]

private lemma regret (K : ℕ) (hK : 0 < K) (Δ : ℝ) (π : PathPolicy m) (n : ℕ)
    (j : Fin m) (hj : j.val = 0) :
    pathRegret K (pathMean K m Δ) π n =
      Δ * ∑ i ∈ univ.erase j, pathCount (pathMean K m Δ) π n i := by
  let μ := pathMean K m Δ
  let pay (i : Fin m) (u : Obs m) := (K:ℝ) * (if u j then (1:ℝ) else 0) -
    (K:ℝ) * (if u i then (1:ℝ) else 0)
  let w (i : Fin m) (u : Obs m) := pay i u - Δ * (if i = j then 0 else 1)
  have hw (i : Fin m) : ∑ u, trial μ u * w i u = 0 := by
    unfold w pay
    simp only [mul_sub,sum_sub_distrib,mul_left_comm (trial μ _) (K:ℝ),
      ← mul_sum,meanPay,← sum_mul,rowOne]
    by_cases hij : i = j
    · simp [hij]
    · have h0 : i.val ≠ 0 := fun hv => hij (Fin.ext (hv.trans hj.symm))
      simp [μ,pathMean,hj,h0,hij]
      field_simp
      ring
  have hc := centered μ π n w hw
  have miss (a : Acts m n) :
      ∑ t, (if a t = j then (0:ℝ) else 1) = (n:ℝ)-picks j a := by
    unfold picks
    conv_rhs => lhs; rw [show (n:ℝ) = ∑ _ : Fin n, (1:ℝ) by simp]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by split <;> simp
  let R : Acts m n → DataRows m n → ℝ := fun a z => ∑ t, pay (a t) (z t)
  have dr : (fun (a : Acts m n) (z : DataRows m n) => ∑ t, w (a t) (z t)) =
      R - Δ • ((fun (_ : Acts m n) (_ : DataRows m n) => (n:ℝ)) -
        (fun (a : Acts m n) (_ : DataRows m n) => picks j a)) := by
    funext a z
    simp only [w,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,R,sum_sub_distrib,← mul_sum,miss]
  rw [dr,map_sub,map_smul,map_sub,smul_eq_mul,ev_const,ev_picks] at hc
  have reward (u : Obs m) :
      (∑ i : Fin m, if i.val = 0 ∧ u i then (1:ℝ) else 0) = (if u j then 1 else 0) := by
    rw [sum_eq_single j]
    · simp [hj]
    · intro i _ hi
      have h0 : i.val ≠ 0 := fun h => hi (Fin.ext (h.trans hj.symm))
      simp [h0]
    · simp
  rw [sum_erase_eq_sub (mem_univ _),total_counts,← show ev μ π n R =
      Δ * ((n:ℝ)-pathCount μ π n j) from sub_eq_zero.mp hc]
  unfold pathRegret
  simp_rw [reward]
  rfl

theorem solution : Audit.A8991.claim_10 := by
  intro L K Δ hK hL hdvd hp hs π hπ
  let m := L/K
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hL hdvd) hK
  let j : Fin m := ⟨0,hm⟩
  have hD : 0 < Δ := by
    by_contra! hu
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hu (by positivity))) hp
  let δ := Δ/(K:ℝ)
  let d := 4*δ^2
  have hd : 0 < d := by unfold d δ; positivity
  let μ := pathMean K m Δ
  have base : innerMeans μ := by
    intro i
    unfold μ pathMean
    split <;> constructor <;> linarith
  obtain ⟨q,hq,hq1,gap⟩ := nearbyBetterMean hp hs
  have all : ∀ᶠ (n:ℕ) in atTop, ∀ i : Fin m, i ≠ j →
      Real.log n/d ≤ pathCount μ π n i := by
    rw [Filter.eventually_all]
    intro i
    by_cases e : i = j
    · exact Eventually.of_forall fun _ h => False.elim (h e)
    have h0 : i.val ≠ 0 := fun h => e (Fin.ext h)
    let ν (t : Fin m) := if t=i then q else μ t
    have alt : innerMeans ν := by
      intro t
      unfold ν
      split
      · exact ⟨by linarith,hq1⟩
      · exact base t
    have hi : μ i = 1/2-Δ/K := ite_eq_right h0
    have change : ν i = q := by simp [ν]
    have hiq : entropy (μ i) (ν i) < d := by rw [hi,change];exact gap
    have higher (t : Fin m) (ht : t ≠ i) : ν t < ν i := by
      rw [show ν t = μ t from ite_eq_right ht,change]
      unfold μ pathMean
      split <;> linarith
    have poor : ∃ j, μ i < μ j := by
      refine ⟨j,?_⟩
      rw [hi,show μ j = 1/2 from ite_eq_left rfl]
      linarith
    exact (one_arm base alt hπ i poor higher (fun t ht => ite_eq_right ht) hd hiq).mono
      (fun n h _ => h)
  refine Filter.le_liminf_of_le (h := ?_)
  have logGrow : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [all,logGrow.eventually (eventually_gt_atTop 0)] with n hh hl
  change 0 < Real.log n at hl
  rw [EReal.coe_le_coe_iff,le_div_iff₀ hl,regret K hK Δ π n j rfl]
  calc
    _ = Δ * ∑ _i ∈ univ.erase j, Real.log n / d := by
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
        Fintype.card_fin,Nat.cast_sub hm,Nat.cast_one]
      have hmul : (m:ℝ)*K=L := by exact_mod_cast Nat.div_mul_cancel hdvd
      unfold d δ
      field_simp
      rw [← hmul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum fun i hi => hh i (mem_erase.mp hi).1) hD.le

end Sub.S11310
