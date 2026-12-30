import Audit.A10265
import Audit.A10265s7
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11243

open Filter Set Metric
open scoped Topology
open Audit.A10265s7

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem uniformZ (F : E → E) (K : Set E) (hK : IsCompact K)
    (hf : ContDiff ℝ 1 F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∃ v : ℝ → E, v 0 = x ∧
      ∀ t ∈ Icc (0:ℝ) δ, HasDerivAt v (F (v t)) t := by
  let G := fun (x : E) (δ : ℝ) => ∃ v : ℝ → E, v 0 = x ∧
    ∀ t ∈ Icc (0:ℝ) δ, HasDerivAt v (F (v t)) t
  have shrink (x : E) (a b : ℝ) (h : a ≤ b) : G x b → G x a := by
    rintro ⟨v,r,d⟩
    exact ⟨v,r,fun t ht => d t ⟨ht.1,ht.2.trans h⟩⟩
  refine hK.induction_on (p := fun T => ∃ δ, 0 < δ ∧ ∀ x ∈ T, G x δ)
    ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro A B incl ⟨δ,h,d⟩
    exact ⟨δ,h,fun x hx => d x (incl hx)⟩
  · rintro A B ⟨a,ha,da⟩ ⟨b,hb,db⟩
    refine ⟨min a b,lt_min ha hb,?_⟩
    rintro x (hx|hx)
    · exact shrink x _ a (min_le_left _ _) (da x hx)
    · exact shrink x _ b (min_le_right _ _) (db x hx)
  · intro x _
    obtain ⟨r,hr,ε,hε,H⟩ :=
      (hf.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    refine ⟨closedBall x r,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hr),ε/2,by linarith,?_⟩
    intro y hy
    obtain ⟨v,ini,d⟩ := H y hy
    refine ⟨v,ini,fun t ht => d t ?_⟩
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem spliceZ (F : E → E) (a d : ℝ) (ha : 0 ≤ a)
    (f g : ℝ → E) (hf : ∀ t ∈ Icc (0:ℝ) a, HasDerivAt f (F (f t)) t)
    (hg : ∀ t ∈ Icc (0:ℝ) d, HasDerivAt g (F (g t)) t)
    (h0 : g 0 = f a) (hd : 0 ≤ d) :
    ∃ v : ℝ → E, (∀ t ≤ a, v t = f t) ∧
      ∀ t ∈ Icc (0:ℝ) (a+d), HasDerivAt v (F (v t)) t := by
  let w := fun t => g (t-a)
  have hw (t : ℝ) (hl : a ≤ t) (hu : t ≤ a+d) : HasDerivAt w (F (w t)) t := by
    have dr := hg (t-a) ⟨sub_nonneg.mpr hl,by linarith⟩
    have inner : HasDerivAt (fun z : ℝ => z-a) 1 t := (hasDerivAt_id' t).sub_const a
    simpa only [Function.comp_def,one_smul,w] using dr.scomp t inner
  let v := fun t => if t ≤ a then f t else w t
  have vl (t) (ht : t ≤ a) : v t = f t := by simp [v,ht]
  have vr (t) (ht : a ≤ t) : v t = w t := by
    rcases ht.eq_or_lt with e|h
    · subst t
      simp [v,w,h0]
    · simp [v,not_le.mpr h]
  refine ⟨v,vl,?_⟩
  intro t ht
  rcases lt_trichotomy t a with h|rfl|h
  · rw [vl t h.le]
    exact (hf t ⟨ht.1,h.le⟩).congr_of_eventuallyEq
      ((eventually_lt_nhds h).mono (fun z hz => vl z hz.le))
  · have hl : HasDerivWithinAt v (F (v t)) (Iic t) t := by
      rw [vl t le_rfl]
      exact (hf t ⟨ha,le_rfl⟩).hasDerivWithinAt.congr vl (vl t le_rfl)
    have hr : HasDerivWithinAt v (F (v t)) (Ici t) t := by
      rw [vr t le_rfl]
      exact (hw t le_rfl (by linarith)).hasDerivWithinAt.congr vr (vr t le_rfl)
    have hu : Iic t ∪ Ici t = univ := by ext z; simp
    exact hasDerivWithinAt_univ.mp (hu ▸ hl.union hr : HasDerivWithinAt v (F (v t)) univ t)
  · rw [vr t h.le]
    exact (hw t h.le ht.2).congr_of_eventuallyEq
      ((eventually_gt_nhds h).mono (fun z hz => vr z hz.le))

theorem globalZ (F : E → E) (x : E) (K : Set E) (hK : IsCompact K) (hx : x ∈ K)
    (hf : ContDiff ℝ 1 F) (inv : ∀ (b : ℝ), 0 ≤ b → ∀ f : ℝ → E, f 0 = x →
      (∀ t ∈ Icc (0:ℝ) b, HasDerivAt f (F (f t)) t) → f b ∈ K) :
    ∃ w : ℝ → E, w 0 = x ∧ ∀ t : ℝ, 0 ≤ t → HasDerivAt w (F (w t)) t := by
  obtain ⟨δ,hδ,localF⟩ := uniformZ F K hK hf
  let time (i : ℕ) := (i:ℝ)*δ
  have nz (i) : 0 ≤ time i := by unfold time; positivity
  have tm : Monotone time := fun i j h =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hδ.le
  let P (i : ℕ) (v : ℝ → E) := v 0 = x ∧ ∀ t ∈ Icc (0:ℝ) (time i), HasDerivAt v (F (v t)) t
  have base : ∃ v, P 0 v := by
    obtain ⟨v,hv,d⟩ := localF x hx
    refine ⟨v,hv,fun t ht => d t ⟨ht.1,?_⟩⟩
    exact ht.2.trans (by simpa [time] using hδ.le)
  have step (i) (v : {v // P i v}) : ∃ w : {w // P (i+1) w}, ∀ t ≤ time i, w.val t = v.val t := by
    obtain ⟨g,hg,dg⟩ := localF _ (inv _ (nz i) _ v.property.1 v.property.2)
    obtain ⟨w,hw,dw⟩ := spliceZ F (time i) δ (nz i) _ _ v.property.2 dg hg hδ.le
    have e : time (i+1) = time i + δ := by simp [time,add_mul]
    exact ⟨⟨w,(hw 0 (nz i)).trans v.property.1,by rw [e]; exact dw⟩,hw⟩
  obtain ⟨v0,h0⟩ := base
  let path : (i : ℕ) → {v // P i v} :=
    Nat.rec (motive := fun i => {v // P i v}) ⟨v0,h0⟩ (fun i v => (step i v).choose)
  have stable (i j : ℕ) (t : ℝ) (ht : t ≤ time i) (hij : i ≤ j) :
      (path j).val t = (path i).val t := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j h ij =>
      exact ((step j (path j)).choose_spec t (ht.trans (tm h))).trans ij
  have cover (t : ℝ) : ∃ i : ℕ, t < time i := by
    obtain ⟨i,h⟩ := exists_nat_gt (t/δ)
    exact ⟨i,(div_lt_iff₀ hδ).mp h⟩
  let w := fun t => (path (cover t).choose).val t
  have same (i : ℕ) (t : ℝ) (h : t ≤ time i) : w t = (path i).val t := by
    have ht := (cover t).choose_spec.le
    rcases le_total i (cover t).choose with le|le
    · exact stable _ _ _ h le
    · exact (stable _ _ _ ht le).symm
  refine ⟨w,(path (cover 0).choose).property.1,?_⟩
  intro t ht
  obtain ⟨i,hi⟩ := cover t
  rw [same i t hi.le]
  exact ((path i).property.2 t ⟨ht,hi.le⟩).congr_of_eventuallyEq
    ((eventually_lt_nhds hi).mono fun z hz => same i z hz.le)

abbrev stateZ (n h : ℕ) := Bool → Fin n → Fin h → ℝ
variable {n h : ℕ}

noncomputable def driveZ (x : stateZ n h) : stateZ n h :=
  fun b i j => ∑ l, x (!b) l j * (-vecDot (x (!b) l) (x b i))

theorem smoothZ : ContDiff ℝ 1 (driveZ (n := n) (h := h)) := by
  refine contDiff_pi.mpr (fun b => contDiff_pi.mpr (fun i => contDiff_pi.mpr (fun j => ?_)))
  simp only [driveZ,vecDot]
  fun_prop

noncomputable def rowEnergyZ (x : stateZ n h) (b : Bool) (i : Fin n) : ℝ :=
  ∑ j, x b i j ^ 2

theorem rowNegZ (w : ℝ → stateZ n h) (t : ℝ)
    (hw : HasDerivAt w (driveZ (w t)) t) (b : Bool) (i : Fin n) :
    ∃ r ≤ (0 : ℝ), HasDerivAt (fun z => rowEnergyZ (w z) b i) r t := by
  have d (j : Fin h) : HasDerivAt (fun z => (w z b i j)^2)
      (2 * w t b i j * driveZ (w t) b i j) t := by
    have q := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_pi.mp hw b) i) j
    simp only [pow_two]
    rw [show 2 * w t b i j * driveZ (w t) b i j =
      driveZ (w t) b i j * w t b i j + w t b i j * driveZ (w t) b i j by ring]
    exact q.mul q
  refine ⟨∑ j, 2 * w t b i j * driveZ (w t) b i j,?_,
    HasDerivAt.fun_sum (A := fun j z => (w z b i j)^2) (fun j _ => d j)⟩
  simp only [driveZ,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nonpos (fun l _ => ?_)
  have eq : (∑ j, 2 * w t b i j * (w t (!b) l j * (-vecDot (w t (!b) l) (w t b i)))) =
      -2 * vecDot (w t (!b) l) (w t b i) ^ 2 := by
    rw [sq, ← mul_assoc]
    conv_rhs => lhs; rhs; unfold vecDot
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [eq]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

theorem runZ (x : stateZ n h) : ∃ w : ℝ → stateZ n h, w 0 = x ∧
    ∀ t : ℝ, 0 ≤ t → HasDerivAt w (driveZ (w t)) t := by
  let R := ∑ b, ∑ i, rowEnergyZ x b i
  have en (z : stateZ n h) (b i) : 0 ≤ rowEnergyZ z b i :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hr : 0 ≤ R := Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun i _ => en x b i))
  let K := closedBall (0 : stateZ n h) (R+1)
  have inK (z : stateZ n h) (q : ∀ b i, rowEnergyZ z b i ≤ rowEnergyZ x b i) : z ∈ K := by
    have hp : 0 ≤ R + 1 := by linarith
    simp only [K,mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hp]
    intro b i j
    have e : z b i j ^ 2 ≤ R := calc
      _ ≤ rowEnergyZ z b i := Finset.single_le_sum
        (f := fun k => z b i k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ _ := q b i
      _ ≤ ∑ k, rowEnergyZ x b k := Finset.single_le_sum (f := rowEnergyZ x b)
        (fun k _ => en x b k) (Finset.mem_univ i)
      _ ≤ _ := Finset.single_le_sum (f := fun c => ∑ k, rowEnergyZ x c k)
        (fun c _ => Finset.sum_nonneg (fun k _ => en x c k)) (Finset.mem_univ b)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (z b i j - 1),sq_nonneg (z b i j + 1)]
  refine globalZ driveZ x K (isCompact_closedBall _ _) (inK x (fun _ _ => le_rfl)) smoothZ ?_
  intro T hT w ini hw
  apply inK
  intro b i
  let g := fun t => rowEnergyZ (w t) b i
  have dec (t) (ht : t ∈ Icc (0:ℝ) T) : ∃ r ≤ (0:ℝ), HasDerivAt g r t :=
    rowNegZ w t (hw t ht) b i
  have diff (t) (ht : t ∈ Icc (0:ℝ) T) : DifferentiableAt ℝ g t :=
    (dec t ht).choose_spec.2.differentiableAt
  have ant : AntitoneOn g (Icc (0:ℝ) T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => (diff t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (diff t (interior_subset ht)).differentiableWithinAt
    · intro t ht
      obtain ⟨r,h,d⟩ := dec t (interior_subset ht)
      rw [d.deriv]
      exact h
  have e := ant (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simpa only [g,ini] using e

open Matrix
open scoped Matrix
abbrev MZ (p q : ℕ) := Matrix (Fin p) (Fin q) ℝ

def colZ (x : stateZ n h) : MZ h n := Matrix.of fun j i => x false i j
def rowZ (x : stateZ n h) : MZ n h := Matrix.of fun i j => x true i j

theorem flowZ (A : MZ h n) (B : MZ n h) :
    ∃ (u : ℝ → MZ h n) (v : ℝ → MZ n h), u 0 = A ∧ v 0 = B ∧
      ∀ t : ℝ, 0 ≤ t →
       (∀ i j, HasDerivAt (fun z => u z i j) (matrixRhsA 0 (u t) (v t) i j) t) ∧
       (∀ i j, HasDerivAt (fun z => v z i j) (matrixRhsB 0 (u t) (v t) i j) t) := by
  let x : stateZ n h := fun b i j => if b then B i j else A j i
  obtain ⟨w,h0,d⟩ := runZ x
  refine ⟨fun z => colZ (w z), fun z => rowZ (w z),by simp only [h0]; rfl, by simp only [h0]; rfl,?_⟩
  intro t ht
  have D (b : Bool) (i : Fin n) (j : Fin h) :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_pi.mp (d t ht) b) i) j
  constructor
  · intro i j
    have e : matrixRhsA (0 : MZ n n) (colZ (w t)) (rowZ (w t)) i j =
        driveZ (w t) false j i := by
      simp [matrixRhsA,driveZ,rowZ,colZ,Matrix.mul_apply,vecDot]
    rw [e]
    exact D false j i
  · intro i j
    have e : matrixRhsB (0 : MZ n n) (colZ (w t)) (rowZ (w t)) i j =
        driveZ (w t) true i j := by
      simp [matrixRhsB,driveZ,rowZ,colZ,Matrix.mul_apply,vecDot,mul_comm]
    rw [e]
    exact D true i j

theorem coreZ (H : Audit.A10265s7.claim_1) (hn : 0 < n) (hh : 0 < h)
    (A : MZ h n) (B : MZ n h) (i : Fin n) (j : Fin h) :
    matrixRhsA (0 : MZ n n) A B j i = modeRhsA 0 A B i j ∧
    matrixRhsB (0 : MZ n n) A B i j = modeRhsB 0 A B i j := by
  let x := fun p k : Fin n => (1 : MZ n n) p k
  let y := fun _ _ : Fin n => (0 : ℝ)
  have xid : inputCorr x = 1 := by
    change (1 : MZ n n)ᵀ * 1 = 1
    simp
  have yid : corr31 x y = ((1 : MZ n n) * 0) * (1 : MZ n n)ᵀ := by
    ext p k
    simp [corr31,y]
  obtain ⟨u,v,hA,hB,step⟩ := flowZ A B
  have ha (t) : changeA (u t) (1 : MZ n n) = u t := by simp [changeA]
  have hb (t) : changeB (1 : MZ n n) (v t) = v t := by simp [changeB]
  have hs : ∀ t : ℝ, 0 ≤ t →
      (∀ i j, HasDerivAt (fun z => tauOf 1 * changeA (u z) (1 : MZ n n) i j)
        (matrixRhsA (0 : MZ n n) (changeA (u t) 1) (changeB 1 (v t)) i j) t) ∧
      (∀ i j, HasDerivAt (fun z => tauOf 1 * changeB (1 : MZ n n) (v z) i j)
        (matrixRhsB (0 : MZ n n) (changeA (u t) 1) (changeB 1 (v t)) i j) t) := by
    simpa only [ha,hb,tauOf,div_one,one_mul] using step
  have h' := H n h n n hn hh hn hn x y xid 1 0 1
    (by simp) (by simp) (by simp) (by simp) yid (by simp)
    (by intro a; simp [diagVal,a.isLt]) (by intro a b _; simp [diagVal,a.isLt,b.isLt])
    1 one_pos u v hs 0 le_rfl
  have ha' := (hs 0 le_rfl).1 j i |>.unique (h'.1 i j)
  have hb' := (hs 0 le_rfl).2 i j |>.unique (h'.2 i j)
  simpa [changeA,changeB,hA,hB] using And.intro ha' hb'

theorem erasedZ (i : Fin n) (f : Fin n → ℝ) :
    (∑ l : Fin n, if l.val ≠ i.val then f l else 0) =
    ∑ l ∈ Finset.univ.erase i, f l := by
  have u : (Finset.univ.filter (fun l : Fin n => l.val ≠ i.val)) = Finset.univ.erase i := by
    ext l
    simp [Fin.ext_iff]
  rw [← Finset.sum_filter,u]

theorem extractZ (H : Audit.A10265s7.claim_1) : Audit.A10265.claim_7 := by
  intro n h s A B i j
  obtain ⟨ha,hb⟩ := coreZ H (Nat.zero_lt_of_lt i.isLt) (Nat.zero_lt_of_lt j.isLt) A B i j
  have qa (l : Fin n) : vecDot (colVec A i) (rowVec B l) = (B*A) l i := by
    simp [vecDot,colVec,rowVec,Matrix.mul_apply,mul_comm]
  have qb (l : Fin n) : vecDot (rowVec B i) (colVec A l) = (B*A) i l := by
    simp [vecDot,colVec,rowVec,Matrix.mul_apply]
  simp only [modeRhsA,modeRhsB,rowAt,colAt,diagVal,dite_eq_left i.isLt,Matrix.zero_apply,qa,qb] at ha hb
  rw [erasedZ i (fun l => rowVec B l j * (B*A) l i)] at ha
  rw [erasedZ i (fun l => colVec A l j * (B*A) i l)] at hb
  have baseA : Audit.A10265.leftF (diagonal s) A B j i =
      B i j * s i + matrixRhsA 0 A B j i := by
    simp [Audit.A10265.leftF,matrixRhsA,sub_eq_add_neg,Matrix.mul_add]
  have baseB : Audit.A10265.rightF (diagonal s) A B i j =
      s i * A j i + matrixRhsB 0 A B i j := by
    simp [Audit.A10265.rightF,matrixRhsB,sub_eq_add_neg,Matrix.add_mul]
  constructor
  · rw [baseA,ha]
    simp only [rowVec]
    ring
  · rw [baseB,hb]
    simp only [colVec]
    ring

variable {m : ℕ}

theorem columnZ (H : Audit.A10265.claim_7) (S : MZ m n) (A : MZ h n) (B : MZ m h)
    (off : ∀ i j, i.val ≠ j.val → S i j = 0) (i : Fin n) (j : Fin h) :
    matrixRhsA S A B j i = modeRhsA S A B i j := by
  have dot (l : Fin m) : vecDot (colVec A i) (rowVec B l) = (B*A) l i := by
    simp [vecDot,colVec,rowVec,Matrix.mul_apply,mul_comm]
  by_cases hi : i.val < m
  · let p : Fin m := ⟨i.val,hi⟩
    let s := fun _ : Fin m => S p i
    let X : MZ h m := Matrix.of fun z _ => A z i
    have xd (l : Fin m) : (B*X) l p = (B*A) l i := by simp [Matrix.mul_apply,X]
    have sd (l : Fin m) : diagonal s l p = S l i := by
      by_cases h0 : l = p
      · subst l; simp [s]
      · rw [diagonal_apply_ne _ h0,off l i (fun eq => h0 (Fin.ext eq))]
    have bridge : matrixRhsA S A B j i = Audit.A10265.leftF (diagonal s) X B j p := by
      unfold matrixRhsA Audit.A10265.leftF
      rw [Matrix.mul_apply,Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => by simp only [Matrix.sub_apply,xd,sd]
    rw [bridge,(H m h s X B p j).1]
    simp only [modeRhsA,rowAt,diagVal,dite_eq_left i.isLt,dite_eq_left hi,dot,xd]
    rw [erasedZ p (fun l => rowVec B l j * (B*A) l i)]
    rfl
  · have no (l : Fin m) : l.val ≠ i.val := by omega
    have z (l : Fin m) := off l i (no l)
    simp only [modeRhsA,rowAt,diagVal,dite_eq_left i.isLt,dite_eq_right hi,
      Pi.zero_apply,mul_zero,zero_sub,dot]
    unfold matrixRhsA
    rw [Matrix.mul_apply]
    simp [Matrix.sub_apply,z,rowVec,Finset.sum_neg_distrib,no]

theorem rowModeZ (H : Audit.A10265.claim_7) (S : MZ m n) (A : MZ h n) (B : MZ m h)
    (off : ∀ i j, i.val ≠ j.val → S i j = 0) (i : Fin m) (j : Fin h) :
    matrixRhsB S A B i j = modeRhsB S A B i j := by
  have dot (l : Fin n) : vecDot (rowVec B i) (colVec A l) = (B*A) i l := by
    simp [vecDot,colVec,rowVec,Matrix.mul_apply]
  have rev (l : Fin n) : vecDot (colVec A l) (rowVec B i) = (B*A) i l := by
    simp [vecDot,colVec,rowVec,Matrix.mul_apply,mul_comm]
  by_cases hi : i.val < n
  · let p : Fin n := ⟨i.val,hi⟩
    let s := fun _ : Fin n => S i p
    let X : MZ n h := Matrix.of fun _ z => B i z
    have xd (l : Fin n) : (X*A) p l = (B*A) i l := by simp [Matrix.mul_apply,X]
    have sd (l : Fin n) : diagonal s p l = S i l := by
      by_cases h0 : p = l
      · subst l; simp [s]
      · rw [diagonal_apply_ne _ h0,off i l (fun eq => h0 (Fin.ext eq))]
    have bridge : matrixRhsB S A B i j = Audit.A10265.rightF (diagonal s) A X p j := by
      unfold matrixRhsB Audit.A10265.rightF
      rw [Matrix.mul_apply,Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => by simp only [Matrix.sub_apply,xd,sd]
    rw [bridge,(H n h s A X p j).2]
    simp only [modeRhsB,colAt,diagVal,dite_eq_left hi,dite_eq_left i.isLt,dot,rev,xd]
    rw [erasedZ p (fun l => colVec A l j * (B*A) i l)]
    rfl
  · have no (l : Fin n) : l.val ≠ i.val := by omega
    have z (l : Fin n) := off i l (Ne.symm (no l))
    simp only [modeRhsB,colAt,diagVal,dite_eq_right hi,
      Pi.zero_apply,mul_zero,zero_sub,dot]
    unfold matrixRhsB
    rw [Matrix.mul_apply]
    simp [Matrix.sub_apply,z,colVec,Finset.sum_neg_distrib,no,mul_comm]

theorem pushZ (H : Audit.A10265.claim_7) : Audit.A10265s7.claim_1 := by
  intro a b c p _ _ _ _ x y _ U S V _ _ _ _ _ off _ _ rho _ W Q step t ht
  obtain ⟨l,r⟩ := step t ht
  constructor
  · intro i j
    rw [← columnZ H _ _ _ off]
    exact l j i
  · intro i j
    rw [← rowModeZ H _ _ _ off]
    exact r i j

theorem solution : Audit.A10265.claim_7 ↔ Audit.A10265s7.claim_1 :=
  ⟨pushZ,extractZ⟩

end Sub.S11243
