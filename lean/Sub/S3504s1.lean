import Mathlib
import Audit.A3504
import Audit.A3504s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3504s1

open MeasureTheory Audit.A3504 Audit.A3504s1

-- The statement concerns only the four conditional positive rates. A stratum
-- of mass zero in the table uses rate zero. Realize those same four rates
-- with positive strata before applying the measure-space statement.
private def bit : Bool → Fin 2 := fun b => if b then 1 else 0

private theorem cellSplit {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → Fin 2) (hf : Measurable f)
    {s : Set Ω} (hs : MeasurableSet s) :
    μ.real s = μ.real {w | f w = 0 ∧ w ∈ s} + μ.real {w | f w = 1 ∧ w ∈ s} := by
  let t := fun (k : Fin 2) => {w | f w = k ∧ w ∈ s}
  have d : Disjoint (t 0) (t 1) := by
    refine Set.disjoint_left.mpr ?_
    intro w x y
    exact zero_ne_one (x.1.symm.trans y.1)
  have m : MeasurableSet (t 1) := (hf (measurableSet_singleton 1)).inter hs
  have u : t 0 ∪ t 1 = s := by
    ext w
    simp only [t, Set.mem_union, Set.mem_setOf_eq, ← or_and_right]
    exact and_iff_right (show f w = 0 ∨ f w = 1 from by omega)
  exact (congrArg μ.real u.symm).trans (measureReal_union (μ := μ) d m)

private theorem commonRate {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (h a y : Ω → Fin 2) (mh : Measurable h) (ma : Measurable a)
    (my : Measurable y) (pos : HasPosAY μ a y) :
    SatisfiesEqualizedOdds μ h a y ↔
    ∀ j, condProbAY μ a y {w | h w = 1} 0 j = condProbAY μ a y {w | h w = 1} 1 j := by
  let d := fun (i j : Fin 2) => μ.real {w | a w = i ∧ y w = j}
  let c := fun (k i j : Fin 2) => μ.real {w | h w = k ∧ a w = i ∧ y w = j}
  have hd : ∀ i j, 0 < d i j := pos
  have row (j : Fin 2) : μ.real {w | y w = j} = d 0 j + d 1 j :=
    cellSplit μ a ma (my (measurableSet_singleton j))
  have col (k j : Fin 2) : μ.real {w | h w = k ∧ y w = j} = c k 0 j + c k 1 j := by
    have Z := cellSplit μ a ma ((mh (measurableSet_singleton k)).inter (my (measurableSet_singleton j)))
    change μ.real {w | h w = k ∧ y w = j} = μ.real {w | a w = 0 ∧ h w = k ∧ y w = j} +
        μ.real {w | a w = 1 ∧ h w = k ∧ y w = j} at Z
    rw [Z]
    simp only [c, and_left_comm]
  have tot (i j) : d i j = c 0 i j + c 1 i j :=
    cellSplit μ h mh ((ma (measurableSet_singleton i)).inter (my (measurableSet_singleton j)))
  change _ ↔ ∀ j, c 1 0 j / d 0 j = c 1 1 j / d 1 j
  constructor
  · intro H j
    have z : c 1 0 j * μ.real {w | y w = j} = μ.real {w | h w = 1 ∧ y w = j} * d 0 j := H j 1 0
    rw [row,col] at z
    rw [div_eq_div_iff (hd _ _).ne' (hd _ _).ne']
    linarith only [z]
  · intro H j k i
    have z := (div_eq_div_iff (hd 0 j).ne' (hd 1 j).ne').mp (H j)
    have e : c k 0 j * d 1 j = c k 1 j * d 0 j := by
      fin_cases k
      · have l : c 0 0 j = d 0 j - c 1 0 j := by linarith only [tot 0 j]
        have r : c 0 1 j = d 1 j - c 1 1 j := by linarith only [tot 1 j]
        change c 0 0 j * d 1 j = c 0 1 j * d 0 j
        rw [l,r]
        linarith only [z]
      · exact z
    change c k i j * μ.real {w | y w = j} = μ.real {w | h w = k ∧ y w = j} * d i j
    rw [row,col]
    rcases (show i = 0 ∨ i = 1 from by omega) with rfl | rfl <;> linarith only [e]

private theorem represent {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (h a y : Ω → Fin 2) (mh : Measurable h) (ma : Measurable a)
    (my : Measurable y) (pos : HasPosAY μ a y) (p : Predictor)
    (align : ∀ i j, condProbAY μ a y {w | h w = 1} (bit i) (bit j) =
      conditionalPositiveRate p i j) :
    ((SatisfiesEqualizedOdds μ h a y ↔ gammaA μ a y h 0 = gammaA μ a y h 1) ∧
     (SatisfiesEqualOpportunity μ h a y ↔ (gammaA μ a y h 0).2 = (gammaA μ a y h 1).2)) ↔
    ((EqualizedOdds p ↔ gamma p false = gamma p true) ∧
     (EqualOpportunity p ↔ (gamma p false).2 = (gamma p true).2)) := by
  have e (i : Bool) : gammaA μ a y h (bit i) = gamma p i :=
    Prod.ext (align i false) (align i true)
  have o : SatisfiesEqualOpportunity μ h a y ↔ EqualOpportunity p :=
    by
      constructor
      · intro t
        exact (align false true).symm.trans (t.trans (align true true))
      · intro t
        exact (align false true).trans (t.trans (align true true).symm)
  have f : SatisfiesEqualizedOdds μ h a y ↔ EqualizedOdds p := by
    rw [commonRate μ h a y mh ma my pos]
    constructor
    · intro H j
      exact (align false j).symm.trans ((H (bit j)).trans (align true j))
    · intro H j
      obtain ⟨k, rfl⟩ : ∃ k, bit k = j := by
        fin_cases j
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
      exact (align false k).trans ((H k).trans (align true k).symm)
  have e0 : gammaA μ a y h 0 = gamma p false := e false
  have e1 : gammaA μ a y h 1 = gamma p true := e true
  rw [e0,e1,o,f]

private theorem bounds (p : Predictor) (i j : Bool) :
    conditionalPositiveRate p i j ∈ Set.Icc (0:ℝ) 1 := by
  unfold conditionalPositiveRate
  rw [Fintype.sum_bool]
  dsimp only
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · rename_i ne
    have l := p.joint_nonneg i j true
    have r := p.joint_nonneg i j false
    refine ⟨div_nonneg l (add_nonneg l r), (div_le_iff₀ ?_).mpr ?_⟩
    · exact lt_of_le_of_ne (add_nonneg l r) (Ne.symm ne)
    · linarith

private noncomputable def discrete {A : Type} [Fintype A] [MeasurableSpace A]
    (f : A → ℝ) : Measure A :=
  Measure.sum fun a => ENNReal.ofReal (f a) • Measure.dirac a

private theorem discreteAtom {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (f : A → ℝ) (a : A) :
    discrete f {a} = ENNReal.ofReal (f a) := by
  classical
  rw [discrete,Measure.sum_apply_of_countable,tsum_fintype,Finset.sum_eq_single a]
  · simp
  · intro x _ h
    simp [Measure.dirac_apply,h]
  · simp

private theorem discreteProb {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {f : A → ℝ} (pos : ∀ a, 0 ≤ f a) (total : ∑ a, f a = 1) :
    IsProbabilityMeasure (discrete f) := by
  constructor
  rw [discrete,Measure.sum_apply_of_countable,tsum_fintype]
  calc
    _ = ∑ a, ENNReal.ofReal (f a) := by
      apply Finset.sum_congr rfl
      intro _ _
      simp
    _ = 1 := by rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => pos x),total,ENNReal.ofReal_one]

private theorem toTable (H : Audit.A3504.claim_1) : Audit.A3504s1.claim_1 := by
  intro p
  let flag := fun (i : Fin 2) => decide (i = 1)
  have rev (i) : flag (bit i) = i := by cases i <;> rfl
  let r := fun i j => conditionalPositiveRate p (flag i) (flag j)
  let Ω := Fin 2 × Fin 2 × Fin 2
  let f := fun (u : Ω) =>
    if u.1 = 1 then r u.2.1 u.2.2 / 4 else (1 - r u.2.1 u.2.2) / 4
  have nn (u : Ω) : 0 ≤ f u := by
    have l : 0 ≤ r u.2.1 u.2.2 := (bounds p _ _).1
    have b : r u.2.1 u.2.2 ≤ 1 := (bounds p _ _).2
    dsimp only [f]
    split <;> linarith
  have eq (i j) : f (0,i,j) + f (1,i,j) = 1/4 := by
    simp [f]
    <;> ring
  have sum : ∑ u, f u = 1 := by
    rw [Fintype.sum_prod_type,Fin.sum_univ_two, ← Finset.sum_add_distrib]
    simp only [eq, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  let μ := discrete f
  haveI : IsProbabilityMeasure μ := discreteProb nn sum
  let h : Ω → Fin 2 := fun u => u.1
  let a : Ω → Fin 2 := fun u => u.2.1
  let y : Ω → Fin 2 := fun u => u.2.2
  have atom (k i j) : μ.real {w | h w = k ∧ a w = i ∧ y w = j} = f (k,i,j) := by
    have one : {w | h w = k ∧ a w = i ∧ y w = j} = {(k,i,j)} := by
      ext ⟨k',i',j'⟩
      change (k' = k ∧ i' = i ∧ j' = j) ↔ (k',i',j') = (k,i,j)
      simp only [Prod.mk.injEq]
    rw [one,measureReal_def, discreteAtom, ENNReal.toReal_ofReal (nn _)]
  have mh := measurable_of_finite h
  have ma := measurable_of_finite a
  have my := measurable_of_finite y
  have mass (i j) : μ.real {w | a w = i ∧ y w = j} = 1/4 := by
    have m : MeasurableSet {w | a w = i ∧ y w = j} :=
      (ma (measurableSet_singleton i)).inter (my (measurableSet_singleton j))
    exact (cellSplit μ h mh m).trans (((congrArg₂ (· + ·) (atom 0 i j) (atom 1 i j))).trans (eq i j))
  have pos : HasPosAY μ a y := by
    intro i j
    change 0 < μ.real _
    rw [mass]
    norm_num
  apply (represent μ h a y mh ma my pos p ?_).mp (H _ μ h a y mh ma my pos)
  intro i j
  change μ.real {w | h w = 1 ∧ a w = bit i ∧ y w = bit j} /
    μ.real {w | a w = bit i ∧ y w = bit j} = _
  rw [atom, mass]
  simp only [f, r, if_true, rev]
  ring

private theorem toSpace (H : Audit.A3504s1.claim_1) : Audit.A3504.claim_1 := by
  intro Ω _ μ _ h a y mh ma my pos
  let q := fun (i j k : Bool) =>
    μ.real {w | h w = bit k ∧ a w = bit i ∧ y w = bit j}
  have cols (i j) : ∑ k, q i j k = μ.real {w | a w = bit i ∧ y w = bit j} := by
    rw [Fintype.sum_bool, add_comm]
    exact (cellSplit μ h mh ((ma (measurableSet_singleton (bit i))).inter
      (my (measurableSet_singleton (bit j))))).symm
  have rows (j) : ∑ i, μ.real {w | a w = bit i ∧ y w = bit j} = μ.real {w | y w = bit j} := by
    rw [Fintype.sum_bool, add_comm]
    exact (cellSplit μ a ma (my (measurableSet_singleton (bit j)))).symm
  have total : ∑ i, ∑ j, ∑ k, q i j k = 1 := by
    rw [Finset.sum_comm]
    simp only [cols, rows, Fintype.sum_bool]
    rw [add_comm]
    have e := cellSplit μ y my MeasurableSet.univ
    simpa only [Set.mem_univ, and_true, probReal_univ, bit, Bool.false_eq_true, if_false, if_true] using e.symm
  let p : Predictor := ⟨q, fun _ _ _ => measureReal_nonneg, total⟩
  apply (represent μ h a y mh ma my pos p ?_).mpr (H p)
  intro i j
  have nonzero : μ.real {w | a w = bit i ∧ y w = bit j} ≠ 0 := (pos _ _).ne'
  simp only [conditionalPositiveRate,p,cols,if_neg nonzero]
  rfl

theorem solution : Audit.A3504.claim_1 ↔ Audit.A3504s1.claim_1 := by
  constructor
  · exact fun h => toTable h
  · exact fun h => toSpace h

end Sub.S3504s1
