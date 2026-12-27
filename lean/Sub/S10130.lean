import Audit.A2678
import Audit.A2678s16
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10130

open Audit.A2678 Audit.A2678s16 MvPolynomial
open scoped ComplexOrder Matrix

noncomputable def applyList {ι : Type} [DecidableEq ι] : List ι → MvPolynomial ι ℂ → MvPolynomial ι ℂ
  | [], p => p
  | i :: rest, p => applyList rest (p - MvPolynomial.pderiv i p)

variable {ι : Type} [DecidableEq ι]

theorem derivative_at (p : MvPolynomial ι ℂ) (z : ι → ℂ) (i : ι) :
    HasDerivAt (fun t : ℂ => eval (z + Pi.single i t) p) (eval z (pderiv i p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa using hasDerivAt_const (𝕜 := ℂ) (0 : ℂ) a
  | add p q hp hq =>
    simpa only [map_add] using! hp.add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun t : ℂ => (z + Pi.single i t : ι → ℂ) j)
        (eval z (pderiv i (X j))) 0 := by
      by_cases he : j = i
      · subst j
        simpa [Pi.single_apply] using (hasDerivAt_id' (0 : ℂ)).const_add (z i)
      · simpa [Pi.single_apply,he, pderiv_X_of_ne he] using hasDerivAt_const (𝕜 := ℂ) (0 : ℂ) (z j)
    simp only [pderiv_mul, map_add, map_mul, eval_X]
    simpa only [Pi.single_zero, add_zero] using! hp.mul hj

theorem apply_append (s t : List ι) (p : MvPolynomial ι ℂ) :
    applyList (s ++ t) p = applyList t (applyList s p) := by
  induction s generalizing p with
  | nil => rfl
  | cons i s ih => exact ih _

theorem same_operator_list {s t : List ι} (h : s.Perm t) (p : MvPolynomial ι ℂ) :
    applyList s p = applyList t p := by
  induction h generalizing p with
  | nil => rfl
  | cons i l ih => exact ih _
  | swap i j l =>
    simp only [applyList, map_sub, pderiv_comm i j p]
    apply congrArg (applyList l)
    abel
  | trans h g ih ig => exact (ih p).trans (ig p)

theorem index_order (m : ℕ) :
    ((List.finRange m).reverse).Perm (Finset.univ : Finset (Fin m)).toList := by
  refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr ?_
  · exact List.nodup_reverse.mpr (List.nodup_finRange m)
  · exact Finset.nodup_toList _
  · intro i
    simp

noncomputable def roll {D J : Type} (move : J → D → ℂ → D) (i : J) (f : D → ℂ) (x : D) : ℂ :=
  f x - deriv (fun t => f (move i x t)) 0

theorem transfer_eval {D J : Type} (move : J → D → ℂ → D)
    (ρ : J → ι) (B : (ι → ℂ) → D)
    (he : ∀ z i t, B (z + Pi.single (ρ i) t) = move i (B z) t)
    (F : D → ℂ) (p : MvPolynomial ι ℂ) (hp : ∀ z, eval z p = F (B z))
    (l : List J) (z : ι → ℂ) :
    eval z (applyList (l.reverse.map ρ) p) = (l.foldr (roll move) F) (B z) := by
  induction l generalizing z with
  | nil => exact hp z
  | cons i s ih =>
    rw [List.reverse_cons, List.map_append, apply_append]
    let q := applyList (s.reverse.map ρ) p
    change eval z (q - pderiv (ρ i) q) =
      (s.foldr (roll move) F) (B z) - deriv (fun t => (s.foldr (roll move) F) (move i (B z) t)) 0
    rw [map_sub, ← (derivative_at q z (ρ i)).deriv]
    have it : ∀ u, eval u q = (s.foldr (roll move) F) (B u) := ih
    simp only [it, he]

variable {m d : ℕ}

noncomputable def varMat (A : Fin m → Mat d) (z : Option (Fin m) → ℂ) : Mat d :=
  z none • (1 : Mat d) + ∑ i, z (some i) • A i

theorem mat_move (A : Fin m → Mat d) (z : Option (Fin m) → ℂ) (i : Fin m) (t : ℂ) :
    varMat A (z + Pi.single (some i) t) = varMat A z + t • A i := by
  have h : ∑ j, (Pi.single (M := fun _ : Option (Fin m) => ℂ) (some i) t) (some j) • A j =
      t • A i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  unfold varMat
  simp only [Pi.add_apply,add_smul, Finset.sum_add_distrib,h]
  simp [add_assoc]

theorem det_XZ_eval (A : Fin m → Mat d) (z : Option (Fin m) → ℂ) :
    eval z (detPoly A) = Matrix.det (varMat A z) := by
  unfold detPoly
  refine (RingHom.map_det (eval z) _).trans ?_
  apply congrArg Matrix.det
  ext i j
  change (eval z ((if i = j then X none else 0) +
    ∑ k : Fin m, X (some k) * C (A k i j))) = _
  by_cases hi : i = j <;>
    simp [varMat, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, hi]


theorem applyFold (s : List (Fin m)) (f : MvPolynomial (Option (Fin m)) ℂ) :
    applyList (s.map some) f = s.foldl (fun g i => g - pderiv (some i) g) f := by
  induction s generalizing f with
  | nil => rfl
  | cons i t ih => exact ih _
theorem translateXZ (A : Fin m → Mat d) (x : ℂ) : rhsVal A x = mixed A x := by
  let z : Option (Fin m) → ℂ := fun v => match v with
    | none => x
    | some _ => 0
  have e := transfer_eval (fun i M t => M + t • A i) some (varMat A) (mat_move A)
    Matrix.det (detPoly A) (det_XZ_eval A) (List.finRange m) z
  rw [same_operator_list ((index_order m).map some)] at e
  have ea : varMat A z = x • (1 : Mat d) := by simp [varMat,z]
  rw [ea, applyFold] at e
  exact e

theorem fromChar (A : Mat d) (x : ℂ) : Polynomial.eval x (Matrix.charpoly A) = charF A x := by
  rw [Matrix.eval_charpoly]
  have h : Matrix.scalar (Fin d) x = x • (1:Mat d) := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply]
  rw [h]; rfl

open MeasureTheory ProbabilityTheory
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem finiteMean {α I : Type} [Fintype I] (X : Ω → α) (v : I → α) (inj : Function.Injective v)
    (ms : ∀ i, MeasurableSet {ω | X ω = v i})
    (hs : ∀ᵐ ω ∂P, ∃ j, v j = X ω) (g : α → ℂ) :
    (∫ ω, g (X ω) ∂P) = ∑ i, (P.real {ω | X ω = v i} : ℂ) * g (v i) := by
  let f : I → Ω → ℂ := fun i => Set.indicator {ω | X ω = v i} (fun _ => g (v i))
  have h : (fun ω => g (X ω)) =ᵐ[P] fun ω => ∑ i, f i ω := by
    filter_upwards [hs] with ω hω
    obtain ⟨j,hj⟩ := hω
    rw [Finset.sum_eq_single j]
    · simp [f,hj]
    · intro i _ hne
      exact Set.indicator_of_notMem (fun hi => hne (inj ((Eq.symm hi).trans hj.symm))) _
    · simp
  have hi : ∀ i ∈ Finset.univ, Integrable (f i) P :=
    fun i _ => (integrable_const _).indicator (ms i)
  rw [integral_congr_ae h, integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold f
  rw [integral_indicator (ms i), setIntegral_const, Complex.real_smul]

theorem keepPositive {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → α)
    (fin : (Set.range X).Finite) (mX : Measurable X) :
    ∃ (n : ℕ) (v : Fin n → α), Function.Injective v ∧
      (∀ j, 0 < P.real {ω | X ω = v j}) ∧
      (∀ᵐ ω ∂P, ∃ j, v j = X ω) ∧ (∑ j, P.real {ω | X ω = v j}) = 1 := by
  let S := {x | x ∈ Set.range X ∧ 0 < P.real {ω | X ω = x}}
  have hfin : S.Finite := fin.subset (fun _ h => h.1)
  letI := hfin.fintype
  let e := (Fintype.equivFin S).symm
  let v : Fin (Fintype.card S) → α := fun j => (e j).val
  have hinj : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  have good : ∀ x ∈ Set.range X, ∀ᵐ ω ∂P, X ω = x → 0 < P.real {ω | X ω = x} := by
    intro x hx
    by_cases h : 0 < P.real {ω | X ω = x}
    · exact Filter.Eventually.of_forall fun _ _ => h
    · have hz : P.real {ω | X ω = x} = 0 := le_antisymm (not_lt.mp h) measureReal_nonneg
      have null : ∀ᵐ ω ∂P, X ω ≠ x := by
        rw [ae_iff]
        simpa only [ne_eq,not_not] using ((measureReal_eq_zero_iff (measure_ne_top P {ω | X ω = x})).mp hz)
      exact null.mono fun _ hn h' => False.elim (hn h')
  have ae : ∀ᵐ ω ∂P, ∃ j, v j = X ω := by
    have ga : ∀ᵐ ω ∂P, ∀ x ∈ Set.range X, X ω = x → 0 < P.real {ω | X ω = x} :=
      (ae_ball_iff fin.countable).mpr good
    filter_upwards [ga] with ω hh
    let x : S := ⟨X ω,⟨ω,rfl⟩,hh _ ⟨ω,rfl⟩ rfl⟩
    exact ⟨e.symm x,congrArg Subtype.val (e.apply_symm_apply x)⟩
  refine ⟨_,v,hinj,fun j => (e j).property.2,ae,?_⟩
  have hc := finiteMean X v hinj (fun j => mX (measurableSet_singleton _)) ae (fun _ => 1)
  simp only [integral_const, probReal_univ, one_smul, mul_one, ← Complex.ofReal_sum] at hc
  exact_mod_cast hc.symm

theorem productJoint {m d : ℕ} {l : Fin m → ℕ} {X : Fin m → Ω → Vec d}
    (hi : iIndepFun X P) (v : (i : Fin m) → Fin (l i) → Vec d) (s : ChoiceAt l) :
    P.real {ω | (fun i => X i ω) = (fun i => v i (s i))} =
    ∏ i, P.real {ω | X i ω = v i (s i)} := by
  let T := fun i => ({v i (s i)} : Set (Vec d))
  have he : {ω | (fun i => X i ω) = (fun i => v i (s i))} =
      ⋂ i ∈ Finset.univ, X i ⁻¹' T i := by
    ext ω
    simp [funext_iff, T]
  have key := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi Finset.univ
    (sets := T) (fun _ _ => measurableSet_singleton _)
  rw [he, Measure.real, key, ENNReal.toReal_prod]
  rfl

theorem finiteForward (H : Audit.A2678.claim_16)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin m → Ω → Vec d)
    (hi : iIndepFun X P) (mx : ∀ i, Measurable (X i)) (hf : ∀ i, (Set.range (X i)).Finite)
    (x : ℂ) :
    (∫ ω, Polynomial.eval x (Matrix.charpoly (∑ i, outerMat (X i ω))) ∂P) =
      rhsVal (fun i => expOuter P (X i)) x := by
  choose l v inj pos full total using fun i => keepPositive P (X i) (hf i) (mx i)
  let p := fun i (j : Fin (l i)) => P.real {ω | X i ω = v i j}
  have hx (i : Fin m) : expOuter P (X i) = ∑ j, (p i j : ℂ) • outerM (v i j) := by
    ext a b
    rw [Matrix.sum_apply]
    exact finiteMean (X i) (v i) (inj i) (fun j => mx i (measurableSet_singleton _))
      (full i) (fun w => w a * star (w b))
  let W := fun ω i => X i ω
  let Y : ChoiceAt l → Fin m → Vec d := fun s i => v i (s i)
  have hn : Function.Injective Y := by
    intro a b hab
    exact funext fun i => inj i (congrFun hab i)
  have hs (s : ChoiceAt l) : MeasurableSet {ω | W ω = Y s} :=
    (show Measurable W from measurable_pi_iff.mpr mx) (measurableSet_singleton (Y s))
  have hall : ∀ᵐ ω ∂P, ∃ s, Y s = W ω := by
    filter_upwards [ae_all_iff.mpr full] with ω hω
    choose s hs using hω
    exact ⟨s, funext hs⟩
  let g := fun z : Fin m → Vec d =>
    Polynomial.eval x (Matrix.charpoly (∑ i, outerMat (z i)))
  change (∫ ω, g (W ω) ∂P) = _
  rw [finiteMean W Y hn hs hall g, translateXZ]
  simp_rw [hx]
  rw [← H d m l v p ⟨pos,total⟩ x]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold W Y g
  rw [productJoint hi v s, Complex.ofReal_prod, fromChar]
  rfl

noncomputable def drawLaw {n : ℕ} (p : Fin n → ℝ) : Measure (Fin n) :=
  Measure.sum fun i => ENNReal.ofReal (p i) • Measure.dirac i

lemma drawProb {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (hs : ∑ j, p j = 1) :
    IsProbabilityMeasure (drawLaw p) := by
  constructor
  unfold drawLaw
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hp i).le), hs, ENNReal.ofReal_one]

lemma drawVal {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (i : Fin n) :
    (drawLaw p).real {i} = p i := by
  rw [Measure.real,drawLaw, Measure.sum_apply _ (measurableSet_singleton _),tsum_fintype,
    Finset.sum_eq_single i]
  · rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton i),
      smul_eq_mul, mul_one, ENNReal.toReal_ofReal (hp i).le]
  · intro j _ hji
    simp [Measure.smul_apply, Measure.dirac_apply, hji]
  · simp

theorem reverseSample {l : Fin m → ℕ}
    (v : (i : Fin m) → Fin (l i) → Vec d)
    (p : (i : Fin m) → Fin (l i) → ℝ) (hp : weights p) (x : ℂ) :
    ∃ (Q : Measure (ChoiceAt l)) (Y : Fin m → ChoiceAt l → Vec d),
      IsProbabilityMeasure Q ∧ iIndepFun Y Q ∧
      (∀ i, Measurable (Y i)) ∧ (∀ i, (Set.range (Y i)).Finite) ∧
      (∀ i, expOuter Q (Y i) = ∑ j, (p i j:ℂ) • outerM (v i j)) ∧
      (∫ ω, Polynomial.eval x (Matrix.charpoly (∑ i, outerMat (Y i ω))) ∂Q) =
        ∑ s : ChoiceAt l, leaf v p s x := by
  let μ := fun i => drawLaw (p i)
  letI hμ : ∀ i, IsProbabilityMeasure (μ i) := fun i => drawProb (p i) (hp.1 i) (hp.2 i)
  let Q := Measure.pi μ
  let Y := fun i (ω : ChoiceAt l) => v i (ω i)
  have mv : ∀ i, Measurable (v i) := fun i => measurable_of_finite _
  have prob : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have mval (i : Fin m) (j : Fin (l i)) : (μ i).real {j} = p i j :=
    drawVal _ (hp.1 i) _
  refine ⟨Q,Y,prob,?_,fun i => (mv i).comp (measurable_pi_apply i),
    fun i => Set.finite_range _,?_,?_⟩
  · exact iIndepFun_pi (μ:=μ) (X:=v) (fun i => (mv i).aemeasurable)
  · intro i
    ext a b
    let φ := fun j => v i j a * star (v i j b)
    change (∫ ω, φ (ω i) ∂Q) = _
    have int : (∫ ω, φ (ω i) ∂Q) = ∫ j, φ j ∂μ i := by
      have he := (measurePreserving_eval μ i).map_eq
      have hm : Measurable φ := measurable_of_finite _
      have tr := integral_map (μ:=Q) (measurable_pi_apply i).aemeasurable hm.aestronglyMeasurable
      rw [show Q.map (Function.eval i) = μ i from he] at tr
      exact tr.symm
    rw [int, integral_fintype Integrable.of_finite, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mval, Complex.real_smul]
    rfl
  · rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hr : Q.real {s} = ∏ i, p i (s i) := by
      rw [Measure.real, show Q {s} = ∏ i, μ i {s i} from Measure.pi_singleton μ s,
        ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun i _ => mval i (s i)
    rw [hr, Complex.real_smul, Complex.ofReal_prod, fromChar]
    rfl


theorem liftLaw.{u} (H : Audit.A2678s16.claim_1.{u}) (d m : ℕ)
    (α : Type) [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q]
    (Y : Fin m → α → Vec d) (ind : iIndepFun Y Q) (ms : ∀ i, Measurable (Y i))
    (fin : ∀ i, (Set.range (Y i)).Finite) (x : ℂ) :
    (∫ ω, Polynomial.eval x (Matrix.charpoly (∑ i, outerMat (Y i ω))) ∂Q) =
        rhsVal (fun i => expOuter Q (Y i)) x := by
  let e : α ≃ᵐ ULift.{u} α := MeasurableEquiv.ulift.symm
  let R := Q.map e
  let Z := fun i => Y i ∘ e.symm
  have pr : IsProbabilityMeasure R := by
    constructor
    unfold R
    rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have finZ (i : Fin m) : (Set.range (Z i)).Finite := (fin i).subset (Set.range_comp_subset_range _ _)
  have indZ : iIndepFun Z R := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S U hU
    have hh := iIndepFun_iff_measure_inter_preimage_eq_mul.mp ind S (sets:=U) hU
    unfold R
    simp only [e.measurableEmbedding.map_apply, Set.preimage_iInter, ← Set.preimage_comp]
    have ident (i : Fin m) : Z i ∘ e = Y i := by ext ω; simp [Z]
    simpa only [ident] using hh
  have hz := H d m (ULift.{u} α) R Z indZ (fun i => (ms i).comp e.symm.measurable) finZ x
  have trans (i : Fin m) : expOuter R (Z i) = expOuter Q (Y i) := by
    ext a b
    change (∫ ω, Z i ω a * star (Z i ω b) ∂Q.map e) = ∫ t, Y i t a * star (Y i t b) ∂Q
    rw [integral_map_equiv]
    simp only [Z,Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  simp_rw [trans] at hz
  unfold R at hz
  rw [integral_map_equiv] at hz
  simpa only [Z,Function.comp_apply,MeasurableEquiv.symm_apply_apply] using hz

theorem solution : Audit.A2678.claim_16 ↔ Audit.A2678s16.claim_1 := by
  constructor
  · intro H d m Ω _ P _ X hi mx hf x
    exact finiteForward H P X hi mx hf x
  · intro H d m l v p hp x
    obtain ⟨Q,Y,pr,ind,ms,fin,ex,E⟩ := reverseSample v p hp x
    letI := pr
    have ht := liftLaw H d m (ChoiceAt l) Q Y ind ms fin x
    rw [E,translateXZ] at ht
    simpa only [ex] using ht

end Sub.S10130
