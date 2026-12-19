import Mathlib
import Audit.A3659

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7985

open Audit.A3659 ProbabilityTheory MeasureTheory Filter Finset Real
open scoped Classical ENNReal
variable {m n : ℕ}
abbrev Row (m : ℕ) := Fin m → ℝ
abbrev Law := Measure ℝ

-- A common scalar input theorem for the two ensembles.
structure Entry (n : ℕ) (μ : Law) : Prop where
  prob : IsProbabilityMeasure μ
  first : (∫ x, x ∂μ) = 0
  second : (∫ x, x^2 ∂μ) = 1/(n:ℝ)
  mgf : ∀ t : ℝ, 0 < (∫ x, exp (t*x) ∂μ) ∧
    (∫ x, exp (t*x) ∂μ) ≤ exp (t^2/(2*n))

theorem gaussEntry {μ : Law} (h : srGaussianEntry n μ) (hn : 0<n) : Entry n μ := by
  have : IsProbabilityMeasure μ := h.1
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have all : integrableExpSet id μ = Set.univ :=
    Set.eq_univ_of_forall fun t => (h.2 t).1
  have near : 0 ∈ interior (integrableExpSet id μ) := by simp [all]
  let v := 1/(n:ℝ)
  have law : mgf id μ = fun t => exp (v*t^2/2) := by
    ext t
    change (∫ x, exp (t*x) ∂μ) = _
    rw [(h.2 t).2]
    unfold v
    congr 1
    ring
  have diff : deriv (mgf id μ) = fun t => v*t*exp (v*t^2/2) := by
    rw [law]
    funext t
    apply HasDerivAt.deriv
    convert ((((hasDerivAt_id' t).pow 2).const_mul v).div_const 2).exp using 1
    simp only [Pi.pow_apply]
    norm_num
    ring
  refine ⟨h.1,?_,?_,fun t => by rw [(h.2 t).2];exact ⟨exp_pos _,le_rfl⟩⟩
  · simpa [diff] using (deriv_mgf_zero near).symm
  · have e := (iteratedDeriv_mgf_zero near 2).symm
    rw [show 2=1+1 from rfl,iteratedDeriv_succ',iteratedDeriv_one,diff] at e
    rw [deriv_fun_mul (by fun_prop) (by fun_prop),deriv_fun_mul (by fun_prop) (by fun_prop)] at e
    simpa [v] using e

theorem binEntry (hn : 0<n) : Entry n (srBinaryEntry n) := by
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have eq (f : ℝ → ℝ) :
      (∫ x, f x ∂srBinaryEntry n) = (f (√n)⁻¹ + f (-(√n)⁻¹))/2 := by
    rw [srBinaryEntry,integral_add_measure,integral_smul_measure,integral_smul_measure,
      integral_dirac,integral_dirac]
    · simp;ring
    · exact (integrable_dirac (by simp)).smul_measure (by finiteness)
    · exact (integrable_dirac (by simp)).smul_measure (by finiteness)
  refine ⟨⟨?_⟩,?_,?_,?_⟩
  · simpa [srBinaryEntry] using (ENNReal.add_halves 1)
  · simpa using eq id
  · rw [eq]
    simp [inv_pow,Real.sq_sqrt pos.le]
  · intro t
    rw [eq,mul_neg,←Real.cosh_eq]
    refine ⟨cosh_pos _,(cosh_le_exp_half_sq _).trans_eq ?_⟩
    rw [mul_pow,inv_pow,Real.sq_sqrt pos.le]
    congr 1;ring

noncomputable def rows (μ : Law) (m : ℕ) : Measure (Row m) :=
  Measure.pi (fun _ => μ)

noncomputable def linear (n : ℕ) (x a : Row m) := √n * ∑ j, a j * x j

variable {μ : Law} {x : Row m}
theorem crossRow (h : Entry n μ) (i j : Fin m) :
    Integrable (fun z => z i * z j) (rows μ m) ∧
      (∫ z, z i * z j ∂rows μ m) = if i=j then 1/(n:ℝ) else 0 := by
  have := h.prob
  let law := fun _ : Fin m => μ
  have ind : iIndepFun (fun i : Fin m => fun z : Row m => z i) (rows μ m) :=
    iIndepFun_pi (μ:=law) (X:=fun _ => id) (fun _ => aemeasurable_id)
  have e : integrableExpSet id μ = Set.univ :=
    Set.eq_univ_of_forall fun t => (mgf_pos_iff (X:=id)).mp ((h.mgf t).1)
  have near : 0 ∈ interior (integrableExpSet id μ) := by simp [e]
  have int (k : Fin m) : Integrable (fun z => z k) (rows μ m) :=
    (measurePreserving_eval law k).integrable_comp_of_integrable
      (integrable_of_mem_interior_integrableExpSet near)
  have avg (k : Fin m) : (∫ z, z k ∂rows μ m) = 0 :=
    (integral_comp_eval (μ:=law) (i:=k) (f:=id) aestronglyMeasurable_id).trans h.first
  by_cases same : i=j
  · subst j
    have second : Integrable (fun y => y^2) μ := by
      simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet near 2
    simp_rw [←sq,ite_true]
    exact ⟨(measurePreserving_eval law i).integrable_comp_of_integrable second,
      (integral_comp_eval (μ:=law) (i:=i) second.aestronglyMeasurable).trans h.second⟩
  · have indep := ind.indepFun same
    refine ⟨indep.integrable_mul (int i) (int j),?_⟩
    rw [indep.integral_fun_mul_eq_mul_integral (int i).1 (int j).1,avg,zero_mul,ite_eq_right same]

theorem rowVariance (h : Entry n μ) (hn : 0<n) (unit : ∑ j, (x j)^2 = 1) :
    Integrable (fun z => linear n x z ^ 2) (rows μ m) ∧
      (∫ z, linear n x z ^ 2 ∂rows μ m) = 1 := by
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let f := fun i j (z : Row m) => x i*x j*(z i*z j)
  have int (i j) : Integrable (f i j) (rows μ m) := (crossRow h i j).1.const_mul _
  have inner (i) : Integrable (fun z => ∑ j, f i j z) (rows μ m) :=
    integrable_finsetSum _ (fun j _ => int i j)
  have eq (z) : linear n x z ^ 2 = (n:ℝ)*∑ i, ∑ j, f i j z := by
    rw [linear,mul_pow,sq_sqrt p.le,sq,sum_mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold f;ring
  simp_rw [eq]
  refine ⟨(integrable_finsetSum _ (fun i _ => inner i)).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => inner i)]
  have aux (i) : (∫ z, ∑ j, f i j z ∂rows μ m) = (x i)^2 * (1/(n:ℝ)) := by
    rw [integral_finsetSum _ (fun j _ => int i j)]
    simp only [f,integral_const_mul,fun j => (crossRow h i j).2]
    simp [mul_ite,sq]
  simp_rw [aux,←sum_mul,unit]
  field_simp

theorem rowMgf (h : Entry n μ) (hn : 0<n) (unit : ∑ j, (x j)^2 = 1) (t : ℝ) :
    0 < mgf (linear n x) (rows μ m) t ∧ mgf (linear n x) (rows μ m) t ≤ exp (t^2/2) := by
  have := h.prob
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let a := fun j => t*√n*x j
  have form (z : Row m) : exp (t * linear n x z) = ∏ j, exp (a j * z j) := by
    rw [←Real.exp_sum,linear,mul_sum,mul_sum]
    congr 1;apply sum_congr rfl;intro j _;unfold a;ring
  have eq : mgf (linear n x) (rows μ m) t = ∏ j, ∫ y, exp (a j*y) ∂μ := by
    unfold mgf rows
    simp_rw [form]
    exact integral_fintype_prod_eq_prod (fun j y => exp (a j*y))
  rw [eq]
  refine ⟨prod_pos fun j _ => (h.mgf _).1,?_⟩
  apply le_trans (prod_le_prod₀ (fun j _ => (h.mgf (a j)).1.le) (fun j _ => (h.mgf (a j)).2))
  rw [←Real.exp_sum]
  apply le_of_eq
  congr 1
  unfold a
  simp only [mul_pow,sq_sqrt pos.le,←sum_div,←mul_sum,unit]
  field_simp

-- Gaussian randomization of the scalar MGF gives a common exponential
-- moment of the square. The auxiliary Gaussian is independent of the row.
noncomputable def normal := gaussianReal 0 1
noncomputable def K (a : ℝ) := ∫ z, exp (a*z^2) ∂normal

theorem someMoment : ∃ a, 0<a ∧ Integrable (fun z => exp (a*z^2)) normal ∧ 0<K a := by
  obtain ⟨a,p,h⟩ := IsGaussian.exists_integrable_exp_sq (gaussianReal 0 1)
  have int : Integrable (fun z => exp (a*z^2)) normal := by simpa [normal] using h
  have : IsProbabilityMeasure normal := by unfold normal;infer_instance
  refine ⟨a,p,int,?_⟩
  have le := integral_mono (integrable_const (μ:=normal) (1:ℝ)) int
    (fun z => Real.one_le_exp (mul_nonneg p.le (sq_nonneg z)))
  exact lt_of_lt_of_le (by simp) le

theorem squareExp {a : ℝ} (pa : 0<a) (aux : Integrable (fun z => exp (a*z^2)) normal)
    (h : Entry n μ) (hn : 0<n) (unit : ∑ j, (x j)^2 = 1) :
    Integrable (fun z => exp (a*(linear n x z)^2)) (rows μ m) ∧
      (∫ z, exp (a*(linear n x z)^2) ∂rows μ m) ≤ K a := by
  have : IsProbabilityMeasure normal := by unfold normal;infer_instance
  have := h.prob
  have : IsProbabilityMeasure (rows μ m) := by unfold rows;infer_instance
  let F := fun (z : ℝ) (y : Row m) => exp ((√(2*a)*z)*linear n x y)
  have mf : Continuous (Function.uncurry F) := by unfold Function.uncurry F linear;fun_prop
  have inner (z : ℝ) : (∫ y, F z y ∂rows μ m) ≤ exp (a*z^2) := by
    apply le_trans (rowMgf h hn unit (√(2*a)*z)).2
    rw [mul_pow,sq_sqrt (by positivity)]
    exact le_of_eq (by congr 1;ring)
  have it : Integrable (fun z => ∫ y, F z y ∂rows μ m) normal := by
    refine aux.mono' (mf.aestronglyMeasurable.integral_prod_right') ?_
    filter_upwards with z
    exact (abs_of_nonneg (integral_nonneg (μ:=rows μ m) (f:=F z) (fun _ =>
      (exp_pos _).le))).trans_le (inner z)
  have full : Integrable (Function.uncurry F) (normal.prod (rows μ m)) := by
    rw [integrable_prod_iff mf.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun z => mgf_pos_iff.mp (rowMgf h hn unit _).1,?_⟩
    simpa only [Function.uncurry_apply_pair,F,Real.norm_eq_abs,abs_of_pos (exp_pos _)] using it
  have formula (y) : (∫ z, F z y ∂normal) = exp (a*(linear n x y)^2) := by
    have e : (fun z => F z y) = fun z => exp ((√(2*a)*linear n x y)*z) := by
      funext z;unfold F;congr 1;ring
    rw [e]
    change mgf id (gaussianReal 0 1) _ = _
    rw [mgf_id_gaussianReal]
    simp only [NNReal.coe_one,one_mul,zero_mul,zero_add]
    rw [mul_pow,sq_sqrt (by positivity)]
    congr 1
    ring
  simp_rw [←formula]
  exact ⟨full.integral_prod_right,(integral_integral_swap full).symm.trans_le
    (integral_mono it aux inner)⟩

theorem scalarExp (x : ℝ) : exp x ≤ 1+x+x^2*exp |x| := by
  have h : exp x - 1 ≤ x * exp x := by
    have le := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [←exp_add,neg_add_cancel,exp_zero] at le
    linarith
  rcases le_total 0 x with p|neg
  · rw [abs_of_nonneg p]
    linarith [mul_le_mul_of_nonneg_left h p]
  · have le : 0 ≤ x^2 * (exp |x| - 1) := mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (one_le_exp (abs_nonneg _)))
    linarith [mul_le_mul_of_nonpos_left (add_one_le_exp x) neg]

theorem tiltedSquare {a t : ℝ} (pa : 0<a) (ht : |t| ≤ a/2) {y : ℝ} (ny : 0≤y) :
    exp (t*y) ≤ 1+t*y + t^2*(4/a)^2*exp (a*y) := by
  apply (scalarExp _).trans
  apply add_le_add le_rfl
  have l : a/4*y ≤ exp (a/4*y) := by linarith [add_one_le_exp (a/4*y)]
  rw [mul_pow,abs_mul,abs_of_nonneg ny,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    _ ≤ ((4/a) * exp (a/4*y))^2 * exp (|t| * y) := by
      gcongr
      exact le_trans (le_of_eq (by field_simp : y=(4/a)*(a/4*y)))
        (mul_le_mul_of_nonneg_left l (by positivity))
    _ ≤ _ := by
      rw [mul_pow,mul_assoc,sq (exp _),←exp_add,←exp_add]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_right ht ny]

noncomputable def expense (a : ℝ) := (4/a)^2 * K a
noncomputable def tilted (n : ℕ) (x : Row m) (t : ℝ) (z : Row m) :=
  exp (t*((linear n x z)^2-1))

theorem rowExp {a t : ℝ} (pa : 0<a) (aux : Integrable (fun z => exp (a*z^2)) normal)
    (ht : |t| ≤ a/2) (h : Entry n μ) (hn : 0<n) (unit : ∑ j, (x j)^2 = 1) :
    Integrable (tilted n x t) (rows μ m) ∧
      (∫ z, tilted n x t z ∂rows μ m) ≤ exp (expense a * t^2) := by
  have := h.prob
  have : IsProbabilityMeasure (rows μ m) := by unfold rows;infer_instance
  obtain ⟨ig,hg⟩ := squareExp pa aux h hn unit
  obtain ⟨iy,ey⟩ := rowVariance h hn unit
  let P := rows μ m
  let L := fun z => linear n x z ^ 2
  let f := fun z => exp (t*L z)
  let b := t^2*(4/a)^2
  have lin : Integrable (fun z => 1+t*L z) P :=
    (integrable_const _).add (iy.const_mul _)
  let g := fun z => 1+t*L z + b*exp (a*L z)
  have intg : Integrable g P := lin.add (ig.const_mul b)
  have le (z) : f z ≤ g z := tiltedSquare pa ht (sq_nonneg _)
  have intf : Integrable f P := by
    refine intg.mono' (by apply Continuous.aestronglyMeasurable;unfold f L linear;fun_prop)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact le z
  have avg := integral_mono intf intg le
  unfold g b L P at avg
  rw [integral_add lin (ig.const_mul _),integral_add (integrable_const _) (iy.const_mul t),
    integral_const,probReal_univ,one_smul,integral_const_mul,ey,mul_one,integral_const_mul] at avg
  have ef : (∫ z, f z ∂P) ≤ exp (t+expense a*t^2) := by
    apply le_trans _ (add_one_le_exp _)
    unfold expense P
    linarith [mul_le_mul_of_nonneg_left hg (show 0 ≤ t^2*(4/a)^2 by positivity)]
  have eq : tilted n x t = fun z => exp (-t) * f z := by
    ext z;unfold tilted f L;rw [←exp_add];congr 1;ring
  rw [eq,integral_const_mul]
  refine ⟨intf.const_mul _,?_⟩
  exact (mul_le_mul_of_nonneg_left ef (exp_pos (-t)).le).trans_eq (by rw [←exp_add];congr 1;ring)

open scoped Matrix
abbrev Mat (n m : ℕ) := Matrix (Fin n) (Fin m) ℝ

theorem matrixLaw (h : Entry n μ) (m : ℕ) : IsProbabilityMeasure (srProductSample n m μ) := by
  have := h.prob
  exact inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n =>
    Measure.pi (fun _ : Fin m => μ))))

theorem squareForm (A : Mat n m) (x : Row m) (t : ℝ) :
    ∏ i, tilted n x t (A i) = exp (t*n*(srEnNorm (A *ᵥ x)-1)) := by
  unfold tilted
  rw [←Real.exp_sum]
  have e (i) : linear n x (A i)^2 = (n:ℝ)*‖(A *ᵥ x) i‖^2 := by
    change (√n * (A *ᵥ x) i)^2 = _
    rw [mul_pow,sq_sqrt (by positivity),Real.norm_eq_abs,sq_abs]
  simp_rw [e]
  rw [←mul_sum,sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold srEnNorm
  congr 1
  ring

theorem fixedSide {a t : ℝ} (pa : 0<a) (aux : Integrable (fun z => exp (a*z^2)) normal)
    (ht : |t| ≤ a/2) (rate : expense a * |t| ≤ 1/16)
    (h : Entry n μ) (hn : 0<n) (unit : ∑ j, (x j)^2 = 1) :
    (srProductSample n m μ).real {A | |t|/8 ≤ t*(srEnNorm (A *ᵥ x)-1)} ≤
      exp (-|t|/16*n) := by
  have := h.prob
  have := matrixLaw h m
  have : IsProbabilityMeasure (rows μ m) := by unfold rows;infer_instance
  let law := srProductSample n m μ
  let f := fun A : Mat n m => ∏ i, tilted n x t (A i)
  obtain ⟨int,bd⟩ := rowExp pa aux ht h hn unit
  have hf : Integrable f law := Integrable.fintype_prod_dep (ι:=Fin n)
    (μ:=fun _ => rows μ m) (f:=fun _ => tilted n x t) (fun _ => int)
  have nn : 0 ≤ᵐ[law] f := Eventually.of_forall (fun A => (prod_pos
    (s:=univ) (fun i _ => exp_pos (t*(linear n x (A i)^2-1)))).le)
  have ev : (∫ A, f A ∂law) ≤ exp (expense a * t^2)^n := by
    have eq : (∫ A, f A ∂law) = ∏ _i : Fin n, ∫ z, tilted n x t z ∂rows μ m :=
      integral_fintype_prod_eq_prod (μ:=fun _ => rows μ m) (fun _ : Fin n => tilted n x t)
    rw [eq,prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_left₀ (integral_nonneg (fun _ => (exp_pos _).le)) bd n
  have mark := (mul_meas_ge_le_integral_of_nonneg nn hf (exp (|t|/8*n))).trans ev
  have subset : {A : Mat n m | |t|/8 ≤ t*(srEnNorm (A *ᵥ x)-1)} ⊆
      {A | exp (|t|/8*n) ≤ f A} := by
    intro A hA
    change exp _ ≤ ∏ i, tilted n x t (A i)
    rw [squareForm,Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)).trans_eq (by ring)
  apply le_trans (measureReal_mono (μ:=law) subset)
  apply le_of_mul_le_mul_left _ (exp_pos (|t|/8*n))
  apply mark.trans
  rw [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
  have r := mul_le_mul_of_nonneg_right rate (abs_nonneg t)
  rw [mul_assoc,←sq,sq_abs] at r
  linarith [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg n)]

theorem fixedVector {a t : ℝ} (pa : 0<a) (aux : Integrable (fun z => exp (a*z^2)) normal)
    (pt : 0<t) (ht : t ≤ a/2) (rate : expense a * t ≤ 1/16)
    (h : Entry n μ) (hn : 0<n) (unit : ∑ j, (x j)^2 = 1) :
    (srProductSample n m μ).real {A | 1/8 ≤ |srEnNorm (A *ᵥ x)-1|} ≤
      2*exp (-(t/16)*n) := by
  have := matrixLaw h m
  have one := fixedSide (t:=t) pa aux (by rwa [abs_of_pos pt])
    (by rwa [abs_of_pos pt]) h hn unit
  have two := fixedSide (t:=-t) pa aux (by rwa [abs_neg,abs_of_pos pt])
    (by rwa [abs_neg,abs_of_pos pt]) h hn unit
  rw [abs_of_pos pt] at one
  rw [abs_neg,abs_of_pos pt] at two
  rw [two_mul,←neg_div]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add one two))
  intro A hA
  change 1/8 ≤ |srEnNorm (A *ᵥ x)-1| at hA
  rcases le_abs.mp hA with hi|lo
  · left;change t/8 ≤ t*(srEnNorm (A *ᵥ x)-1);linarith [mul_le_mul_of_nonneg_left hi pt.le]
  · right;change t/8 ≤ -t*(srEnNorm (A *ᵥ x)-1);linarith [mul_le_mul_of_nonneg_left lo pt.le]

-- A dimension-dependent net on the unit sphere, by disjoint small balls.
variable {I : Type} [Fintype I]
abbrev Space (I : Type) := EuclideanSpace ℝ I

theorem packing (S : Finset (Space I)) (onSphere : ∀ x ∈ S, ‖x‖=1)
    (apart : ∀ x ∈ S, ∀ y ∈ S, x≠y → 1/32 ≤ dist x y) :
    (S.card:ℝ) ≤ (128:ℝ)^Fintype.card I := by
  let B := fun x : Space I => Metric.ball x (1/64)
  have apart' : (S : Set (Space I)).PairwiseDisjoint B := by
    intro x hx y hy ne
    apply Set.disjoint_left.mpr
    intro z h k
    change dist z x < 1/64 at h
    change dist z y < 1/64 at k
    rw [dist_comm] at h
    linarith [dist_triangle x z y,apart x hx y hy ne]
  have inside : (⋃ x ∈ S, B x) ⊆ Metric.ball (0 : Space I) 2 := by
    intro z hz
    obtain ⟨x,hx,m⟩ := Set.mem_iUnion₂.mp hz
    change dist z x < 1/64 at m
    apply Metric.mem_ball.mpr
    linarith [dist_triangle z x 0,show dist x 0=1 by rw [dist_zero_right,onSphere x hx]]
  let c := volume.real (Metric.ball (0 : Space I) 1)
  have pos : 0 < c := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
    measure_ball_lt_top.ne
  have size (x : Space I) (r : ℝ) (h : 0 < r) :
      volume.real (Metric.ball x r) = r^(Fintype.card I)*c := by
    rw [measureReal_def,Measure.addHaar_ball_of_pos _ _ h,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [c,Space,measureReal_def]
  have bd := measureReal_mono (μ:=volume) inside measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset apart' (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne),size _ 2 (by norm_num)] at bd
  unfold B at bd
  simp_rw [fun x => size x (1/64) (by norm_num)] at bd
  rw [sum_const,nsmul_eq_mul,←mul_assoc] at bd
  have le := le_of_mul_le_mul_right bd pos
  rw [one_div,inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity),←mul_pow] at le
  norm_num at le
  exact le

theorem net (I : Type) [Fintype I] : ∃ S : Finset (Space I),
    (S.card:ℝ) ≤ (128:ℝ)^Fintype.card I ∧ (∀ x ∈ S, ‖x‖=1) ∧
      ∀ y : Space I, ‖y‖=1 → ∃ x ∈ S, dist y x < 1/32 := by
  by_contra fail
  have grow (j : ℕ) : ∃ S : Finset (Space I), S.card=j ∧
      (∀ x ∈ S, ‖x‖=1) ∧ ∀ x ∈ S, ∀ y ∈ S, x≠y → 1/32 ≤ dist x y := by
    induction j with
    | zero => exact ⟨∅,by simp⟩
    | succ j ih =>
      obtain ⟨S,hj,onSphere,apart⟩ := ih
      have missed : ¬ ∀ y : Space I, ‖y‖=1 → ∃ x ∈ S, dist y x < 1/32 :=
        fun h => fail ⟨S,packing S onSphere apart,onSphere,h⟩
      push Not at missed
      obtain ⟨y,hy,far⟩ := missed
      have fresh : y ∉ S := fun h => by have e := far _ h;norm_num at e
      refine ⟨insert y S,by rw [card_insert_of_notMem fresh,hj],?_,?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl|mem
        · exact hy
        · exact onSphere _ mem
      · intro a ha b hb ne
        rcases mem_insert.mp ha with rfl|i
        · exact far _ ((mem_insert.mp hb).resolve_left ne.symm)
        rcases mem_insert.mp hb with rfl|j
        · rw [dist_comm];exact far _ i
        exact apart _ i _ j ne
  obtain ⟨j,hj⟩ := exists_nat_gt ((128:ℝ)^Fintype.card I)
  obtain ⟨S,eq,a,b⟩ := grow j
  exact hj.not_ge (eq ▸ packing S a b)

theorem transfer (u : Space I →L[ℝ] Space (Fin n)) (N : Finset (Space I))
    (near : ∀ y : Space I, ‖y‖=1 → ∃ z ∈ N, dist y z < 1/32)
    (good : ∀ z ∈ N, |‖u z‖^2-1| < 1/8) (x : Space I) :
    (1-7/16)*‖x‖^2 ≤ ‖u x‖^2 ∧ ‖u x‖^2 ≤ (1+7/16)*‖x‖^2 := by
  have unit (y : Space I) (hy : ‖y‖=1) :
      7/8-‖u‖/32 ≤ ‖u y‖ ∧ ‖u y‖ ≤ 9/8+‖u‖/32 := by
    obtain ⟨z,hz,close⟩ := near y hy
    have le := abs_norm_sub_norm_le (u y) (u z)
    rw [←map_sub] at le
    rw [dist_eq_norm] at close
    have hd := abs_le.mp (le.trans ((u.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left close.le (norm_nonneg u))))
    obtain ⟨a,b⟩ := abs_lt.mp (good z hz)
    have bounds : 7/8 ≤ ‖u z‖ ∧ ‖u z‖ ≤ 9/8 := by
      constructor <;> nlinarith [norm_nonneg (u z)]
    constructor <;> linarith
  have all (y : Space I) : (7/8-‖u‖/32)*‖y‖ ≤ ‖u y‖ ∧
      ‖u y‖ ≤ (9/8+‖u‖/32)*‖y‖ := by
    by_cases e : y = 0
    · simp [e]
    have py := norm_pos_iff.mpr e
    have h := unit (‖y‖⁻¹ • y) (norm_smul_inv_norm (𝕜:=ℝ) e)
    rw [map_smul,norm_smul,norm_inv,Real.norm_of_nonneg py.le,←div_eq_inv_mul,
      le_div_iff₀ py,div_le_iff₀ py] at h
    exact h
  have ub := u.opNorm_le_bound (M:=9/8+‖u‖/32) (by positivity) (fun y => (all y).2)
  have approx := all x
  have hh := mul_le_mul_of_nonneg_right (show ‖u‖≤2 by linarith) (norm_nonneg x)
  have small : 13/16*‖x‖ ≤ ‖u x‖ := by linarith
  have large : ‖u x‖ ≤ 19/16*‖x‖ := by linarith
  constructor
  · nlinarith [pow_le_pow_left₀ (by positivity) small 2]
  · nlinarith [pow_le_pow_left₀ (norm_nonneg _) large 2]

noncomputable def pad (T : Finset (Fin m)) (z : Space T) : Row m :=
  fun i => if h : i ∈ T then z ⟨i,h⟩ else 0

theorem padNorm (T : Finset (Fin m)) (z : Space T) : srEnNorm (pad T z)=‖z‖^2 := by
  rw [srEnNorm,←sum_subset (subset_univ T),sum_subtype T (p:=fun i => i∈T)
    (fun _ => Iff.rfl),EuclideanSpace.norm_sq_eq]
  · exact sum_congr rfl (fun i _ => by simp [pad,i.property])
  · intro i _ h
    simp [pad,h]

noncomputable def restrict (A : Mat n m) (T : Finset (Fin m)) :
    Space T →L[ℝ] Space (Fin n) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => WithLp.toLp 2 (A *ᵥ pad T z)
    map_add' := by
      intro x y
      rw [show pad T (x+y) = pad T x + pad T y by
        ext i;by_cases h : i∈T <;> simp [pad,h],Matrix.mulVec_add]
      rfl
    map_smul' := by
      intro c x
      rw [show pad T (c • x) = c • pad T x by
        ext i;by_cases h : i∈T <;> simp [pad,h],Matrix.mulVec_smul]
      rfl }

theorem padImage (A : Mat n m) (T : Finset (Fin m)) (z : Space T) :
    ‖restrict A T z‖^2=srEnNorm (A *ᵥ pad T z) := EuclideanSpace.norm_sq_eq _

variable {S : ℕ}

theorem stable (hk : 4*S ≤ m) (A : Mat n m)
    (N : ∀ T : Finset (Fin m), Finset (Space T))
    (near : ∀ T : Finset (Fin m), ∀ y : Space T, ‖y‖=1 → ∃ z ∈ N T, dist y z < 1/32)
    (good : ∀ T : Finset (Fin m), T.card = 4*S → ∀ z ∈ N T, |srEnNorm (A *ᵥ pad T z)-1| < 1/8) :
    srEnStable A S := by
  have rip : srEnRIP A (4*S) (7/16) := by
    refine ⟨by norm_num,?_⟩
    intro V hV y hy
    obtain ⟨T,sub,card⟩ := exists_superset_card_eq hV (by simpa using hk)
    let x : Space T := WithLp.toLp 2 (fun i : T => y i)
    have eq : pad T x = y := by
      ext i
      by_cases mem : i∈T
      · simp [pad,mem,x]
      · simp [pad,mem,hy i (fun h => mem (sub h))]
    have h := transfer (restrict A T) (N T) (near T)
      (fun z hz => by rw [padImage];exact good T card z hz) x
    rwa [padImage,←padNorm,eq] at h
  exact ⟨7/16,7/16,⟨rip.1,fun V hv => rip.2 V (by omega)⟩,rip,by norm_num⟩

theorem failureBound {a t : ℝ} (pa : 0<a) (aux : Integrable (fun z => exp (a*z^2)) normal)
    (pt : 0<t) (ht : t ≤ a/2) (rate : expense a * t ≤ 1/16)
    (h : Entry n μ) (hn : 0<n) (hk : 4*S ≤ m) :
    (srProductSample n m μ).real (srEnFailure (S:=S)) ≤
      ((m.choose (4*S) : ℝ)*128^(4*S))*(2*exp (-(t/16)*n)) := by
  have := matrixLaw h m
  choose N count sphere near using (fun T : Finset (Fin m) => net T)
  let event := fun (T : Finset (Fin m)) (z : Space T) =>
    {A : Mat n m | 1/8 ≤ |srEnNorm (A *ᵥ pad T z)-1|}
  let all := (univ : Finset (Fin m)).powersetCard (4*S)
  have sub : srEnFailure (n:=n) (m:=m) (K:=ℝ) (S:=S) ⊆
      ⋃ T ∈ all, ⋃ z ∈ N T, event T z := by
    intro A fail
    by_contra ok
    apply fail
    refine stable hk A N near ?_
    intro T card z hz
    apply lt_of_not_ge
    intro hbad
    exact ok (Set.mem_iUnion₂.mpr ⟨T,mem_powersetCard.mpr ⟨subset_univ _,card⟩,
      Set.mem_iUnion₂.mpr ⟨z,hz,hbad⟩⟩)
  refine (measureReal_mono (μ:=srProductSample n m μ) sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  let p := 2*exp (-(t/16)*n)
  have per (T : Finset (Fin m)) (hT : T∈all) :
      (srProductSample n m μ).real (⋃ z ∈ N T, event T z) ≤ 128^(4*S)*p := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have tail (z) (hz : z∈N T) : (srProductSample n m μ).real (event T z) ≤ p := by
      apply fixedVector pa aux pt ht rate h hn
      have eq := padNorm T z
      simpa [srEnNorm,sphere T z hz] using eq
    refine (sum_le_sum tail).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by unfold p;positivity)
    simpa [show T.card=4*S from (mem_powersetCard.mp hT).2] using count T
  refine (sum_le_sum per).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  simp [all,p,mul_assoc]

-- Bound the number of supports and test directions by one binomial term.
theorem entropy {k : ℕ} (hk : k ≤ m) (hn : 0<(n:ℝ)) (hm : 0<(m:ℝ))
    {b : ℝ} (hb : 0<b) : (m.choose k:ℝ)*128^k ≤
      exp (b*n+(k:ℝ)*(log (m/n)+log (128/b))) := by
  let p := b*n/m
  have hp : 0<p := by unfold p;positivity
  have bin : p^k * (m.choose k:ℝ) ≤ exp (b*n) := by
    calc
      _ ≤ (p+1)^m := by
        rw [add_pow]
        simpa using (single_le_sum
          (f:=fun i => p^i * (1:ℝ)^(m-i) * (m.choose i:ℝ))
          (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk)))
      _ ≤ (exp p)^m := pow_le_pow_left₀ (by positivity) (add_one_le_exp p) _
      _ = _ := by rw [←exp_nat_mul];congr 1;unfold p;field_simp
  rw [exp_add,exp_nat_mul,exp_add,exp_log (by positivity),exp_log (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right bin (by positivity))
  rw [mul_comm (p^k),mul_assoc,←mul_pow,show p*(m/n*(128/b))=128 by
    unfold p;field_simp]

theorem sparseScale {c η ℓ B : ℝ} (hc : 0<c) (he : 0<η) (hl : 0<ℓ)
    (hb : 0<B) : ∃ C : ℝ, 0<C ∧
      ∀ n S L : ℝ, 0<n → 1 ≤ S → ℓ ≤ L → S ≤ C*n/L →
      4*S ≤ n ∧ (4*S)*(L+B) ≤ c*n/4 ∧ η*L ≤ c*n/4 := by
  let R := 1+B/ℓ
  have hr : 0<R := by unfold R;positivity
  let C := min (ℓ/4) (min (c/16/R) (c/4/η))
  have pc : 0<C := by unfold C;positivity
  have cl : C ≤ ℓ/4 := min_le_left _ _
  have cr : C*R ≤ c/16 := (le_div_iff₀ hr).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have ce : C*η ≤ c/4 := (le_div_iff₀ he).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨C,pc,?_⟩
  intro n S L hn hs ll le
  have pl := hl.trans_le ll
  have h := (le_div_iff₀ pl).mp le
  have ps : 0<S := by linarith
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ pl
    linarith [mul_le_mul_of_nonneg_right (cl.trans (by linarith : ℓ/4≤L/4)) hn.le]
  · have lr : L+B ≤ L*R := by
      have a := mul_le_mul_of_nonneg_right ll (show 0≤B/ℓ by positivity)
      rw [mul_div_cancel₀ _ hl.ne'] at a
      unfold R
      linarith
    linarith [mul_le_mul_of_nonneg_left lr ps.le,mul_le_mul_of_nonneg_right h hr.le,
      mul_le_mul_of_nonneg_right cr hn.le]
  · have hL : L ≤ C*n := by linarith [mul_le_mul_of_nonneg_right hs pl.le]
    linarith [mul_le_mul_of_nonneg_left hL he.le,mul_le_mul_of_nonneg_right ce hn.le]

theorem polynomial {c η ρ : ℝ} (hc : 0<c) (he : 0<η) (hp : 0<ρ) (hr : ρ<1) :
    ∃ C D : ℝ, 0<C ∧ 0<D ∧ ∀ n m S : ℕ, 0<n → n < m → (n:ℝ) ≤ ρ*m → 0<S →
      (S:ℝ) ≤ C*n/log ((m:ℝ)/n) → 4*S ≤ m ∧
      ((m.choose (4*S) : ℝ)*128^(4*S))*(2*exp (-c*n)) ≤ D*(m:ℝ)^(-η) := by
  let ℓ := log (1/ρ)
  let b := min 1 (c/4)
  let B := log (128/b)
  let u := c/4/η
  have pu : 0<u := by unfold u;positivity
  have pb : 0<b := by unfold b;positivity
  have pl : 0<ℓ := log_pos ((lt_div_iff₀ hp).mpr (by linarith))
  have pB : 0<B := log_pos ((lt_div_iff₀ pb).mpr
    (by linarith [show b≤1 from min_le_left _ _]))
  obtain ⟨C,pc,H⟩ := sparseScale hc he pl pB
  refine ⟨C,2*exp (-η*log u),pc,by positivity,?_⟩
  intro n m S hn nm sub hs le
  have pn : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have pm : 0<(m:ℝ) := Nat.cast_pos.mpr (hn.trans nm)
  have hl : ℓ ≤ log ((m:ℝ)/n) :=
    log_le_log (by positivity) ((div_le_div_iff₀ hp pn).mpr (by linarith))
  obtain ⟨ks,hd,heL⟩ := H n S _ pn (by exact_mod_cast hs) hl le
  have hk : 4*S ≤ m := (show 4*S ≤ n by exact_mod_cast ks).trans nm.le
  refine ⟨hk,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right (entropy hk pn pm pb) (by positivity))
  rw [←mul_assoc,mul_comm _ 2,mul_assoc,←exp_add,rpow_def_of_pos pm,mul_assoc,
    ←exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤2)
  apply exp_le_exp.mpr
  have bsmall : b ≤ c/4 := min_le_right _ _
  have lg := log_le_sub_one_of_pos (mul_pos pu pn)
  rw [log_mul pu.ne' pn.ne'] at lg
  have last := mul_le_mul_of_nonneg_left lg he.le
  have ex : η*u=c/4 := by unfold u;field_simp
  rw [log_div pm.ne' pn.ne'] at heL
  push_cast
  unfold B at hd
  linarith [mul_le_mul_of_nonneg_right bsmall pn.le,congrArg (fun x => x*(n:ℝ)) ex]

theorem commonIID (ν : ℕ → Law) (entry : ∀ n, 0 < n → Entry n (ν n)) :
    srEnIID (fun n m => srProductSample n m (ν n)) := by
  intro η he ρ hp hr
  obtain ⟨a,pa,aux,hK⟩ := someMoment
  have e : 0<expense a := by unfold expense;positivity
  let t := min (a/2) ((1/16)/expense a)
  have pt : 0<t := by unfold t;positivity
  have ht : t ≤ a/2 := min_le_left _ _
  have rate : expense a * t ≤ 1/16 := by
    rw [mul_comm]
    exact (le_div_iff₀ e).mp (min_le_right _ _)
  obtain ⟨C,D,pC,pD,bd⟩ := polynomial (show 0<t/16 by positivity) he hp hr
  refine ⟨C,D,pC,pD,0,?_⟩
  intro n m S hn _ lt sub hs _ size
  obtain ⟨hk,small⟩ := bd n m S hn lt sub hs size
  have h := entry n hn
  have := matrixLaw h m
  have estimate := (failureBound pa aux pt ht rate h hn hk).trans small
  have final := ENNReal.ofReal_le_ofReal estimate
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at final
  exact final

theorem prove_claim_12 : Audit.A3659.claim_12 := by
  intro μ h
  exact commonIID μ (fun n hn => gaussEntry (h n hn) hn)

theorem prove_claim_13 : Audit.A3659.claim_13 := by
  exact commonIID srBinaryEntry (fun _ hn => binEntry hn)

end Sub.S7985
