import Mathlib
import Audit.A3226

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8205

open Audit.A3226 Finset Filter Topology
open scoped Classical ENNReal
variable {a : ℕ → N} {F : W N} {f : CF N}

-- Transfer finite-dimensional unitary representations to the Euclidean
-- model in the statement. This permits direct sums and tensor products.
open scoped TensorProduct
variable {Y : Type} [Group Y] {d e : CF Y} {G D : W Y}

theorem mcRep {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (v w : E) (A : Y → (E ≃ₗᵢ[ℂ] E))
    (one : ∀ u, A 1 u=u) (mul : ∀ x y u, A (x*y) u=A x (A y u))
    (eq : ∀ x, d x=inner ℂ (A x w) v) : matrixCF d := by
  let n : N := ⟨Module.finrank ℂ E,Module.finrank_pos⟩
  let T : E ≃ₗᵢ[ℂ] Vec n := (stdOrthonormalBasis ℂ E).repr
  refine ⟨n,T v,T w,fun x => (T.symm.trans (A x)).trans T,?_,?_,?_⟩
  · intro u;simp [one]
  · intro x y u;simp [mul]
  · intro x;simp [eq,LinearIsometryEquiv.inner_map_map]

theorem mcConst (z : ℂ) : matrixCF (fun _ : Y => z) :=
  mcRep z (1:ℂ) (fun _ => LinearIsometryEquiv.refl ℂ ℂ)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => by simp)

theorem mcScale (z : ℂ) (hd : matrixCF d) : matrixCF (z • d) := by
  obtain ⟨n,v,w,A,o,m,eq⟩ := hd
  exact ⟨n,z • v,w,A,o,m,fun x => by simp [eq,inner_smul_right]⟩

theorem mcAdd (hd : matrixCF d) (he : matrixCF e) : matrixCF (d+e) := by
  obtain ⟨n,v,w,A,o,m,eq⟩ := hd
  obtain ⟨r,b,c,B,o',m',eq'⟩ := he
  refine mcRep (WithLp.toLp 2 (v,b)) (WithLp.toLp 2 (w,c))
    (fun x => LinearIsometryEquiv.withLpProdCongr 2 (A x) (B x)) ?_ ?_ ?_
  · intro u
    apply WithLp.ofLp_injective 2
    exact Prod.ext (o _) (o' _)
  · intro x y u
    apply WithLp.ofLp_injective 2
    exact Prod.ext (m x y _) (m' x y _)
  · intro x
    rw [Pi.add_apply,eq,eq',WithLp.prod_inner_apply]
    rfl

theorem mcMul (hd : matrixCF d) (he : matrixCF e) : matrixCF (d*e) := by
  obtain ⟨n,v,w,A,o,m,eq⟩ := hd
  obtain ⟨r,b,c,B,o',m',eq'⟩ := he
  refine mcRep (v ⊗ₜ[ℂ] b) (w ⊗ₜ[ℂ] c)
    (fun x => TensorProduct.congrIsometry (A x) (B x)) ?_ ?_ ?_
  · intro u
    induction u using TensorProduct.inductionOn with
    | tmul x y => simp [o,o']
    | add a b ha hb => rw [map_add,ha,hb]
  · intro x y u
    induction u using TensorProduct.inductionOn with
    | tmul a b => simp [m,m']
    | add a b ha hb => rw [map_add,ha,hb,map_add,map_add]
  · intro x;simp [eq,eq',TensorProduct.inner_tmul]

noncomputable def reflectVec (n : N) : Vec n ≃ₗᵢ⋆[ℂ] Vec n where
  toFun := fun x => WithLp.toLp 2 (fun i => star (x i))
  invFun := fun x => WithLp.toLp 2 (fun i => star (x i))
  left_inv := by intro x;ext i;simp
  right_inv := by intro x;ext i;simp
  map_add' := by intro x y;ext i;simp
  map_smul' := by intro c x;ext i;simp [star_mul,mul_comm]
  norm_map' := by intro x;simp [EuclideanSpace.norm_eq]

theorem mcStar (hd : matrixCF d) : matrixCF (fun x => star (d x)) := by
  obtain ⟨n,v,w,A,o,m,eq⟩ := hd
  let T := reflectVec n
  let B (x) : Vec n ≃ₗᵢ[ℂ] Vec n := (T.symm.trans (A x)).trans T
  refine ⟨n,T v,T w,B,?_,?_,?_⟩
  · intro u;simp [B,o]
  · intro x y u;simp [B,m]
  · intro x
    simp only [B,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,eq]
    simp [PiLp.inner_apply,RCLike.inner_apply,T,reflectVec,star_sum,star_mul,mul_comm]

theorem mcFinite [Finite Y] (d : CF Y) : matrixCF d := by
  let _ := Fintype.ofFinite Y
  let A := fun x : Y => LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulLeft x)
  refine mcRep (WithLp.toLp 2 d) (EuclideanSpace.single (1:Y) (1:ℂ)) A ?_ ?_ ?_
  · intro u;ext i;change u ((1:Y)⁻¹*i)=u i;simp
  · intro x y u;ext i;change u ((x*y)⁻¹*i)=u (y⁻¹*(x⁻¹*i));simp [mul_assoc]
  · intro x
    have hz : A x (EuclideanSpace.single 1 1)=EuclideanSpace.single x 1 := by
      ext i
      simp [A,EuclideanSpace.single,PiLp.single_apply]
    rw [hz,EuclideanSpace.inner_single_left]
    simp

theorem mcBound (hd : matrixCF d) : bd d := by
  obtain ⟨n,v,w,A,_,_,rep⟩ := hd
  exact ⟨‖w‖*‖v‖,fun x => by
    rw [rep]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])⟩

theorem mcReal (hd : matrixCF d) : matrixCF (fun x => ((d x).re : ℂ)) := by
  have eq : (fun x => ((d x).re:ℂ))=(1/2:ℂ) • (d+fun x => star (d x)) := by
    funext x
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im];ring
  rw [eq]
  exact mcScale _ (mcAdd hd (mcStar hd))

theorem mcPoly (hd : matrixCF d) (p : Polynomial ℝ) :
    matrixCF (fun x => ((p.eval (d x).re:ℝ):ℂ)) := by
  induction p using Polynomial.induction_on with
  | C z => simp only [Polynomial.eval_C];exact mcConst _
  | add p q hp hq =>
    simpa only [Pi.add_def,Polynomial.eval_add,Complex.ofReal_add] using mcAdd hp hq
  | monomial n a h =>
    rw [pow_succ,←mul_assoc]
    simpa only [Pi.mul_def,Polynomial.eval_mul,Polynomial.eval_X,Complex.ofReal_mul]
      using mcMul h (mcReal hd)

structure Cap (d : CF Y) (c : ℂ → ℂ) : Prop where
  fixes : ∀ x, c (d x)=d x
  contract : ∀ z w, ‖c z-c w‖ ≤ ‖z-w‖
  range : ∀ v : CF Y, inheritI d (c ∘ v)
  approx : ∀ e : CF Y, matrixCF e → ∀ ε : ℝ, 0 < ε →
    ∃ v, matrixCF v ∧ ∀ x, ‖c (e x)-v x‖ ≤ ε

-- A single contraction preserves every real interval containing the
-- range of d. On the bounded range of any matrix coefficient, it has
-- uniform polynomial approximants which are again matrix coefficients.
theorem getCap (d : CF Y) : ∃ c, Cap d c := by
  by_cases ex : ∃ a b : ℝ, a ≤ b ∧ withinI d a b
  case neg =>
    refine ⟨id,fun _ => rfl,fun _ _ => le_rfl,fun _ a b l h => (ex ⟨a,b,l,h⟩).elim,?_⟩
    exact fun e he ε pe => ⟨e,he,fun _ => by simp [pe.le]⟩
  obtain ⟨a,b,_,hreal,inside⟩ := ex
  let S := Set.range (fun n => (d n).re)
  let A := sInf S
  let B := sSup S
  have left : BddBelow S := ⟨a,by rintro _ ⟨n,rfl⟩;exact (inside n).1⟩
  have right : BddAbove S := ⟨b,by rintro _ ⟨n,rfl⟩;exact (inside n).2⟩
  have lo (n) : A ≤ (d n).re := csInf_le left (Set.mem_range_self n)
  have hi (n) : (d n).re ≤ B := le_csSup right (Set.mem_range_self n)
  let r := fun z : ℝ => min (max z A) B
  refine ⟨fun z => (r z.re:ℂ),?_,?_,?_,?_⟩
  · intro x
    apply Complex.ext <;> simp [r,max_eq_left (lo x),min_eq_left (hi x),hreal x]
  · intro z w
    have small (x y : ℝ) : |min x B-min y B| ≤ |x-y| := by
      simpa only [max_neg_neg,neg_sub_neg,abs_sub_comm y x,abs_sub_comm (min y B) (min x B)]
        using abs_max_sub_max_le_abs (-x) (-y) (-B)
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (small _ _).trans ((abs_max_sub_max_le_abs _ _ _).trans (Complex.abs_re_le_norm (z-w)))
  · intro v x y _ h
    have xA : x ≤ A := le_csInf (Set.range_nonempty _) (by rintro _ ⟨n,rfl⟩;exact (h.2 n).1)
    have By : B ≤ y := csSup_le (Set.range_nonempty _) (by rintro _ ⟨n,rfl⟩;exact (h.2 n).2)
    refine ⟨fun i => by simp,fun i => ?_⟩
    simp only [Function.comp_apply,r,Complex.ofReal_re]
    exact ⟨le_min (xA.trans (le_max_right _ _)) (xA.trans ((lo i).trans (hi i))),
      (min_le_right _ _).trans By⟩
  · intro e he ε pe
    obtain ⟨C,bound⟩ := mcBound he
    have cont : Continuous r := (continuous_id.max continuous_const).min continuous_const
    obtain ⟨p,approx⟩ := exists_polynomial_near_of_continuousOn (-C) C r cont.continuousOn ε pe
    refine ⟨_,mcPoly he p,?_⟩
    intro x
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact (approx _ (abs_le.mp ((Complex.abs_re_le_norm _).trans (bound x)))).le

omit [Group Y] in
theorem afterSub (h : subW G D) : aftW G D := by
  obtain ⟨r,mono,rfl⟩ := h
  exact ⟨r,mono,Eventually.of_forall fun _ => rfl⟩

omit [Group Y] in
theorem composeW {A : W Y} (h : subW G D) (k : subW D A) : subW G A := by
  obtain ⟨r,hr,rfl⟩ := h
  obtain ⟨s,hs,rfl⟩ := k
  exact ⟨r ∘ s,hr.comp hs,rfl⟩

omit [Group Y] in
theorem transferEnergy (h : aftW G D) {f : CF Y} {c : ℝ}
    (ev : ∀ᶠ i in atTop, energy G f i ≤ c) : ∀ᶠ i in atTop, energy D f i ≤ c := by
  obtain ⟨r,mono,agree⟩ := h
  filter_upwards [agree,mono.tendsto_atTop.eventually ev] with i e up
  unfold energy avgR at *
  rw [e]
  exact up

omit [Group Y] in
theorem diagonalWindow (A : ℕ → W Y) (link : ∀ n, subW (A n) (A (n+1))) :
    ∃ D, subW (A 0) D ∧ ∀ n, aftW (A n) D := by
  choose r mono eq using link
  let step := fun k => Nat.rec (motive:=fun _ => ℕ → ℕ) id
    (fun n u => u ∘ r (k+n))
  have strict (k n : ℕ) : StrictMono (step k n) := by
    induction n with
    | zero => exact strictMono_id
    | succ n ih => exact ih.comp (mono (k+n))
  have path (k n : ℕ) : A (k+n) = A k ∘ step k n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [←Nat.add_assoc,eq (k+n),ih];rfl
  have grow (k t : ℕ) : Monotone (fun n => step k n t) := by
    apply monotone_nat_of_le_succ
    intro n
    exact (strict _ _).monotone ((mono (k+n)).id_le t)
  let σ := fun k i => step k (i-k) i
  have increasing (k) : StrictMono (σ k) := by
    intro i j lt
    exact ((strict k (i-k)) lt).trans_le ((grow k j) (Nat.sub_le_sub_right lt.le k))
  let D := fun i => A i i
  have matchAt (k i) (le : k ≤ i) : D i = A k (σ k i) := by
    have e := path k (i-k)
    rw [Nat.add_sub_of_le le] at e
    exact congrFun e i
  exact ⟨D,⟨_,increasing 0,funext fun i => matchAt _ _ (Nat.zero_le _)⟩,
    fun k => ⟨_,increasing k,(eventually_ge_atTop k).mono (matchAt k)⟩⟩

-- All finite-row estimates below are valid on arbitrary window sets.
noncomputable def sizeR (G : W Y) (d : CF Y) (i : ℕ) := Real.sqrt (energy G d i)

omit [Group Y] in
theorem nonnegE (G : W Y) (d : CF Y) (i : ℕ) : 0 ≤ energy G d i := by
  unfold energy avgR
  positivity

omit [Group Y] in
theorem sqR (G : W Y) (d : CF Y) (i : ℕ) : sizeR G d i ^ 2 = energy G d i :=
  Real.sq_sqrt (nonnegE G d i)

omit [Group Y] in
theorem triangleR (G : W Y) (d e : CF Y) (i : ℕ) :
    sizeR G (d+e) i ≤ sizeR G d i + sizeR G e i := by
  let q := fun v : CF Y => (WithLp.toLp 2 (fun j : G i => v j) : EuclideanSpace ℂ (G i))
  have rep (v) : sizeR G v i = ‖q v‖ / Real.sqrt (G i).card := by
    unfold sizeR energy avgR q
    rw [Real.sqrt_div' _ (Nat.cast_nonneg _),EuclideanSpace.norm_eq]
    rw [←sum_attach]
    rfl
  rw [rep,rep,rep,←add_div]
  exact div_le_div_of_nonneg_right (norm_add_le (q d) (q e)) (Real.sqrt_nonneg _)

omit [Group Y] in
theorem uniE (G : W Y) (i : ℕ) {C : ℝ} (le : ∀ x, ‖d x‖ ≤ C) :
    energy G d i ≤ C^2 := by
  have major := sum_le_sum (s:=G i) (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (le x) 2)
  rw [sum_const,nsmul_eq_mul] at major
  by_cases z : (G i).card = 0
  · simp [energy,avgR,z,sq_nonneg]
  have pos : 0 < ((G i).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
  exact (div_le_iff₀ pos).mpr (by rw [mul_comm];exact major)

omit [Group Y] in
theorem smallR {ε : ℝ} (_pe : 0 < ε) (le : ∀ᶠ i in atTop, sizeR G d i ≤ ε) :
    sn G d ≤ ENNReal.ofReal ε :=
  limsup_le_of_le (by isBoundedDefault) (le.mono fun _ h => ENNReal.ofReal_le_ofReal h)

omit [Group Y] in
theorem finiteE {C : ℝ} (le : ∀ᶠ i in atTop, energy G d i ≤ C) : inL G d := by
  apply lt_of_le_of_lt (smallR (show 0 < Real.sqrt C+1 by positivity) ?_) ENNReal.ofReal_lt_top
  exact le.mono fun _ h => (Real.sqrt_le_sqrt h).trans (by linarith)

omit [Group Y] in
theorem boundedE (fin : inL G d) :
    ∃ C : ℝ, ∀ᶠ i in atTop, energy G d i ≤ C := by
  let C := (sn G d).toReal+1
  have pc : 0 < C := by unfold C;positivity
  have h : sn G d < ENNReal.ofReal C := by
    rw [←ENNReal.ofReal_toReal (show sn G d ≠ ⊤ from fin.ne)]
    exact (ENNReal.ofReal_lt_ofReal_iff pc).mpr (by unfold C;linarith)
  have t : ∀ᶠ i in atTop, rootEnergy G d i < ENNReal.ofReal C := eventually_lt_of_limsup_lt h
  exact ⟨C^2,t.mono fun _ h => (Real.sqrt_le_iff.mp ((ENNReal.ofReal_lt_ofReal_iff pc).mp h).le).2⟩

omit [Group Y] in
theorem subE (G : W Y) (d e : CF Y) (i) :
    energy G (d-e) i ≤ 2*(energy G d i + energy G e i) := by
  have le := triangleR G d (-e) i
  rw [←sub_eq_add_neg,show sizeR G (-e) i = sizeR G e i by simp [sizeR,energy]] at le
  have sq := pow_le_pow_left₀ (show 0 ≤ sizeR G (d-e) i from Real.sqrt_nonneg _) le 2
  nlinarith [sqR G d i,sqR G e i,sqR G (d-e) i,sq_nonneg (sizeR G d i-sizeR G e i)]

omit [Group Y] in
theorem midE (G : W Y) (d p q : CF Y) (i : ℕ) :
    energy G (p-q) i + 4*energy G (d-(1/2:ℂ) • (p+q)) i =
      2*energy G (d-p) i + 2*energy G (d-q) i := by
  unfold energy avgR
  simp only [←mul_div_assoc,←add_div,mul_sum,←sum_add_distrib]
  congr 1
  refine sum_congr rfl ?_
  intro n _
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,←Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im]
  norm_num
  ring

-- Optimize over all further subsequences. At each stage make one
-- more fixed matrix coefficient nearly optimal. The diagonal sequence
-- preserves all of the lower bounds as well as these upper estimates.
def admissible (G : W Y) (d : CF Y) (r : ℝ) :=
  ∃ D, subW G D ∧ ∃ u, matrixCF u ∧ ∀ᶠ j in atTop, energy D (d-u) j ≤ r
noncomputable def floorE (G : W Y) (d : CF Y) := sInf {r | admissible G d r}

theorem lowerE (G : W Y) (d : CF Y) : BddBelow {r | admissible G d r} := by
  refine ⟨0,?_⟩
  rintro _ ⟨D,_,u,_,h⟩
  obtain ⟨_,le⟩ := h.exists
  exact (nonnegE _ _ _).trans le

theorem stableFloor (sub : aftW G D) (he : matrixCF e) {r : ℝ} (lt : r < floorE G d) :
    ∀ᶠ i in atTop, r < energy D (d-e) i := by
  by_contra fail
  obtain ⟨u,inc,eq⟩ := sub
  obtain ⟨σ,hs,good⟩ := extraction_of_frequently_atTop ((not_eventually.mp fail).and_eventually eq)
  have pick : admissible G d r := by
    refine ⟨D ∘ σ,⟨u ∘ σ,inc.comp hs,funext fun i => (good i).2⟩,e,he,?_⟩
    exact Eventually.of_forall fun i => not_lt.mp (good i).1
  exact lt.not_ge (csInf_le (lowerE G d) pick)

noncomputable def err (i : ℕ) := 1/((i:ℝ)+1)
theorem errPos (i) : 0 < err i := by unfold err;positivity

theorem errZero : Tendsto err atTop (𝓝 0) := by
  have t : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun i : ℕ => (i:ℝ)) (fun _ => by linarith) tendsto_natCast_atTop_atTop
  exact t.const_div_atTop _

structure Fits (G : W Y) (d : CF Y) (M : ℝ) (v : ℕ → CF Y) : Prop where
  lower : ∀ e, matrixCF e → ∀ r < M, ∀ᶠ i in atTop, r < energy G (d-e) i
  member : ∀ j, matrixCF (v j)
  upper : ∀ j, ∀ᶠ i in atTop, energy G (d-v j) i ≤ M+err j

theorem minimize (fin : inL G d) : ∃ D, subW G D ∧ ∃ M v, Fits D d M v := by
  obtain ⟨C,le⟩ := boundedE fin
  let S := {B : W Y // subW G B}
  have base (B : S) : admissible B.val d C := by
    refine ⟨B.val,⟨id,strictMono_id,rfl⟩,0,mcConst _,?_⟩
    rw [sub_zero]
    exact transferEnergy (afterSub B.property) le
  have step (j : ℕ) (B : S) : ∃ D : S, subW B.val D.val ∧ ∃ u, matrixCF u ∧
      ∀ᶠ i in atTop, energy D.val (d-u) i ≤ floorE B.val d + err j := by
    have ne : {r | admissible B.val d r}.Nonempty := ⟨C,base B⟩
    obtain ⟨r,⟨D,bd,u,mem,ev⟩,small⟩ := exists_lt_of_csInf_lt ne
      (show floorE B.val d < floorE B.val d+err j from lt_add_of_pos_right _ (errPos j))
    exact ⟨⟨D,composeW B.property bd⟩,bd,u,mem,ev.mono fun _ hi => hi.trans small.le⟩
  choose next link u mem bound using step
  let chain := Nat.rec (motive:=fun _ => S) ⟨G,⟨id,strictMono_id,rfl⟩⟩ next
  let A := fun j => (chain j).val
  obtain ⟨D,sub,diag⟩ := diagonalWindow A (fun i => link i (chain i))
  let r := fun j => floorE (A j) d
  let M := sSup (Set.range r)
  have bdd : BddAbove (Set.range r) := by
    refine ⟨C,?_⟩
    rintro _ ⟨j,rfl⟩
    exact csInf_le (lowerE (A j) d) (base (chain j))
  refine ⟨D,sub,M,fun j => u j (chain j),⟨?_,fun j => mem j (chain j),?_⟩⟩
  · intro e he t lt
    obtain ⟨_,⟨j,rfl⟩,high⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) lt
    exact stableFloor (diag j) he high
  · intro j
    have h : floorE (A j) d ≤ M := le_csSup bdd (Set.mem_range_self j)
    exact transferEnergy (diag (j+1)) ((bound j (chain j)).mono
      (fun _ hi => hi.trans (add_le_add h le_rfl)))

variable {M : ℝ} {v : ℕ → CF Y}
theorem compareFit (h : Fits G d M v) (i j : ℕ) :
    ∀ᶠ k in atTop, energy G (v i-v j) k ≤ 6*err i+2*err j := by
  have mid := mcScale (1/2:ℂ) (mcAdd (h.member i) (h.member j))
  filter_upwards [h.upper i,h.upper j,h.lower _ mid (M-err i) (by linarith [errPos i])] with k hi hj lo
  linarith only [midE G d (v i) (v j) k,hi,hj,lo]

-- In an infinite group the windows grow. Assign each point the value
-- of the approximant for the first selected row in which it appears.
-- Choose the new row large enough that all earlier assignments cost
-- at most err i in its mean square estimate.
noncomputable def oldCost (G : W Y) (v : ℕ → CF Y) (i p : ℕ) :=
  ∑ x ∈ (range (p+1)).biUnion G, ∑ t∈range i, ‖v t x - v i x‖^2

omit [Group Y] in
theorem firstFill (G : W Y) (v : ℕ → CF Y) {σ p : ℕ → ℕ}
    (back : ∀ i t, t < i → σ t ≤ p i) :
    ∃ a : CF Y, ∀ i,
      energy (G ∘ σ) (a-v i) i ≤ oldCost G v i (p i)/((G (σ i)).card:ℝ) := by
  let r (x : Y) := if ex : ∃ t, x∈G (σ t) then Nat.find ex else 0
  let a : CF Y := fun x => v (r x) x
  refine ⟨a,?_⟩
  intro i
  let S := (range (p i+1)).biUnion G
  have spec (x) (hx : x∈G (σ i)) : r x ≤ i ∧ x∈G (σ (r x)) := by
    have ex : ∃ t, x∈G (σ t) := ⟨i,hx⟩
    rw [show r x=Nat.find ex by simp only [r,dite_eq_left ex]]
    exact ⟨Nat.find_min' ex hx,Nat.find_spec ex⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let R := (G (σ i)).filter (fun x => r x < i)
  have sub : R ⊆ S := by
    intro x hx
    obtain ⟨hx,lt⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨σ (r x),mem_range.mpr (Nat.lt_succ_of_le (back _ _ lt)),(spec x hx).2⟩
  have eq : (∑ x∈R, ‖(a-v i) x‖^2) = ∑ x∈G (σ i), ‖(a-v i) x‖^2 := by
    apply sum_subset (filter_subset _ _)
    intro x hx miss
    have e : r x=i := le_antisymm (spec x hx).1
      (le_of_not_gt (fun lt => miss (mem_filter.mpr ⟨hx,lt⟩)))
    simp [a,e]
  change (∑ x∈G (σ i), ‖(a-v i) x‖^2) ≤ oldCost G v i (p i)
  rw [←eq]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (f:=fun x => ∑ t∈range i, ‖v t x - v i x‖^2) (by intros;positivity))
  exact sum_le_sum (fun x hx => single_le_sum
    (f:=fun t => ‖v t x - v i x‖^2) (fun _ _ => sq_nonneg _) (mem_range.mpr (mem_filter.mp hx).2))

theorem fitRows (grow : grows G) (h : Fits G d M v) :
    ∃ σ, StrictMono σ ∧ ∃ a : CF Y,
      (∀ i, energy (G ∘ σ) (a-v i) i ≤ err i) ∧
      (∀ i, energy (G ∘ σ) (d-v i) i ≤ M+err i) ∧
      ∀ i j, j ≤ i → energy (G ∘ σ) (v i-v j) i ≤ 6*err i+2*err j := by
  have step (i p : ℕ) : ∃ k : ℕ, p < k ∧ oldCost G v i p / (G k).card ≤ err i ∧
      energy G (d-v i) k ≤ M+err i ∧
      ∀ j ≤ i, energy G (v i-v j) k ≤ 6*err i+2*err j := by
    have van : Tendsto (fun k => oldCost G v i p / (G k).card) atTop (𝓝 0) :=
      (tendsto_const_nhds (x:=oldCost G v i p)).div_atTop (tendsto_natCast_atTop_atTop.comp grow)
    have cv : ∀ᶠ k in atTop, ∀ j∈range (i+1), energy G (v i-v j) k ≤ 6*err i+2*err j :=
      (eventually_all_finset _).mpr fun j _ => compareFit h i j
    apply Eventually.exists (f:=(atTop : Filter ℕ))
    filter_upwards [eventually_gt_atTop p,van.eventually_lt_const (errPos i),h.upper i,cv] with k lk ok up cmp
    exact ⟨lk,ok.le,up,fun j hj => cmp j (mem_range.mpr (Nat.lt_succ_of_le hj))⟩
  choose next inc small up cmp using step
  let p := Nat.rec (motive:=fun _ => ℕ) 0 next
  let σ := fun i => next i (p i)
  have mono : StrictMono σ := strictMono_nat_of_lt_succ fun i => inc (i+1) (p (i+1))
  have back (i t) (l : t < i) : σ t ≤ p i := by
    cases i with
    | zero => omega
    | succ i => exact mono.monotone (Nat.le_of_lt_succ l)
  obtain ⟨a,ha⟩ := firstFill G v back
  exact ⟨σ,mono,a,fun i => (ha i).trans (small i (p i)),fun i => up i (p i),
    fun i => cmp i (p i)⟩

structure Selected (G : W Y) (d : CF Y) (M : ℝ) (u : CF Y) : Prop where
  lower : ∀ e, matrixCF e → ∀ r < M, ∀ᶠ i in atTop, r < energy G (d-e) i
  upper : ∀ ε : ℝ, 0<ε → ∀ᶠ i in atTop, energy G (d-u) i < M+ε
  near : ∀ ε : ℝ, 0<ε → ∃ e, matrixCF e ∧ ∀ᶠ i in atTop, sizeR G (u-e) i ≤ ε

theorem shrinkE (G : W Y) {c : ℂ → ℂ} (hc : Cap d c) (a b : CF Y) (i) :
    energy G (c ∘ a-c ∘ b) i ≤ energy G (a-b) i :=
  div_le_div_of_nonneg_right
    (sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hc.contract (a x) (b x)) 2)
    (Nat.cast_nonneg _)

theorem selectRows (grow : grows G) (h : Fits G d M v) :
    ∃ D, subW G D ∧ ∃ u, inheritI d u ∧ Selected D d M u := by
  obtain ⟨σ,inc,a,close,up,cmp⟩ := fitRows grow h
  obtain ⟨c,hc⟩ := getCap d
  let D := G ∘ σ
  have Mpos : 0 ≤ M := by
    have lim := (tendsto_const_nhds (x:=M)).add errZero
    rw [add_zero] at lim
    exact ge_of_tendsto' lim fun i => (nonnegE _ _ _).trans (up i)
  refine ⟨D,⟨σ,inc,rfl⟩,c ∘ a,hc.range _,?_,?_,?_⟩
  · intro e he r lt
    exact inc.tendsto_atTop.eventually (h.lower e he r lt)
  · intro ε pe
    have lim : Tendsto (fun i => (Real.sqrt (M+err i)+Real.sqrt (err i))^2) atTop (𝓝 M) := by
      simpa only [add_zero,Real.sqrt_zero,Real.sq_sqrt Mpos] using
        (((tendsto_const_nhds (x:=M)).add errZero).sqrt.add errZero.sqrt).pow 2
    filter_upwards [lim.eventually_lt_const (lt_add_of_pos_right M pe)] with i hi
    have cap := shrinkE D hc d a i
    rw [show c ∘ d=d by exact funext hc.fixes] at cap
    apply cap.trans_lt
    have tri := triangleR D (d-v i) (v i-a) i
    have flip : sizeR D (v i-a) i=sizeR D (a-v i) i := by
      have eq : v i-a= -(a-v i) := by abel
      rw [eq];simp only [sizeR,energy,Pi.neg_apply,norm_neg]
    rw [sub_add_sub_cancel,flip] at tri
    have le : sizeR D (d-a) i ≤ Real.sqrt (M+err i)+Real.sqrt (err i) :=
      tri.trans (add_le_add (Real.sqrt_le_sqrt (up i)) (Real.sqrt_le_sqrt (close i)))
    rw [←sqR]
    exact (pow_le_pow_left₀ (show 0 ≤ sizeR D (d-a) i from Real.sqrt_nonneg _) le 2).trans_lt hi
  · intro ε pe
    have half := half_pos pe
    have low := errZero.eventually_lt_const (show 0 < ε^2/100 by positivity)
    obtain ⟨j,hj⟩ := low.exists
    obtain ⟨e,he,approx⟩ := hc.approx _ (h.member j) _ half
    refine ⟨e,he,?_⟩
    filter_upwards [low,eventually_ge_atTop j] with i hi le
    have aSmall : energy D (a-v j) i ≤ (ε/2)^2 := by
      have bound := subE D (a-v i) (v j-v i) i
      rw [show a-v i-(v j-v i)=a-v j by abel,
        show energy D (v j-v i) i=energy D (v i-v j) i by
          rw [show v j-v i= -(v i-v j) by abel];simp only [energy,Pi.neg_apply,norm_neg]] at bound
      have h1 : energy D (a-v i) i ≤ err i := close i
      have h2 : energy D (v i-v j) i ≤ 6*err i+2*err j := cmp i j le
      linarith only [bound,h1,h2,hi,hj,sq_nonneg ε]
    have tri := triangleR D (c ∘ a-c ∘ v j) (c ∘ v j-e) i
    rw [sub_add_sub_cancel] at tri
    refine tri.trans ((add_le_add ?_ ?_).trans_eq (add_halves ε))
    · exact Real.sqrt_le_iff.mpr ⟨half.le,(shrinkE D hc _ _ _).trans aSmall⟩
    · exact Real.sqrt_le_iff.mpr ⟨half.le,uniE D i (d:=c ∘ v j-e) approx⟩

variable {u : CF Y}

-- Lower bounds for fixed matrix coefficients persist under approximation
-- of u, and so apply to every fixed perturbation u+e.
theorem perturbed (h : Selected G d M u) (he : matrixCF e) {r : ℝ} (lt : r < M) :
    ∀ᶠ i in atTop, r < energy G (d-u-e) i := by
  by_cases sign : r < 0
  · exact .of_forall fun _ => sign.trans_le (nonnegE _ _ _)
  obtain ⟨q,lo,hi⟩ := exists_between lt
  have gap := Real.sqrt_lt_sqrt (le_of_not_gt sign) lo
  obtain ⟨p,hp,close⟩ := h.near _ (sub_pos.mpr gap)
  filter_upwards [close,h.lower _ (mcAdd hp he) q hi] with i near lower
  have tri := triangleR G (d-u-e) (u-p) i
  rw [show d-u-e+(u-p)=d-(p+e) by abel] at tri
  have large : Real.sqrt q < sizeR G (d-(p+e)) i :=
    Real.sqrt_lt_sqrt ((le_of_not_gt sign).trans lo.le) lower
  by_contra! fail
  have small : sizeR G (d-u-e) i ≤ Real.sqrt r := Real.sqrt_le_sqrt fail
  linarith only [tri,near,large,small]

noncomputable def coeff (G : W Y) (d e : CF Y) (i : ℕ) : ℂ :=
  avr G (fun x => d x * e x) i

omit [Group Y] in
theorem expandE (G : W Y) (q e : CF Y) (t : ℝ) (i : ℕ) :
    energy G (q-(t:ℂ) • (fun x => star (e x))) i =
    energy G q i + t^2*energy G e i - 2*t*(coeff G q e i).re := by
  unfold energy avgR coeff avr
  simp only [Complex.div_natCast_re,Complex.re_sum,←mul_div_assoc,←add_div,←sub_div,
    mul_sum,←sum_add_distrib,←sum_sub_distrib]
  congr 1
  refine sum_congr rfl ?_
  intro n _
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.star_def,
    Complex.conj_im,Complex.conj_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

omit [Group Y] in
theorem coeffScale (G : W Y) (q e : CF Y) (z : ℂ) (i : ℕ) :
    coeff G q (z • e) i = z*coeff G q e i := by
  unfold coeff avr
  rw [←mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl (fun _ _ => by simp only [Pi.smul_apply,smul_eq_mul];ring)

theorem realVanish (h : Selected G d M u) (he : matrixCF e) {ε : ℝ} (pe : 0<ε) :
    ∀ᶠ i in atTop, (coeff G (d-u) e i).re < ε := by
  obtain ⟨C,bound⟩ := mcBound he
  let b := C^2+1
  have pb : 0 < b := by unfold b;positivity
  let t := ε/b
  have pt := show 0<t from div_pos pe pb
  have ratio : t*b=ε := div_mul_cancel₀ _ pb.ne'
  let δ := t*ε/4
  have pd : 0 < δ := by unfold δ;positivity
  have mc := mcScale (t:ℂ) (mcStar he)
  filter_upwards [perturbed h mc (show M-δ<M from sub_lt_self _ pd),h.upper δ pd] with i lo hi
  rw [expandE] at lo
  have cost : energy G e i ≤ b := (uniE G i bound).trans (le_add_of_nonneg_right zero_le_one)
  unfold δ at lo hi
  apply lt_of_mul_lt_mul_left _ pt.le
  linarith only [lo,hi,mul_le_mul_of_nonneg_left cost (sq_nonneg t),
    congrArg (fun x => t*x) ratio,mul_pos pt pe]

theorem antiLimit (h : Selected G d M u) (he : matrixCF e) :
    Tendsto (coeff G (d-u) e) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pe
  have small (c : ℂ) := realVanish h (mcScale c he) (half_pos pe)
  filter_upwards [small 1,small (-1),small Complex.I,small (-Complex.I)] with i a b c d
  simp only [coeffScale,one_mul,neg_mul,Complex.neg_re,Complex.I_mul_re] at a b c d
  rw [dist_zero_right]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  rw [←add_halves ε]
  exact add_lt_add (abs_lt.mpr ⟨by linarith,a⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩)

theorem finishSelection (h : Selected G d M u) :
    inL G u ∧ gBes G u ∧ gAnti G (d-u) := by
  have close : gBes G u := by
    intro ε pe
    obtain ⟨e,he,near⟩ := h.near _ (half_pos pe)
    exact ⟨e,he,(smallR (half_pos pe) near).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff pe).mpr (half_lt_self pe))⟩
  have finite : inL G u := by
    obtain ⟨e,he,near⟩ := h.near 1 one_pos
    obtain ⟨C,bnd⟩ := mcBound he
    apply finiteE (C:=2*(1+C^2))
    filter_upwards [near] with i ni
    have a : energy G (u-e) i ≤ 1 := by simpa using (Real.sqrt_le_iff.mp ni).2
    have b := subE G (u-e) (-e) i
    rw [sub_neg_eq_add,sub_add_cancel,
      show energy G (-e) i=energy G e i by simp only [energy,Pi.neg_apply,norm_neg]] at b
    exact b.trans (mul_le_mul_of_nonneg_left (add_le_add a (uniE G i bnd)) (by norm_num))
  exact ⟨finite,close,finiteE ((h.upper 1 one_pos).mono fun _ hi => hi.le),fun _ he => antiLimit h he⟩

theorem prove_claim_46 : Audit.A3226.claim_46 := by
  intro Y _ _ F hf f fin
  cases finite_or_infinite Y with
  | inl inst =>
    have all : gBes F f := by
      intro ε pe
      refine ⟨f,mcFinite f,?_⟩
      rw [sub_self]
      simpa [sn,energy,avgR] using ENNReal.ofReal_pos.mpr pe
    have zero : gAnti F (f-f) := by
      rw [sub_self]
      exact ⟨by simp [inL,sn,energy,avgR],fun a _ => by
        simp only [Pi.zero_apply,zero_mul]
        exact (tendsto_const_nhds (x:=(0:ℂ))).congr fun i => by simp [avr]⟩
    exact ⟨F,f,⟨id,strictMono_id,rfl⟩,fin,all,zero,fun _ _ _ h => h⟩
  | inr inst =>
    have grow : grows F := cardGrows F hf.1 (· * ·)
      (fun _ _ _ e => mul_left_cancel e) (fun x => (hf.2 x).1)
    obtain ⟨B,sub,M,v,fit⟩ := minimize fin
    have big : grows B := by
      obtain ⟨σ,inc,rfl⟩ := sub
      exact (show Tendsto _ _ _ from grow).comp inc.tendsto_atTop
    obtain ⟨D,sub',u,range,choice⟩ := selectRows big fit
    obtain ⟨fu,bu,anti⟩ := finishSelection choice
    exact ⟨D,u,composeW sub sub',fu,bu,anti,range⟩

end Sub.S8205
