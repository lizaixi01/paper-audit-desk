import Mathlib
import Audit.A5875

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7904

open Audit.A5875 Matrix Finset Topology
open scoped Classical

abbrev V (ι : Type) := ι → ℝ
variable {I J : Type} [Fintype I] [Fintype J]

noncomputable def basis (i : I) : V I := fun j => if i=j then 1 else 0

theorem basisDot (i : I) (x : V I) : basis i ⬝ᵥ x = x i := by
  simp [basis,dotProduct]

theorem dotBasis (i : I) (x : V I) : x ⬝ᵥ basis i = x i := by
  rw [dotProduct_comm,basisDot]

theorem dotExt {x y : V I} (eq : ∀ u, x ⬝ᵥ u = y ⬝ᵥ u) : x=y := by
  ext i
  simpa only [dotBasis] using eq (basis i)

theorem represent (f : V I →ₗ[ℝ] ℝ) (x : V I) :
    (fun i => f (basis i)) ⬝ᵥ x = f x := by
  have eq : ∑ i, x i • basis i = x := by
    ext i; simp [basis]
  have e := congrArg f eq
  simp only [map_sum,map_smul,smul_eq_mul] at e
  exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans e

theorem vanishes (U : Submodule ℝ (V I)) (f : V I →ₗ[ℝ] ℝ) {a : ℝ}
    (h : ∀ x ∈ U, f x < a) (x : V I) (hx : x ∈ U) : f x = 0 := by
  by_contra ne
  have le := h _ (U.smul_mem (a / f x) hx)
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ne] at le
  exact lt_irrefl _ le

-- Separate a subspace from the unit simplex. A linear functional bounded
-- above on the subspace annihilates it, and each vertex tests one coefficient.
theorem separate (U : Submodule ℝ (V I)) (h : ∀ x ∈ U, 0 ≤ x → x=0) :
    ∃ z : V I, (∀ i, 0 < z i) ∧ ∀ x ∈ U, z ⬝ᵥ x = 0 := by
  have disj : Disjoint (U : Set (V I)) (stdSimplex ℝ I) := by
    rw [Set.disjoint_left]
    intro x hx hs
    have eq := h x hx hs.1
    have e := hs.2
    simp [eq] at e
  obtain ⟨f,a,b,low,lt,high⟩ := geometric_hahn_banach_closed_compact
    U.convex U.isClosed_of_finiteDimensional (convex_stdSimplex ℝ I) (isCompact_stdSimplex ℝ I) disj
  have ha : 0 < a := by simpa using low 0 U.zero_mem
  refine ⟨fun i => f (basis i),fun i => (ha.trans lt).trans (high _ ?_),?_⟩
  · exact ⟨fun j => by simp [basis];split <;> norm_num,by simp [basis]⟩
  · intro x hx
    exact (represent f.toLinearMap x).trans (vanishes U _ low _ hx)

theorem transposeEval (A : Matrix I J ℝ) (y : V I) (j : J) :
    (Aᵀ *ᵥ y) j = ∑ i, y i * A i j :=
  sum_congr rfl (fun _ _ => mul_comm _ _)

theorem pairing (A : Matrix I J ℝ) (x : V J) (y : V I) :
    (Aᵀ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ (A *ᵥ x) := by
  rw [←dotProduct_transpose_mulVec,dotProduct_comm]

theorem prove_claim_1 : Audit.A5875.claim_1 := by
  intro m n _ _ A b
  constructor
  · intro h
    let U := A.mulVecLin.range
    have out : b ∉ (U : Set (V (Fin m))) := h
    obtain ⟨f,a,small,big⟩ := geometric_hahn_banach_closed_point
      U.convex U.isClosed_of_finiteDimensional out
    let y := fun i => f (basis i)
    have ann (x) : (Aᵀ *ᵥ y) ⬝ᵥ x = 0 := by
      rw [pairing]
      exact (represent f.toLinearMap _).trans (vanishes U _ small _ ⟨x,rfl⟩)
    have ha : 0 < a := by simpa using small 0 U.zero_mem
    refine ⟨y,fun j => ?_,?_⟩
    · rw [←transposeEval,←dotBasis j (Aᵀ *ᵥ y),ann]
    · exact (show y ⬝ᵥ b ≠ 0 from (represent f.toLinearMap b).trans_ne (ha.trans big).ne')
  · rintro ⟨y,h,ne⟩ ⟨x,rfl⟩
    have zero : Aᵀ *ᵥ y = 0 := funext (fun j => (transposeEval A y j).trans (h j))
    apply ne
    change y ⬝ᵥ (A *ᵥ x) = 0
    rw [←pairing,zero,zero_dotProduct]

theorem rowCriterion (A : Matrix I J ℝ) (h : ∀ y, 0 ≤ Aᵀ *ᵥ y → Aᵀ *ᵥ y = 0) :
    ∃ x : V J, A *ᵥ x = 0 ∧ ∀ j, 0 < x j := by
  obtain ⟨x,hx,ann⟩ := separate Aᵀ.mulVecLin.range (by rintro _ ⟨y,rfl⟩;exact h y)
  refine ⟨x,?_,hx⟩
  ext i
  have e : x ⬝ᵥ (Aᵀ *ᵥ basis i) = 0 := ann _ ⟨basis i,rfl⟩
  rwa [dotProduct_transpose_mulVec,basisDot] at e

theorem prove_claim_4 : Audit.A5875.claim_4 := by
  intro m n _ _ A
  constructor
  · intro h
    apply rowCriterion
    intro y hy
    ext j
    by_contra ne
    exact h ⟨y,fun i => (transposeEval A y i) ▸ hy i,j,
      fun eq => ne ((transposeEval _ _ _).trans eq)⟩
  · rintro ⟨x,zero,pos⟩ ⟨y,good,j,nonzero⟩
    have h (k) : 0 ≤ (Aᵀ *ᵥ y) k := by rw [transposeEval];exact good k
    have hj : 0 < (Aᵀ *ᵥ y) j := by
      rw [transposeEval]
      exact lt_of_le_of_ne (good j) nonzero.symm
    have p : 0 < (Aᵀ *ᵥ y) ⬝ᵥ x :=
      sum_pos' (fun i _ => mul_nonneg (h i) (pos i).le) ⟨j,mem_univ _,mul_pos hj (pos j)⟩
    rw [pairing,zero,dotProduct_zero] at p
    exact lt_irrefl _ p

noncomputable def joinMap (A : V I →ₗ[ℝ] V J) : V I →ₗ[ℝ] V (I ⊕ J) where
  toFun x := Sum.elim x (A x)
  map_add' x y := by ext i;cases i <;> simp
  map_smul' t x := by ext i;cases i <;> simp

theorem dotJoin (x : V I) (y : V J) (w : V (I ⊕ J)) :
    w ⬝ᵥ (Sum.elim x y) = (w ∘ Sum.inl) ⬝ᵥ x + (w ∘ Sum.inr) ⬝ᵥ y := by
  simp [dotProduct,Fintype.sum_sum_type]

-- A strict column strategy and a nonnegative row strategy separated
-- at level zero obey a dichotomy.
theorem gameDichotomy (A : Matrix I J ℝ) :
    (∃ y : V I, 0 ≤ y ∧ y ≠ 0 ∧ 0 ≤ Aᵀ *ᵥ y) ∨
      (∃ x : V J, (∀ j, 0 < x j) ∧ ∀ i, (A *ᵥ x) i < 0) := by
  by_cases h : ∃ y : V I, 0 ≤ y ∧ y ≠ 0 ∧ 0 ≤ Aᵀ *ᵥ y
  · exact Or.inl h
  have no : ∀ w ∈ (joinMap Aᵀ.mulVecLin).range, 0 ≤ w → w = 0 := by
    rintro _ ⟨y,rfl⟩ nn
    have e : y = 0 := by
      by_contra ne
      exact h ⟨y,fun i => nn (.inl i),ne,fun j => nn (.inr j)⟩
    rw [e,map_zero]
  obtain ⟨w,hw,ann⟩ := separate _ no
  let x := w ∘ Sum.inr
  refine Or.inr ⟨x,fun j => hw (.inr j),?_⟩
  intro i
  have e : w ⬝ᵥ (Sum.elim (basis i) (Aᵀ *ᵥ basis i)) = 0 := ann _ ⟨basis i,rfl⟩
  rw [dotJoin,dotBasis,dotProduct_transpose_mulVec,basisDot] at e
  change w (.inl i) + (A *ᵥ x) i = 0 at e
  linarith [hw (.inl i)]

theorem positiveTotal {x : V I} (nn : 0 ≤ x) (ne : x ≠ 0) : 0 < ∑ i, x i := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  exact sum_pos' (fun i _ => nn i) ⟨i,mem_univ _,lt_of_le_of_ne (nn i) hi.symm⟩

theorem normalize {x : V I} (nn : 0 ≤ x) (ne : x ≠ 0) :
    (∑ i, x i)⁻¹ • x ∈ stdSimplex ℝ I := by
  have pos := positiveTotal nn ne
  refine ⟨fun i => mul_nonneg (inv_pos.mpr pos).le (nn i),?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,←mul_sum,inv_mul_cancel₀ pos.ne']

theorem positiveRow {B : Matrix I J ℝ} (pos : ∀ i j, 0 < B i j) {x : V J}
    (hx : x ∈ stdSimplex ℝ J) (i : I) : 0 < (B *ᵥ x) i := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < x j := by
    by_contra! h
    have e := hx.2
    have le := sum_nonpos (s := univ) (fun j _ => h j)
    linarith
  exact sum_pos' (fun j _ => mul_nonneg (pos i j).le (hx.1 j)) ⟨j,mem_univ _,mul_pos (pos _ _) hj⟩

-- Minimize the largest payoff ratio. If there were no dual strategy at
-- the minimum, the dichotomy above would strictly lower every ratio.
theorem prove_claim_5 : Audit.A5875.claim_5 := by
  intro m n hm hn A B pos
  have nn : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  let D := stdSimplex ℝ (Fin n)
  have ex : D.Nonempty := ⟨basis ⟨0,hn⟩,⟨fun i => by simp [basis];split <;> norm_num,
    by rw [sum_eq_single (⟨0,hn⟩ : Fin n)];simp [basis];intro j _ ne;simp [basis,ne.symm];simp⟩⟩
  let ratio := fun (i : Fin m) (x : V (Fin n)) => (A*ᵥx) i / (B*ᵥx) i
  let value := fun x => univ.sup' nn (fun i => ratio i x)
  have cont : ContinuousOn value D := by
    apply ContinuousOn.finset_sup'_apply (f:=ratio)
    intro i _
    have h (M : Matrix (Fin m) (Fin n) ℝ) : Continuous (fun x => (M *ᵥ x) i) := by
      exact (continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id)
    exact (h A).continuousOn.div (h B).continuousOn (fun x hx => (positiveRow pos hx i).ne')
  obtain ⟨x,hx,least⟩ := (isCompact_stdSimplex ℝ _).exists_isMinOn ex cont
  let v := value x
  let M := A - v • B
  rcases gameDichotomy M with ⟨z,nz,ne,bd⟩|⟨w,pw,improve⟩
  · let y := (∑ i, z i)⁻¹ • z
    have hy := normalize nz ne
    refine ⟨x,y,v,hx.1,hx.2,hy.1,hy.2,?_,?_⟩
    · intro i
      rw [mul_comm]
      exact (div_le_iff₀ (positiveRow pos hx i)).mp
        (le_sup' (fun l => ratio l x) (mem_univ i))
    · intro j
      have e : 0 ≤ (Mᵀ *ᵥ y) j := by
        unfold y
        rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
        exact mul_nonneg (inv_pos.mpr (positiveTotal nz ne)).le (bd j)
      rw [←transposeEval,←transposeEval]
      unfold M at e
      rw [transpose_sub,transpose_smul,sub_mulVec,smul_mulVec,Pi.sub_apply,Pi.smul_apply,
        smul_eq_mul] at e
      exact sub_nonneg.mp e
  · have ne : w ≠ 0 := by intro h;have g := pw ⟨0,hn⟩;simp [h] at g
    have wn : 0 ≤ w := fun j => (pw j).le
    let y := (∑ i,w i)⁻¹ • w
    have hy : y ∈ D := normalize wn ne
    exfalso
    have lb : v ≤ value y := least hy
    apply lb.not_gt
    apply (sup'_lt_iff nn).mpr
    intro i _
    have e : (M *ᵥ y) i < 0 := by
      unfold y
      rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr (positiveTotal wn ne)) (improve i)
    unfold M at e
    rw [sub_mulVec,smul_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at e
    exact (div_lt_iff₀ (positiveRow pos hy i)).mpr (sub_neg.mp e)

theorem weakGame (A : Matrix I J ℝ) {x : V J} {y : V I} {u v : ℝ}
    (hx : 0 ≤ x) (tx : ∑ j, x j = 1) (hy : 0 ≤ y) (ty : ∑ i, y i = 1)
    (lo : ∀ j, u ≤ (Aᵀ *ᵥ y) j) (hi : ∀ i, (A *ᵥ x) i ≤ v) : u ≤ v := by
  calc
    u = ∑ j, u*x j := by rw [←mul_sum,tx,mul_one]
    _ ≤ (Aᵀ *ᵥ y) ⬝ᵥ x := sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (lo j) (hx j))
    _ = y ⬝ᵥ (A *ᵥ x) := pairing A x y
    _ ≤ ∑ i, y i * v := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hi i) (hy i))
    _ = v := by rw [←sum_mul,ty,one_mul]

theorem prove_claim_3 : Audit.A5875.claim_3 := by
  intro m n hm hn A x v y u hx hy
  obtain ⟨z,w,t,nz,tz,nw,tw,hi,lo⟩ :=
    prove_claim_5 m n hm hn A (Matrix.of (fun _ _ => 1)) (fun _ _ => one_pos)
  have upper (i : Fin m) : (A*ᵥz) i ≤ t := by
    simpa [Matrix.mulVec,dotProduct,tz] using hi i
  have lower (j : Fin n) : t ≤ (Aᵀ*ᵥw) j := by
    rw [transposeEval]
    simpa [tw] using lo j
  exact le_antisymm (weakGame A hx.1 hx.2.1 hy.1 hy.2.1 hy.2.2.1 hx.2.2.1)
    ((hx.2.2.2 z t nz tz upper).trans (hy.2.2.2 w t nw tw lower))

-- Sum witnesses so that every coordinate which can be positive is
-- already positive. On the remaining coordinates the projected subspace
-- cannot contain a nonzero nonnegative vector.
theorem maximal (U : Submodule ℝ (V I)) :
    ∃ x ∈ U, 0 ≤ x ∧ ∀ i, x i = 0 → ∀ z ∈ U, 0 ≤ z → z i = 0 := by
  have ex (i : I) : ∃ y ∈ U, 0 ≤ y ∧ (∀ z ∈ U, 0 ≤ z → 0 < z i → 0 < y i) := by
    by_cases h : ∃ z ∈ U, 0 ≤ z ∧ 0 < z i
    · obtain ⟨z,hz,nn,pos⟩ := h
      exact ⟨z,hz,nn,fun _ _ _ _ => pos⟩
    · exact ⟨0,U.zero_mem,le_rfl,fun z hz nn pos => (h ⟨z,hz,nn,pos⟩).elim⟩
  choose y hy nn pos using ex
  let x := ∑ i, y i
  refine ⟨x,U.sum_mem (fun i _ => hy i),sum_nonneg (fun i _ => nn i),?_⟩
  intro i zero z hz nz
  apply le_antisymm _ (nz i)
  by_contra! lt
  have le : y i i ≤ x i := by
    unfold x
    rw [Finset.sum_apply]
    exact single_le_sum (fun j _ => nn j i) (mem_univ i)
  exact (pos i z hz nz lt).not_ge (le.trans_eq zero)

theorem tucker (U : Submodule ℝ (V I)) :
    ∃ x ∈ U, ∃ y : V I, 0 ≤ x ∧ 0 ≤ y ∧ (∀ w ∈ U, y ⬝ᵥ w = 0) ∧
      ∀ i, 0 < x i + y i := by
  obtain ⟨x,hx,nx,forbid⟩ := maximal U
  let S := {i : I // x i = 0}
  let R : V I →ₗ[ℝ] V S := LinearMap.pi fun i => LinearMap.proj i.val
  have h : ∀ v ∈ U.map R, 0 ≤ v → v = 0 := by
    rintro _ ⟨z,hz,rfl⟩ nn
    let r := ∑ i, |z i| / x i
    have ok : 0 ≤ z + r • x := by
      intro i
      change 0 ≤ z i + r*x i
      rcases (show 0 ≤ x i from nx i).eq_or_lt with zero|lt
      · rw [←zero,mul_zero,add_zero]
        exact nn ⟨i,zero.symm⟩
      have bd : |z i| / x i ≤ r :=
        single_le_sum (fun j _ => div_nonneg (abs_nonneg _) (nx j)) (mem_univ i)
      linarith [(div_le_iff₀ lt).mp bd,neg_le_abs (z i)]
    ext i
    have e := forbid i.val i.property _ (U.add_mem hz (U.smul_mem r hx)) ok
    change z i.val + r*x i.val = 0 at e
    rw [i.property,mul_zero,add_zero] at e
    exact e
  obtain ⟨y,py,ann⟩ := separate _ h
  let L : V I →ₗ[ℝ] ℝ := {
    toFun := fun z => y ⬝ᵥ (R z)
    map_add' := by intros;rw [map_add,dotProduct_add]
    map_smul' := by intros;rw [map_smul,dotProduct_smul];rfl }
  have nn (i : I) (j : S) : 0 ≤ y j * R (basis i) j := by
    apply mul_nonneg (py j).le
    change 0 ≤ basis i j.val
    unfold basis;split <;> norm_num
  have nonneg (i) : 0 ≤ L (basis i) := sum_nonneg (s:=univ) (fun j _ => nn i j)
  refine ⟨x,hx,fun i => L (basis i),nx,nonneg,
    fun z hz => (represent _ z).trans (ann _ ⟨z,hz,rfl⟩),?_⟩
  intro i
  rcases (show 0 ≤ x i from nx i).eq_or_lt with zero|lt
  · rw [←zero,zero_add]
    let j : S := ⟨i,zero.symm⟩
    have one : R (basis i) j = 1 := ite_eq_left rfl
    exact sum_pos' (s:=univ) (fun a _ => nn i a) ⟨j,mem_univ _,by rw [one,mul_one];exact py j⟩
  · exact add_pos_of_pos_of_nonneg lt (nonneg i)

-- The orthogonal complement of the graph of a skew map is obtained by
-- swapping the two coordinate blocks of that graph.
theorem skewSolution (T : V I →ₗ[ℝ] V I)
    (skew : ∀ x y, x ⬝ᵥ (T y) = -((T x) ⬝ᵥ y)) :
    ∃ x : V I, 0 ≤ x ∧ 0 ≤ T x ∧ ∀ i, 0 < x i + T x i := by
  obtain ⟨_,⟨x,rfl⟩,z,nx,nz,ann,strict⟩ := tucker (joinMap T).range
  let b := z ∘ Sum.inr
  have eq : z ∘ Sum.inl = T b := by
    apply dotExt
    intro u
    have e : z ⬝ᵥ (Sum.elim u (T u)) = 0 := ann _ ⟨u,rfl⟩
    rw [dotJoin,skew] at e
    exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])
  refine ⟨x+b,fun i => add_nonneg (nx (.inl i)) (nz (.inr i)),?_,?_⟩
  · rw [map_add,←eq]
    exact fun i => add_nonneg (nx (.inr i)) (nz (.inl i))
  · intro i
    rw [map_add,←eq,Pi.add_apply,Pi.add_apply]
    have gt : 0 < x i + z (.inl i) := strict (.inl i)
    have e : 0 ≤ b i := nz (.inr i)
    have h : 0 ≤ T x i := nx (.inr i)
    simp only [Function.comp_apply]
    linarith

abbrev Aug (I J : Type) := (I ⊕ J) ⊕ Unit
abbrev rowPart (z : V (Aug I J)) := fun i => z (.inl (.inl i))
abbrev colPart (z : V (Aug I J)) := fun j => z (.inl (.inr j))
abbrev scalePart (z : V (Aug I J)) := z (.inr ())

noncomputable def game (A : Matrix I J ℝ) (b : V I) (c : V J) :
    V (Aug I J) →ₗ[ℝ] V (Aug I J) where
  toFun z := Sum.elim (Sum.elim
    (scalePart z • b - A *ᵥ colPart z)
    (Aᵀ *ᵥ rowPart z - scalePart z • c))
    (fun _ => c ⬝ᵥ colPart z - b ⬝ᵥ rowPart z)
  map_add' x y := by
    have he : rowPart (x+y) = rowPart x + rowPart y := rfl
    have hf : colPart (x+y) = colPart x + colPart y := rfl
    have hg : scalePart (x+y) = scalePart x + scalePart y := rfl
    ext i
    rcases i with (i|j)|u <;>
      simp only [he,hf,hg,Pi.add_apply,Sum.elim_inl,Sum.elim_inr,mulVec_add,add_smul,
        Pi.sub_apply,dotProduct_add] <;> ring
  map_smul' t x := by
    have he : rowPart (t • x) = t • rowPart x := rfl
    have hf : colPart (t • x) = t • colPart x := rfl
    have hg : scalePart (t • x) = t * scalePart x := rfl
    ext i
    rcases i with (i|j)|u <;>
      simp only [he,hf,hg,Pi.smul_apply,RingHom.id_apply,Sum.elim_inl,Sum.elim_inr,
        mulVec_smul,Pi.sub_apply,dotProduct_smul,smul_eq_mul] <;> ring

theorem gameDot (A : Matrix I J ℝ) (b : V I) (c : V J) (z w : V (Aug I J)) :
    z ⬝ᵥ (game A b c w) =
      scalePart w * (rowPart z ⬝ᵥ b) - rowPart z ⬝ᵥ (A *ᵥ colPart w) +
      (rowPart w ⬝ᵥ (A *ᵥ colPart z) - scalePart w * (colPart z ⬝ᵥ c)) +
      scalePart z * (c ⬝ᵥ colPart w - b ⬝ᵥ rowPart w) := by
  change z ⬝ᵥ Sum.elim (Sum.elim _ _) _ = _
  rw [dotJoin,dotJoin,dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,
    dotProduct_transpose_mulVec,smul_eq_mul,smul_eq_mul]
  have unit (a : ℝ) : (z ∘ Sum.inr) ⬝ᵥ (fun _ => a) = scalePart z * a := by
    rw [dotProduct,Fintype.sum_unique]
    rfl
  rw [unit]
  rfl

theorem gameSkew (A : Matrix I J ℝ) (b : V I) (c : V J) (z w : V (Aug I J)) :
    z ⬝ᵥ (game A b c w) = -((game A b c z) ⬝ᵥ w) := by
  rw [dotProduct_comm _ w,gameDot,gameDot,dotProduct_comm c (colPart w),
    dotProduct_comm b (rowPart w),dotProduct_comm c (colPart z),dotProduct_comm b (rowPart z)]
  ring

theorem dotNonneg {x y : V I} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x ⬝ᵥ y :=
  sum_nonneg (s:=univ) (fun i _ => mul_nonneg (hx i) (hy i))

theorem dotLe {x y z : V I} (hx : 0 ≤ x) (le : y ≤ z) : x ⬝ᵥ y ≤ x ⬝ᵥ z :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (le i) (hx i))

theorem zeroScale (A : Matrix I J ℝ) (b : V I) (c : V J) {x : V J} {y : V I}
    (p : 0 ≤ x) (q : 0 ≤ y) (rx : A *ᵥ x ≤ 0) (ry : 0 ≤ Aᵀ *ᵥ y)
    (primal : ∃ u : V J, (∀ i, (A *ᵥ u) i ≤ b i) ∧ (∀ j, 0 ≤ u j))
    (dual : ∃ v : V I, (∀ j, c j ≤ (Aᵀ *ᵥ v) j) ∧ (∀ i, 0 ≤ v i)) :
    c ⬝ᵥ x - b ⬝ᵥ y ≤ 0 := by
  obtain ⟨u,au,pu⟩ := primal
  obtain ⟨v,av,pv⟩ := dual
  have le : c ⬝ᵥ x ≤ 0 := by
    rw [dotProduct_comm]
    apply le_trans (dotLe p av)
    rw [dotProduct_transpose_mulVec]
    exact (dotLe pv rx).trans_eq (dotProduct_zero _)
  have ge : 0 ≤ b ⬝ᵥ y := by
    rw [dotProduct_comm]
    refine le_trans ?_ (dotLe q au)
    rw [←pairing]
    exact dotNonneg ry pu
  linarith

theorem prove_claim_6 : Audit.A5875.claim_6 := by
  intro m n _ _ A b c hp hd
  obtain ⟨z,nz,slack,strict⟩ := skewSolution (game A b c) (gameSkew A b c)
  let x := colPart z
  let y := rowPart z
  let t := scalePart z
  have nx : 0 ≤ x := fun j => nz (.inl (.inr j))
  have ny : 0 ≤ y := fun i => nz (.inl (.inl i))
  have ax : 0 ≤ t • b - A *ᵥ x := fun i => slack (.inl (.inl i))
  have ay : 0 ≤ Aᵀ *ᵥ y - t • c := fun j => slack (.inl (.inr j))
  have endPos : 0 < t + (c ⬝ᵥ x - b ⬝ᵥ y) := strict (.inr ())
  have val : 0 ≤ c ⬝ᵥ x - b ⬝ᵥ y := slack (.inr ())
  have pos : 0 < t := by
    rcases (show 0 ≤ t from nz (.inr ())).eq_or_lt with zero|lt
    · rw [←zero,zero_smul,sub_nonneg] at ax ay
      have le := zeroScale A b c nx ny ax ay hp hd
      linarith
    · exact lt
  let X := t⁻¹ • x
  let Y := t⁻¹ • y
  have Xpos : 0 ≤ X := fun j => mul_nonneg (inv_pos.mpr pos).le (nx j)
  have Ypos : 0 ≤ Y := fun i => mul_nonneg (inv_pos.mpr pos).le (ny i)
  have l : b - A *ᵥ X = t⁻¹ • (t • b - A *ᵥ x) := by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ pos.ne',one_smul]
    unfold X
    rw [mulVec_smul]
  have r : Aᵀ *ᵥ Y - c = t⁻¹ • (Aᵀ *ᵥ y - t • c) := by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ pos.ne',one_smul]
    unfold Y
    rw [mulVec_smul]
  have left : 0 ≤ b - A *ᵥ X := by
    rw [l];exact fun i => mul_nonneg (inv_pos.mpr pos).le (ax i)
  have right : 0 ≤ Aᵀ *ᵥ Y - c := by
    rw [r];exact fun j => mul_nonneg (inv_pos.mpr pos).le (ay j)
  have rev : 0 ≤ c ⬝ᵥ X - Y ⬝ᵥ b := by
    unfold X Y
    rw [dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,dotProduct_comm y b,
      ←mul_sub]
    exact mul_nonneg (inv_pos.mpr pos).le val
  have first := dotNonneg Ypos left
  have second := dotNonneg right Xpos
  rw [dotProduct_sub] at first
  rw [sub_dotProduct,pairing] at second
  refine ⟨X,Y,sub_nonneg.mp left,Xpos,sub_nonneg.mp right,Ypos,?_,?_,?_,?_,?_⟩
  · change c ⬝ᵥ X = Y ⬝ᵥ b
    linarith
  · change Y ⬝ᵥ (b-A *ᵥ X) = 0
    rw [dotProduct_sub]
    linarith
  · change (Aᵀ *ᵥ Y-c) ⬝ᵥ X = 0
    rw [sub_dotProduct,pairing]
    linarith
  · intro i
    have good : 0 < y i + (t • b-A *ᵥ x) i := strict (.inl (.inl i))
    change 0 < Y i + (b-A *ᵥ X) i
    rw [l]
    exact (mul_pos (inv_pos.mpr pos) good).trans_eq (mul_add _ _ _)
  · intro j
    have good : 0 < x j + (Aᵀ *ᵥ y-t • c) j := strict (.inl (.inr j))
    change 0 < X j + (Aᵀ *ᵥ Y-c) j
    rw [r]
    exact (mul_pos (inv_pos.mpr pos) good).trans_eq (mul_add _ _ _)

theorem prove_claim_2 : Audit.A5875.claim_2 := by
  intro m n hm hn A b c p d
  obtain ⟨x,y,h1,h2,h3,h4,e,_⟩ := prove_claim_6 m n hm hn A b c p d
  exact ⟨x,y,h1,h2,h3,h4,e⟩

end Sub.S7904
