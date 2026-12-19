import Mathlib
import Audit.A4427

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7933

open Audit.A4427 Matrix Finset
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

noncomputable def joinMap (A : V I →ₗ[ℝ] V J) : V I →ₗ[ℝ] V (I ⊕ J) where
  toFun x := Sum.elim x (A x)
  map_add' x y := by ext i;cases i <;> simp
  map_smul' t x := by ext i;cases i <;> simp

theorem dotJoin (x : V I) (y : V J) (w : V (I ⊕ J)) :
    w ⬝ᵥ (Sum.elim x y) = (w ∘ Sum.inl) ⬝ᵥ x + (w ∘ Sum.inr) ⬝ᵥ y := by
  simp [dotProduct,Fintype.sum_sum_type]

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


theorem duality (A : Matrix I J ℝ) (b : V I) (c : V J)
    (hp : ∃ x : V J, (∀ i, (A *ᵥ x) i ≤ b i) ∧ (∀ j, 0 ≤ x j))
    (hd : ∃ y : V I, (∀ j, c j ≤ (Aᵀ *ᵥ y) j) ∧ (∀ i, 0 ≤ y i)) :
    ∃ x : V J, ∃ y : V I, A *ᵥ x ≤ b ∧ 0 ≤ x ∧ c ≤ Aᵀ *ᵥ y ∧ 0 ≤ y ∧
      c ⬝ᵥ x = y ⬝ᵥ b := by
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
  exact ⟨X,Y,sub_nonneg.mp left,Xpos,sub_nonneg.mp right,Ypos,by linarith⟩

-- Add an identity block for the upper bounds xₜ ≤ 1.
variable {m n : ℕ} {a : Fin m → Fin n → ℝ} {b p : V (Fin m)} {π x y : V (Fin n)}

noncomputable def stacked (a : Fin m → Fin n → ℝ) : Matrix (Fin m ⊕ Fin n) (Fin n) ℝ :=
  Matrix.of (Sum.elim a (1 : Matrix (Fin n) (Fin n) ℝ))
noncomputable def budget (b : V (Fin m)) (n : ℕ) : V (Fin m ⊕ Fin n) :=
  Sum.elim b (fun _ => 1)

theorem stackPrimal : PrimalFeasible m n a b x ↔ (stacked a *ᵥ x ≤ budget b n ∧ 0 ≤ x) := by
  have e (j) : (stacked a *ᵥ x) (.inr j) = x j :=
    congrFun (Matrix.one_mulVec x) j
  constructor
  · rintro ⟨h,l⟩
    refine ⟨?_,fun j => (l j).1⟩
    rintro (i|j)
    · exact h i
    · rw [e];exact (l j).2
  · rintro ⟨h,l⟩
    exact ⟨fun i => h (.inl i),fun j => ⟨l j,(e j).symm.trans_le (h (.inr j))⟩⟩

theorem stackDual (z : V (Fin m ⊕ Fin n)) :
    DualFeasible m n π a (z ∘ Sum.inl) (z ∘ Sum.inr) ↔
      π ≤ (stacked a)ᵀ *ᵥ z ∧ 0 ≤ z := by
  have e (j : Fin n) : ((stacked a)ᵀ *ᵥ z) j =
      (∑ i, a i j * z (.inl i)) + z (.inr j) := by
    rw [Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
    change (∑ i, a i j * z (.inl i)) + (∑ i, (1 : Matrix (Fin n) (Fin n) ℝ) i j * z (.inr i)) = _
    simp [Matrix.one_apply,ite_mul]
  constructor
  · rintro ⟨hp,hy,h⟩
    refine ⟨fun j => (h j).trans_eq (e j).symm,?_⟩
    rintro (i|j)
    · exact hp i
    · exact hy j
  · rintro ⟨h,l⟩
    exact ⟨fun i => l (.inl i),fun j => l (.inr j),fun j => (h j).trans_eq (e j)⟩

theorem stackDualValue (z : V (Fin m ⊕ Fin n)) :
    z ⬝ᵥ budget b n = DualObjective m n b (z ∘ Sum.inl) (z ∘ Sum.inr) := by
  rw [budget,dotJoin,dotProduct_comm _ b]
  simp [dotProduct,DualObjective]

theorem matching (hp : ∃ x, PrimalFeasible m n a b x) (hd : ∃ p y, DualFeasible m n π a p y) :
    ∃ x p y, PrimalFeasible m n a b x ∧ DualFeasible m n π a p y ∧
      PrimalObjective n π x = DualObjective m n b p y := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨p,y,hy⟩ := hd
  obtain ⟨u,z,h1,h2,h3,h4,eq⟩ := duality (stacked a) (budget b n) π
    ⟨x,(stackPrimal.mp hx).1,(stackPrimal.mp hx).2⟩
    ⟨Sum.elim p y,((stackDual _).mp hy).1,((stackDual _).mp hy).2⟩
  exact ⟨u,_,_,stackPrimal.mpr ⟨h1,h2⟩,(stackDual z).mpr ⟨h3,h4⟩,eq.trans (stackDualValue z)⟩

theorem weak (hx : PrimalFeasible m n a b x) (hy : DualFeasible m n π a p y) :
    PrimalObjective n π x ≤ DualObjective m n b p y := by
  let z := Sum.elim p y
  obtain ⟨ax,nx⟩ := stackPrimal.mp hx
  obtain ⟨az,nz⟩ := (stackDual (π:=π) (a:=a) z).mp hy
  change π ⬝ᵥ x ≤ _
  rw [dotProduct_comm]
  exact (dotLe nx az).trans ((dotProduct_transpose_mulVec (stacked a) x z).trans_le
    ((dotLe nz ax).trans_eq (stackDualValue z)))

theorem best (h : ValidInput m n π a) (hb : BudgetLower m b 0) :
    ∃ x p y, IsPrimalOpt m n π a b x ∧ DualFeasible m n π a p y ∧
      OptValue m n π a b = DualObjective m n b p y := by
  have primal : PrimalFeasible m n a b 0 :=
    ⟨fun i => by simpa using hb i,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  have dual : DualFeasible m n π a 0 π :=
    ⟨fun _ => le_rfl,h.1,by simp⟩
  obtain ⟨x,p,y,hx,hy,eq⟩ := matching ⟨0,primal⟩ ⟨_,_,dual⟩
  refine ⟨x,p,y,⟨hx,fun z hz => (weak hz hy).trans_eq eq.symm⟩,hy,?_⟩
  apply IsGreatest.csSup_eq
  exact ⟨⟨x,hx,eq.symm⟩,by rintro _ ⟨z,hz,rfl⟩;exact weak hz hy⟩

theorem prove_claim_1 : Audit.A4427.claim_1 := by
  intro m n π a b x p y hx hy
  obtain ⟨z,q,w,hz,hw,eq⟩ := matching ⟨x,hx.1⟩ ⟨p,y,hy.1⟩
  have reverse := (hy.2 q w hw).trans (eq.symm.trans_le (hx.2 z hz))
  let d := fun t => π t - PriceValue m n a p t
  have price (t) : d t ≤ y t := sub_le_iff_le_add'.mpr (hy.1.2.2 t)
  have gaps (t) : 0 ≤ y t - d t * x t := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_right (price t) (hx.1.2 t).1).trans
      (mul_le_of_le_one_right (hy.1.2.1 t) (hx.1.2 t).2))
  have budget : (∑ t, PriceValue m n a p t * x t) ≤ ∑ i, b i*p i := by
    unfold PriceValue
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    convert mul_le_mul_of_nonneg_right (hx.1.1 i) (hy.1.1 i) using 1
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have zero : (∑ t, (y t - d t*x t)) = 0 := by
    apply le_antisymm _ (sum_nonneg (fun t _ => gaps t))
    unfold d
    simp only [sub_mul,sum_sub_distrib]
    unfold DualObjective PrimalObjective at reverse
    linarith
  have tight (t) : y t = d t*x t :=
    sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => gaps i)).mp zero t (mem_univ t))
  have one (t) (high : π t > PriceValue m n a p t) : x t = 1 := by
    apply le_antisymm (hx.1.2 t).2
    apply le_of_mul_le_mul_left _ (show 0 < d t from sub_pos.mpr high)
    rw [mul_one,←tight]
    exact price _
  refine ⟨?_,fun tie => le_trans (card_le_card ?_) (tie p)⟩
  · intro t
    unfold ThresholdAlloc
    split
    · exact (one t ‹_›).symm.le
    · exact (hx.1.2 t).1
  · intro t ht
    have ne := (mem_filter.mp ht).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    unfold ThresholdAlloc at ne
    rcases lt_trichotomy (PriceValue m n a p t) (π t) with hi|same|lo
    · exact (ne ((one _ hi).trans (ite_eq_left hi).symm)).elim
    · exact same
    · rw [ite_eq_right lo.not_gt] at ne
      have neg : d t < 0 := sub_neg.mpr lo
      exact (mul_neg_of_neg_of_pos neg (lt_of_le_of_ne (hx.1.2 t).1 (Ne.symm ne))).not_ge
        ((hy.1.2.1 t).trans_eq (tight t)) |>.elim

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
theorem factorialPos (n : ℕ) : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos _
theorem avgConst (n : ℕ) (c : ℝ) : avgPerm n (fun _ => c) = c := by
  simp only [avgPerm,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (factorialPos n).ne'

theorem avgMono {F G : Perm n → ℝ} (h : ∀ σ, F σ ≤ G σ) : avgPerm n F ≤ avgPerm n G :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (factorialPos _).le

theorem avgAdd (F G : Perm n → ℝ) : avgPerm n (fun σ => F σ+G σ) = avgPerm n F + avgPerm n G :=
  by rw [avgPerm,avgPerm,avgPerm,sum_add_distrib,add_div]
theorem avgScale (c : ℝ) (F : Perm n → ℝ) :
    avgPerm n (fun σ => c*F σ) = c * avgPerm n F :=
  by rw [avgPerm,avgPerm,←mul_sum,mul_div_assoc]
theorem avgSum {ι : Type} (S : Finset ι) (F : Perm n → ι → ℝ) :
    avgPerm n (fun σ => ∑ i ∈ S, F σ i) = ∑ i ∈ S, avgPerm n (fun σ => F σ i) := by
  unfold avgPerm
  rw [sum_comm,sum_div]

theorem swapAvg (F : Perm n → ℝ) (i j : Fin n) :
    avgPerm n F = avgPerm n (fun σ => F (σ * Equiv.swap i j)) := by
  unfold avgPerm
  congr 1
  symm
  exact Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ (fun _ => rfl)

theorem avgCoord (hn : 0<n) (y : V (Fin n)) (i : Fin n) :
    avgPerm n (fun σ => y (σ i)) = (∑ j, y j) / n := by
  have all (j) : avgPerm n (fun σ => y (σ j)) = avgPerm n (fun σ => y (σ i)) := by
    rw [swapAvg _ j i]
    simp
  have h := avgSum univ (fun σ j => y (σ j))
  have same (σ : Perm n) : ∑ j, y (σ j) = ∑ j, y j := Equiv.sum_comp _ _
  simp_rw [same,all] at h
  rw [avgConst,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rwa [eq_div_iff (Nat.cast_pos.mpr hn).ne',mul_comm,eq_comm]

theorem prove_claim_8 : Audit.A4427.claim_8 := by
  intro m n l π a b _ hn hl valid hb
  obtain ⟨x,p,y,_,dual,eq⟩ := best valid hb
  let cast := Fin.castLEEmb hl
  let D := (l:ℝ)/n
  let cap := ScaledCapacity m n l b
  have upper (σ : Perm n) :
      OptValue m l (prefixPi n l π σ) (prefixA m n l a σ) cap ≤
        D*(∑ i, b i * p i) + ∑ t : Fin l, y (σ (cast t)) := by
    let z := fun t : Fin l => y (σ (cast t))
    have dual' : DualFeasible m l (prefixPi n l π σ) (prefixA m n l a σ) p z := by
      refine ⟨dual.1,fun _ => dual.2.1 _,?_⟩
      intro t
      simp only [prefixPi,prefixA,dite_eq_left (t.isLt.trans_le hl)]
      exact dual.2.2 _
    have val : DualObjective m l cap p z = D*(∑ i, b i*p i) + ∑ t, y (σ (cast t)) := by
      simp only [DualObjective,cap,D,ScaledCapacity,mul_sum,mul_assoc,z]
    have ok : PrimalFeasible m l (prefixA m n l a σ) cap 0 := by
      refine ⟨fun i => ?_,fun _ => ⟨le_rfl,zero_le_one⟩⟩
      simpa [cap,ScaledCapacity] using mul_nonneg (show 0 ≤ D by unfold D;positivity) (hb i)
    apply csSup_le
    · exact ⟨_,_,ok,rfl⟩
    · rintro _ ⟨u,h,rfl⟩
      exact (weak h dual').trans_eq val
  apply le_trans (avgMono upper)
  rw [avgAdd,avgConst,avgSum,eq]
  simp_rw [avgCoord hn]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,DualObjective]
  unfold D
  exact le_of_eq (by ring)

-- Sampling without replacement. Swap a new position j with each position
-- i, and pair the two permutations. For i inside S the difference reduces
-- to the square of the difference of the two entries times a positive product.
theorem swapProduct (v : Fin n → ℝ) (i j : Fin n)
    (S : Finset (Fin n)) (hi : i ∉ S) (hj : j ∉ S) (σ : Perm n) :
    (∏ k ∈ S, v ((σ * Equiv.swap i j) k)) = ∏ k ∈ S, v (σ k) := by
  apply prod_congr rfl
  intro k hk
  rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne
    (show k ≠ i from fun e => hi (e ▸ hk)) (show k ≠ j from fun e => hj (e ▸ hk))]

theorem negAssoc (v : Fin n → ℝ) (pos : ∀ i, 0 ≤ v i)
    (S : Finset (Fin n)) {j : Fin n} (hj : j ∉ S) (i : Fin n) :
    avgPerm n (fun σ => v (σ j) * ∏ k ∈ S, v (σ k)) ≤
    avgPerm n (fun σ => v (σ i) * ∏ k ∈ S, v (σ k)) := by
  let F := fun (a : Fin n) (σ : Perm n) => v (σ a) * ∏ k ∈ S, v (σ k)
  let G := fun (a : Fin n) (σ : Perm n) => F a (σ * Equiv.swap i j)
  have point (σ) : F j σ + G j σ ≤ F i σ + G i σ := by
    by_cases hi : i ∈ S
    · let W := ∏ k ∈ S.erase i, v (σ k)
      have w : 0 ≤ W := prod_nonneg (fun _ _ => pos _)
      have e := swapProduct v i j (S.erase i) (notMem_erase _ _) (fun h => hj (mem_of_mem_erase h)) σ
      unfold G F
      rw [←mul_prod_erase S (fun k => v (σ k)) hi,
        ←mul_prod_erase S (fun k => v ((σ * Equiv.swap i j) k)) hi,e]
      simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
      linarith [mul_nonneg (sq_nonneg (v (σ i)-v (σ j))) w]
    · unfold G F
      rw [swapProduct v i j S hi hj]
      simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
      exact le_of_eq (add_comm _ _)
  have e := avgMono point
  have eq (k) : avgPerm n (G k) = avgPerm n (F k) := (swapAvg _ i j).symm
  rw [avgAdd,avgAdd,eq,eq] at e
  change avgPerm n (F j) ≤ avgPerm n (F i)
  linarith

theorem productCap (hn : 0<n) (v : Fin n → ℝ) (pos : ∀ i, 0 ≤ v i) (S : Finset (Fin n)) :
    avgPerm n (fun σ => ∏ k ∈ S, v (σ k)) ≤ (meanOf n v)^S.card := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have nn : 0 ≤ meanOf n v := mul_nonneg (inv_pos.mpr np).le (sum_nonneg fun i _ => pos i)
  induction S using Finset.induction_on with
  | empty => simp [avgConst]
  | @insert j S hj ih =>
    let W := fun σ : Perm n => ∏ k ∈ S, v (σ k)
    have e := sum_le_sum (s:=univ) (fun i _ => negAssoc v pos S hj i)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ←avgSum univ (fun σ i => v (σ i) * W σ)] at e
    have h (σ : Perm n) : ∑ i, v (σ i) * W σ = (∑ i, v i)*W σ := by
      rw [←sum_mul,Equiv.sum_comp]
    simp_rw [h] at e
    rw [avgScale] at e
    simp only [prod_insert hj,card_insert_of_notMem hj,pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_left ih nn)
    rw [meanOf,mul_assoc,inv_mul_eq_div]
    exact (le_div_iff₀ np).mpr (by rwa [mul_comm])

theorem expLow (z : ℝ) (hz : z ≤ 0) : Real.exp z ≤ 1+z+z^2/2 := by
  let f := fun x : ℝ => 1+x+x^2/2-Real.exp x
  have d (x : ℝ) : HasDerivAt f (1+x-Real.exp x) x := by
    have g := (((hasDerivAt_id' x).const_add (1:ℝ)).add
      (((hasDerivAt_id' x).pow 2).div_const 2)).sub (Real.hasDerivAt_exp x)
    convert g using 1
    ring
  have anti : Antitone f :=
    antitone_of_deriv_nonpos (fun x => (d x).differentiableAt)
      (fun x => by rw [(d x).deriv];linarith [Real.add_one_le_exp x])
  have le := anti hz
  simp [f] at le
  linarith

theorem expControl {z b : ℝ} (hb : 0 ≤ b) (lim : b < 2) (hz : z ≤ b) :
    Real.exp z ≤ 1+z+z^2/(2-b) := by
  rcases le_or_gt z 0 with neg|pos
  · exact (expLow _ neg).trans (by
      gcongr
      linarith)
  let f := fun x : ℝ => 2+x-(2-x)*Real.exp x
  have d (x : ℝ) : HasDerivAt f (1-(1-x)*Real.exp x) x := by
    have g := ((hasDerivAt_id' x).const_add (2:ℝ)).sub
      (((hasDerivAt_id' x).const_sub 2).mul (Real.hasDerivAt_exp x))
    convert g using 1
    ring
  have up : Monotone f := by
    apply monotone_of_deriv_nonneg (fun x => (d x).differentiableAt)
    intro x
    have le := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at le
    rw [(d x).deriv];linarith
  have le := up pos.le
  simp [f] at le
  calc
    _ ≤ 1+z+z^2/(2-z) := by
      rw [←sub_le_iff_le_add',le_div_iff₀ (by linarith : 0 < 2-z)]
      linarith
    _ ≤ _ := by gcongr

theorem expMean (hn : 0<n) (c : V (Fin n)) {V B t : ℝ}
    (mean : ∑ j, c j = 0) (sq : (∑ j, (c j)^2) ≤ n*V) (nn : 0 ≤ B)
    (bd : ∀ j, c j ≤ B) (ht : 0<t) (lim : t*B < 2) :
    meanOf n (fun i => Real.exp (t*c i)) ≤ Real.exp (t^2*V/(2-t*B)) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have den := sub_pos.mpr lim
  have e := sum_le_sum (s:=univ) (fun i _ =>
    expControl (mul_nonneg ht.le nn) lim (mul_le_mul_of_nonneg_left (bd i) ht.le))
  simp only [sum_add_distrib,←sum_div,mul_pow,←mul_sum,mean,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,mul_zero,add_zero] at e
  apply le_trans _ (Real.add_one_le_exp _)
  rw [meanOf,inv_mul_eq_div,div_le_iff₀ np]
  apply le_trans e
  rw [add_mul,one_mul,add_comm,mul_comm _ (n:ℝ),←mul_div_assoc]
  rw [mul_left_comm]
  exact add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left sq (sq_nonneg _)) den.le) le_rfl

theorem expTail (hn : 0<n) (c : V (Fin n)) {V B t : ℝ}
    (mean : ∑ j, c j = 0) (sq : (∑ j, (c j)^2) ≤ n*V) (nn : 0 ≤ B)
    (bd : ∀ j, c j ≤ B) (ht : 0<t) (lim : t*B < 2)
    (S : Finset (Fin n)) (d : ℝ) :
    avgPerm n (fun σ => if d ≤ ∑ i ∈ S, c (σ i) then 1 else 0) ≤
      Real.exp ((S.card:ℝ)*(t^2*V/(2-t*B)) - t*d) := by
  let v := fun i => Real.exp (t*c i)
  have e := productCap hn v (fun i => (Real.exp_pos _).le) S
  have nnv : 0 ≤ meanOf n v :=
    mul_nonneg (by positivity) (sum_nonneg (fun _ _ => (Real.exp_pos _).le))
  have le := pow_le_pow_left₀ nnv (expMean hn c mean sq nn bd ht lim) S.card
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),mul_comm,←avgScale,Real.exp_nat_mul]
  apply le_trans _ (e.trans le)
  apply avgMono
  intro σ
  unfold v
  rw [←Real.exp_sum,←mul_sum]
  split
  · rw [mul_one];exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ‹_› ht.le)
  · rw [mul_zero];exact (Real.exp_pos _).le

theorem bern (hn : 0<n) (c : V (Fin n)) {v B d : ℝ}
    (mean : ∑ j, c j = 0) (sq : (∑ j, (c j)^2) ≤ n*v)
    (nn : 0 ≤ B) (bd : ∀ j, c j ≤ B)
    (S : Finset (Fin n)) (sz : 0 < S.card) (pos : 0<v) (hd : 0<d) :
    avgPerm n (fun σ => if d ≤ ∑ i ∈ S, c (σ i) then 1 else 0) ≤
      Real.exp ((-d^2)/(2*S.card*v+d*B)) := by
  let D := 2*(S.card:ℝ)*v+d*B
  let t := 2*d/D
  have sp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr sz
  have dp : 0 < D := by unfold D;positivity
  have tp : 0 < t := by unfold t; positivity
  have lim : t*B < 2 := by
    unfold t
    rw [div_mul_eq_mul_div,div_lt_iff₀ dp]
    unfold D
    linarith [mul_pos sp pos]
  have denom : 2-t*B = 4*(S.card:ℝ)*v/D := by
    unfold t
    field_simp
    unfold D
    ring
  apply (expTail hn c mean sq nn bd tp lim S d).trans_eq
  congr 1
  rw [denom]
  change _ = -d^2/D
  unfold t
  field_simp
  ring

theorem centerFacts (hn : 0<n) (c : V (Fin n)) :
    let a := meanOf n c
    let s := spreadOf n c
    let v := varianceOf n c
    (∑ j, (c j-a)) = 0 ∧ (∑ j, (c j-a)^2) = n*v ∧
    0 ≤ s ∧ ∀ j, |c j-a| ≤ s := by
  intro a s v
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h := Set.finite_range c
  let u := sSup (Set.range c)
  let l := sInf (Set.range c)
  have hi (j) : c j ≤ u := le_csSup h.bddAbove (Set.mem_range_self _)
  have lo (j) : l ≤ c j := csInf_le h.bddBelow (Set.mem_range_self _)
  have eq : ∑ j, c j = n*a := by unfold a meanOf;rw [mul_inv_cancel_left₀ np.ne']
  have upper := sum_le_sum (s:=univ) (fun j _ => hi j)
  have lower := sum_le_sum (s:=univ) (fun j _ => lo j)
  rw [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at upper lower
  have ua := le_of_mul_le_mul_left upper np
  have la := le_of_mul_le_mul_left lower np
  refine ⟨?_,?_,sub_nonneg.mpr (la.trans ua),?_⟩
  · rw [sum_sub_distrib,eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_self]
  · unfold v varianceOf
    rw [mul_inv_cancel_left₀ np.ne']
  · intro j
    change |c j-a| ≤ u-l
    exact abs_le.mpr ⟨by linarith [lo j],by linarith [hi j]⟩

theorem bothTails (hn : 0<n) (c : V (Fin n)) (S : Finset (Fin n)) (sz : 0<S.card)
    (d : ℝ) (hd : 0<d) :
    avgPerm n (fun σ => if d ≤ |(∑ i ∈ S, c (σ i))-S.card*meanOf n c| then 1 else 0) ≤
      2*Real.exp ((-d^2)/(2*S.card*varianceOf n c+d*spreadOf n c)) := by
  obtain ⟨m,s,b,h⟩ := centerFacts hn c
  let x := fun i => c i-meanOf n c
  by_cases pos : 0 < varianceOf n c
  · have h1 := bern hn x m s.le b (fun i => (abs_le.mp (h i)).2) S sz pos hd
    have h2 := bern hn (fun i => -x i) (by rw [sum_neg_distrib,m,neg_zero])
      (by simp only [neg_sq];exact s.le) b (fun i => neg_le.mp (abs_le.mp (h i)).1) S sz pos hd
    rw [two_mul]
    apply le_trans _ (add_le_add h1 h2)
    rw [←avgAdd]
    apply avgMono
    intro σ
    simp only [sum_neg_distrib,x,sum_sub_distrib,sum_const,nsmul_eq_mul]
    split
    · rename_i le
      rcases le_abs.mp le with lo|hi
      · rw [ite_eq_left lo];split <;> norm_num
      · rw [ite_eq_left hi];split <;> norm_num
    · split_ifs <;> norm_num
  · have vanish : ∑ j, x j^2 = 0 :=
      le_antisymm (s.trans_le (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (le_of_not_gt pos))) (sum_nonneg (fun _ _ => sq_nonneg _))
    have e (i) : c i = meanOf n c := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).mp vanish i (mem_univ _)))
    apply le_trans _ (by positivity : (0:ℝ) ≤ _)
    have cap : avgPerm n (fun _ => 0) = 0 := avgConst _ _
    apply le_trans _ cap.le
    apply avgMono
    intro σ
    simp [e,hd.not_ge]

theorem injReindex (r n : ℕ) (σ : Perm n) (g : (Fin r → Fin n) → ℝ) :
    ∑ f ∈ injSamples r n, g (σ ∘ f) = ∑ f ∈ injSamples r n, g f := by
  apply sum_bij (fun f _ => σ ∘ f)
  · intro f hf
    exact mem_filter.mpr ⟨mem_univ _,σ.injective.comp (mem_filter.mp hf).2⟩
  · intro f _ h _ e
    exact funext (fun i => σ.injective (congrFun e i))
  · intro h hh
    exact ⟨σ.symm ∘ h,mem_filter.mpr
      ⟨mem_univ _,σ.symm.injective.comp (mem_filter.mp hh).2⟩,by ext;simp⟩
  · intro _ _;rfl

theorem prove_claim_11 : Audit.A4427.claim_11 := by
  intro n r c hr le d hd
  let C := 2*Real.exp ((-d^2)/(2*r*varianceOf n c+d*spreadOf n c))
  let g := fun f : Fin r → Fin n =>
    if d ≤ |(∑ i, c (f i))-r*meanOf n c| then (1:ℝ) else 0
  let S := injSamples r n
  have nonempty : S.Nonempty := ⟨Fin.castLEEmb le,
    mem_filter.mpr ⟨mem_univ _,(Fin.castLEEmb le).injective⟩⟩
  have pos : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr nonempty)
  have bd (f) (hf : f ∈ S) : avgPerm n (fun σ => g (σ ∘ f)) ≤ C := by
    let e : Fin r ↪ Fin n := ⟨f,(mem_filter.mp hf).2⟩
    have card : (univ.map e).card = r := by rw [card_map,card_univ,Fintype.card_fin]
    have h := bothTails (hr.trans_le le) c _ (hr.trans_eq card.symm) d hd
    simp only [card,sum_map] at h
    exact h
  have h := sum_le_sum bd
  rw [←avgSum S (fun σ f => g (σ ∘ f)),sum_const,nsmul_eq_mul] at h
  unfold S at h
  simp_rw [injReindex r n _ g] at h
  rw [avgConst] at h
  unfold g at h
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,mul_comm _ C] at h
  exact (div_le_iff₀ pos).mpr h

noncomputable def chosen (π : V (Fin n)) (a : Fin m → Fin n → ℝ) (p : V (Fin m)) :=
  univ.filter (fun j => PriceValue m n a p j < π j)

noncomputable def patterns (π : V (Fin n)) (a : Fin m → Fin n → ℝ) :=
  univ.filter (fun s => ∃ p, chosen π a p = s)

theorem signChoice {s : Finset (Fin n)} (h : (patterns π a).Shatters s)
    (f : s → Prop) : ∃ p, ∀ j : s, PriceValue m n a p j < π j ↔ f j := by
  let T := Finset.univ.filter f
  let e : s ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨W,hW,eq⟩ := h (t:=T.map e) (by
    intro j hj; obtain ⟨k,_,rfl⟩ := mem_map.mp hj;exact k.property)
  obtain ⟨p,rfl⟩ := (mem_filter.mp hW).2
  refine ⟨p,fun j => ?_⟩
  have test := congrArg (fun A : Finset (Fin n) => e j ∈ A) eq
  simpa [e,chosen,j.property,T,Subtype.ext_iff] using test

theorem shatteredRank {s : Finset (Fin n)} (h : (patterns π a).Shatters s) : s.card ≤ m := by
  suffices LinearIndependent ℝ (fun j : s => fun i => a i j) by
    simpa using this.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro c eq
  have sum (p) : (∑ j : s, c j*PriceValue m n a p j) = 0 := by
    unfold PriceValue
    simp_rw [mul_sum,←mul_assoc]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    have e := congrFun eq i
    rw [Finset.sum_apply] at e
    rw [←sum_mul,show ∑ j : s, c j*a i j = 0 from e,zero_mul]
  obtain ⟨p,hp⟩ := signChoice h (fun j => 0<c j)
  obtain ⟨q,hq⟩ := signChoice h (fun j => c j<0)
  have gap (j : s) (ne : c j ≠ 0) : c j*PriceValue m n a p j < c j*PriceValue m n a q j := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact mul_lt_mul_of_neg_left (((hq j).mpr lt).trans_le
        (not_lt.mp (fun e => lt.not_gt ((hp j).mp e)))) lt
    · exact mul_lt_mul_of_pos_left (((hp j).mpr lt).trans_le
        (not_lt.mp (fun e => lt.not_gt ((hq j).mp e)))) lt
  intro j
  by_contra ne
  have weak (i : s) (_ : i ∈ univ) : c i*PriceValue m n a p i ≤ c i*PriceValue m n a q i := by
    by_cases e : c i=0
    · rw [e,zero_mul,zero_mul]
    · exact (gap i e).le
  have gt := sum_lt_sum weak ⟨j,mem_univ _,gap j ne⟩
  rw [sum,sum] at gt
  exact lt_irrefl _ gt

theorem countPatterns (π : V (Fin n)) (a : Fin m → Fin n → ℝ) :
    (patterns π a).card ≤ (n+1)^m := by
  let F := patterns π a
  have vc : F.vcDim ≤ m := Finset.sup_le (fun _ h => shatteredRank (mem_shatterer.mp h))
  have sum (r : ℕ) : (∑ j ∈ range (r+1), n.choose j) ≤ (n+1)^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ,pow_succ]
      have hn := Nat.choose_le_pow n (r+1)
      rw [pow_succ] at hn
      nlinarith [Nat.mul_le_mul_right n (Nat.pow_le_pow_left (Nat.le_succ n) r)]
  apply le_trans (card_le_card_shatterer F)
  apply le_trans card_shatterer_le_sum_vcDim
  rw [Fintype.card_fin,show Finset.Iic F.vcDim = range (F.vcDim+1) by ext;simp]
  exact (sum _).trans (Nat.pow_le_pow_right (by omega) vc)

noncomputable def loss (P : Prop) := if P then (1:ℝ) else 0

theorem compareEvents {P Q : Perm n → Prop} (h : ∀ σ, P σ → Q σ) :
    avgPerm n (fun σ => loss (P σ)) ≤ avgPerm n (fun σ => loss (Q σ)) := by
  apply avgMono
  intro σ
  unfold loss
  split_ifs <;> norm_num
  exact ‹¬ Q σ› (h σ ‹P σ›)

theorem lossNonneg (P : Prop) : 0 ≤ loss P := by unfold loss;split <;> norm_num

theorem mPow {z : ℝ} (nn : 0 ≤ z) (small : z ≤ 1/2) (hm : 0 < m) :
    (m:ℝ)*z^m ≤ z := by
  induction m with
  | zero => omega
  | succ d ih =>
    by_cases zero : d=0
    · simp [zero]
    have le : (1:ℝ) ≤ d := by exact_mod_cast (show 1≤d by omega)
    rw [pow_succ',Nat.cast_succ,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (show ((d:ℝ)+1)*z ≤ d by nlinarith) (pow_nonneg nn _)).trans
      (ih (by omega))

theorem unionGood {E : ℕ} {ε q : ℝ} (hm : 0 < m) (nn : 0 ≤ q)
    (cap : (n+1:ℝ)*q ≤ 1/2) (size : (E:ℝ)*((n+1:ℝ)*q) ≤ ε)
    (bad : Fin E → Fin m → Finset (Fin n) → Perm n → Prop)
    (bound : ∀ r i S, avgPerm n (fun σ => loss (bad r i S σ)) ≤ q^m)
    (good : Perm n → Prop)
    (cover : ∀ σ, (∀ r i p, ¬ bad r i (chosen π a p) σ) → good σ) :
    1-ε ≤ probPerm n good := by
  let D := patterns π a
  let W := fun (σ : Perm n) (r : Fin E) (i : Fin m) S => loss (bad r i S σ)
  have nonneg (σ r i S) : 0 ≤ W σ r i S := lossNonneg _
  have row (σ r i) : 0 ≤ ∑ S ∈ D, W σ r i S := sum_nonneg (fun _ _ => nonneg _ _ _ _)
  have stage (σ r) : 0 ≤ ∑ i, ∑ S ∈ D, W σ r i S := sum_nonneg (fun _ _ => row _ _ _)
  have point (σ) : 1 ≤ loss (good σ) + ∑ r, ∑ i, ∑ S ∈ D, W σ r i S := by
    by_cases h : good σ
    · rw [show loss (good σ) = 1 by simp [loss,h]]
      exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => stage _ _))
    have ex := mt (cover σ) h
    push Not at ex
    obtain ⟨r,i,p,hp⟩ := ex
    have mem : chosen π a p ∈ D := mem_filter.mpr ⟨mem_univ _,p,rfl⟩
    have eq : W σ r i (chosen π a p) = 1 := by simp [W,loss,hp]
    exact (eq.symm.trans_le ((single_le_sum (fun s _ => nonneg σ r i s) mem).trans
      ((single_le_sum (fun i _ => row σ r i) (mem_univ i)).trans
        (single_le_sum (fun r _ => stage σ r) (mem_univ r))))).trans
      (le_add_of_nonneg_left (lossNonneg _))
  have h := avgMono point
  rw [avgConst,avgAdd] at h
  simp_rw [avgSum] at h
  have up : (∑ r, ∑ i, ∑ S ∈ D, avgPerm n (fun σ => W σ r i S)) ≤
      ∑ _ : Fin E, ∑ _ : Fin m, ∑ _ ∈ D, q^m :=
    sum_le_sum fun r _ => sum_le_sum fun i _ => sum_le_sum fun S _ => bound r i S
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at up
  have count : (D.card:ℝ) ≤ (n+1:ℝ)^m := by exact_mod_cast countPatterns π a
  have num : (D.card:ℝ)*q^m ≤ ((n+1:ℝ)*q)^m := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right count (pow_nonneg nn _)
  have last := (mul_le_mul_of_nonneg_left num (Nat.cast_nonneg m)).trans
    (mPow (by positivity) cap hm)
  have bd := up.trans ((mul_le_mul_of_nonneg_left last (Nat.cast_nonneg E)).trans size)
  have eq : avgPerm n (fun σ => loss (good σ)) = probPerm n good := by
    simp [avgPerm,loss,probPerm,←sum_filter]
  rw [eq] at h
  linarith

noncomputable def load (a : Fin m → Fin n → ℝ) (T : Finset (Fin n)) (i : Fin m) (j : Fin n) :=
  if j ∈ T then a i j else 0
theorem loadEq (π : V (Fin n)) (a : Fin m → Fin n → ℝ) (p : V (Fin m)) (i : Fin m) (j : Fin n) :
    load a (chosen π a p) i j = a i j * ThresholdAlloc m n π a p j := by
  simp [load,chosen,ThresholdAlloc,mul_ite]
theorem boundedLoad (ok : ValidInput m n π a) (T : Finset (Fin n)) (i j) :
    0 ≤ load a T i j ∧ load a T i j ≤ 1 := by
  unfold load; split;exact ok.2 i j;norm_num

noncomputable def start (n l : ℕ) := univ.filter (fun i : Fin n => i.val < l)
noncomputable def window (n l : ℕ) := univ.filter (fun i : Fin n => l ≤ i.val ∧ i.val < 2*l)

theorem startEq {l : ℕ} (le : l ≤ n) : start n l = univ.map (Fin.castLEEmb le) := by
  ext i
  simp only [start,mem_filter,mem_univ,true_and,mem_map]
  exact ⟨fun h => ⟨⟨i.val,h⟩,rfl⟩,by rintro ⟨j,rfl⟩;exact j.isLt⟩
theorem startCard {l : ℕ} (le : l ≤ n) : (start n l).card = l := by
  rw [startEq le,card_map,card_univ,Fintype.card_fin]
theorem windowCard {l : ℕ} (le : 2*l ≤ n) : (window n l).card = l := by
  have d : Disjoint (start n l) (window n l) := by
    rw [disjoint_left]
    exact fun _ h g => (mem_filter.mp h).2.not_ge (mem_filter.mp g).2.1
  have e : start n l ∪ window n l = start n (2*l) := by
    ext;simp [start,window];omega
  have h := card_union_of_disjoint d
  rw [e,startCard le,startCard (by omega : l ≤ n)] at h
  omega

theorem prefixLoad {l : ℕ} (le : l ≤ n) (valid : ValidInput m n π a)
    (σ : Perm n) (hb : BudgetLower m b 0)
    (opt : IsDualOptPrice m l (prefixPi n l π σ) (prefixA m n l a σ) b p) (i : Fin m) :
    (∑ t ∈ start n l, load a (chosen π a p) i (σ t)) ≤ b i := by
  have val : ValidInput m l (prefixPi n l π σ) (prefixA m n l a σ) := by
    constructor
    · intro j
      rw [prefixPi,dite_eq_left (j.isLt.trans_le le)]
      exact valid.1 _
    · intro r j
      rw [prefixA,dite_eq_left (j.isLt.trans_le le)]
      exact valid.2 _ _
  obtain ⟨x,_,_,primal,_⟩ := best val hb
  obtain ⟨y,dual⟩ := opt
  have h := (prove_claim_1 _ _ _ _ _ _ _ _ primal dual).1
  refine le_trans ?_ (primal.1.1 i)
  rw [startEq le,sum_map]
  apply sum_le_sum
  intro j _
  have step := mul_le_mul_of_nonneg_left (h j) (val.2 i j).1
  rw [loadEq]
  simp only [prefixPi,prefixA,PriceValue,ThresholdAlloc,dite_eq_left (j.isLt.trans_le le)] at step ⊢
  exact step

noncomputable def sample (c : V (Fin n)) (S : Finset (Fin n)) (σ : Perm n) := ∑ i ∈ S, c (σ i)

theorem deviationBound (hn : 0<n) (c : V (Fin n)) (bounds : ∀ j, 0 ≤ c j ∧ c j ≤ 1)
    (S : Finset (Fin n)) (sz : 0<S.card)
    {M d s : ℝ} (eq : M = S.card*meanOf n c) (hd : 0<d) (sign : |s|=1) :
    avgPerm n (fun σ => loss (d ≤ s*(sample c S σ-M))) ≤
      Real.exp ((-d^2)/(2*M+d)) := by
  let a := meanOf n c
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have total : ∑ j, c j = n*a := by unfold a meanOf; rw [mul_inv_cancel_left₀ np.ne']
  have nn : 0 ≤ a := mul_nonneg (inv_pos.mpr np).le (sum_nonneg fun j _ => (bounds j).1)
  have cap : a ≤ 1 := by
    have h := sum_le_sum (s:=univ) (fun j _ => (bounds j).2)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,total] at h
    exact le_of_mul_le_mul_left h np
  rcases nn.eq_or_lt with zero|pos
  · have vanish (j) : c j = 0 :=
      (sum_eq_zero_iff_of_nonneg (s:=univ) (fun j _ => (bounds j).1)).mp
        (total.trans (by rw [←zero,mul_zero])) _ (mem_univ j)
    change M=S.card*a at eq
    rw [←zero,mul_zero] at eq
    simp only [sample,vanish,sum_const_zero,eq,sub_zero,mul_zero,loss,ite_eq_right hd.not_ge,
      avgConst]
    exact (Real.exp_pos _).le
  let v := fun j => s*(c j-a)
  have mean : ∑ j, v j = 0 := by unfold v;rw [←mul_sum,(centerFacts hn c).1,mul_zero]
  have sq : (∑ j, v j^2) ≤ n*a := by
    have mid : ∑ j, c j^2 ≤ n*a :=
      (sum_le_sum (fun j _ => by
        have h := bounds j
        exact show c j^2 ≤ c j by nlinarith)).trans_eq total
    have h : s^2=1 := by rw [←sq_abs,sign,one_pow]
    have e (j) : v j^2 = c j^2 - (2*a)*c j + a^2 := by unfold v;rw [mul_pow,h];ring
    simp_rw [e]
    rw [sum_add_distrib,sum_sub_distrib,←mul_sum,total,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    linarith [mul_nonneg np.le (sq_nonneg a)]
  have bd (j) : v j ≤ 1 := by
    apply le_trans (le_abs_self _)
    unfold v
    rw [abs_mul,sign,one_mul]
    exact abs_le.mpr ⟨by linarith [(bounds j).1],by linarith [(bounds j).2]⟩
  have e (σ : Perm n) : s*(sample c S σ-M) = ∑ t ∈ S, v (σ t) := by
    unfold v sample
    rw [←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,eq]
  simp only [loss,e]
  apply le_trans (bern hn v mean sq zero_le_one bd S sz pos hd)
  rw [eq,mul_one,mul_assoc 2]

theorem oneTimeBound {s : ℕ} (hn : 0<n) (hm : 0 < m)
    (c : V (Fin n)) (ok : ∀ j, 0 ≤ c j ∧ c j ≤ 1)
    {ε B : ℝ} (he : 0<ε) (hl : ε<1) (hs : (s:ℝ)=ε*n) (le : s ≤ n)
    (cap : 6*m*Real.log ((n:ℝ)/ε)/ε^3 ≤ B) :
    avgPerm n (fun σ => loss (sample c (start n s) σ ≤ (1-ε)*((s:ℝ)/n)*B ∧
      B < ∑ i, c i)) ≤ ((ε/n)^2)^m := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have below : 1 < (n:ℝ)/ε := (one_lt_div he).mpr
    (hl.trans_le (by exact_mod_cast hn))
  have bp : 0 < B := lt_of_lt_of_le
    (div_pos (mul_pos (by positivity) (Real.log_pos below)) (by positivity)) cap
  have ep : (s:ℝ)/n = ε := by rw [hs,mul_div_cancel_right₀ _ np.ne']
  by_cases large : B < ∑ i, c i
  swap
  · simp only [large,and_false,loss,ite_false,avgConst];positivity
  let M := ε * ∑ i, c i
  have lower : ε*B ≤ M := mul_le_mul_of_nonneg_left large.le he.le
  have mp := lt_of_lt_of_le (mul_pos he bp) lower
  have mean : M = (start n s).card * meanOf n c := by
    rw [startCard le,meanOf,hs]
    unfold M; field_simp
  have sz : 0 < (start n s).card := by
    rw [startCard le]
    exact Nat.cast_pos.mp (hs.symm ▸ mul_pos he np)
  have bd := deviationBound hn c ok _ sz mean (mul_pos he mp) (show |(-1:ℝ)|=1 by norm_num)
  apply le_trans _ (le_trans bd _)
  · apply compareEvents
    intro σ bad
    rw [ep] at bad
    linarith [bad.1,mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr hl.le)]
  have eq : ((ε/n)^2)^m = Real.exp (-2*m*Real.log ((n:ℝ)/ε)) := by
    rw [show -2*m*Real.log ((n:ℝ)/ε) = (m:ℝ)*(-(2*Real.log ((n:ℝ)/ε))) by ring,
      Real.exp_nat_mul,Real.exp_neg,two_mul,Real.exp_add,Real.exp_log (by positivity)]
    simp [sq]
  rw [eq,Real.exp_le_exp,neg_mul,neg_div,neg_mul,neg_le_neg_iff]
  have a : 2*m*Real.log ((n:ℝ)/ε) ≤ ε^2*M/3 := by
    rw [div_le_iff₀ (by positivity)] at cap
    linarith [mul_le_mul_of_nonneg_left lower (sq_nonneg ε)]
  apply a.trans
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_nonneg (sub_nonneg.mpr hl.le) (mul_nonneg (sq_nonneg ε) (sq_nonneg M))]

theorem prove_claim_2 : Audit.A4427.claim_2 := by
  intro m n s ε π a b hm hn he hl le hs valid cap
  let q := (ε/(n:ℝ))^2
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have sn : s<n := by
    have lt : (s:ℝ)<n := by rw [hs];nlinarith
    exact_mod_cast lt
  have sp : 0<s := Nat.cast_pos.mp (hs.symm ▸ mul_pos he np)
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2≤n)
  have est : (n+1:ℝ)*q ≤ ε/n := by
    have h : (s:ℝ)+1 ≤ n := by exact_mod_cast sn
    unfold q
    field_simp
    linarith
  have lg : 0 ≤ Real.log ((n:ℝ)/ε) :=
    Real.log_nonneg ((one_le_div he).mpr (by linarith))
  let bad := fun (_ : Fin 1) (i : Fin m) (T : Finset (Fin n)) (σ : Perm n) =>
    sample (load a T i) (start n s) σ ≤ (1-ε)*((s:ℝ)/n)*b i ∧ b i < ∑ j, load a T i j
  refine unionGood (π:=π) (a:=a) hm (show 0 ≤ q by unfold q;positivity)
    (est.trans ((div_le_iff₀ np).mpr (by linarith)))
    (by simp;exact est.trans (div_le_self he.le (by linarith))) bad
    (fun _ i T => oneTimeBound hn hm _ (boundedLoad valid T i) he hl hs le (cap i)) _ ?_
  intro σ safe p opt i
  by_contra! fail
  have ge : BudgetLower m (SampleCapacity m n s ε b) 0 := by
    intro j
    have bj : 0 ≤ b j := le_trans (by positivity) (cap j)
    unfold SampleCapacity
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hl.le) (by positivity)) bj
  apply safe 0 i p
  refine ⟨prefixLoad le valid σ ge opt i,?_⟩
  simpa only [loadEq] using fail

-- Split at the deterministic population mean. In the upper case the
-- first block has a large downward deviation, and in the lower case the
-- second has a large upward deviation. Only one tail is needed per pattern.
theorem stageTail {l : ℕ} (hn : 0<n) (pl : 0<l) (le : 2*l ≤ n)
    (c : V (Fin n)) (ok : ∀ j, 0 ≤ c j ∧ c j ≤ 1)
    {h B : ℝ} (ph : 0<h) (h1 : h ≤ 1) (pb : 0<B) :
    avgPerm n (fun σ => loss (sample c (start n l) σ ≤ (1-h)*B ∧
      B < sample c (window n l) σ)) ≤ Real.exp (-(h^2*B)/8) := by
  let M := (l:ℝ)*meanOf n c
  have nn : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (by positivity) (sum_nonneg fun j _ => (ok j).1))
  have tail (S : Finset (Fin n)) (card : S.card = l) (s : ℝ) (hs : |s|=1)
      (d : ℝ) (size : h*B ≤ 2*d) (den : h*(2*M+d) ≤ 4*d) :
      avgPerm n (fun σ => loss (d ≤ s*(sample c S σ-M))) ≤ Real.exp (-(h^2*B)/8) := by
    have pos : 0 < d := by linarith [mul_pos ph pb]
    have e : M = S.card * meanOf n c := by rw [card]
    apply le_trans (deviationBound hn c ok S (pl.trans_eq card.symm) e pos hs)
    rw [Real.exp_le_exp,neg_div,neg_div,neg_le_neg_iff,
      div_le_div_iff₀ (by norm_num : (0:ℝ)<8) (by positivity)]
    linarith [mul_le_mul size den (by positivity) (by positivity)]
  rcases le_total M ((1-h/2)*B) with small|large
  · have ub : M ≤ B := by linarith [mul_pos ph pb]
    apply le_trans _ (tail (window n l) (windowCard le) 1 (by simp) (B-M)
      (by linarith) (by linarith [mul_le_mul_of_nonneg_left ub ph.le]))
    apply compareEvents
    intro σ e;linarith [e.2]
  · have bd : h*B ≤ 2*(M-(1-h)*B) := by linarith
    have den : h*(2*M+(M-(1-h)*B)) ≤ 4*(M-(1-h)*B) := by
      linarith [mul_le_mul_of_nonneg_left bd (sub_nonneg.mpr h1),
        mul_nonneg ph.le (show 0 ≤ M-(1-h)*B by linarith [mul_pos ph pb])]
    apply le_trans _ (tail (start n l) (startCard (by omega : l≤n)) (-1)
      (by norm_num) _ bd den)
    apply compareEvents
    intro σ e;linarith [e.1]

variable {E s : ℕ} {ε : ℝ}

theorem dyadic (pos : 0<E) (he : ε = ((2:ℝ)^E)⁻¹) :
    0 < ε ∧ ε ≤ 1/2 ∧ (E:ℝ)*ε ≤ 1/2 := by
  have lower : 2*(E:ℝ) ≤ 2^E := by
    clear he
    induction E with
    | zero => norm_num
    | succ n ih =>
      by_cases z : n=0
      · subst n;norm_num
      · have h : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1≤n)
        rw [pow_succ,Nat.cast_succ]
        have e := ih (by omega)
        nlinarith
  have ep : (1:ℝ) ≤ E := by exact_mod_cast pos
  rw [he]
  have le : (E:ℝ) * ((2:ℝ)^E)⁻¹ ≤ 1/2 := by
    rw [←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  exact ⟨by positivity,(le_mul_of_one_le_left (by positivity) ep).trans le,le⟩

theorem roundData (hn : 0<n) (he : ε = ((2:ℝ)^E)⁻¹) (hs : (s:ℝ)=ε*n)
    (r : ℕ) (hr : r<E) :
    let l := powerTime E s r
    let h := ε * Real.sqrt ((n:ℝ)/l)
    0<l ∧ 2*l ≤ n ∧ 0<h ∧ h ≤ 1 ∧ h^2*((l:ℝ)/n)=ε^2 := by
  intro l h
  obtain ⟨e0,e1,_⟩ := dyadic (by omega) he
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have sp : 0 < s := Nat.cast_pos.mp (hs.symm ▸ mul_pos e0 np)
  have sle : s ≤ l := Nat.le_mul_of_pos_left s (by positivity)
  have lp : 0 < (l:ℝ) := Nat.cast_pos.mpr (sp.trans_le sle)
  have eq : 2^E*s = n := by
    have h : (2:ℝ)^E*s = n := by rw [hs,he,mul_inv_cancel_left₀ (by positivity)]
    exact_mod_cast h
  have bound : 2*l ≤ n := by
    unfold l powerTime
    rw [←mul_assoc,←pow_succ']
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hr)).trans_eq eq
  have pos : 0 < h := by unfold h;positivity
  have sq : h^2*((l:ℝ)/n)=ε^2 := by
    unfold h
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
  have le : ε ≤ (l:ℝ)/n := (le_div_iff₀ np).mpr (hs.symm.trans_le (Nat.cast_le.mpr sle))
  refine ⟨sp.trans_le sle,bound,pos,?_,sq⟩
  have h2 : h^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < (l:ℝ)/n by positivity)
    rw [sq,one_mul]
    nlinarith
  nlinarith

theorem exponentialBudget (hn : 0<n) (hm : 0 < m) (hE : 0<E)
    (he : ε = ((2:ℝ)^E)⁻¹) {B : ℝ}
    (cap : 10*m*Real.log ((n:ℝ)/ε)/ε^2 ≤ B) (small : B < n) :
    Real.exp (-(ε^2*B)/8) ≤ (ε/(n*2*E))^m := by
  obtain ⟨e0,_,e⟩ := dyadic hE he
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have mp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ep : 0 < (E:ℝ) := Nat.cast_pos.mpr hE
  let L := Real.log ((n:ℝ)/ε)
  have lg : (E:ℝ)/2 ≤ L := by
    have h : ((2:ℝ)^E) ≤ n/ε := by
      rw [le_div_iff₀ e0,he,mul_inv_cancel₀ (by positivity)]
      exact np
    have le := Real.log_le_log (by positivity) h
    rw [Real.log_pow] at le
    have l2 : 1/2 ≤ Real.log 2 := by
      rw [show (1/2:ℝ) = 1-(2:ℝ)⁻¹ by norm_num]
      exact Real.one_sub_inv_le_log_of_pos (by norm_num)
    exact le_trans (by linarith : (E:ℝ)/2 ≤ E*(1/2:ℝ))
      ((mul_le_mul_of_nonneg_left l2 ep.le).trans le)
  have lp : 0 < L := lt_of_lt_of_le (by positivity) lg
  have bound : 10*m*L ≤ B*ε^2 := (div_le_iff₀ (by positivity)).mp cap
  have big : (2*(E:ℝ))^4 ≤ (n:ℝ)/ε := by
    rw [le_div_iff₀ e0]
    apply le_of_mul_le_mul_right _ (pow_pos e0 2)
    have cube := pow_le_pow_left₀ (mul_pos ep e0).le e 3
    have left : (2*(E:ℝ))^4 * ε * ε^2 ≤ 2*E := by
      linarith [mul_le_mul_of_nonneg_left cube ep.le]
    exact left.trans ((show 2*(E:ℝ) ≤ 10*m*L by
      linarith [mul_le_mul_of_nonneg_right mp lp.le]).trans
      (bound.trans (mul_le_mul_of_nonneg_right small.le (sq_nonneg _))))
  have lb : 4*Real.log (2*(E:ℝ)) ≤ L := by
    have h := Real.log_le_log (by positivity) big
    rw [Real.log_pow] at h
    simpa using h
  have ne : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have eq : (ε/(n*2*E))^m =
      Real.exp ((m:ℝ)*(-(L+Real.log (2*E)))) := by
    rw [Real.exp_nat_mul,Real.exp_neg,Real.exp_add,Real.exp_log (by positivity)]
    rw [Real.exp_log (by positivity)]
    congr 1
    field_simp
  rw [eq,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg m)]

theorem dynamicBound (hn : 0<n) (hm : 0 < m) (hE : 0<E)
    (he : ε = ((2:ℝ)^E)⁻¹) (hs : (s:ℝ)=ε*n) {B : ℝ}
    (cap : 10*m*Real.log ((n:ℝ)/ε)/ε^2 ≤ B)
    (c : V (Fin n)) (ok : ∀ j, 0 ≤ c j ∧ c j ≤ 1) (r : Fin E) :
    let l := powerTime E s r
    let h := ε * Real.sqrt ((n:ℝ)/l)
    avgPerm n (fun σ => loss (sample c (start n l) σ ≤ (1-h)*((l:ℝ)/n)*B ∧
      (l:ℝ)/n*B < sample c (window n l) σ)) ≤ (ε/(n*2*E))^m := by
  intro l h
  obtain ⟨e0,e1,_⟩ := dyadic hE he
  obtain ⟨pl,le,ph,h1,sq⟩ := roundData hn he hs r r.isLt
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rcases lt_or_ge B (n:ℝ) with small|large
  · have g : 1 < (n:ℝ)/ε := (one_lt_div e0).mpr
      (lt_of_lt_of_le (by linarith : ε<1) (by exact_mod_cast hn))
    have lg := Real.log_pos g
    have bp : 0 < B := lt_of_lt_of_le (by positivity) cap
    have tail := stageTail hn pl le c ok ph h1
      (show 0 < (l:ℝ)/n*B by unfold l;positivity)
    change h^2*((l:ℝ)/n)=ε^2 at sq
    rw [←mul_assoc (h^2),sq] at tail
    rw [mul_assoc (1-h)]
    exact tail.trans (exponentialBudget hn hm hE he cap small)
  · apply le_trans _ (show 0 ≤ (ε/(n*2*E))^m by positivity)
    apply le_trans _ (avgConst n 0).le
    apply avgMono
    intro σ
    have bd : sample c (window n l) σ ≤ (l:ℝ)/n*B := by
      calc
        _ ≤ ∑ _ ∈ window n l, (1:ℝ) := sum_le_sum (fun i _ => (ok _).2)
        _ = l := by rw [sum_const,windowCard le,nsmul_eq_mul,mul_one]
        _ ≤ _ := by
          rw [div_mul_eq_mul_div,le_div_iff₀ np]
          exact mul_le_mul_of_nonneg_left large (Nat.cast_nonneg _)
    simp [loss,bd.not_gt]

theorem prove_claim_6 : Audit.A4427.claim_6 := by
  intro m n E s ε π a b hm hn hE he _ hs valid cap
  obtain ⟨e0,e1,_⟩ := dyadic hE he
  have en : (1:ℝ) ≤ E := by exact_mod_cast hE
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ep : 0 < (E:ℝ) := by linarith
  have pos : 0 < (n:ℝ) := by linarith
  let q := ε/(n*2*E)
  have bd : (E:ℝ)*((n+1:ℝ)*q) ≤ ε := by
    unfold q
    field_simp
    linarith
  have z : (n+1:ℝ)*q ≤ 1/2 := by
    apply le_trans _ e1
    exact (le_mul_of_one_le_left (by unfold q;positivity) en).trans bd
  let bad := fun (r : Fin E) (i : Fin m) (T : Finset (Fin n)) (σ : Perm n) =>
    let l := powerTime E s r
    sample (load a T i) (start n l) σ ≤ DynamicCapacity m n l ε b i ∧
    (l:ℝ)/n*b i < sample (load a T i) (window n l) σ
  refine unionGood (π:=π) (a:=a) hm (show 0 ≤ q by unfold q;positivity) z bd bad
    (fun r i T => dynamicBound hn hm hE he hs (cap i) _ (boundedLoad valid T i) r) _ ?_
  intro σ safe r hr p opt i
  obtain ⟨_,le,_,h1,_⟩ := roundData hn he hs r hr
  let l := powerTime E s r
  have hb : BudgetLower m (DynamicCapacity m n l ε b) 0 := by
    have lg : 0 ≤ Real.log ((n:ℝ)/ε) :=
      Real.log_nonneg ((one_le_div e0).mpr (by linarith))
    intro j
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (by positivity))
      (le_trans (by positivity) (cap j))
  by_contra! fail
  apply safe ⟨r,hr⟩ i p
  refine ⟨prefixLoad (show l ≤ n by unfold l;omega) valid σ hb opt i,?_⟩
  change (l:ℝ)/n*b i < sample (load a (chosen π a p) i) (window n l) σ
  rw [sample,window,sum_filter]
  simpa only [loadEq] using fail

end Sub.S7933
