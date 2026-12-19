import Mathlib
import Audit.A6726

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8344

open Audit.A6726 Finset
open scoped Classical TensorProduct

variable {F W A L : Type} [Field F] [Ring W] [Algebra F W]
  [Ring A] [Algebra F A] [Ring L] [Algebra F L] {d m n : ℕ}

def keep (n : ℕ) (w : List (Fin d)) := 1 ≤ w.length ∧ w.length ≤ n

noncomputable def evaluate (F : Type) [Field F] {A : Type} [Ring A] [Algebra F A]
    (g : Fin d → A) (n : ℕ) : (List (Fin d) →₀ F) →ₗ[F] A :=
  Finsupp.linearCombination F (fun w => if keep n w then (w.map g).prod else 0)

theorem evaluated (g : Fin d → A) (n : ℕ) (w : List (Fin d) →₀ F) :
    evaluate F g n w = (w.filter (keep n)).sum (fun i a => a • (i.map g).prod) := by
  rw [evaluate,Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.sum,Finsupp.support_filter,sum_filter]
  apply sum_congr rfl
  intro i _
  rw [Finsupp.filter_apply]
  split <;> simp

theorem wordRange (F : Type) [Field F] {A : Type} [Ring A] [Algebra F A]
    (g : Fin d → A) (n : ℕ) :
    (evaluate F g n).range=Submodule.span F
      {x | ∃ w : List (Fin d), 1 ≤ w.length ∧ w.length ≤ n ∧ x = (w.map g).prod} := by
  rw [evaluate,Finsupp.range_linearCombination]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    dsimp only
    split
    · rename_i hi
      exact Submodule.subset_span ⟨i,hi.1,hi.2,rfl⟩
    · exact Submodule.zero_mem _
  · apply Submodule.span_mono
    rintro _ ⟨i,lo,hi,rfl⟩
    exact ⟨i,ite_eq_left (show keep n i from ⟨lo,hi⟩)⟩

theorem dimRange (F : Type) [Field F] {A : Type} [Ring A] [Algebra F A]
    (g : Fin d → A) (n : ℕ) : wordDim F g n=Module.finrank F (evaluate F g n).range := by
  rw [wordRange,wordDim]

-- The assumed relation on nonempty words gives a quotient map on
-- the two spaces of products of every prescribed length bound.
theorem compareWords (g : Fin d → A) (u : Fin d → L)
    (preserve : ∀ w : List (Fin d) →₀ F, (∀ i∈w.support, i≠[]) →
      w.sum (fun i a => a • (i.map g).prod) = 0 →
      w.sum (fun i a => a • (i.map u).prod) = 0)
    (finite : Module.Finite F (evaluate F g n).range) :
    wordDim F u n ≤ wordDim F g n := by
  let G := evaluate F g n
  let U := evaluate F u n
  have ker : G.ker ≤ U.rangeRestrict.ker := by
    rw [LinearMap.ker_rangeRestrict]
    intro w hw
    change evaluate F g n w=0 at hw
    change evaluate F u n w=0
    rw [evaluated] at hw ⊢
    apply preserve _ _ hw
    intro i h
    rw [Finsupp.support_filter] at h
    have := (mem_filter.mp h).2.1
    exact List.ne_nil_of_length_pos this
  let q := G.ker.liftQ U.rangeRestrict ker
  let φ : G.range →ₗ[F] U.range := q.comp G.quotKerEquivRange.symm.toLinearMap
  have surj : Function.Surjective φ := by
    rintro ⟨y,w,rfl⟩
    refine ⟨G.quotKerEquivRange (Submodule.Quotient.mk w),?_⟩
    simp [φ,q]
    rfl
  rw [dimRange,dimRange]
  exact LinearMap.finrank_le_finrank_of_surjective surj

abbrev Var (d m : ℕ) := Fin d × Fin m
abbrev Space (F W : Type) [Field F] [Ring W] [Algebra F W] (d m : ℕ) :=
  W ⊗[F] MvPolynomial (Var d m) F

-- The coefficients may depend on both indices and may vanish, so
-- the same estimate applies if a generator uses only its prescribed
-- homogeneous basis elements.
noncomputable def generic (F : Type) [Field F] {W : Type} [Ring W] [Algebra F W]
    (v : Fin d → Fin m → W) (j : Fin d) : Space F W d m :=
  ∑ i, v j i ⊗ₜ[F] (MvPolynomial.X (j,i) : MvPolynomial (Var d m) F)

noncomputable def pieces (F W : Type) [Field F] [Ring W] [Algebra F W] (d m n : ℕ) :
    Submodule F (Space F W d m) :=
  Submodule.span F {x | ∃ (w : W) (e : Var d m →₀ ℕ), (∀ i, e i ≤ n) ∧
    x=w ⊗ₜ[F] (MvPolynomial.monomial e (1:F))}

theorem bump (v : Fin d → Fin m → W) (j : Fin d) {x : Space F W d m}
    (hx : x∈pieces F W d m n) : generic F v j * x∈pieces F W d m (n+1) := by
  unfold pieces at hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add];exact Submodule.add_mem _ ha hb
  | smul a x _ h => rw [mul_smul_comm];exact Submodule.smul_mem _ a h
  | mem x h =>
    obtain ⟨w,e,lim,rfl⟩ := h
    rw [generic,sum_mul]
    apply Submodule.sum_mem
    intro i _
    rw [Algebra.TensorProduct.tmul_mul_tmul,MvPolynomial.X,MvPolynomial.monomial_mul_monomial,
      one_mul]
    refine Submodule.subset_span ⟨v j i*w,Finsupp.single (j,i) 1+e,?_,rfl⟩
    intro z
    rw [Finsupp.add_apply,Finsupp.single_apply]
    have := lim z
    split <;> omega

theorem wordPiece (v : Fin d → Fin m → W) (s : List (Fin d)) :
    (s.map (generic F v)).prod∈pieces F W d m s.length := by
  induction s with
  | nil =>
    rw [List.map_nil,List.prod_nil,Algebra.TensorProduct.one_def]
    refine Submodule.subset_span ⟨1,0,by simp,?_⟩
    rw [MvPolynomial.monomial_zero',map_one]
  | cons j js ih => rw [List.map_cons,List.prod_cons];exact bump v j ih

theorem piecesMono {u : ℕ} (le : u ≤ n) : pieces F W d m u ≤ pieces F W d m n := by
  apply Submodule.span_mono
  rintro x ⟨w,e,h,rfl⟩
  exact ⟨w,e,fun i => (h i).trans le,rfl⟩

theorem generatedPiece (v : Fin d → Fin m → W) (n : ℕ) :
    (evaluate F (generic F v) n).range ≤ pieces F W d m n := by
  rw [wordRange]
  apply Submodule.span_le.mpr
  rintro x ⟨s,_,le,rfl⟩
  exact piecesMono le (wordPiece v s)

abbrev Index (d m n : ℕ) := Fin m × (Var d m → Fin (n+1))
noncomputable def entry (b : Module.Basis (Fin m) F W) (z : Index d m n) : Space F W d m :=
  b z.1 ⊗ₜ[F] (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
    (fun i => (z.2 i).val)) (1:F))

-- Instead of counting all monomials of total degree ≤ n exactly,
-- embed them into the box of independently bounded exponents.
theorem spanning (b : Module.Basis (Fin m) F W) (d n : ℕ) :
    pieces F W d m n ≤ Submodule.span F (Set.range (entry (d:=d) (n:=n) b)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,e,le,rfl⟩
  let index (i : Var d m) : Fin (n+1) := ⟨e i,Nat.lt_succ_of_le (le i)⟩
  have eq : Finsupp.equivFunOnFinite.symm (fun i => (index i).val)=e :=
    Finsupp.equivFunOnFinite.symm_apply_apply e
  rw [←b.sum_repr w,TensorProduct.sum_tmul]
  apply Submodule.sum_mem
  intro i _
  rw [←TensorProduct.smul_tmul']
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨(i,index),?_⟩
  unfold entry
  dsimp only
  rw [eq]

theorem finiteDimension (b : Module.Basis (Fin m) F W)
    (v : Fin d → Fin m → W) (n : ℕ) :
    Module.Finite F (evaluate F (generic F v) n).range ∧
    wordDim F (generic F v) n ≤ m*(n+d)^(d*m) := by
  let f := entry (n:=n) (d:=d) b
  have cap : (evaluate F (generic F v) n).range ≤ Submodule.span F (Set.range f) :=
    (generatedPiece v n).trans (spanning b d n)
  have finite : Module.Finite F (Submodule.span F (Set.range f)) :=
    Module.Finite.span_of_finite F (Set.finite_range f)
  refine ⟨Submodule.finiteDimensional_of_le cap,?_⟩
  rw [dimRange]
  apply (Submodule.finrank_mono cap).trans
  apply (finrank_range_le_card (R:=F) f).trans
  simp only [Index,Var,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun]
  by_cases zero : d=0
  · simp [zero]
  exact Nat.mul_le_mul_left m (Nat.pow_le_pow_left (by omega) _)

theorem prove_claim_17 : Audit.A6726.claim_17 := by
  intro F W L _ _ _ _ _ _ _ k l s m _ _ b u g h
  let d := (k+l)*s
  let v : Fin d → Fin m → W := fun _ i => b i
  refine ⟨m*(1+d)^(d*m),d*m,?_⟩
  intro n hn
  obtain ⟨finite,high⟩ := finiteDimension b v n
  refine ⟨compareWords g u h finite,high,?_⟩
  have le : n+d ≤ (1+d)*n := by nlinarith
  exact (Nat.mul_le_mul_left m (Nat.pow_le_pow_left le (d*m))).trans_eq
    (by rw [mul_pow,←mul_assoc m])

end Sub.S8344
