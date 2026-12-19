import Mathlib
import Audit.A1704

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8013

open Audit.A1704 Finset Module Submodule
open scoped Classical RealInnerProductSpace
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n d s : ℕ} {X : Finset (Space n)}

-- Restrict homogeneous monomials to the finite set and count their
-- possible exponents by counting multisets of coordinate indices.
noncomputable def coord (X : Finset (Space n)) (j : Fin n) : X → ℝ :=
  fun y => y.val j

noncomputable def mono (X : Finset (Space n)) (u : Sym (Fin n) d) : X → ℝ :=
  fun y => ((u : Multiset (Fin n)).map (fun j => y.val j)).prod

noncomputable def H (X : Finset (Space n)) (d : ℕ) : Submodule ℝ (X → ℝ) :=
  span ℝ (Set.range (mono (d:=d) X))

theorem count (X : Finset (Space n)) (d : ℕ) :
    finrank ℝ (H X d) ≤ Nat.choose (n+d-1) d := by
  apply (finrank_span_le_card _).trans
  rw [Set.toFinset_card]
  apply (Fintype.card_range_le (mono (d:=d) X)).trans
  rw [Sym.card_sym_eq_choose,Fintype.card_fin]

theorem oneH (X : Finset (Space n)) : (1 : X → ℝ) ∈ H X 0 := by
  apply subset_span
  exact ⟨Sym.nil,by ext;simp [mono]⟩

theorem raiseCoord (j : Fin n) {f : X → ℝ} (hf : f∈H X d) :
    coord X j * f ∈ H X (d+1) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨u,rfl⟩ := h
    apply subset_span
    exact ⟨Sym.cons j u,by ext y;simp [coord,mono,Sym.coe_cons]⟩
  | zero => simp
  | add f g _ _ ih jh => rw [mul_add];exact add_mem ih jh
  | smul r f _ ih => rw [mul_smul_comm];exact Submodule.smul_mem _ _ ih

noncomputable def linear (X : Finset (Space n)) (x : Space n) : X → ℝ :=
  fun y => inner ℝ x y.val

theorem raiseLinear (x : Space n) {f : X → ℝ} (hf : f∈H X d) :
    linear X x * f ∈ H X (d+1) := by
  have eq : linear X x * f = ∑ i, x i • (coord X i * f) := by
    ext y
    simp only [linear,PiLp.inner_apply,coord,Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,
      smul_eq_mul,Real.inner_apply,Finset.sum_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [eq]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (raiseCoord i hf))

theorem raiseTwo (unit : ∀ x∈X, ‖x‖=1) {f : X → ℝ} (hf : f∈H X d) :
    f∈H X (d+2) := by
  have eq : ∑ i, coord X i * (coord X i * f) = f := by
    ext y
    have u := EuclideanSpace.norm_sq_eq y.val
    simp [unit y.val y.property] at u
    simp only [Finset.sum_apply,Pi.mul_apply,coord]
    simp only [←mul_assoc,←sq,←Finset.sum_mul]
    rw [←u,one_mul]
  rw [←eq]
  exact Submodule.sum_mem _ (fun i _ => raiseCoord i (raiseCoord i hf))

noncomputable def W (X : Finset (Space n)) (d : ℕ) := H X d ⊔ H X (d-1)

theorem affine (x : Space n) (b : ℝ) (unit : ∀ y ∈ X, ‖y‖=1)
    {f : X → ℝ} (hf : f∈W X d) :
    (linear X x - b • (1 : X → ℝ)) * f ∈ W X (d+1) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hf
  rw [W,Nat.add_sub_cancel,sub_mul,smul_mul_assoc,one_mul,mul_add]
  refine sub_mem (add_mem (mem_sup_left (raiseLinear x hu)) ?_) (Submodule.smul_mem _ _ ?_)
  · cases d with
    | zero => exact mem_sup_left (raiseLinear x hv)
    | succ d => exact mem_sup_right (raiseLinear x (show v∈H X d from hv))
  · refine add_mem (mem_sup_right hu) ?_
    cases d with
    | zero => exact mem_sup_right hv
    | succ d => exact mem_sup_left (raiseTwo unit (show v∈H X d from hv))

-- The evaluation vectors of the interpolation polynomials are diagonal
-- with nonzero diagonal, so every function on X is represented.
theorem interpolation (β : Fin s → ℝ) (unit : ∀ x∈X, ‖x‖=1)
    (off : ∀ x∈X, ∀ y∈X, x≠y → ∃ i, inner ℝ x y = β i)
    (attained : ∀ i, ∃ x∈X, ∃ y∈X, x≠y ∧ inner ℝ x y = β i) :
    W X s = ⊤ := by
  let F := fun (x : X) (i : Fin s) => linear X x.val - β i • (1 : X → ℝ)
  let P := fun x => ∏ i, F x i
  have inW (x : X) : P x ∈ W X s := by
    have aux (T : Finset (Fin s)) : (∏ i∈T, F x i) ∈ W X T.card := by
      induction T using Finset.induction_on with
      | empty => rw [prod_empty,card_empty];exact mem_sup_left (oneH X)
      | @insert i T hi ih =>
        rw [prod_insert hi,card_insert_of_notMem hi]
        exact affine x.val (β i) unit ih
    simpa only [card_univ,Fintype.card_fin] using aux univ
  have diag (x : X) : P x x ≠ 0 := by
    unfold P
    rw [Finset.prod_apply]
    apply prod_ne_zero_iff.mpr
    intro i _
    obtain ⟨a,ha,b,hb,ne,ip⟩ := attained i
    have d := norm_sub_sq_real a b
    rw [unit _ ha,unit _ hb,ip] at d
    have pos := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
    simp only [F,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,linear,
      real_inner_self_eq_norm_sq,unit x.val x.property]
    linarith
  have vanishes (x y : X) (hne : x≠y) : P x y=0 := by
    obtain ⟨i,hi⟩ := off x.val x.property y.val y.property (fun h => hne (Subtype.ext h))
    unfold P
    rw [Finset.prod_apply]
    exact prod_eq_zero (mem_univ i) (by simp [F,linear,hi])
  refine Submodule.eq_top_iff'.mpr ?_
  intro f
  have eq : (∑ x, (f x/P x x) • P x) = f := by
    ext y
    rw [Finset.sum_apply,Fintype.sum_eq_single y]
    · simp only [Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ (diag y)]
    · intro x ne
      simp [vanishes x y ne]
  rw [←eq]
  exact Submodule.sum_mem _ (fun x _ => Submodule.smul_mem _ _ (inW x))

theorem prove_claim_2 : Audit.A1704.claim_2 := by
  intro n s X β hs _ unit off attained
  have eq := interpolation β unit off attained
  have d := Submodule.finrank_sup_add_finrank_inf_eq (H X s) (H X (s-1))
  unfold W at eq
  rw [eq,finrank_top,Module.finrank_pi,Fintype.card_coe] at d
  have a := count X s
  have b := count X (s-1)
  rw [show n+(s-1)-1=n+s-2 by omega] at b
  omega

end Sub.S8013
