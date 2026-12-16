import Audit.A4336
import Audit.A4336s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5523

open Audit.A4336 Audit.A4336s1 Matrix Finset
open scoped Classical

variable {V W : Type}

def trimE (E : V → V → Prop) : V → V → Prop := fun u v => u ≠ v ∧ E u v

theorem cleanE (E : V → V → Prop) : ∀ x, ¬trimE E x x :=
  fun _ h => h.1 rfl

theorem matTrim [Fintype V] [DecidableEq V] (E : V → V → Prop) :
    hermAdj E = herm (trimE E) := by
  ext u v
  by_cases e : u = v
  · subst v
    simp [hermAdj,herm,trimE]
  · by_cases h : E u v <;> by_cases k : E v u <;>
      simp [hermAdj,herm,trimE,e,Ne.symm e,h,k]

theorem matClean [Fintype V] [DecidableEq V] {E : V → V → Prop} (h : ∀ x, ¬ E x x) :
    hermAdj E = herm E := by
  rw [matTrim]
  congr 1
  funext u v
  exact propext ⟨And.right,fun k => ⟨fun e => h u (e ▸ k), k⟩⟩

theorem matchList [Fintype V] (f g : V → ℂ)
    (h : Multiset.map f univ.val = Multiset.map g univ.val) :
    ∃ e : V ≃ V, g ∘ e = f := by
  have hc (c : ℂ) : Fintype.card {i // f i = c} = Fintype.card {i // g i = c} := by
    have t := congrArg (Multiset.count c) h
    rw [Multiset.count_map,Multiset.count_map] at t
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simp_rw [eq_comm (a := c)] at t
    exact t
  let e := fun c => Fintype.equivOfCardEq (hc c)
  exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩

theorem changeBasis [Fintype V] [DecidableEq V] {H B : Matrix V V ℂ} {f g : V → ℂ}
    (h : Bᴴ * B = 1) (k : B * Bᴴ = 1) (a : Bᴴ * H * B = diagonal g)
    (hf : H.charpoly.roots = Multiset.map f univ.val) :
    ∃ U : Matrix.unitaryGroup V ℂ, H = (U : Matrix V V ℂ) * diagonal f * star (U : Matrix V V ℂ) := by
  have hg : H.charpoly.roots = Multiset.map g univ.val := by
    have e : H.charpoly = (diagonal g).charpoly := by
      rw [← a,charpoly_mul_comm,← Matrix.mul_assoc,k,one_mul]
    rw [e,charpoly_diagonal,Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]
  obtain ⟨e,rfl⟩ := matchList f g (hf.symm.trans hg)
  let M := B.submatrix (Equiv.refl V) e
  have mk : M * Mᴴ = 1 := by
    unfold M
    rw [conjTranspose_submatrix,submatrix_mul_equiv,k,submatrix_one_equiv]
  have mh : Mᴴ * M = 1 := by
    unfold M
    rw [conjTranspose_submatrix,submatrix_mul_equiv,h,submatrix_one_equiv]
  have mt : Mᴴ * H * M = diagonal (g ∘ e) := by
    have eq : H = H.submatrix (Equiv.refl V) (Equiv.refl V) := rfl
    unfold M
    rw [conjTranspose_submatrix,eq,submatrix_mul_equiv,submatrix_mul_equiv,a,submatrix_diagonal_equiv]
  refine ⟨⟨M,mh,mk⟩,?_⟩
  change H = M * diagonal (g ∘ e) * Mᴴ
  rw [← mt,← Matrix.mul_assoc,← Matrix.mul_assoc,mk,one_mul,Matrix.mul_assoc,mk,mul_one]

theorem solution : Audit.A4336.claim_1 ↔ Audit.A4336s1.claim_1 := by
  constructor
  · intro a V _ _ E he
    obtain ⟨_,⟨U,hU⟩,hr,_⟩ := a V E
    let d : V → ℝ := fun i => (hermAdj_hermitian E).eigenvalues₀
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)).symm i)
    let M := U.val
    have l : Mᴴ * M = 1 := U.property.1
    have r : M * Mᴴ = 1 := U.property.2
    have s : hermAdj E * M = M * diagonal (fun i => (d i : ℂ)) := by
      rw [hU,Matrix.mul_assoc _ (star _),show star M * M = 1 from l,mul_one]
    rw [← matClean he]
    refine ⟨hr,M,d,l,r,?_,?_⟩
    · intro i
      funext j
      have t := congrFun (congrFun s j) i
      rw [Matrix.mul_diagonal] at t
      change (hermAdj E * M) j i = (d i : ℂ) * M j i
      exact t.trans (mul_comm _ _)
    · rw [Matrix.mul_assoc,s,← Matrix.mul_assoc,l,one_mul]
  · intro a V _ _ E
    obtain ⟨hr,B,d,l,r,_,diag⟩ := a V (trimE E) (cleanE E)
    rw [← matTrim E] at hr diag
    have h := hermAdj_hermitian E
    refine ⟨h,changeBasis l r diag ?_,hr,h.splits_charpoly⟩
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivOfCardEq (Fintype.card_fin _).symm
    rw [h.roots_charpoly_eq_eigenvalues₀]
    change _ = Multiset.map ((RCLike.ofReal ∘ h.eigenvalues₀) ∘ e) univ.val
    conv_rhs => rw [← Multiset.map_map,Multiset.map_univ_val_equiv]

end Sub.S5523
