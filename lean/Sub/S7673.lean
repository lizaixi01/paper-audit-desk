import Mathlib
import Audit.A4336

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7673

open Audit.A4336

open scoped Classical
open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

theorem opp_prod (E : V → V → Prop) (u v : V) :
    hermAdj E u v * hermAdj E v u = if underAdj E u v then 1 else 0 := by
  by_cases e : u = v
  · subst v; simp [hermAdj,underAdj]
  by_cases a : E u v <;> by_cases b : E v u <;>
    simp [hermAdj,underAdj,e,Ne.symm e,a,b,Complex.I_mul_I]

theorem prove_claim_2 : Audit.A4336.claim_2 := by
  intro V fin de E u
  rw [pow_two,Matrix.mul_apply,Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun v _ => opp_prod E u v

theorem prove_claim_7 : Audit.A4336.claim_7 := by
  intro V fin de E
  have e : hermAdj (fun u v => E v u) = (hermAdj E)ᵀ := by
    ext u v
    by_cases a : u = v
    · subst v; simp [hermAdj]
    simp [hermAdj,a,Ne.symm a]
  rw [e,Matrix.charpoly_transpose]

theorem switch_poly (A B : Matrix V V ℂ) (f g : V → ℂ)
    (inv : ∀ i, f i * g i = 1) (eq : ∀ i j, B i j = g i * A i j * f j) :
    A.charpoly = B.charpoly := by
  have e : B = diagonal g * A * diagonal f := by
    ext i j
    rw [mul_diagonal,diagonal_mul,eq]
  have fg : diagonal f * diagonal g = 1 := by
    rw [diagonal_mul_diagonal]
    simp [inv]
  rw [e,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,fg,one_mul]

theorem prove_claim_22 : Audit.A4336.claim_22 := by
  intro V fin de E S h
  let f := fun u => if u ∈ S then (-1:ℂ) else 1
  apply switch_poly _ _ f f
  · intro u; unfold f; split <;> simp
  intro u v
  by_cases e : u = v
  · subst v; simp [hermAdj]
  by_cases a : u ∈ S <;> by_cases b : v ∈ S
  · simp [hermAdj,localRev,f,a,b,e]; split_ifs <;> simp
  · have m := h _ a _ b
    by_cases p : E u v <;> by_cases q : E v u <;>
      simp_all only [hermAdj,Matrix.of_apply,localRev,f,isDigon] <;>
      simp_all
  · have m := h _ b _ a
    by_cases p : E u v <;> by_cases q : E v u <;>
      simp_all only [hermAdj,Matrix.of_apply,localRev,f,isDigon] <;>
      simp_all
  simp [hermAdj,localRev,f,a,b,e]

theorem prove_claim_23 : Audit.A4336.claim_23 := by
  intro V fin de E S h
  let f := fun u => if u ∈ S then Complex.I else 1
  let g := fun u => if u ∈ S then -Complex.I else 1
  apply switch_poly _ _ f g
  · intro u; unfold f g; split <;> simp [Complex.I_mul_I]
  intro u v
  by_cases e : u = v
  · subst v; simp [hermAdj]
  by_cases a : u ∈ S <;> by_cases b : v ∈ S
  · simp [hermAdj,cutToArc,f,g,a,b,e]
  · have same : E u v ↔ E v u :=
      ⟨fun p => (h u v ⟨e,Or.inl p⟩ (by simp [a,b])).2.2,
       fun p => (h u v ⟨e,Or.inr p⟩ (by simp [a,b])).2.1⟩
    by_cases p : E v u <;> simp [hermAdj,cutToArc,f,g,a,b,e,same,p]
  · have same : E u v ↔ E v u :=
      ⟨fun p => (h u v ⟨e,Or.inl p⟩ (by simp [a,b])).2.2,
       fun p => (h u v ⟨e,Or.inr p⟩ (by simp [a,b])).2.1⟩
    by_cases p : E v u <;> simp [hermAdj,cutToArc,f,g,a,b,e,same,p]
  simp [hermAdj,cutToArc,f,g,a,b,e]

theorem neg_roots (A : Matrix V V ℂ) (h : A.IsHermitian) :
    (-A).charpoly.roots = A.charpoly.roots.map (fun z => -z) := by
  let d := RCLike.ofReal (K := ℂ) ∘ h.eigenvalues
  have full : (-A).charpoly = (diagonal (-d)).charpoly := by
    conv_lhs => rw [h.spectral_theorem,← map_neg,Unitary.conjStarAlgAut_apply,
      Matrix.charpoly_mul_comm,← Matrix.mul_assoc]
    simp [d, Function.comp_def]
    rfl
  rw [full,h.roots_charpoly_eq_eigenvalues,Matrix.charpoly_diagonal,Polynomial.roots_prod]
  · simp [d,Function.comp_def]
  · exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _)

theorem prove_claim_6 : Audit.A4336.claim_6 := by
  rintro V fin de E _ ⟨p,h⟩
  let f := fun u => if p u then (-1:ℂ) else 1
  have e : (hermAdj E).charpoly = (-hermAdj E).charpoly := by
    apply switch_poly _ _ f f
    · intro u; unfold f; split <;> simp
    intro i j
    by_cases u : underAdj E i j
    · have ne := h i j u
      cases hi : p i <;> cases hj : p j <;> simp [hi,hj,f] at ne ⊢
    have z : hermAdj E i j = 0 := by
      by_cases q : i = j
      · simp [q,hermAdj]
      have k : ¬ E i j ∧ ¬ E j i := by simpa [underAdj,q] using u
      simp [hermAdj,k.1,k.2]
    simp [z]
  exact (congrArg Polynomial.roots e).trans (neg_roots _ (hermAdj_hermitian E))

theorem prove_claim_18 : Audit.A4336.claim_18 := by
  intro V fin de E nd
  have skew : -hermAdj E = (hermAdj E)ᵀ := by
    ext i j
    by_cases q : i = j
    · simp [hermAdj,q]
    have h := nd i j
    by_cases a : E i j <;> by_cases b : E j i <;>
      simp [hermAdj,q,Ne.symm q,a,b,isDigon] at h ⊢
  have e := neg_roots _ (hermAdj_hermitian E)
  rw [skew, Matrix.charpoly_transpose] at e
  exact e

theorem degree_vec (E : V → V → Prop) (u : V) :
    (hermAdj E).mulVec (fun _ => (1 : ℂ)) u =
      (symmDegree E u:ℂ) + ((asymmOutDegree E u:ℂ) - (asymmInDegree E u:ℂ))*Complex.I := by
  simp only [Matrix.mulVec,dotProduct,mul_one,symmDegree,asymmInDegree,asymmOutDegree,
    Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    ← Finset.sum_sub_distrib,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases e : u = v
  · subst v; by_cases a : E u u <;> simp [hermAdj,isDigon,a]
  by_cases a : E u v <;> by_cases b : E v u <;> simp [hermAdj,isDigon,a,b,e]

theorem prove_claim_9 : Audit.A4336.claim_9 := by
  intro V fin de E
  constructor
  · rintro ⟨γ,he⟩
    have eq (u : V) : (symmDegree E u : ℝ) = γ ∧ asymmInDegree E u = asymmOutDegree E u := by
      have z := congrFun he u
      rw [degree_vec] at z
      have a := congrArg Complex.re z
      have b := congrArg Complex.im z
      simp at a b
      exact ⟨a, Nat.cast_injective (R:=ℝ) (sub_eq_zero.mp b).symm⟩
    rcases isEmpty_or_nonempty V with n|n
    · exact ⟨0,fun x => isEmptyElim x, fun x => isEmptyElim x⟩
    obtain ⟨u⟩ := n
    exact ⟨symmDegree E u,fun v => Nat.cast_injective (R:=ℝ) ((eq v).1.trans (eq u).1.symm),
      fun v => (eq v).2⟩
  rintro ⟨k,reg,bal⟩
  refine ⟨(k:ℝ),?_⟩
  funext u
  rw [degree_vec,reg,bal]
  simp

end Sub.S7673
