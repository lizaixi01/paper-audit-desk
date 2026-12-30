import Mathlib
import Audit.A8486

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11116

open Audit.A8486

open Polynomial

-- The paper defines an affine semigroup action by the composition law.
-- Here the identity affine map acts as a retraction. This is NOT a
-- counterexample for actions required to preserve the identity.
abbrev TwinSpace := ℤ_[2] ⊕ ℤ_[2]

noncomputable def basePoint : TwinSpace → ℤ_[2] := Sum.elim id (fun _ => 0)

noncomputable def affineTwin (a b : ℤ) (x : TwinSpace) : TwinSpace :=
  Sum.inl (a * basePoint x + b : ℤ_[2])

theorem twin_system : system posSlope affineTwin := by
  have h : Continuous basePoint := continuous_sum_dom.mpr ⟨continuous_id,continuous_const⟩
  constructor
  · intro a b _
    exact continuous_inl.comp ((continuous_const.mul h).add continuous_const)
  intro a b c d _ _ x
  apply congrArg Sum.inl
  change (a : ℤ_[2]) * (c * basePoint x + d) + b = ((a*c:ℤ) : ℤ_[2]) * basePoint x + ((a*d+b:ℤ) : ℤ_[2])
  push_cast
  ring

theorem orbit_twin (x : TwinSpace) :
    orbitCl affineTwin x = Set.range (Sum.inl : ℤ_[2] → TwinSpace) := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ isClosedMap_inl.isClosed_range
    rintro _ ⟨z,rfl⟩
    exact ⟨_,rfl⟩
  rintro _ ⟨a,rfl⟩
  let f := fun t : ℤ_[2] => (Sum.inl (basePoint x + t) : TwinSpace)
  have hc : Continuous f := continuous_inl.comp (continuous_const.add continuous_id)
  have inside (t : ℤ_[2]) : f t ∈ orbitCl affineTwin x := by
    apply (PadicInt.denseRange_intCast (p := 2)).induction_on
      (p := fun v => f v ∈ orbitCl affineTwin x) t (isClosed_closure.preimage hc)
    intro b
    apply subset_closure
    exact ⟨b,by simp [f,affineTwin]⟩
  simpa [f] using inside (a - basePoint x)

theorem all_minimal_twin : manyMin affineTwin := by
  intro x
  apply subset_closure
  intro y _
  rw [orbit_twin,orbit_twin]

theorem refute_claim_11 : ¬ Audit.A8486.claim_11 := by
  intro h
  let U : Set TwinSpace := Set.range Sum.inr
  have op : IsOpen U := isOpenMap_inr.isOpen_range
  have ne : U.Nonempty := ⟨Sum.inr 0,0,rfl⟩
  let F : Finset (Polynomial ℚ) := {X, X+X}
  have atzero : ∀ p ∈ F, eval 0 p = 0 := by
    simp [F]
  obtain ⟨n,hn,x,hx⟩ := h TwinSpace affineTwin twin_system all_minimal_twin F atzero U op ne
  have e (p) (hp : p ∈ F) : ∃ z : ℤ, eval (n:ℚ) p = z ∧ x = Sum.inl (z : ℤ_[2]) := by
    obtain ⟨z,hz,y,⟨w,rfl⟩,rfl⟩ := hx p hp
    exact ⟨z,hz,by simp [affineTwin,basePoint]⟩
  obtain ⟨i,hi,ei⟩ := e X (by simp [F])
  obtain ⟨j,hj,ej⟩ := e (X+X) (by simp [F])
  have same : i = j := Int.cast_injective (α := ℤ_[2]) (Sum.inl.inj (ei.symm.trans ej))
  rw [same] at hi
  simp only [eval_X,eval_add] at hi hj
  have pos : (0:ℚ) < n := by exact_mod_cast hn
  linarith

-- [REPAIR] Separate positive result under the extra hypothesis that the zero translation is the identity. This is automatic for injective actions by the composition law.
open Audit.A8486 Polynomial Finset
open scoped Classical

-- Clear denominators after removing the constant term. The resulting
-- bound works simultaneously for all multiples of a single positive integer.
theorem unital_denominator (p : Polynomial ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, m ∣ n → ∃ z : ℤ, p.eval (n:ℚ) = p.eval 0 + z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ha,hp⟩ := hp
    obtain ⟨b,hb,hq⟩ := hq
    refine ⟨a*b,mul_pos ha hb,?_⟩
    intro n hn
    obtain ⟨u,hu⟩ := hp n ((dvd_mul_right a b).trans hn)
    obtain ⟨v,hv⟩ := hq n ((dvd_mul_left b a).trans hn)
    refine ⟨u+v,?_⟩
    rw [eval_add,eval_add,hu,hv,Int.cast_add]
    ring
  | monomial i a =>
    refine ⟨a.den,a.den_pos,?_⟩
    rintro n ⟨t,rfl⟩
    cases i with
    | zero => exact ⟨0,by simp⟩
    | succ i =>
      refine ⟨a.num*(t:ℤ)*(((a.den*t:ℕ):ℤ)^i),?_⟩
      rw [eval_monomial,eval_monomial,zero_pow (Nat.succ_ne_zero i),mul_zero,zero_add,
        pow_succ',← mul_assoc, Nat.cast_mul,← mul_assoc,a.mul_den_eq_num]
      push_cast
      rfl

theorem unital_curves (P : Finset (Polynomial ℚ)) (h : ∀ p ∈ P, p.eval 0 = 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ A : Curves, ∀ p ∈ P, ∃ c ∈ A,
      ∀ n : ℕ, p.eval ((m*n:ℕ):ℚ) = (c.u n:ℚ) := by
  choose b pos clear using unital_denominator
  let m := ∏ p ∈ P, b p
  have mp : 0 < m := Finset.prod_pos fun p _ => pos p
  have intv (p : ↥P) (n : ℕ) : ∃ z : ℤ, p.val.eval ((m*n:ℕ):ℚ) = z := by
    obtain ⟨z,hz⟩ := clear p.val (m*n)
      ((Finset.dvd_prod_of_mem b p.property).trans (dvd_mul_right m n))
    exact ⟨z,by rw [hz,h _ p.property,zero_add]⟩
  choose g gv using intv
  let a : ↥P → Curve := fun p =>
    { p := p.val.comp (C (m:ℚ)*X)
      u := g p
      zero := by
        have e := gv p 0
        simpa [h _ p.property] using e.symm
      spec := by
        intro n
        rw [eval_comp,eval_mul,eval_C,eval_X,← Nat.cast_mul,gv] }
  refine ⟨m,mp,P.attach.image a,?_⟩
  intro p hp
  let q : ↥P := ⟨p,hp⟩
  exact ⟨a q,mem_image_of_mem _ (P.mem_attach q),gv q⟩

-- [REPAIR] In this companion result the translation by zero fixes every
-- point. No openness or injectivity of the positive dilations is needed.
theorem unital_case : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (T : Action ℤ X), system posSlope T → (∀ x, T 1 0 x = x) → manyMin T →
    ∀ P : Finset (Polynomial ℚ), (∀ p ∈ P, p.eval 0=0) →
    ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ n : ℕ, 0 < n ∧ ∃ x, ∀ p ∈ P, ∃ z : ℤ,
        p.eval (n:ℚ)=z ∧ x ∈ T 1 z '' U := by
  intro X t c haus T S H D P hp U o e
  obtain ⟨m,mp,A,r⟩ := unital_curves P hp
  obtain ⟨x,minx,xu⟩ := D.exists_mem_open o e
  have xx : x ∈ orbitCl T x := subset_closure (Set.mem_range.mpr ⟨0,H x⟩)
  let V (u : ℤ) := T 1 u ⁻¹' U
  have cov : orbitCl T x ⊆ ⋃ u, V u := by
    intro y hy
    have w : x ∈ orbitCl T y := by rw [minx y hy]; exact xx
    obtain ⟨z,v,⟨u,rfl⟩⟩ := mem_closure_iff.mp w U o xu
    exact Set.mem_iUnion.mpr ⟨u,v⟩
  obtain ⟨K,h⟩ := isClosed_closure.isCompact.elim_finite_subcover V
    (fun u => o.preimage (S.1 _ _ one_pos)) cov
  have returns (z : ℤ) : ∃ u : ↥K, T 1 u.val (T 1 (-z) x) ∈ U := by
    obtain ⟨u,q,v⟩ := Set.mem_iUnion₂.mp (h (subset_closure (Set.mem_range.mpr ⟨-z,rfl⟩)))
    exact ⟨⟨u,q⟩,v⟩
  choose f hf using returns
  let E := Fintype.equivFin ↥K
  obtain ⟨z,n,q,a⟩ := recurrence A _ (E ∘ f)
  refine ⟨m*n,mul_pos mp q,T 1 (f z).val (T 1 (-z) x),?_⟩
  intro p pP
  obtain ⟨u,hu,ev⟩ := r p pP
  refine ⟨u.u n,ev n,_,hf (z+u.u n),?_⟩
  rw [show f (z+u.u n) = f z from E.injective (a _ hu)]
  rw [S.2 _ _ _ _ one_pos one_pos,S.2 _ _ _ _ one_pos one_pos]
  simp only [one_mul]
  rw [S.2 _ _ _ _ one_pos one_pos]
  congr 1
  ring

end Sub.S11116
