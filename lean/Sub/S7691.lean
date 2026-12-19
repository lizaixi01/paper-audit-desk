import Mathlib
import Audit.A4336

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7691

open Audit.A4336

open Matrix
open scoped Classical Kronecker ComplexConjugate

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem kron_sum (E : V → V → Prop) (F : W → W → Prop) :
    hermAdj (cartProd E F) =
      (hermAdj E ⊗ₖ (1 : Matrix W W ℂ)) + ((1 : Matrix V V ℂ) ⊗ₖ hermAdj F) := by
  ext ⟨u,v⟩ ⟨x,y⟩
  rw [Matrix.add_apply,kronecker_apply,kronecker_apply]
  by_cases p : u = x <;> by_cases q : v = y
  · subst x y; simp [hermAdj]
  · subst x; simp [hermAdj,cartProd,q,Ne.symm q,Matrix.one_apply]
  · subst y; simp [hermAdj,cartProd,p,Ne.symm p,Matrix.one_apply]
  simp [hermAdj,cartProd,p,q,Ne.symm p,Ne.symm q,Matrix.one_apply]

theorem roots_diag (d : V → ℂ) :
    (diagonal d).charpoly.roots = (Finset.univ : Finset V).val.map d := by
  rw [charpoly_diagonal,Polynomial.roots_prod]
  · simp
  exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _)

theorem kronecker_char (A : Matrix V V ℂ) (B : Matrix W W ℂ)
    (h : A.IsHermitian) (g : B.IsHermitian) :
    ((A ⊗ₖ (1 : Matrix W W ℂ)) + ((1 : Matrix V V ℂ) ⊗ₖ B)).charpoly =
      (diagonal (fun p : V × W => (h.eigenvalues p.1:ℂ) + (g.eigenvalues p.2:ℂ))).charpoly := by
  let U := h.eigenvectorUnitary.val
  let Z := g.eigenvectorUnitary.val
  let a : V → ℂ := RCLike.ofReal ∘ h.eigenvalues
  let b : W → ℂ := RCLike.ofReal ∘ g.eigenvalues
  have uv : star U * U = 1 := h.eigenvectorUnitary.property.1
  have vz : star Z * Z = 1 := g.eigenvectorUnitary.property.1
  have ae : A = U * diagonal a * star U := h.spectral_theorem
  have be : B = Z * diagonal b * star Z := g.spectral_theorem
  have L : A ⊗ₖ (1 : Matrix W W ℂ) =
      (U ⊗ₖ Z) * diagonal (fun p => a p.1) * (star U ⊗ₖ star Z) := by
    have d : diagonal (fun p : V × W => a p.1) =
        diagonal a ⊗ₖ (1 : Matrix W W ℂ) := by
      rw [← Matrix.diagonal_one,diagonal_kronecker_diagonal]; simp
    rw [d,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,← ae,mul_one]
    rw [show Z * star Z = 1 from g.eigenvectorUnitary.property.2]
  have R : (1 : Matrix V V ℂ) ⊗ₖ B =
      (U ⊗ₖ Z) * diagonal (fun p => b p.2) * (star U ⊗ₖ star Z) := by
    have d : diagonal (fun p : V × W => b p.2) =
        (1 : Matrix V V ℂ) ⊗ₖ diagonal b := by
      rw [← Matrix.diagonal_one,diagonal_kronecker_diagonal]; simp
    rw [d,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,← be,mul_one]
    rw [show U * star U = 1 from h.eigenvectorUnitary.property.2]
  rw [L,R,← add_mul,← mul_add,diagonal_add,Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,uv,vz,one_kronecker_one,one_mul]
  rfl

theorem prove_claim_15 : Audit.A4336.claim_15 := by
  intro V W vi wi ve we E F
  rw [kron_sum,kronecker_char _ _ (hermAdj_hermitian E) (hermAdj_hermitian F),roots_diag,
    (hermAdj_hermitian E).roots_charpoly_eq_eigenvalues,
    (hermAdj_hermitian F).roots_charpoly_eq_eigenvalues]
  rw [← Finset.univ_product_univ,Finset.product_val,Multiset.bind_map]
  change Multiset.map _ (Multiset.bind _ (fun i : V => Multiset.map (Prod.mk i) _)) = _
  rw [Multiset.map_bind]
  simp only [Multiset.map_map,Function.comp_def]
  rfl

theorem second_esymm (s : Multiset ℂ) :
    2 * s.esymm 2 = s.sum ^ 2 - (s.map (fun z => z^2)).sum := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.esymm_of_card_lt (by simp)]; simp
  | cons a s ih =>
    have t : (a ::ₘ s).esymm 2 = s.esymm 2 + a*s.sum := by
      rw [Multiset.esymm,Multiset.powersetCard_cons,Multiset.map_add,Multiset.sum_add,
        Multiset.powersetCard_one,Multiset.map_map,Multiset.map_map]
      change s.esymm 2 + _ = _
      congr 1
      have h : (fun x : ℂ => (a ::ₘ ({x} : Multiset ℂ)).prod) = fun x => a*id x := by
        ext x; simp
      change (s.map (fun x : ℂ => (a ::ₘ ({x} : Multiset ℂ)).prod)).sum = _
      rw [h, Multiset.sum_map_mul_left,Multiset.map_id]
    rw [t,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons]
    linear_combination ih

theorem trace_power_two (A : Matrix V V ℂ) (h : A.IsHermitian) :
    (A.charpoly.roots.map (fun z => z^2)).sum = (A^2).trace := by
  rw [h.roots_charpoly_eq_eigenvalues,Multiset.map_map]
  conv_rhs =>
    rw [h.spectral_theorem,← map_pow,Unitary.conjStarAlgAut_apply,
      Matrix.trace_mul_comm,← Matrix.mul_assoc]
  simp [pow_two,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Function.comp_def]

theorem edge_tally (E : V → V → Prop) :
    (Finset.univ.filter (fun p : Sym2 V => p.out.1 ≠ p.out.2 ∧ (E p.out.1 p.out.2 ∨ E p.out.2 p.out.1))) =
      (underlyingGraph E).edgeFinset := by
  ext p
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,SimpleGraph.mem_edgeFinset]
  change (underlyingGraph E).Adj p.out.1 p.out.2 ↔ _
  rw [← SimpleGraph.mem_edgeSet,Sym2.mk_fst_out_snd_out]

theorem two_steps (E : V → V → Prop) :
    (hermAdj E ^ 2).trace = 2 * ((underlyingGraph E).edgeFinset.card:ℂ) := by
  let G := underlyingGraph E
  have entry (i j : V) :
      hermAdj E i j * hermAdj E j i = if G.Adj i j then (1 : ℂ) else 0 := by
    change _ = if underAdj E i j then 1 else 0
    by_cases e : i = j
    · subst j; simp [hermAdj,underAdj]
    by_cases a : E i j <;> by_cases b : E j i <;>
      simp [hermAdj,underAdj,e,Ne.symm e,a,b,Complex.I_mul_I]
  have deg (i : V) : ((hermAdj E ^2) i i) = (G.degree i:ℂ) := by
    rw [pow_two,Matrix.mul_apply,← G.card_neighborFinset_eq_degree]
    have eq : G.neighborFinset i = Finset.univ.filter (G.Adj i) := by ext; simp
    rw [eq,Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl (fun j _ => entry i j)
  rw [Matrix.trace]
  change (∑ i, (hermAdj E ^ 2) i i) = 2 * (G.edgeFinset.card:ℂ)
  simp_rw [deg]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

theorem prove_claim_3 : Audit.A4336.claim_3 := by
  intro V fin de E hn
  change _ = -((Finset.univ.filter (fun p : Sym2 V => p.out.1 ≠ p.out.2 ∧ (E p.out.1 p.out.2 ∨ E p.out.2 p.out.1))).card:ℂ)
  rw [edge_tally]
  let A := hermAdj E
  have h := hermAdj_hermitian E
  have t : A.charpoly.roots.sum = 0 := by
    rw [← Matrix.trace_eq_sum_roots_charpoly]
    simp [A,Matrix.trace,Matrix.diag,hermAdj]
  have e := second_esymm A.charpoly.roots
  rw [t,trace_power_two _ h] at e
  unfold A at e
  rw [two_steps] at e
  rw [Polynomial.coeff_eq_esymm_roots_of_splits h.splits_charpoly
    (by rw [Matrix.charpoly_natDegree_eq_dim];omega),
    Matrix.charpoly_natDegree_eq_dim,(Matrix.charpoly_monic (hermAdj E)).leadingCoeff,
    show Fintype.card V-(Fintype.card V-2)=2 by omega]
  linear_combination e / 2

theorem prove_claim_24 : Audit.A4336.claim_24 := by
  intro V fin de E forest
  let G := underlyingGraph E
  let arrows := Finset.univ.filter (fun p : V × V => E p.1 p.2 ∧ ¬ E p.2 p.1)
  let side := fun (p : V × V) (x : V) => (G.deleteEdges {s(p.1,p.2)}).Reachable p.1 x
  let phase := fun (p : V × V) (x : V) => if side p x then Complex.I else 1
  let f := fun x => ∏ p ∈ arrows, phase p x
  have nz (x) : f x ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p _
    unfold phase; split <;> simp
  have same (x y) (adj : G.Adj x y) (p : V × V) (diff : s(x,y) ≠ s(p.1,p.2)) :
      phase p x = phase p y := by
    have e : (G.deleteEdges {s(p.1,p.2)}).Adj x y :=
      SimpleGraph.deleteEdges_adj.mpr ⟨adj,diff⟩
    have eq : side p x ↔ side p y :=
      ⟨fun h => h.trans e.reachable, fun h => h.trans e.symm.reachable⟩
    simp [phase,eq]
  have flip (x y) (xy : E x y) (yx : ¬ E y x) : f x = Complex.I * f y := by
    have ne : x ≠ y := by intro h; subst y; contradiction
    have adj : G.Adj x y := ⟨ne,Or.inl xy⟩
    have mem : (x,y) ∈ arrows := Finset.mem_filter.mpr ⟨Finset.mem_univ _,xy,yx⟩
    have cut : G.IsBridge s(x,y) := SimpleGraph.isAcyclic_iff_forall_isBridge.mp forest
      ((G.mem_edgeSet).mpr adj)
    have on : side (x,y) x := SimpleGraph.Reachable.rfl
    have off : ¬side (x,y) y := SimpleGraph.isBridge_iff.mp cut
    have rest : ∏ p ∈ arrows.erase (x,y), phase p x =
        ∏ p ∈ arrows.erase (x,y), phase p y := by
      apply Finset.prod_congr rfl
      rintro ⟨a,b⟩ h
      obtain ⟨np,hp⟩ := Finset.mem_erase.mp h
      have ab : E a b := (Finset.mem_filter.mp hp).2.1
      apply same x y adj
      intro eq
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact np rfl
      exact yx ab
    unfold f
    rw [← Finset.mul_prod_erase arrows _ mem,
      ← Finset.mul_prod_erase arrows (fun p => phase p y) mem,rest]
    simp [phase,on,off]
  have eq (x y) : hermAdj E x y * f y = f x * underMatrix E x y := by
    by_cases ne : x = y
    · subst y; simp [hermAdj,underMatrix,underAdj]
    by_cases xy : E x y <;> by_cases yx : E y x
    · have adj : G.Adj x y := ⟨ne,Or.inl xy⟩
      have hi : f x = f y := by
        apply Finset.prod_congr rfl
        rintro ⟨a,b⟩ h
        have ab : ¬ E b a := (Finset.mem_filter.mp h).2.2
        apply same x y adj
        intro e
        rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ab yx
        exact ab xy
      simp [hermAdj,underMatrix,underAdj,ne,xy,yx,hi]
    · simp [hermAdj,underMatrix,underAdj,ne,xy,yx,flip x y xy yx]
    · simp [hermAdj,underMatrix,underAdj,ne,xy,yx,flip y x yx xy,← mul_assoc,Complex.I_mul_I]
    simp [hermAdj,underMatrix,underAdj,ne,xy,yx]
  let D := Matrix.diagonal f
  let R := Matrix.diagonal (fun i => (f i)⁻¹)
  have rel : hermAdj E * D = D * underMatrix E := by
    ext i j; unfold D; rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    exact eq _ _
  have lr : D * R = 1 := by
    unfold D R; rw [diagonal_mul_diagonal]
    simp [nz]
  have rl : R * D = 1 := by
    unfold D R; rw [diagonal_mul_diagonal]
    simp [nz]
  calc
    _ = ((hermAdj E * D) * R).charpoly := by rw [Matrix.mul_assoc,lr,mul_one]
    _ = _ := by rw [rel,charpoly_mul_comm,← Matrix.mul_assoc,rl,one_mul]

noncomputable def energy (A : Matrix V V ℂ) (x : V → ℂ) : ℝ :=
  (star x ⬝ᵥ A *ᵥ x).re

theorem spectral_energy (A : Matrix V V ℂ) (h : A.IsHermitian) (x : V → ℂ) :
    energy A x = ∑ i, h.eigenvalues i * Complex.normSq ((star h.eigenvectorUnitary.val *ᵥ x) i) := by
  let U := h.eigenvectorUnitary.val
  let d : V → ℂ := RCLike.ofReal ∘ h.eigenvalues
  let y := star U *ᵥ x
  have mat : A = U * diagonal d * star U := h.spectral_theorem
  have starY : star y = star x ᵥ* U := by
    unfold y
    rw [Matrix.star_mulVec,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose]
  unfold energy
  conv_lhs => rw [mat,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← starY]
  change (star y ⬝ᵥ diagonal d *ᵥ y).re = _
  rw [dotProduct,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.star_apply,Matrix.mulVec_diagonal,Complex.star_def,mul_left_comm,mul_comm (conj (y i)),
    Complex.mul_conj]
  change ((h.eigenvalues i:ℂ) * (Complex.normSq (y i):ℂ)).re = h.eigenvalues i * Complex.normSq (y i)
  simp

theorem spectral_mass (U : Matrix.unitaryGroup V ℂ) (x : V → ℂ) :
    (∑ i, Complex.normSq ((star U.val *ᵥ x) i)) = ∑ i, Complex.normSq (x i) := by
  let y := star U.val *ᵥ x
  have same : star y ⬝ᵥ y = star x ⬝ᵥ x := by
    unfold y
    rw [Matrix.star_mulVec,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose,
      ← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,← Matrix.star_eq_conjTranspose,
      show U.val * star U.val = 1 from U.property.2,Matrix.one_mulVec]
  have s (z : V → ℂ) : star z ⬝ᵥ z = ((∑ i, Complex.normSq (z i):ℝ):ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [Pi.star_apply,Complex.star_def,mul_comm,Complex.mul_conj])
  rw [s,s] at same
  exact Complex.ofReal_injective same

theorem sign_kernel (r : V → ℝ) (w : V → ℂ) (B : Finset V)
    (negative : ∀ i ∉ B, r i < 0) (zero : ∀ i ∈ B, w i = 0)
    (s : (∑ i, r i * Complex.normSq (w i)) = 0) : w = 0 := by
  have nn (i) (_ : i ∈ Finset.univ) : r i * Complex.normSq (w i) ≤ 0 := by
    by_cases m : i ∈ B
    · simp [zero _ m]
    exact mul_nonpos_of_nonpos_of_nonneg (negative _ m).le (Complex.normSq_nonneg _)
  have z := (Finset.sum_eq_sum_iff_of_le nn).mp (s.trans (by simp))
  funext i
  by_cases m : i ∈ B
  · exact zero _ m
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp (z i (Finset.mem_univ _))).resolve_left
    (negative _ m).ne)

theorem projection_dimension {K : Type} [Field K] [Algebra K ℂ] [FiniteDimensional K ℂ]
    {P : Type} [AddCommGroup P] [Module K P] [FiniteDimensional K P]
    (A : Matrix V V ℂ) (h : A.IsHermitian) (f : P →ₗ[K] V → ℂ)
    (inj : Function.Injective f) (flat : ∀ u, energy A (f u) = 0)
    (B : Finset V) (signs :
      (∀ i ∉ B, h.eigenvalues i < 0) ∨ (∀ i ∉ B, 0 < h.eigenvalues i)) :
    Module.finrank K P ≤ B.card * Module.finrank K ℂ := by
  let U := h.eigenvectorUnitary.val
  let g : P →ₗ[K] (↥B → ℂ) :=
    { toFun := fun u i => (star U *ᵥ f u) i.val
      map_add' := by intros; funext i; simp [Matrix.mulVec_add]
      map_smul' := by intros; funext i; simp [Matrix.mulVec_smul] }
  have ker (x : P) (gx : g x = 0) : x = 0 := by
    let w := star U *ᵥ f x
    have zero (i) (m : i ∈ B) : w i = 0 := congrFun gx ⟨i,m⟩
    have e : (∑ i, h.eigenvalues i * Complex.normSq (w i)) = 0 :=
      (spectral_energy A h (f x)).symm.trans (flat x)
    have zw : w = 0 := by
      rcases signs with n|p
      · exact sign_kernel _ w B n zero e
      apply sign_kernel (fun i => -h.eigenvalues i) w B (fun i hi => neg_neg_of_pos (p i hi)) zero
      simp [neg_mul,Finset.sum_neg_distrib,e]
    apply inj
    rw [map_zero]
    have e' := congrArg (fun y => U *ᵥ y) zw
    change U *ᵥ star U *ᵥ f x = U *ᵥ 0 at e'
    rw [Matrix.mulVec_mulVec,show U * star U = 1 from h.eigenvectorUnitary.property.2,
      Matrix.one_mulVec,Matrix.mulVec_zero] at e'
    exact e'
  have gi : Function.Injective g := by
    intro x y e
    exact sub_eq_zero.mp (ker _ (by rw [map_sub,e,sub_self]))
  have le := LinearMap.finrank_le_finrank_of_injective gi
  simpa only [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,smul_eq_mul] using le

theorem both_signs {K : Type} [Field K] [Algebra K ℂ] [FiniteDimensional K ℂ]
    {P : Type} [AddCommGroup P] [Module K P] [FiniteDimensional K P]
    (E : V → V → Prop) (f : P →ₗ[K] V → ℂ)
    (inj : Function.Injective f) (flat : ∀ u, energy (hermAdj E) (f u) = 0) :
    Module.finrank K P ≤ nonnegCount E * Module.finrank K ℂ ∧
    Module.finrank K P ≤ nonposCount E * Module.finrank K ℂ := by
  let h := hermAdj_hermitian E
  let g : V → ℂ := RCLike.ofReal ∘ h.eigenvalues
  have count (p : ℂ → Prop) [DecidablePred p] :
      ((hermAdj E).charpoly.roots.filter p).card = (Finset.univ.filter (p ∘ g)).card := by
    rw [h.roots_charpoly_eq_eigenvalues,Multiset.filter_map,Multiset.card_map]
    rfl
  constructor
  · unfold nonnegCount
    rw [count]
    apply projection_dimension _ h f inj flat
    left
    intro i hi
    have nh : ¬0 ≤ (g i).re := fun e => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
    exact lt_of_not_ge nh
  unfold nonposCount
  rw [count]
  apply projection_dimension _ h f inj flat
  right
  intro i hi
  have nh : ¬(g i).re ≤ 0 := fun e => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
  exact lt_of_not_ge nh

theorem prove_claim_11 : Audit.A4336.claim_11 := by
  rintro V fin de E m ⟨S,card,none⟩
  let f : (↥S → ℝ) →ₗ[ℝ] V → ℂ :=
    { toFun := fun a i => if h : i ∈ S then (a ⟨i,h⟩:ℂ) else 0
      map_add' := by
        intro a b; funext i
        by_cases h : i ∈ S <;> simp [h]
      map_smul' := by
        intro a b; funext i
        by_cases h : i ∈ S <;> simp [h,Complex.real_smul] }
  have inj : Function.Injective f := by
    intro a b e
    funext i
    simpa [f,i.property] using congrFun e i.val
  have flat (a) : energy (hermAdj E) (f a) = 0 := by
    unfold energy
    simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,Complex.re_sum]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · have bad := none i hi j hj
        by_cases e : i = j
        · subst j; simp [hermAdj]
        by_cases p : E i j <;> by_cases q : E j i <;>
          simp [f,hi,hj,hermAdj,e,p,q,isDigon] at bad ⊢
      simp [f,hj]
    simp [f,hi]
  have z := both_signs E f inj flat
  rw [Module.finrank_pi,Fintype.card_coe,card,Complex.finrank_real_complex] at z
  omega

theorem prove_claim_12 : Audit.A4336.claim_12 := by
  rintro V fin de E m ⟨S,card,none⟩
  let f : (↥S → ℂ) →ₗ[ℂ] V → ℂ :=
    { toFun := fun a i => if h : i ∈ S then a ⟨i,h⟩ else 0
      map_add' := by
        intro a b; funext i
        by_cases h : i ∈ S <;> simp [h]
      map_smul' := by
        intro a b; funext i
        by_cases h : i ∈ S <;> simp [h] }
  have inj : Function.Injective f := by
    intro a b e
    funext i
    simpa [f,i.property] using congrFun e i.val
  have flat (a) : energy (hermAdj E) (f a) = 0 := by
    unfold energy
    simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,Complex.re_sum]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · have bad := none i hi j hj
        by_cases e : i = j
        · subst j; simp [hermAdj]
        have t : ¬E i j ∧ ¬E j i := by simpa [underAdj,e] using bad
        simp [hermAdj,t.1,t.2]
      simp [f,hj]
    simp [f,hi]
  simpa [Module.finrank_pi,card] using both_signs E f inj flat

theorem upper_lam (A : Matrix V V ℂ) (h : A.IsHermitian) (i : V) :
    h.eigenvalues i ≤ largestEigenvalue A := by
  have p : {r : ℝ | ∃ z : ℂ, z ∈ A.charpoly.roots ∧ r = z.re}.Finite := by
    apply (A.charpoly.roots.finite_toSet.image Complex.re).subset
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,hz,rfl⟩
  have m : (h.eigenvalues i : ℂ) ∈ A.charpoly.roots := by
    rw [h.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
  exact le_csSup p.bddAbove ⟨_,m,rfl⟩

theorem energy_bound (A : Matrix V V ℂ) (h : A.IsHermitian) (x : V → ℂ) :
    energy A x ≤ largestEigenvalue A * ∑ i, Complex.normSq (x i) := by
  rw [spectral_energy A h,← spectral_mass h.eigenvectorUnitary x,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (upper_lam A h i)
    (Complex.normSq_nonneg _))

theorem energy_sign (E : V → V → Prop) (x : V → ℂ) :
    -energy (hermAdj E) x ≤ energy (hermAdj E) (star x) +
      2*energy (hermAdj E) (fun i => (‖x i‖:ℂ)) := by
  simp only [energy,dotProduct,Matrix.mulVec,Finset.mul_sum,Complex.re_sum,
    ← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  simp only [Pi.star_apply,Complex.star_def]
  by_cases e : i = j
  · subst j; simp [hermAdj]
  by_cases a : E i j <;> by_cases b : E j i
  · have l := neg_le_abs (conj (x i) * x j).re
    have u := l.trans (Complex.abs_re_le_norm _)
    rw [norm_mul,Complex.norm_conj] at u
    simp [hermAdj,e,a,b] at u ⊢
    linarith
  · simp [hermAdj,e,a,b]
  · simp [hermAdj,e,a,b]
  simp [hermAdj,e,a,b]

theorem lower_lam (E : V → V → Prop) (i : V) :
    -(hermAdj_hermitian E).eigenvalues i ≤ 3 * largestEigenvalue (hermAdj E) := by
  let h := hermAdj_hermitian E
  let x : V → ℂ := (h.eigenvectorBasis i).ofLp
  let m := ∑ j, Complex.normSq (x j)
  have ne : x ≠ 0 := by
    intro hx
    exact h.eigenvectorBasis.orthonormal.ne_zero i ((WithLp.ofLp_eq_zero 2).mp hx)
  have pos : 0 < m := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (x j))
      ⟨j,Finset.mem_univ _,Complex.normSq_pos.mpr hj⟩
  have ex : energy (hermAdj E) x = h.eigenvalues i * m := by
    unfold energy m
    rw [show hermAdj E *ᵥ x = h.eigenvalues i • x from h.mulVec_eigenvectorBasis i]
    rw [dotProduct,Complex.re_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [Complex.normSq_apply,Complex.real_smul]
    ring
  have a := energy_bound _ h (star x)
  have b := energy_bound _ h (fun i => (‖x i‖:ℂ))
  have norm1 : ∑ j, Complex.normSq (star x j) = m := by simp [m]
  have norm2 : ∑ j, Complex.normSq ((‖x j‖:ℝ):ℂ) = m := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.normSq_eq_norm_sq,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),Complex.sq_norm]
  rw [norm1] at a
  rw [norm2] at b
  have c := energy_sign E x
  rw [ex] at c
  change -h.eigenvalues i ≤ _
  apply le_of_mul_le_mul_right _ pos
  linarith only [a,b,c]

theorem prove_claim_16 : Audit.A4336.claim_16 := by
  intro V fin de E
  let A := hermAdj E
  let R := {r : ℝ | ∃ z : ℂ, z ∈ A.charpoly.roots ∧ r = ‖z‖}
  let P := {r : ℝ | ∃ z : ℂ, z ∈ A.charpoly.roots ∧ r = z.re}
  change sSup P ≤ sSup R ∧ sSup R ≤ 3*sSup P
  by_cases e : A.charpoly.roots = 0
  · have u : P = ∅ := by simp [P,e]
    have v : R = ∅ := by simp [R,e]
    simp [u,v]
  obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero e
  have pr : R.Finite := by
    apply (A.charpoly.roots.finite_toSet.image (fun z => ‖z‖)).subset
    rintro _ ⟨w,m,rfl⟩; exact ⟨w,m,rfl⟩
  have rn : R.Nonempty := ⟨_,z,hz,rfl⟩
  have pn : P.Nonempty := ⟨_,z,hz,rfl⟩
  have h := hermAdj_hermitian E
  have bound (w : ℂ) (hw : w ∈ A.charpoly.roots) :
      ‖w‖ ≤ 3 * sSup P := by
    rw [h.roots_charpoly_eq_eigenvalues] at hw
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hw
    have a : h.eigenvalues i ≤ sSup P := upper_lam A h i
    have b : -h.eigenvalues i ≤ 3 * sSup P := lower_lam E i
    change ‖(h.eigenvalues i : ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  constructor
  · apply csSup_le pn
    rintro r ⟨w,hw,rfl⟩
    exact (Complex.re_le_norm w).trans (le_csSup pr.bddAbove ⟨_,hw,rfl⟩)
  apply csSup_le rn
  rintro _ ⟨w,hw,rfl⟩
  exact bound w hw

end Sub.S7691
