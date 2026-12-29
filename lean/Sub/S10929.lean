import Mathlib
import Audit.A3636

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10929

open Audit.A3636 Finset
open scoped Classical
theorem rowMass19 {V E : Type} [Fintype V] [Fintype E] {A : SgM V}
    {H : Matrix V E ℝ} (h : sgInc A H) (i : V) :
    ∑ e, |H i e| = sgDeg A i := by
  have hit (j) : ∑ e, |H i e| * |H j e| =
      |A i j| + (if i=j then ∑ e, |H i e| else 0) := by
    by_cases ne : i=j
    · subst j
      rw [h.1.1 i,abs_zero,zero_add,ite_eq_left rfl]
      exact sum_congr rfl fun e _ => (sgAbs (h.2.1 i e)).2
    rw [ite_eq_right ne,add_zero]
    exact (h.2.2.2 i j ne).1
  have q : ∑ j, ∑ e, |H i e| * |H j e| =
      sgDeg A i + ∑ e, |H i e| := by
    simp only [hit,sum_add_distrib,sgDeg]
    rw [Fintype.sum_ite_eq]
  rw [sum_comm] at q
  simp_rw [←mul_sum,h.2.2.1,←sum_mul] at q
  linarith

open Audit.A3636 Finset
open scoped Classical

theorem rdG20 {V : Type} {A : SgM V} (h : sgGraph A) : rdGraph A where
  diag := h.1
  sym := h.2.1
  sign := fun i j hit => (h.2.2 i j).resolve_left hit

theorem adjust20 {S T : Multiset ℝ} {m n : ℕ}
    (h : Multiset.replicate m 2 + S = Multiset.replicate n 2 + T) :
    T+Multiset.replicate (n-m) 2 = S+Multiset.replicate (m-n) 2 := by
  rcases le_total m n with le|le
  · rw [Nat.sub_eq_zero_of_le le,Multiset.replicate_zero,add_zero,add_comm]
    apply add_left_cancel (a:=Multiset.replicate m 2)
    rw [←add_assoc,←Multiset.replicate_add,Nat.add_sub_of_le le]
    exact h.symm
  rw [Nat.sub_eq_zero_of_le le,Multiset.replicate_zero,add_zero,add_comm S]
  apply add_left_cancel (a:=Multiset.replicate n 2)
  rw [←add_assoc,←Multiset.replicate_add,Nat.add_sub_of_le le]
  exact h.symm

theorem countFlip20 {I : Type} [Fintype I] (y : I → ℝ) :
    (sgValues (fun v => 2-y v)).count 2 = (sgValues y).count 0 := by
  unfold sgValues
  rw [Multiset.count_map,Multiset.count_map]
  have eq : (fun i => (2:ℝ) = 2-y i) = (fun i => 0=y i) := by
    funext i; apply propext; constructor <;> intro e <;> linarith
  simp only [eq]

theorem lineData20 {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] {G : SgM V} {H : Matrix V E ℝ}
    (y : V → ℝ) (s : sgSpec (sgL G) = sgValues y) (h : sgInc G H) :
    let m := Fintype.card E
    let n := Fintype.card V
    (m:ℝ)-n = n*(sgAvg G/2-1) ∧
      sgSpec (sgLine H) + Multiset.replicate (n-m) 2 =
        sgValues (fun v => 2-y v) + Multiset.replicate (m-n) 2 ∧
      sgEnergy (sgLine H) = (∑ v, |y v - 2|) + 2*((m:ℝ)-n) := by
  intro m n
  have eq := congrArg (Multiset.map (fun t : ℝ => 2-t)) (sgGram G H h)
  rw [Multiset.map_add,Multiset.map_add,Multiset.map_replicate,Multiset.map_replicate,
    sub_zero,←sgRef _ (sgHt H) 2,←sgLineId G H h,s,sgValues,Multiset.map_map] at eq
  have spec := adjust20 eq
  refine ⟨?_,spec,?_⟩
  · have mass : ∑ i, sgDeg G i = (m:ℝ)*2 := by
      simp_rw [←rowMass19 h]
      rw [sum_comm]
      simp [h.2.2.1,m]
    have ne : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold n sgAvg
    rw [mass]
    field_simp
    <;> ring
  · have abs := congrArg (fun S : Multiset ℝ => (S.map (fun i => |i|)).sum) eq
    simp only [Multiset.map_add,Multiset.map_replicate,Multiset.sum_add,Multiset.sum_replicate,
      Multiset.map_map,Function.comp_def,nsmul_eq_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_sub_comm (2:ℝ)] at abs
    have e : (univ.val.map (fun i => |y i - 2|)).sum = ∑ i, |y i - 2| := rfl
    rw [e] at abs
    unfold sgEnergy n m
    linarith only [abs]

open Audit.A3636 Finset

theorem prodG64 {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
    {P : ∀ i, SgM (X i)} (h : ∀ i, sgGraph (P i)) :
    sgGraph (sgCP P) ∧ ∀ u, sgDeg (sgCP P) u = ∑ i, sgDeg (P i) (u i) := by
  let part (u v : ∀ i, X i) (i : I) :=
    if ∀ j, j ≠ i → u j = v j then P i (u i) (v i) else 0
  have formula (u v : ∀ i, X i) : sgCP P u v = ∑ i, part u v i := rfl
  have diag (u : ∀ i, X i) (i : I) : part u u i = 0 := by
    simp [part,(h i).1]
  -- At most one coordinate can give a nonzero term.
  have val (u v : ∀ i, X i) :
      sgEntry (sgCP P u v) ∧ |sgCP P u v| = ∑ i, |part u v i| := by
    rw [formula]
    by_cases e : u = v
    · subst v; simp [diag,sgEntry]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    have other (j : I) (ne : j ≠ i) : part u v j = 0 := by
      unfold part
      exact ite_eq_right (fun f => hi (f i ne.symm))
    have a : (∑ j, part u v j) = part u v i :=
      sum_eq_single_of_mem i (mem_univ i) (fun j _ => other j)
    have b : (∑ j, |part u v j|) = |part u v i| :=
      sum_eq_single_of_mem i (mem_univ i) (fun j _ ne => by rw [other j ne,abs_zero])
    rw [a,b]
    refine ⟨?_,rfl⟩
    unfold part
    split
    · exact (h i).2.2 _ _
    exact Or.inl rfl
  refine ⟨⟨?_,?_,fun u v => (val u v).1⟩,?_⟩
  · intro u
    simp [formula,diag]
  · intro u v
    rw [formula,formula]
    refine sum_congr rfl fun i _ => ?_
    have same : (∀ j, j ≠ i → u j = v j) ↔ (∀ j, j ≠ i → v j = u j) :=
      ⟨fun f j ne => (f j ne).symm,fun f j ne => (f j ne).symm⟩
    simp only [part,same,(h i).2.1 (u i) (v i)]
  intro u
  rw [sgDeg]
  simp_rw [fun v => (val u v).2]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  -- Enumerate the i-coordinate slice by the replacement value.
  have slice (v : ∀ i, X i) : |part u v i| =
      ∑ t, if Function.update u i t = v then |P i (u i) t| else 0 := by
    by_cases same : ∀ j, j ≠ i → u j = v j
    · have eq (t : X i) : Function.update u i t = v ↔ t = v i := by
        constructor
        · intro l
          simpa using congrFun l i
        rintro rfl
        funext j
        by_cases z : j = i
        · subst j; simp
        rw [Function.update_of_ne z,same j z]
      unfold part
      rw [ite_eq_left same]
      simp [eq]
    have ne (t : X i) : Function.update u i t ≠ v := by
      intro l
      apply same
      intro j z
      have e := congrFun l j
      rwa [Function.update_of_ne z] at e
    simp [part,same,ne]
  simp_rw [slice]
  rw [sum_comm]
  simp [sgDeg]


open Audit.A3636 Finset

-- Count zero eigenvalues with multiplicities by subtracting the
-- nonzero eigenvalue count (the rank) from the number of vertices.
theorem lapData20 {V : Type} [Fintype V] [DecidableEq V] {A : SgM V} {f : V → ℝ}
    (g : rdGraph A) (s : sgSpec (sgL A) = sgValues f) :
    (∀ i, 0 ≤ f i) ∧ (sgSpec (sgL A)).count 0 = rdB A := by
  classical
  have graph : sgGraph A := by
    refine ⟨g.diag,g.sym,fun i j => ?_⟩
    by_cases e : A i j = 0
    · exact Or.inl e
    exact Or.inr (g.sign i j e)
  have ps := prove_claim_44 V A graph
  let d := ps.1.eigenvalues
  have roots : sgSpec (sgL A) = sgValues d := by
    rw [sgSpec,ps.1.roots_charpoly_eq_eigenvalues]
    rfl
  constructor
  · intro i
    have mem : f i ∈ sgValues d := by
      rw [← roots,s]
      exact Multiset.mem_map.mpr ⟨i,mem_univ _,rfl⟩
    obtain ⟨j,_,e⟩ := Multiset.mem_map.mp mem
    rw [← e]
    exact ps.eigenvalues_nonneg j
  obtain ⟨E,ie,l,r,H,hi⟩ := rdFiniteInc g
  let _ := ie
  have mass : (sgL A).rank + rdB A = Fintype.card V := by
    change (rdL A).rank + rdB A = _
    rw [(prove_claim_45 V A g).1 E l r H hi]
    exact hi.rank g
  have rn : (sgL A).rank = Fintype.card {i // d i ≠ 0} :=
    ps.1.rank_eq_card_non_zero_eigs
  have counted : (sgValues d).count 0 = Fintype.card {i // d i = 0} := by
    rw [sgValues,Multiset.count_map,Fintype.card_subtype,← filter_val,← card_def]
    simp only [eq_comm]
  rw [roots,counted]
  have cc := rn.trans (Fintype.card_subtype_compl (fun i => d i = 0))
  rw [cc] at mass
  exact Nat.add_left_cancel ((Nat.sub_add_cancel (Fintype.card_subtype_le
    (fun i => d i = 0))).trans mass.symm)

open Audit.A3636 Finset

theorem walkSequence20 {V : Type} {A : SgM V} {x y : V} {n k : ℕ} {t : ℝ}
    (w : rdWalk A x y n k t) :
    ∃ v : ℕ → V, v 0 = x ∧ v n = y ∧ (∀ i < n, A (v i) (v (i+1)) ≠ 0) ∧
    sgProd A n v = t := by
  induction w with
  | stop x => exact ⟨fun _ => x,rfl,rfl,by simp,by simp [sgProd]⟩
  | @step x y z n k t e w ih =>
    obtain ⟨v,h0,h1,edges,p⟩ := ih
    let u : ℕ → V := fun i => Nat.casesOn i x v
    have tail (i : ℕ) : u (i+1) = v i := rfl
    have base : u 0 = x := rfl
    refine ⟨u,base,h1,?_,?_⟩
    · intro i hi
      cases i with
      | zero => rw [base,tail,h0]; exact e
      | succ j => exact edges j (by omega)
    rw [sgProd,prod_range_succ']
    simp only [tail,base,h0]
    rw [mul_comm]
    exact congrArg (fun z => A x y * z) p

theorem sequenceWalk20 {V : Type} {A : SgM V} (n : ℕ) (v : ℕ → V)
    (edges : ∀ i < n, A (v i) (v (i+1)) ≠ 0) :
    ∃ k, rdWalk A (v 0) (v n) n k (sgProd A n v) := by
  induction n with
  | zero => exact ⟨0,by simpa [sgProd] using rdWalk.stop (A:=A) (v 0)⟩
  | succ n ih =>
    obtain ⟨k,w⟩ := ih (fun i hi => edges i (by omega))
    have a := w.append (rdOne (edges n (by omega)))
    rw [Nat.add_comm 1] at a
    rw [sgProd,prod_range_succ]
    exact ⟨_,a⟩

theorem splitProduct20 {V : Type} (A : SgM V) (i j : ℕ) (v : ℕ → V) :
    sgProd A (i+j) v = sgProd A i v * sgProd A j (fun k => v (i+k)) := by
  simp only [sgProd,prod_range_add,Nat.add_assoc]

-- A repetition splits the closed walk into a closed segment and the
-- remaining closed walk. The length-two case is an immediate reversal.
theorem positiveClosed20 {V : Type} {A : SgM V} (g : sgGraph A) (b : sgBalanced A)
    (n : ℕ) (v : ℕ → V) (closed : v n = v 0) (edges : ∀ i < n, A (v i) (v (i+1)) ≠ 0) :
    sgProd A n v = 1 := by
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases small : n < 3
    · interval_cases n
      · simp [sgProd]
      · have e := edges 0 (by omega)
        rw [show (0:ℕ)+1 = 1 by rfl,closed,g.1] at e
        contradiction
      · have s : rdPM (A (v 0) (v 1)) := (g.2.2 _ _).resolve_left (edges 0 (by omega))
        simp only [sgProd,prod_range_succ,range_zero,prod_empty,one_mul]
        rw [closed,g.2.1 (v 1) (v 0),s.sq]
    by_cases inj : Set.InjOn v (Set.Iio n)
    · exact b n v ⟨by omega,closed,inj,edges⟩
    have rep : ∃ i j, i < j ∧ j < n ∧ v i = v j := by
      by_contra! no
      apply inj
      intro i hi j hj eq
      rcases lt_trichotomy i j with h|h|h
      · exact False.elim (no i j h hj eq)
      · exact h
      exact False.elim (no j i h hi eq.symm)
    obtain ⟨i,j,ij,jn,ve⟩ := rep
    have inside : sgProd A (j-i) (fun k => v (i+k)) = 1 := by
      refine ih _ (by omega) _ ?_ (fun k hk => ?_)
      · simp [Nat.add_sub_of_le ij.le,ve]
      rw [←Nat.add_assoc]
      exact edges _ (by omega)
    let u (k : ℕ) := if k ≤ i then v k else v (j+(k-i))
    have L (k : ℕ) (hk : k ≤ i) : u k = v k := ite_eq_left hk
    have R (k : ℕ) (hk : i ≤ k) : u k = v (j+(k-i)) := by
      rcases hk.eq_or_lt with rfl|lt
      · simp [u,ve]
      exact ite_eq_right lt.not_ge
    have outside : sgProd A (i+(n-j)) u = 1 := by
      apply ih _ (by omega)
      · rw [L 0 (by omega),R _ (by omega),show j+(i+(n-j)-i) = n by omega,closed]
      intro k hk
      by_cases lt : k < i
      · rw [L k lt.le,L _ (by omega)]
        exact edges _ (by omega)
      rw [R k (by omega),R _ (by omega),show j+(k+1-i) = j+(k-i)+1 by omega]
      exact edges _ (by omega)
    have fst : sgProd A i u = sgProd A i v := by
      refine prod_congr rfl fun k hk => ?_
      have := mem_range.mp hk
      rw [L k (by omega),L _ (by omega)]
    have snd : (fun k => u (i+k)) = (fun k => v (j+k)) := by
      funext k
      rw [R _ (by omega),Nat.add_sub_cancel_left]
    rw [splitProduct20,fst,snd] at outside
    have pre : sgProd A j v = sgProd A i v := by
      conv_lhs => rw [← Nat.add_sub_of_le ij.le]
      rw [splitProduct20,inside,mul_one]
    conv_lhs => rw [← Nat.add_sub_of_le jn.le]
    rw [splitProduct20,pre]
    exact outside

theorem reaches20 {V : Type} (A : SgM V) (x : V) :
    {y | Relation.ReflTransGen (fun a b => A a b ≠ 0) x y} = rdComp A x := by
  ext y
  change Relation.ReflTransGen (fun a b => A a b ≠ 0) x y ↔ _
  constructor
  · intro r
    induction r with
    | refl => exact rdRefl A x
    | tail _ e ih =>
      obtain ⟨_,_,_,w⟩ := ih
      exact ⟨_,_,_,w.append (rdOne e)⟩
  rintro ⟨_,_,_,w⟩
  induction w with
  | stop => exact Relation.ReflTransGen.refl
  | step e _ ih => exact Relation.ReflTransGen.head e ih

theorem restrictWalk20 {V : Type} {A : SgM V} {x y z : V} {n k : ℕ} {t : ℝ}
    (w : rdWalk A x y n k t) (hx : x ∈ rdComp A z) (hy : y ∈ rdComp A z) :
    rdWalk (A.submatrix (Subtype.val : rdComp A z → V) Subtype.val)
      ⟨x,hx⟩ ⟨y,hy⟩ n k t := by
  induction w with
  | stop => exact rdWalk.stop _
  | @step x y u m l s e w ih =>
    have hm : y ∈ rdComp A z := by
      obtain ⟨_,_,_,p⟩ := hx
      exact ⟨_,_,_,p.append (rdOne e)⟩
    exact rdWalk.step (x:=⟨x,hx⟩) e (ih hm hy)

theorem localBalanced20 {V : Type} [Fintype V] [DecidableEq V] {A : SgM V}
    (g : sgGraph A) (x : V) :
    sgBalanced (A.submatrix (Subtype.val : rdComp A x → V) Subtype.val) ↔ rdLocal A x := by
  classical
  let B : SgM (rdComp A x) := A.submatrix (Subtype.val : rdComp A x → V) Subtype.val
  have gb : sgGraph B := ⟨fun i => g.1 i,fun i j => g.2.1 i j,fun i j => g.2.2 i j⟩
  have ga : rdGraph A := ⟨g.1,g.2.1,fun i j e => (g.2.2 i j).resolve_left e⟩
  constructor
  · intro b n k t w
    obtain ⟨v,l,r,edges,sign⟩ := walkSequence20 (restrictWalk20 w (rdRefl A x) (rdRefl A x))
    exact sign.symm.trans (positiveClosed20 gb b n v (r.trans l.symm) edges)
  intro loc n v cycle
  obtain ⟨_,endV,_,edges⟩ := cycle
  obtain ⟨_,w⟩ := sequenceWalk20 n v edges
  rw [endV] at w
  have q := w.embed Subtype.val A (fun _ _ _ => rfl)
  obtain ⟨_,_,s,p⟩ := (v 0).property
  have agree := loc _ _ _ ((p.append q).append (p.rev ga))
  rw [mul_comm _ s,←mul_assoc,(p.pm ga).sq,one_mul] at agree
  exact agree

theorem balanceEq20 {V : Type} [Fintype V] [DecidableEq V] {A : SgM V}
    (h : sgGraph A) : sgB A = rdB A := by
  have eq : {s : Set V | sgComp A s ∧ sgBalanced
      (A.submatrix (Subtype.val : s → V) Subtype.val)} = rdSets A (rdLocal A) := by
    ext s
    constructor
    · rintro ⟨⟨x,rfl⟩,b⟩
      rw [reaches20] at b ⊢
      exact ⟨x,(localBalanced20 h x).mp b,rfl⟩
    rintro ⟨x,loc,rfl⟩
    exact ⟨⟨x,(reaches20 A x).symm⟩,(localBalanced20 h x).mpr loc⟩
  exact congrArg (fun s : Set (Set V) => Nat.card (↥s)) eq

open Audit.A3636 Finset

-- Match repeated eigenvalues one fibre at a time, so that the diagonalization
-- has precisely the specified indexing of the spectrum.
theorem specPerm20 {V : Type} [Fintype V] {f g : V → ℝ} (e : sgValues f = sgValues g) :
    ∃ p : V ≃ V, g ∘ p = f := by
  classical
  have count (u : V → ℝ) (x : ℝ) :
      Fintype.card {i // u i = x} = (sgValues u).count x := by
    rw [Fintype.card_subtype,sgValues,Multiset.count_map]
    change _ = (univ.filter fun i => x = u i).card
    congr 1
    ext i
    simp [eq_comm]
  let E (x : ℝ) : {i // f i = x} ≃ {i // g i = x} :=
    Fintype.equivOfCardEq (by rw [count,count,e])
  exact ⟨Equiv.ofFiberEquiv E,funext (Equiv.ofFiberEquiv_map E)⟩

theorem toSpec20 {V : Type} [Fintype V] [DecidableEq V] {A : SgM V}
    {f : V → ℝ} (h : A.IsHermitian) (s : sgSpec A = sgValues f) : rdSpec A f := by
  let d : V → ℝ := RCLike.ofReal ∘ h.eigenvalues
  have vals : sgValues f = sgValues d := s.symm.trans h.roots_charpoly_eq_eigenvalues
  obtain ⟨p,ep⟩ := specPerm20 vals
  let W : SgM V := h.eigenvectorUnitary
  let U := star W
  have uw : U * W = 1 := h.eigenvectorUnitary.property.1
  have wu : W * U = 1 := h.eigenvectorUnitary.property.2
  have eq : A = W * Matrix.diagonal d * U := by
    simpa only [Unitary.conjStarAlgAut_apply] using h.spectral_theorem
  have diag : U * A * W = Matrix.diagonal d := by
    rw [eq,← Matrix.mul_assoc,← Matrix.mul_assoc,uw,one_mul,Matrix.mul_assoc,uw,mul_one]
  refine ⟨U.submatrix p id,W.submatrix id p,?_,?_,?_⟩
  · rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,uw,Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv,wu,Matrix.submatrix_id_id]
  have e : (U * A * W).submatrix p p = Matrix.diagonal f := by
    rw [diag,Matrix.submatrix_diagonal _ _ p.injective,ep]
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_mul U A _ id _ Function.bijective_id,Matrix.submatrix_id_id] at e
  exact e

theorem fromSpec20 {V : Type} [Fintype V] [DecidableEq V] {A : SgM V}
    {f : V → ℝ} (s : rdSpec A f) : sgSpec A = sgValues f := by
  obtain ⟨U,W,_,wu,d⟩ := s
  have e : A.charpoly = (Matrix.diagonal f).charpoly := by
    rw [← d, Matrix.charpoly_mul_comm,← Matrix.mul_assoc,wu,one_mul]
  rw [sgSpec,e,Matrix.charpoly_diagonal,prod_eq_multiset_prod]
  have r := Polynomial.roots_multiset_prod_X_sub_C (sgValues f)
  rw [sgValues,Multiset.map_map] at r
  exact r

theorem cpNe20 {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (P : ∀ i, SgM (X i))
    (g : ∀ i, rdGraph (P i)) : sgCP P = rdNE P (rdCart I) := by
  rw [rdNE_sum g,rdCart_mat]
  ext u v
  rw [sgCP,Matrix.of_apply,Matrix.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [rdTM,rdTensor,Matrix.of_apply,← mul_prod_erase _ _ (mem_univ i)]
  by_cases e : ∀ j, j ≠ i → u j = v j
  · rw [ite_eq_left e,prod_eq_one]
    · simp [rdUnit]
    intro j hj
    have ne := (mem_erase.mp hj).1
    simp [rdUnit,ne]
    rw [e j ne,Matrix.one_apply_eq]
  rw [ite_eq_right e]
  obtain ⟨j,ne,neq⟩ := not_forall.mp e |>.imp fun _ h => not_imp.mp h
  rw [prod_eq_zero (mem_erase.mpr ⟨ne,mem_univ j⟩),mul_zero]
  simp [rdUnit,ne,Matrix.one_apply_ne neq]

theorem resultCart20 {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
    (P : ∀ i, SgM (X i)) (f : ∀ i, X i → ℝ) (h : ∀ i, sgGraph (P i))
    (s : ∀ i, sgSpec (sgL (P i)) = sgValues (f i)) :
    sgCP P = rdNE P (rdCart I) ∧
    sgSpec (sgL (sgCP P)) = sgValues (fun v : ∀ i, X i => ∑ i, f i (v i)) := by
  have g := fun i => rdG20 (h i)
  have eq := cpNe20 P g
  refine ⟨eq,?_⟩
  rw [eq]
  apply fromSpec20
  apply (prMulti16Proof I X P g).2 f
  intro i
  have diag : (sgD (P i)).IsHermitian := by
    ext a b
    by_cases e : a = b <;> simp [sgD,e,Ne.symm]
  exact toSpec20 (diag.sub (sgHerm (h i))) (s i)


-- [REPAIR] IMPLICIT_GUARD L521-L524: positive orders for the factors ensure that all average degrees are defined, with a nonempty list of factors as in the display.
-- [REPAIR] PROOF_COMPLETION L521,L530,L544: a negative m-n means deducting copies of 2, written here as a multiset identity with nonnegative counts on both sides. Counting all zeros avoids a choice of ordering.
theorem prove_claim_20 : Audit.A3636.claim_20 := by
  intro I _ _ _ X _ _ _ P f h s G n y
  obtain ⟨eq,spec⟩ := resultCart20 P f h s
  have sg : sgGraph G := (prodG64 h).1
  have gg := fun i => rdG20 (h i)
  have spectrum : sgSpec (sgL G) = sgValues y := spec
  obtain ⟨nn,num⟩ := lapData20 (rdG20 sg) spectrum
  have av : sgAvg G = ∑ i, sgAvg (P i) := by
    unfold G
    rw [eq]
    exact rdCart_avg gg
  have mass : sgSize G = n * sgAvg G / 2 := by
    have ne : (Fintype.card (∀ i, X i):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold sgSize sgAvg n
    field_simp
  have b : sgB G = ∏ i, sgB (P i) := by
    rw [balanceEq20 sg]
    unfold G
    rw [eq,prove_claim_14 I X P gg]
    exact prod_congr rfl fun i _ => (balanceEq20 (h i)).symm
  refine ⟨Fintype.card_pi, av,mass,b,?_,?_,?_⟩
  · rw [countFlip20,←spectrum,num,balanceEq20 sg]
  · intro v no
    have := nn v
    exact lt_of_le_of_ne (by linarith) no
  · intro E _ _ H inc
    exact lineData20 y spectrum inc

end Sub.S10929
