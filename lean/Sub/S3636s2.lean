import Mathlib
import Audit.A3636
import Audit.A3636s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s2

open Audit.A3636 Audit.A3636s2 Matrix Finset
variable {V E : Type}

private theorem uniq2 (S : SignedGraphData V E) (x y : V) {e f : E}
    (u : rdEnds S.tail S.head e x y) (v : rdEnds S.tail S.head f x y) : e = f := by
  apply S.simple
  unfold rdEnds at u v
  rcases u with ⟨a,b⟩|⟨a,b⟩ <;> rcases v with ⟨c,d⟩|⟨c,d⟩ <;> simp [a,b,c,d]

private theorem sym2 (S : SignedGraphData V E) {x y : V} (h : sgAdj S x y) : sgAdj S y x := by
  obtain ⟨e,u⟩ := h
  exact ⟨e,u.symm⟩

variable [Fintype E]

private theorem vals2 (S : SignedGraphData V E) (i j : V) :
    (∀ e, rdEnds S.tail S.head e i j →
      sgSignedAdjMatrix S i j = S.sign e ∧ sgUnsignedAdjMatrix S i j = 1) ∧
    (¬ sgAdj S i j → sgSignedAdjMatrix S i j = 0 ∧ sgUnsignedAdjMatrix S i j = 0) := by
  classical
  constructor
  · intro e h
    have other (f : E) (hf : f ≠ e) : ¬rdEnds S.tail S.head f i j :=
      fun t => hf (uniq2 _ _ _ t h)
    unfold rdEnds at *
    unfold sgSignedAdjMatrix sgUnsignedAdjMatrix
    constructor <;> rw [sum_eq_single_of_mem e (mem_univ e) (fun f _ hf => if_neg (other f hf)),if_pos h]
  · intro hn
    have other (f : E) : ¬rdEnds S.tail S.head f i j := fun t => hn ⟨f,t⟩
    unfold rdEnds at other
    simp [sgSignedAdjMatrix,sgUnsignedAdjMatrix,other]

private theorem adj2 (S : SignedGraphData V E) (i j : V) :
    sgAdj S i j ↔ sgSignedAdjMatrix S i j ≠ 0 := by
  refine ⟨?_,fun h => Classical.byContradiction fun k => h ((vals2 _ _ _).2 k).1⟩
  rintro ⟨e,he⟩
  rw [((vals2 _ _ _).1 e he).1]
  rcases S.sign_is_unit e with h|h <;> simp [h]

private theorem edge2 (S : SignedGraphData V E) (e : E) :
    sgSignedAdjMatrix S (S.tail e) (S.head e) = S.sign e :=
  ((vals2 _ _ _).1 e (Or.inl ⟨rfl,rfl⟩)).1

private theorem graph2 (S : SignedGraphData V E) : rdGraph (sgSignedAdjMatrix S) := by
  constructor
  · intro i
    apply ((vals2 _ _ _).2 ?_).1
    rintro ⟨e,h|h⟩ <;> exact S.loopless e (h.1.trans h.2.symm)
  · intro i j
    by_cases h : sgAdj S i j
    · obtain ⟨e,u⟩ := h
      exact (((vals2 _ _ _).1 e u).1).trans (((vals2 _ _ _).1 e u.symm).1).symm
    · exact ((vals2 _ _ _).2 h).1.trans ((vals2 _ _ _).2 (mt (sym2 S) h)).1.symm
  · intro i j h
    obtain ⟨e,u⟩ := (adj2 _ _ _).mpr h
    rw [((vals2 _ _ _).1 e u).1]
    exact S.sign_is_unit e

private theorem inc2 (S : SignedGraphData V E) :
    rdInc (sgSignedAdjMatrix S) S.tail S.head (sgIncidence S) := by
  classical
  constructor
  · intro e
    exact (adj2 _ _ _).mp ⟨e,Or.inl ⟨rfl,rfl⟩⟩
  · intro i j h
    obtain ⟨e,u⟩ := (adj2 _ _ _).mpr h
    exact ⟨e,u,fun f v => uniq2 _ _ _ v u⟩
  · intro e
    simp [rdPM,sgIncidence]
  · intro e
    rcases S.sign_is_unit e with h|h <;> simp [rdPM,sgIncidence,(S.loopless e).symm,h]
  · intro e
    simp [sgIncidence,(S.loopless e).symm,edge2]
  · intro i e h k
    simp [sgIncidence,h,k]

private theorem unsigned2 (S : SignedGraphData V E) :
    rdAbs (sgSignedAdjMatrix S) = sgUnsignedAdjMatrix S := by
  ext i j
  change |sgSignedAdjMatrix S i j| = _
  by_cases a : sgAdj S i j
  · obtain ⟨e,u⟩ := a
    obtain ⟨m,n⟩ := (vals2 _ _ _).1 e u
    rcases S.sign_is_unit e with h|h <;> simp [m,n,h]
  · simp [((vals2 _ _ _).2 a).1,((vals2 _ _ _).2 a).2]

private theorem concat14 {A : Matrix V V ℝ} {x y z : V} {n k m l : ℕ} {s t : ℝ}
    (w : rdWalk A x y n k s) (r : rdWalk A y z m l t) :
    ∃ a b, rdWalk A x z a b (s*t) := by
  induction w with
  | stop => rw [one_mul];exact ⟨_,_,r⟩
  | step e _ ih =>
    obtain ⟨_,_,v⟩ := ih r
    rw [mul_assoc]
    exact ⟨_,_,rdWalk.step e v⟩

private theorem reverse14 {A : Matrix V V ℝ} (g : rdGraph A) {x y : V} {n k : ℕ} {s : ℝ}
    (w : rdWalk A x y n k s) : ∃ a b, rdWalk A y x a b s := by
  induction w with
  | stop x => exact ⟨_,_,rdWalk.stop x⟩
  | @step x y z m k t e r ih =>
    obtain ⟨_,_,v⟩ := ih
    have he : A y x ≠ 0 := by rwa [g.sym]
    have q := concat14 v (rdWalk.step he (rdWalk.stop x))
    rwa [mul_one,g.sym y x,mul_comm] at q


private theorem pm4 {A : Matrix V V ℝ} (g : rdGraph A) {x y : V} {n k : ℕ} {t : ℝ}
    (w : rdWalk A x y n k t) : rdPM t := by
  induction w with
  | stop => exact Or.inl rfl
  | @step x y z m b v e _ ih =>
    rcases g.sign _ _ e with h|h <;> rcases ih with u|u <;> simp [rdPM,h,u]


private theorem rc2 (S : SignedGraphData V E) (x y : V) :
    sgReach S x y ↔ y ∈ rdComp (sgSignedAdjMatrix S) x := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨_,_,_,rdWalk.stop _⟩
    | head u _ ih =>
      obtain ⟨_,_,_,w⟩ := ih
      exact ⟨_,_,_,rdWalk.step ((adj2 _ _ _).mp u) w⟩
  · rintro ⟨_,_,_,w⟩
    induction w with
    | stop => exact Relation.ReflTransGen.refl
    | step u _ ih => exact Relation.ReflTransGen.head ((adj2 _ _ _).mpr u) ih

private theorem comp2 (S : SignedGraphData V E) (C : Set V) :
    sgIsComponent S C ↔ ∃ x, rdComp (sgSignedAdjMatrix S) x = C := by
  constructor
  · rintro ⟨⟨x,h⟩,t⟩
    exact ⟨x,Set.ext fun y => (rc2 S x y).symm.trans (t x h y)⟩
  · rintro ⟨x,rfl⟩
    refine ⟨⟨x,_,_,_,rdWalk.stop _⟩,?_⟩
    rintro i ⟨_,_,_,w⟩ j
    rw [rc2]
    obtain ⟨_,_,r⟩ := reverse14 (graph2 S) w
    constructor
    · rintro ⟨_,_,_,u⟩
      obtain ⟨_,_,v⟩ := concat14 w u
      exact ⟨_,_,_,v⟩
    · rintro ⟨_,_,_,u⟩
      obtain ⟨_,_,v⟩ := concat14 r u
      exact ⟨_,_,_,v⟩

private theorem bal2 (S : SignedGraphData V E) (x : V) :
    rdLocal (sgSignedAdjMatrix S) x ↔
    sgIsBalancedComponent S (rdComp (sgSignedAdjMatrix S) x) := by
  classical
  let A := sgSignedAdjMatrix S
  let g := graph2 S
  constructor
  · intro h
    have paths : ∀ i : V, ∃ t, rdPM t ∧ (i ∈ rdComp A x → ∃ n k, rdWalk A x i n k t) := by
      intro i
      by_cases hi : i ∈ rdComp A x
      · obtain ⟨_,_,_,w⟩ := hi
        exact ⟨_,pm4 g w,fun _ => ⟨_,_,w⟩⟩
      · exact ⟨1,Or.inl rfl,fun q => (hi q).elim⟩
    choose τ ht hτ using paths
    refine ⟨τ,ht,?_⟩
    intro e hi
    have edge := (inc2 S).edge e
    obtain ⟨_,_,wi⟩ := hτ _ hi
    obtain ⟨_,_,v⟩ := concat14 wi (rdWalk.step edge (rdWalk.stop _))
    obtain ⟨_,_,wj⟩ := hτ (S.head e) ⟨_,_,_,v⟩
    obtain ⟨_,_,r⟩ := reverse14 g wj
    obtain ⟨_,_,p⟩ := concat14 wi (rdWalk.step edge r)
    have hv := h _ _ _ p
    change τ (S.tail e) * (sgSignedAdjMatrix S (S.tail e) (S.head e) * τ (S.head e)) = 1 at hv
    rw [edge2] at hv
    rcases ht (S.tail e) with u|u <;> rcases ht (S.head e) with z|z <;>
      rw [u,z] at hv ⊢ <;> linarith
  · rintro ⟨τ,ht,h⟩
    have he (i j : V) (hi : i ∈ rdComp A x) (hj : j ∈ rdComp A x)
        (ha : A i j ≠ 0) : A i j = τ i * τ j := by
      obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (adj2 S i j).mpr ha
      · exact (edge2 _ _).trans (h _ hi).symm
      · rw [show A _ _ = _ from g.sym (S.head e) (S.tail e),mul_comm]
        exact (edge2 _ _).trans (h _ hj).symm
    have path {i j : V} {m k : ℕ} {t : ℝ} (r : rdWalk A i j m k t)
        (hi : i ∈ rdComp A x) : t = τ i * τ j := by
      induction r with
      | stop a => rcases ht a with u|u <;> simp [u]
      | @step a b d m k t e _ ih =>
        have hb : b ∈ rdComp A x := by
          obtain ⟨_,_,_,w⟩ := hi
          obtain ⟨_,_,p⟩ := concat14 w (rdWalk.step e (rdWalk.stop b))
          exact ⟨_,_,_,p⟩
        rw [ih hb,he _ _ hi hb e]
        rcases ht b with l|l <;> rw [l] <;> ring
    intro n k t w
    rw [path w ⟨_,_,_,rdWalk.stop _⟩]
    rcases ht x with u|u <;> simp [u]

private theorem append46 {A : Matrix V V ℝ} {x y z : V} {n k m l : ℕ} {s t : ℝ}
    (w : rdWalk A x y n k s) (r : rdWalk A y z m l t) :
    ∃ a b, rdWalk A x z (n+m) a b := by
  induction w with
  | stop => rw [zero_add];exact ⟨_,_,r⟩
  | step e _ ih =>
    obtain ⟨_,_,v⟩ := ih r
    rw [Nat.succ_add]
    exact ⟨_,_,rdWalk.step e v⟩

private theorem reverse46 {A : Matrix V V ℝ} (g : rdGraph A) {x y : V} {n k : ℕ} {s : ℝ}
    (w : rdWalk A x y n k s) : ∃ a b, rdWalk A y x n a b := by
  induction w with
  | stop x => exact ⟨_,_,rdWalk.stop x⟩
  | @step x y z m k t e r ih =>
    obtain ⟨_,_,v⟩ := ih
    have he : A y x ≠ 0 := by rwa [g.sym]
    exact append46 v (rdWalk.step he (rdWalk.stop x))


private theorem bip2 (S : SignedGraphData V E) (x : V) :
    rdBiLocal (sgSignedAdjMatrix S) x ↔
    sgIsBipartiteComponent S (rdComp (sgSignedAdjMatrix S) x) := by
  classical
  let A := sgSignedAdjMatrix S
  let g := graph2 S
  constructor
  · intro h
    let c (i : V) := decide (∃ n k t, rdWalk A x i n k t ∧ Even n)
    have parity {i : V} {m k : ℕ} {t : ℝ} (r : rdWalk A x i m k t) : c i ↔ Even m := by
      simp only [c,decide_eq_true_eq]
      constructor
      · rintro ⟨n,l,s,w,ev⟩
        obtain ⟨_,_,u⟩ := reverse46 g w
        obtain ⟨_,_,v⟩ := append46 r u
        have he := h _ _ _ v
        rw [Nat.even_iff] at he ev ⊢
        omega
      · exact fun he => ⟨_,_,_,r,he⟩
    refine ⟨c,?_⟩
    intro e hi hc
    obtain ⟨n,k,t,w⟩ := hi
    obtain ⟨_,_,r⟩ := append46 w (rdWalk.step ((inc2 S).edge e) (rdWalk.stop _))
    have con := parity w
    rw [hc,parity r,Nat.even_iff,Nat.even_iff] at con
    omega
  · rintro ⟨c,h⟩
    have he (i j : V) (hi : i ∈ rdComp A x) (hj : j ∈ rdComp A x)
        (ha : A i j ≠ 0) : c i ≠ c j := by
      obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (adj2 S i j).mpr ha
      · exact h e hi
      · exact (h e hj).symm
    have path {i j : V} {m k : ℕ} {t : ℝ} (r : rdWalk A i j m k t) :
        i ∈ rdComp A x → (c i = c j ↔ Even m) := by
      induction r with
      | stop => simp
      | @step a b d m k t e _ ih =>
        intro ha
        have hb : b ∈ rdComp A x := by
          obtain ⟨_,_,_,w⟩ := ha
          obtain ⟨_,_,p⟩ := concat14 w (rdWalk.step e (rdWalk.stop b))
          exact ⟨_,_,_,p⟩
        have hd := he a b ha hb e
        have sw : c a = c d ↔ c b ≠ c d := by
          revert hd
          generalize c a = p, c b = q, c d = u
          cases p <;> cases q <;> cases u <;> decide
        rw [sw,ne_eq,ih hb,Nat.even_iff,Nat.even_iff]
        omega
    exact fun _ _ _ w => (path w ⟨_,_,_,rdWalk.stop _⟩).mp rfl

private theorem comps2 (S : SignedGraphData V E) :
    rdB (sgSignedAdjMatrix S) = sgBalancedComponentCount S ∧
    rdC (sgSignedAdjMatrix S) = sgComponentCount S ∧
    rdCB (sgSignedAdjMatrix S) = sgBipartiteComponentCount S := by
  have key (p : V → Prop) (q : Set V → Prop)
      (t : ∀ x, p x ↔ q (rdComp (sgSignedAdjMatrix S) x)) :
      Nat.card (rdSets (sgSignedAdjMatrix S) p) =
      Nat.card {C // sgIsComponent S C ∧ q C} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro C
    change (∃ x, p x ∧ rdComp (sgSignedAdjMatrix S) x = C) ↔ _
    rw [comp2]
    constructor
    · rintro ⟨x,h,rfl⟩
      exact ⟨⟨x,rfl⟩,(t x).mp h⟩
    · rintro ⟨⟨x,rfl⟩,h⟩
      exact ⟨x,(t x).mpr h,rfl⟩
  refine ⟨key _ _ (bal2 S),?_,key _ _ (bip2 S)⟩
  exact (key (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)).trans
    (Nat.card_congr (Equiv.subtypeEquivRight (fun _ => by simp)))

variable [Fintype V]

private theorem degree2 (S : SignedGraphData V E) (i : V) :
    rdDeg (sgSignedAdjMatrix S) i = sgDegree S i := by
  classical
  let f (e : E) (j : V) := if (S.tail e = i ∧ S.head e = j) ∨
    (S.tail e = j ∧ S.head e = i) then (1 : ℝ) else 0
  have row (e : E) : ∑ j, f e j =
      if S.tail e = i ∨ S.head e = i then (1 : ℝ) else 0 := by
    by_cases hi : S.tail e = i
    · have hn : S.head e ≠ i := fun t => S.loopless e (hi.trans t.symm)
      simp [f,hi,hn]
    by_cases hj : S.head e = i
    · simp [f,hi,hj]
    · simp [f,hi,hj]
  have a (j : V) : |sgSignedAdjMatrix S i j| = ∑ e, f e j :=
    congrArg (fun M : Matrix V V ℝ => M i j) (unsigned2 S)
  rw [rdDeg]
  simp only [a]
  rw [Finset.sum_comm]
  simp [row,sgDegree,← Finset.sum_filter]

private theorem rank2 {W : Type} [Fintype W] (B : Matrix V W ℝ) :
    sgMatrixRank B = B.rank := (rank_eq_finrank_span_cols B).symm

private def first2 [DecidableEq V] (A : Matrix V V ℝ) (H : Matrix V E ℝ) : Prop :=
   H.rank = Fintype.card V - rdB A ∧
   (rdL A).rank = Fintype.card V - rdB A ∧
   (rdL (rdAbs A)).rank = Fintype.card V - rdC A ∧
   (rdL (-rdAbs A)).rank = Fintype.card V - rdCB A

private def second2 (S : SignedGraphData V E) : Prop :=
  sgMatrixRank (sgIncidence S) = Fintype.card V - sgBalancedComponentCount S ∧
  sgMatrixRank (sgSignedLaplacian S) = Fintype.card V - sgBalancedComponentCount S ∧
  sgMatrixRank (sgUnsignedLaplacian S) = Fintype.card V - sgComponentCount S ∧
  sgMatrixRank (sgSignlessLaplacian S) = Fintype.card V - sgBipartiteComponentCount S

private theorem bridge2 [dv : DecidableEq V] (S : SignedGraphData V E) :
    first2 (sgSignedAdjMatrix S) (sgIncidence S) ↔ second2 S := by
  obtain ⟨a,b,c⟩ := comps2 S
  have deg : rdDeg (sgSignedAdjMatrix S) = sgDegree S := funext (degree2 S)
  have dm (A : Matrix V V ℝ) : rdD (rdAbs A) = rdD A ∧ rdD (-rdAbs A) = rdD A := by
    have ha : rdDeg (rdAbs A) = rdDeg A := by ext;simp [rdDeg,rdAbs]
    have hn : rdDeg (-rdAbs A) = rdDeg A := by ext;simp [rdDeg,rdAbs]
    simp only [rdD,ha,hn,and_self]
  simp only [first2,second2,rank2,a,b,c,rdL,(dm _).1,(dm _).2]
  simp only [rdD,deg,sub_neg_eq_add,unsigned2,sgSignedLaplacian,sgUnsignedLaplacian,sgSignlessLaplacian]
  rw [show dv = Classical.decEq V from Subsingleton.elim _ _]

private theorem from2 [DecidableEq V] (A : Matrix V V ℝ) (l r : E → V) (H : Matrix V E ℝ)
    (g : rdGraph A) (h : rdInc A l r H) :
    ∃ S : SignedGraphData V E, sgSignedAdjMatrix S = A ∧ (sgIncidence S).rank = H.rank := by
  classical
  have ne (e : E) : l e ≠ r e := fun t => h.edge e (by rw [t,g.diag])
  have uniq (e f : E) (u : rdEnds l r e (l f) (r f)) : e = f :=
    (h.cov _ _ (h.edge f)).unique u (Or.inl ⟨rfl,rfl⟩)
  let S : SignedGraphData V E := ⟨l,r,ne,uniq,fun e => A (l e) (r e),
    fun e => g.sign _ _ (h.edge e)⟩
  refine ⟨S,?_,?_⟩
  · ext i j
    by_cases a : A i j ≠ 0
    · obtain ⟨e,u,_⟩ := h.cov i j a
      rw [((vals2 S i j).1 e u).1]
      change A (l e) (r e) = _
      rcases u with ⟨t,v⟩|⟨t,v⟩
      · rw [t,v]
      · rw [t,v,g.sym]
    · have no : ¬ sgAdj S i j := by
        rintro ⟨e,u⟩
        change rdEnds l r e i j at u
        have b := h.edge e
        rcases u with ⟨t,v⟩|⟨t,v⟩
        · rw [t,v] at b
          exact a b
        · rw [t,v,g.sym] at b
          exact a b
      exact ((vals2 _ _ _).2 no).1.trans (not_not.mp a).symm
  · let D : Matrix E E ℝ := diagonal fun e => H (l e) e
    have he : H * D = sgIncidence S := by
      ext i e
      rw [show D = diagonal _ from rfl,mul_diagonal]
      by_cases t : i = l e
      · subst i
        rcases h.lh e with u|u <;> simp [sgIncidence,S,u]
      by_cases v : i = r e
      · subst i
        rw [mul_comm,h.prod]
        simp [sgIncidence,S,t]
      · simp [sgIncidence,S,t,v,h.away _ _ t v]
    have unit : IsUnit D.det := by
      rw [isUnit_iff_ne_zero]
      simp only [D,det_diagonal,prod_ne_zero_iff]
      intro e _
      rcases h.lh e with u|u <;> simp [u]
    rw [← he]
    exact rank_mul_eq_left_of_isUnit_det _ _ unit

theorem solution : Audit.A3636.claim_2 ↔ Audit.A3636s2.claim_1 := by
  classical
  constructor
  · intro h V E _ _ S
    exact (bridge2 S).mp (h V E _ _ _ _ (graph2 S) (inc2 S))
  · intro h V E _ _ _ A l r H g w
    obtain ⟨S,ha,hr⟩ := from2 A l r H g w
    have t := (bridge2 S).mpr (h S)
    rw [first2,ha,hr] at t
    exact t

end Sub.S3636s2
