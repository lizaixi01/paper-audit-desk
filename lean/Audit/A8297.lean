import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8297

open Finset SimpleGraph
open scoped Classical

abbrev Vtx (n : ℕ) := Fin n
abbrev Graph (n : ℕ) := SimpleGraph (Vtx n)
abbrev Edge (n : ℕ) := Sym2 (Vtx n)
variable {n m k : ℕ}

noncomputable def degreeN (G : Graph n) (i : Vtx n) : ℕ :=
  (univ.filter (G.Adj i)).card
noncomputable def leaves (G : Graph n) := (univ.filter fun i => degreeN G i=1).card
noncomputable def comps (G : Graph n) : Finset G.ConnectedComponent :=
  Set.toFinset Set.univ
noncomputable def sizes (G : Graph n) : Multiset ℕ :=
  (comps G).val.map fun C => Nat.card C.supp
noncomputable def sub (A : Finset (Edge n)) : Graph n := fromEdgeSet (↑A : Set (Edge n))
noncomputable def πS (A : Finset (Edge n)) := sizes (sub A)
noncomputable def cuts (G : Graph n) (A : Finset (Edge n)) := πS (G.edgeFinset \ A)
-- The largest branch at i. A cut deeper in a branch detaches
-- only a subset of what its first edge detaches. The whole branch
-- together with i has one edge per detached vertex.
noncomputable def far (G : Graph n) (e : Edge n) (i : Vtx n) :=
  univ.filter fun j => ¬(G.deleteEdges {e}).Reachable i j
noncomputable def weight (G : Graph n) (i : Vtx n) : ℕ :=
  G.edgeFinset.sup fun e => (far G e i).card
def centroids (G : Graph n) := {x | ∀ y, weight G x ≤ weight G y}
def centered (G : Graph n) := ∃! x, x ∈ centroids G

def claim_1 : Prop :=
  ∀ n (G : Graph n),
    (G.IsTree → (∀ x y, ∃! p : G.Walk x y, p.IsPath) ∧
      G.edgeFinset.card+1=n ∧ (2 ≤ n → 2 ≤ leaves G)) ∧
    (G.IsAcyclic → G.edgeFinset.card + Nat.card G.ConnectedComponent = n ∧
      2 * ((comps G).filter fun c => 2 ≤ Nat.card c.supp).card ≤ leaves G)
def claim_2 : Prop :=
  ∀ n (G : Graph n), G.IsTree →
    centered G ∨ ∃ x y, G.Adj x y ∧ centroids G = {x,y}

-- All finite specializations in an integer alphabet. The palette
-- is arbitrary, and integer polynomial evaluations determine all coefficients.
def valid (G : Graph n) (c : Vtx n → Fin k) :=
  ∀ i j, G.Adj i j → c i ≠ c j
noncomputable def contribution (G : Graph n) (c : Vtx n → Fin k) (w : Fin k → ℤ) :=
  if valid G c then ∏ i, w (c i) else 0
noncomputable def X (G : Graph n) (w : Fin k → ℤ) :=
  ∑ c : Vtx n → Fin k, contribution G c w
noncomputable def power (A : Finset (Edge n)) (w : Fin k → ℤ) :=
  ∏ C ∈ comps (sub A), ∑ a, (w a)^(Nat.card C.supp)

def claim_3 : Prop :=
  ∀ n (G : Graph n) k (w : Fin k → ℤ),
    X G w = ∑ A ∈ G.edgeFinset.powerset, (-1:ℤ)^A.card * power A w

-- The coefficient of the monomial of a colour pattern, multiplied
-- by the product of the factorials of its colour-class sizes.
noncomputable def indexed (G : Graph n) (p : Vtx n → Vtx n) :=
  ∑ σ : Equiv.Perm (Vtx n), if valid G (p ∘ σ.symm) then (1:ℤ) else 0
def sameX (G H : Graph n) := ∀ p, indexed G p=indexed H p
noncomputable def squareSum (G : Graph n) : ℕ := ∑ i, degreeN G i ^ 2
noncomputable def line (G : Graph n) (i j : Vtx n) : ℤ := if G.Adj i j then 1 else 0
noncomputable def tri (G : Graph n) : ℤ :=
  (∑ i, ∑ j, ∑ l, line G i j * line G i l * line G j l) / 6
def claim_4 : Prop :=
  ∀ n (G H : Graph n), sameX G H → squareSum G = squareSum H
def claim_5 : Prop :=
  ∀ n (G H : Graph n), sameX G H → tri G=tri H

noncomputable def addLink (G : Graph n) (x y : Vtx n) := G ⊔ edge x y
noncomputable def del (G : Graph n) (x y : Vtx n) := G.deleteEdges {s(x,y)}
def triangle (G : Graph n) (x y z : Vtx n) := G.Adj x y ∧ G.Adj x z ∧ G.Adj y z

def claim_6 : Prop :=
  ∀ n (G : Graph n) x y z, triangle G x y z → ∀ k (w : Fin k → ℤ),
    X G w=X (del G x y) w+X (del G x z) w-X (del (del G x y) x z) w
def claim_7 : Prop :=
  ∀ n (G : Graph n) x y z, y≠z → G.Adj x y → G.Adj x z → ¬G.Adj y z →
    ∀ k (w : Fin k → ℤ),
      X G w=X (addLink (del G x y) y z) w + X (del G x z) w -
        X (addLink (del (del G x y) x z) y z) w
def claim_8 : Prop :=
  ∀ n (G : Graph n) x y z, triangle G x y z → ∀ k (w : Fin k → ℤ),
    X G w=2*X (del G y z) w+X (del (del G x y) x z) w-
      X (del (del G x z) y z) w-X (del (del G x y) y z) w

def unicyclic (G : Graph n) (p : ℕ) :=
  G.Connected ∧ G.edgeFinset.card=n ∧ G.girth=p ∧ 0 < p
noncomputable def innerTwo (G : Graph n) :=
  (univ.filter fun i => degreeN G i=2 ∧ ∃ w : G.Walk i i, w.IsCycle).card
def claim_9 : Prop :=
  ∀ n (G H : Graph n) p, unicyclic G p → unicyclic H p → sameX G H →
    (p-1)*leaves G + innerTwo G=(p-1)*leaves H + innerTwo H
def claim_10 : Prop :=
  ∀ n (G : Graph n) u v w z, G.Adj u z → G.Adj w z → G.Adj v w →
    ¬G.Adj u w → ¬G.Adj v z → ¬G.Adj u v → u≠w → v≠z → u≠v →
    (∃ f : del G w z ≃g del G w z, s(f u,f w)=s(v,z) ∧ s(f v,f z)=s(u,w)) →
    ∀ k (t : Fin k → ℤ), X (addLink G u w) t = X (addLink G v z) t

def attracts (T : Graph n) (a b : Edge n) :=
  ∃ x ∈ centroids T, ∃ y, ∃ p : T.Walk x y, p.IsPath ∧ a ∈ p.edges ∧ b ∈ p.edges
def bisects (T : Graph n) (a : Edge n) :=
  a ∈ T.edgeSet ∧ cuts T {a} = ({n/2,n/2} : Multiset ℕ)
def splitSize (T : Graph n) (a : Edge n) (i : ℕ) :=
  0 < i ∧ 2*i ≤ n ∧ cuts T {a} = ({n-i,i} : Multiset ℕ)

def claim_11 : Prop :=
  ∀ n (T : Graph n), T.IsTree → Even n →
    (∀ a b, bisects T a → bisects T b → a=b) ∧
    ∀ i j, bisects T s(i,j) → i ∈ centroids T ∧ j ∈ centroids T
def claim_12 : Prop :=
  ∀ n (T : Graph n), T.IsTree → ∀ a ∈ T.edgeSet, ∀ b ∈ T.edgeSet, a≠b →
    ∀ i k, splitSize T a i → splitSize T b k → k ≤ i →
      (k=i → cuts T {a,b} = ({n-2*i,i,i} : Multiset ℕ)) ∧
      (k < i → cuts T {a,b} = ({n-i-k,i,k} : Multiset ℕ) ∨
        cuts T {a,b} = ({n-i,i-k,k} : Multiset ℕ))
def claim_13 : Prop :=
  ∀ n (T : Graph n), T.IsTree → ∀ a ∈ T.edgeSet, ∀ b ∈ T.edgeSet, a≠b →
    ∀ i k, splitSize T a i → splitSize T b k → k ≤ i →
      (cuts T {a,b} = ({n-i,i-k,k} : Multiset ℕ) ↔ attracts T a b)
def claim_14 : Prop :=
  ∀ n (T : Graph n), T.IsTree → ∀ a ∈ T.edgeSet, ∀ b ∈ T.edgeSet, a≠b →
    cuts T {a}=cuts T {b} → ¬attracts T a b

-- Compare the labelled cut data under ONE fixed matching of edges.
def samePairs (T H : Graph n) (e : ↥T.edgeSet ≃ ↥H.edgeSet) :=
  ∀ a b, a≠b → cuts T {a.val,b.val} = cuts H {(e a).val,(e b).val}
def claim_15 : Prop :=
  ∀ n (T H : Graph n), T.IsTree → H.IsTree → centered T → centered H →
    ∀ e : ↥T.edgeSet ≃ ↥H.edgeSet, (∀ a, cuts T {a.val} = cuts H {(e a).val}) →
    samePairs T H e → Nonempty (T ≃g H)
def claim_16 : Prop :=
  ∀ n (T H : Graph n), T.IsTree → H.IsTree → centered T → centered H →
    ∀ e : ↥T.edgeSet ≃ ↥H.edgeSet, samePairs T H e → Nonempty (T ≃g H)

-- Here X is expressed by its coordinates in the p-basis of Theorem 1.5.
noncomputable def fiber (G : Graph n) (p : Multiset ℕ) :=
  G.edgeFinset.powerset.filter fun s => πS s=p
noncomputable def powerCoeff (G : Graph n) (p : Multiset ℕ) : ℤ :=
  ∑ s ∈ fiber G p, (-1:ℤ)^s.card
noncomputable def cutCount (G : Graph n) (p : Multiset ℕ) :=
  (G.edgeFinset.powerset.filter fun s => cuts G s=p).card

def claim_17 : Prop :=
  ∀ n (F H : Graph n), F.IsAcyclic → H.IsAcyclic →
    (powerCoeff F = powerCoeff H ↔ ∀ p, (fiber F p).card=(fiber H p).card)
def claim_18 : Prop :=
  ∀ n (F H : Graph n), F.IsAcyclic → H.IsAcyclic →
    (powerCoeff F = powerCoeff H ↔ ∀ p, cutCount F p=cutCount H p)

variable {G H : Graph n} {A : Finset (Edge n)} {u v w z : Vtx n}
def monoEdge (c : Vtx n → Fin k) (e : Edge n) :=
  ∀ i j, e=s(i,j) → c i=c j
def constantOn (c : Vtx n → Fin k) (A : Finset (Edge n)) := ∀ e ∈ A, monoEdge c e

theorem monoPair (c : Vtx n → Fin k) : monoEdge c s(u,v) ↔ c u=c v := by
  refine ⟨fun h => h u v rfl,?_⟩
  intro h i j e
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  exact h.symm

theorem neverMono (c : Vtx n → Fin k) : valid G c ↔ ∀ e ∈ G.edgeFinset, ¬monoEdge c e := by
  constructor
  · intro h e
    induction e using Sym2.inductionOn with
    | _ i j =>
      intro t u
      exact h i j (G.mem_edgeSet.mp (mem_edgeFinset.mp t)) (u _ _ rfl)
  intro h i j e t
  exact h _ (mem_edgeFinset.mpr (G.mem_edgeSet.mpr e)) ((monoPair _).mpr t)

theorem colorProduct (G : Graph n) (c : Vtx n → Fin k) :
    (if valid G c then (1:ℤ) else 0) =
      ∑ A ∈ G.edgeFinset.powerset, if constantOn c A then (-1:ℤ)^A.card else 0 := by
  let f := fun e => if monoEdge c e then (-1:ℤ) else 0
  have expand := prod_add f (fun _ => 1) G.edgeFinset
  have coeff (A : Finset (Edge n)) :
      ∏ e ∈ A, f e = if constantOn c A then (-1:ℤ)^A.card else 0 := by
    split_ifs with h
    · rw [prod_congr rfl (fun e he => show f e= -1 from ite_eq_left (h e he)),prod_const]
    unfold constantOn at h
    push Not at h
    obtain ⟨e,u,t⟩ := h
    exact prod_eq_zero u (ite_eq_right t)
  simp only [coeff,prod_const_one,mul_one] at expand
  rw [←expand]
  split_ifs with good
  · symm
    exact prod_eq_one (fun i hi => by simp [f,(neverMono _).mp good i hi])
  rw [neverMono] at good
  push Not at good
  obtain ⟨i,hi,m⟩ := good
  exact (prod_eq_zero hi (by simp [f,m])).symm

theorem byComponent (A : Finset (Edge n)) (c : Vtx n → Fin k) :
    constantOn c A ↔ ∃ t : (sub A).ConnectedComponent → Fin k,
      ∀ i, c i=t ((sub A).connectedComponentMk i) := by
  constructor
  · intro h
    have along (i j) (w : (sub A).Walk i j) : c i=c j := by
      induction w with
      | nil => rfl
      | cons a _ ih =>
        have m := (fromEdgeSet_adj _).mp a
        exact ((monoPair c).mp (h _ m.1)).trans ih
    exact ⟨ConnectedComponent.lift c (fun i j w _ => along i j w),fun _ => rfl⟩
  rintro ⟨t,l⟩ e
  induction e using Sym2.inductionOn with
  | _ i j =>
    intro he
    apply (monoPair c).mpr
    by_cases eq : i=j
    · rw [eq]
    have e : (sub A).Adj i j := (fromEdgeSet_adj _).mpr ⟨he,eq⟩
    rw [l,l j,ConnectedComponent.sound e.reachable]

theorem sumConstant (A : Finset (Edge n)) (w : Fin k → ℤ) :
    power A w=∑ c : Vtx n → Fin k, if constantOn c A then ∏ i, w (c i) else 0 := by
  let G := sub A
  let C := G.ConnectedComponent
  let : Fintype C := Fintype.ofFinite C
  let q := G.connectedComponentMk
  have all : comps (sub A) = (univ : Finset C) := by ext;simp [comps]
  unfold power
  rw [all,Fintype.prod_sum (κ:=fun _ => Fin k),←sum_filter]
  apply sum_bij (fun t _ => t ∘ q)
  · intro t _
    exact mem_filter.mpr ⟨mem_univ _,(byComponent _ _).mpr ⟨t,fun _ => rfl⟩⟩
  · intro a _ b _ e
    funext c
    exact ConnectedComponent.ind (G:=G) (fun i => congrFun e i) c
  · intro c hc
    obtain ⟨t,eq⟩ := (byComponent _ _).mp (mem_filter.mp hc).2
    exact ⟨t,mem_univ _,(funext eq).symm⟩
  intro t _
  rw [←Fintype.prod_fiberwise q (fun i => w ((t ∘ q) i))]
  refine prod_congr rfl fun u _ => ?_
  have e (i : {i // q i=u}) : w ((t ∘ q) i.val) = w (t u) := by rw [Function.comp_apply,i.2]
  rw [prod_congr rfl (fun i _ => e i),prod_const,card_univ]
  congr 1
  rw [← Nat.card_eq_fintype_card]
  rfl

theorem prove_claim_3 : claim_3 := by
  intro n G k w
  simp only [sumConstant,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  have e := congrArg (fun z : ℤ => z * ∏ i, w (c i)) (colorProduct G c)
  simp only [sum_mul,ite_mul,one_mul,zero_mul] at e
  simpa only [contribution,mul_ite,mul_zero] using e

theorem validPlus (cu : Vtx n → Fin k) (ne : u≠v) :
    valid (addLink G u v) cu ↔ valid G cu ∧ cu u ≠ cu v := by
  simp only [valid,addLink,sup_adj,edge_adj]
  constructor
  · intro h
    exact ⟨fun _ _ e => h _ _ (Or.inl e),h u v (Or.inr ⟨Or.inl ⟨rfl,rfl⟩,ne⟩)⟩
  rintro ⟨t,p⟩ i j (e|⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,_⟩)
  · exact t _ _ e
  · exact p
  exact p.symm

theorem validErase (cu : Vtx n → Fin k) (e : G.Adj u v) :
    valid G cu ↔ valid (del G u v) cu ∧ cu u ≠ cu v := by
  constructor
  · intro h
    exact ⟨fun _ _ g => h _ _ (deleteEdges_adj.mp g).1,h u v e⟩
  rintro ⟨h,l⟩ a b m
  by_cases eq : s(a,b)=s(u,v)
  · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact l
    exact l.symm
  exact h _ _ (deleteEdges_adj.mpr ⟨m,eq⟩)

theorem eraseFacts (c : Vtx n → Fin k) (x : G.Adj u v) (y : G.Adj u w) (d : v≠w) :
    let R := del (del G u v) u w
    (valid G c ↔ valid R c ∧ c u ≠ c w ∧ c u ≠ c v) ∧
    (valid (del G u v) c ↔ valid R c ∧ c u ≠ c w) ∧
    (valid (del G u w) c ↔ valid R c ∧ c u ≠ c v) := by
  have a : (del G u v).Adj u w := deleteEdges_adj.mpr ⟨y,by simp [d.symm,x.ne]⟩
  have b : (del G u w).Adj u v := deleteEdges_adj.mpr ⟨x,by simp [d,y.ne]⟩
  have e : del (del G u w) u v = del (del G u v) u w := by
    ext i j;simp [del,and_assoc,and_left_comm,and_comm]
  refine ⟨?_,validErase c a,?_⟩
  · rw [validErase c x,validErase c a,and_assoc]
  rw [validErase c b,e]

theorem keepThird (h : triangle G u v w) :
    (del (del G u v) u w).Adj v w := by
  have a := h.1.ne
  have b := h.2.1.ne
  simp [del,h.2.2,a.symm,b.symm]

theorem prove_claim_6 : claim_6 := by
  intro n G u v w h k t
  unfold X
  rw [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  obtain ⟨a,b,d⟩ := eraseFacts c h.1 h.2.1 h.2.2.ne
  have l (q : valid (del (del G u v) u w) c) := q v w (keepThird h)
  simp only [contribution,a,b,d]
  split_ifs <;> first | ring1 | grind

theorem prove_claim_7 : claim_7 := by
  intro n G u v w d x y _ k t
  unfold X
  rw [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  obtain ⟨a,b,e⟩ := eraseFacts c x y d
  simp only [contribution,a,validPlus c d,b,e]
  split_ifs <;> first | ring1 | grind

theorem prove_claim_8 : claim_8 := by
  intro n G u v w h k t
  have a := prove_claim_6 n G u v w h k t
  have b := prove_claim_6 n G v u w ⟨h.1.symm,h.2.2,h.2.1⟩ k t
  have c := prove_claim_6 n G w u v ⟨h.2.1.symm,h.2.2.symm,h.1⟩ k t
  have sym (G : Graph n) (i j) : del G i j=del G j i := by
    unfold del
    rw [Sym2.eq_swap]
  rw [sym G v u] at b
  rw [sym G w u,sym G w v,sym _ w v] at c
  linarith

-- Adding a missing edge in a wedge can be computed by
-- first deleting the other edge at the shared vertex.
theorem addAt (a : G.Adj u z) (b : G.Adj w z) (ne : u≠w) (t : Fin k → ℤ) :
    X (addLink G u w) t=X G t+X (addLink (del G w z) u w) t-X (del G w z) t := by
  have keep : (del G w z).Adj u z := deleteEdges_adj.mpr ⟨a,by simp [ne,a.ne]⟩
  unfold X
  rw [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  have h (p : valid (del G w z) c) := p u z keep
  simp only [contribution,validPlus c ne,validErase c b]
  split_ifs <;> first | ring1 | grind

theorem addAuto (f : G ≃g G) (ne : u≠w) (ne' : v≠z)
    (e : s(f u,f w)=s(v,z)) (t : Fin k → ℤ) :
    X (addLink G u w) t=X (addLink G v z) t := by
  let move : (Vtx n → Fin k) ≃ (Vtx n → Fin k) :=
    ⟨fun c => c ∘ f.symm,fun c => c ∘ f,
      fun c => funext fun i => congrArg c (f.symm_apply_apply i),
      fun c => funext fun i => congrArg c (f.apply_symm_apply i)⟩
  unfold X
  apply Fintype.sum_equiv move
  intro c
  have good : valid G c ↔ valid G (move c) := by
    constructor
    · intro h i j adj
      exact h _ _ (f.symm.map_rel_iff.mpr adj)
    intro h i j adj
    have l := h _ _ (f.map_rel_iff.mpr adj)
    simpa [move] using l
  have point (i) : move c (f i)=c i := congrArg c (f.symm_apply_apply _)
  have unequal : (c u ≠ c w) ↔ (move c v ≠ move c z) := by
    rcases Sym2.eq_iff.mp e with ⟨a,b⟩ | ⟨a,b⟩
    · rw [←a,←b,point,point]
    rw [←a,←b,point,point,ne_comm]
  have h : (∏ i, t (c i))=∏ i, t (move c i) :=
    Fintype.prod_equiv f.toEquiv _ _ (fun i => congrArg t (point i).symm)
  simp only [contribution,validPlus c ne,validPlus (move c) ne',good,unequal,h]

theorem prove_claim_10 : claim_10 := by
  rintro n G u v w z e h b _ _ _ d f _ ⟨σ,t,_⟩ k r
  have eq : del G z w=del G w z := by unfold del;rw [Sym2.eq_swap]
  rw [addAt e h d,addAt b h.symm f,eq,addAuto σ d f t]

theorem subExactly (u : A ⊆ G.edgeFinset) : (sub A).edgeSet = ↑A := by
  rw [sub,edgeSet_fromEdgeSet]
  ext e
  exact ⟨And.left,fun h => ⟨h,G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (u h))⟩⟩

theorem sizeCount (G : Graph n) :
    (sizes G).card=Nat.card G.ConnectedComponent := by
  rw [sizes,Multiset.card_map]
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  change (comps G).card=_
  rw [show comps G = univ by ext;simp [comps],card_univ,Nat.card_eq_fintype_card]

theorem forestCount (a : G.IsAcyclic) (u : A ⊆ G.edgeFinset) :
    A.card + (πS A).card=n := by
  have h : (sub A).IsAcyclic := by
    apply a.comap (f:=⟨id,?_⟩) Function.injective_id
    intro i j e
    exact G.mem_edgeSet.mp (mem_edgeFinset.mp (u ((fromEdgeSet_adj _).mp e).1))
  have c := h.ncard_edgeSet_add_card_connectedComponent
  rw [subExactly u,Set.ncard_coe_finset,Nat.card_eq_fintype_card (α:=Vtx n),Fintype.card_fin] at c
  rwa [πS,sizeCount]

theorem fiberCoeff (p : Multiset ℕ) (a : G.IsAcyclic) :
    powerCoeff G p=(fiber G p).card * (-1:ℤ)^(n-p.card) := by
  have w (s) (h : s ∈ fiber G p) : (-1:ℤ)^s.card=(-1:ℤ)^(n-p.card) := by
    obtain ⟨b,rfl⟩ := mem_filter.mp h
    have := forestCount a (mem_powerset.mp b)
    congr 1;omega
  rw [powerCoeff,sum_congr rfl w,sum_const,nsmul_eq_mul]

theorem prove_claim_17 : claim_17 := by
  intro n F H a b
  constructor
  · intro e p
    have h := congrFun e p
    rw [fiberCoeff p a,fiberCoeff p b] at h
    exact_mod_cast mul_right_cancel₀ (by simp : (-1:ℤ)^(n-p.card) ≠ 0) h
  intro e
  funext p
  rw [fiberCoeff p a,fiberCoeff p b,e]

theorem cutFiber (G : Graph n) (p : Multiset ℕ) : cutCount G p=(fiber G p).card := by
  have back {s : Finset (Edge n)} (h : s ⊆ G.edgeFinset) : G.edgeFinset \ (G.edgeFinset \ s)=s := by
    ext; simp only [mem_sdiff];grind
  apply card_bij' (fun s _ => G.edgeFinset \ s) (fun s _ => G.edgeFinset \ s)
  · intro s h
    exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,(mem_filter.mp h).2⟩
  · intro s h
    obtain ⟨u,rfl⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,
      by rw [cuts,back (mem_powerset.mp u)]⟩
  all_goals exact fun _ h => back (mem_powerset.mp (mem_filter.mp h).1)

theorem prove_claim_18 : claim_18 := by
  intro n F H a b
  simp only [cutFiber]
  exact prove_claim_17 n F H a b

-- Count colour patterns after relabelling every vertex. Summing over the
-- parameter tuples removes the common permutation multiplicity exactly.
abbrev Perm (n : ℕ) := Equiv.Perm (Vtx n)
noncomputable def fits (G : Graph n) (p : Vtx n → Vtx n) : ℤ := by
  classical exact if valid G p then 1 else 0
theorem totalInvariant (h : sameX G H) {ι : Type} [Fintype ι]
    (pat : ι → Vtx n → Vtx n) (f : Graph n → ι → ℤ)
    (e : Perm n → Equiv.Perm ι)
    (eq : ∀ (M : Graph n) (σ : Perm n) (t : ι), fits M (pat t ∘ σ.symm)=f M (e σ t)) :
    (∑ i, f G i) = ∑ i, f H i := by
  have scale (M : Graph n) : (∑ t, indexed M (pat t)) =
      (Fintype.card (Perm n):ℤ) * ∑ i, f M i := by
    change (∑ t, ∑ σ : Perm n, fits M (pat t ∘ σ.symm))=_
    simp_rw [eq]
    rw [sum_comm]
    have r (σ : Perm n) : (∑ i, f M (e σ i))=∑ i, f M i := Equiv.sum_comp (e σ) _
    rw [sum_congr rfl (fun i _ => r i),sum_const,card_univ,nsmul_eq_mul]
  apply mul_left_cancel₀ (show (Fintype.card (Perm n):ℤ) ≠ 0 by positivity)
  rw [←scale,←scale]
  exact sum_congr rfl fun i _ => h _

theorem reindexTest (G : Graph n) (s : Perm n) (p : Vtx n → Vtx n) :
    valid G (p ∘ s.symm) ↔ ∀ i j, p i=p j → ¬G.Adj (s i) (s j) := by
  constructor
  · intro h i j e a
    exact h _ _ a (by simp [e])
  intro h i j a e
  exact h (s.symm i) (s.symm j) e (by simpa using a)

noncomputable def miss (G : Graph n) (i j : Vtx n) : ℤ :=
  if i=j then 0 else if G.Adj i j then 0 else 1
def duo (a : Vtx n × Vtx n) (i : Vtx n) : Vtx n :=
  if i=a.2 then a.1 else i
theorem missTotal (h : sameX G H) :
    (∑ i, ∑ j, miss G i j) = ∑ i, ∑ j, miss H i j := by
  have aux : (∑ a : Vtx n × Vtx n, miss G a.1 a.2) =
      ∑ a : Vtx n × Vtx n, miss H a.1 a.2 := by
    -- Remove the diagonal, which always contributes the all-distinct pattern.
    let val := fun (F : Graph n) (a : Vtx n × Vtx n) =>
      miss F a.1 a.2 + if a.1=a.2 then (1:ℤ) else 0
    have total : (∑ a, val G a)=∑ a, val H a := by
      apply totalInvariant h duo val (fun s => Equiv.prodCongr s s)
      rintro M s ⟨i,j⟩
      have ok : valid M (duo (i,j) ∘ s.symm) ↔ ¬M.Adj (s i) (s j) := by
        rw [reindexTest]
        constructor
        · intro g
          apply g i j
          simp [duo]
        intro g a b eq
        have rev := mt SimpleGraph.Adj.symm g
        simp only [duo] at eq
        by_cases t : a=b
        · subst b;exact M.loopless.irrefl _
        split_ifs at eq <;> grind
      simp only [fits,ok,val,Equiv.prodCongr_apply,miss]
      split_ifs <;> simp_all
    simp only [val,sum_add_distrib,add_left_inj] at total
    exact total
  simpa only [Fintype.sum_prod_type] using aux

abbrev Four (n : ℕ) := Vtx n × Vtx n × Vtx n × Vtx n
def separate4 (a b c d : Vtx n) :=
  a≠b ∧ c≠d ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d
noncomputable def twoMatch (G : Graph n) (a b c d : Vtx n) : ℤ :=
  if separate4 a b c d then miss G a b * miss G c d else 0
noncomputable def fourPattern : Four n → Vtx n → Vtx n
  | (a,b,c,d),x => if separate4 a b c d then (if x=b then a else if x=d then c else x) else x

theorem fourTest (G : Graph n) (s : Perm n) (a b c d : Vtx n) (ok : separate4 a b c d) :
    valid G (fourPattern (a,b,c,d) ∘ s.symm) ↔
    ¬G.Adj (s a) (s b) ∧ ¬G.Adj (s c) (s d) := by
  rw [reindexTest]
  simp only [fourPattern,ok,ite_true]
  unfold separate4 at ok
  constructor
  · intro h
    exact ⟨h a b (by split_ifs <;> grind), h c d (by split_ifs <;> grind)⟩
  rintro ⟨e,f⟩ i j eq
  have r := mt SimpleGraph.Adj.symm e
  have t := mt SimpleGraph.Adj.symm f
  by_cases ne : i=j
  · subst j;exact G.loopless.irrefl _
  split_ifs at eq <;> grind

theorem sameDouble (h : sameX G H) :
    (∑ i, ∑ j, ∑ l, ∑ r, twoMatch G i j l r) = ∑ i, ∑ j, ∑ l, ∑ r, twoMatch H i j l r := by
  let score := fun (M : Graph n) (z : Four n) =>
    twoMatch M z.1 z.2.1 z.2.2.1 z.2.2.2 +
      if separate4 z.1 z.2.1 z.2.2.1 z.2.2.2 then 0 else 1
  have total : (∑ a, score G a)=∑ a, score H a := by
    apply totalInvariant h fourPattern score (fun s =>
      Equiv.prodCongr s (Equiv.prodCongr s (Equiv.prodCongr s s)))
    rintro M s ⟨a,b,c,d⟩
    have all : separate4 (s a) (s b) (s c) (s d) ↔ separate4 a b c d := by simp [separate4]
    simp only [score,Equiv.prodCongr_apply,Prod.map,twoMatch,all,fits]
    by_cases ok : separate4 a b c d
    · rw [fourTest M s a b c d ok,ite_eq_left ok,ite_eq_left ok]
      simp only [miss,ite_eq_right (s.injective.ne ok.1),ite_eq_right (s.injective.ne ok.2.1)]
      split_ifs <;> norm_num <;> grind
    have good : valid M (fourPattern (a,b,c,d) ∘ s.symm) := by
      rw [reindexTest]
      intro i j e
      simp [fourPattern,ok] at e
      subst j;exact M.loopless.irrefl _
    simp [ok,good]
  simp only [score,sum_add_distrib,add_left_inj] at total
  simpa only [Fintype.sum_prod_type] using total

noncomputable def independent3 (G : Graph n) (a b c : Vtx n) :=
  (1-line G a b)*(1-line G a c)*(1-line G b c)
def triplet : (Vtx n × Vtx n × Vtx n) → Vtx n → Vtx n
  | (a,b,c),i => if i=b ∨ i=c then a else i

theorem tripleTotal (h : sameX G H) :
    (∑ a, ∑ b, ∑ c, independent3 G a b c)=∑ a, ∑ b, ∑ c, independent3 H a b c := by
  let f := fun (M : Graph n) (t : Vtx n × Vtx n × Vtx n) =>
    independent3 M t.1 t.2.1 t.2.2
  have total : (∑ t, f G t)=∑ t, f H t := by
    apply totalInvariant h triplet f (fun s => Equiv.prodCongr s (Equiv.prodCongr s s))
    rintro M s ⟨a,b,c⟩
    have ok : valid M (triplet (a,b,c) ∘ s.symm) ↔
        ¬M.Adj (s a) (s b) ∧ ¬M.Adj (s a) (s c) ∧ ¬M.Adj (s b) (s c) := by
      rw [reindexTest]
      simp only [triplet]
      constructor
      · intro w
        exact ⟨w a b (by simp),w a c (by simp),w b c (by simp)⟩
      rintro ⟨p,q,r⟩ i j eq
      have l := mt SimpleGraph.Adj.symm p
      have m := mt SimpleGraph.Adj.symm q
      have n' := mt SimpleGraph.Adj.symm r
      have ne {i : Vtx n} : ¬M.Adj (s i) (s i) := M.loopless.irrefl _
      split_ifs at eq <;> grind
    simp only [fits,ok,f,Equiv.prodCongr_apply,Prod.map,independent3,line]
    split_ifs <;> norm_num <;> grind
  simpa only [f,Fintype.sum_prod_type] using total

theorem missSym (G : Graph n) (i j) : miss G i j=miss G j i := by
  simp [miss,eq_comm,G.adj_comm]
theorem missSelf (G : Graph n) (i) : miss G i i=0 := by simp [miss]
theorem missSq (G : Graph n) (i j) : miss G i j * miss G i j = miss G i j := by
  unfold miss;split_ifs <;> simp

noncomputable def row (G : Graph n) (i) := ∑ j, miss G i j
noncomputable def entries (G : Graph n) := ∑ i, row G i
noncomputable def squares (G : Graph n) := ∑ i, row G i ^ 2

theorem column (G : Graph n) (i) : (∑ j, miss G j i)=row G i :=
  sum_congr rfl fun _ _ => missSym _ _ _

theorem firstSum (G : Graph n) (a b c : Vtx n) :
    (∑ d, twoMatch G a b c d) = miss G a b *
      (row G c - miss G c a - miss G c b -
        (if c=a then row G a - miss G a b else 0) -
        (if c=b then row G b - miss G b a else 0)) := by
  by_cases e : a=b
  · subst b
    simp [twoMatch,separate4,missSelf]
  by_cases i : c=a
  · subst c
    simp [twoMatch,separate4,e,missSelf]
  by_cases j : c=b
  · subst c
    simp [twoMatch,separate4,(Ne.symm e),missSelf]
  have test (d) : twoMatch G a b c d = miss G a b *
      (miss G c d - (if d=a then miss G c a else 0) - (if d=b then miss G c b else 0)) := by
    by_cases x : d=a
    · subst d;simp [twoMatch,separate4,e]
    by_cases y : d=b
    · subst d;simp [twoMatch,separate4,(Ne.symm e)]
    by_cases z : d=c
    · subst d;simp [twoMatch,separate4,i,j,missSelf]
    simp [twoMatch,separate4,x,y,e,(Ne.symm i),(Ne.symm j),(Ne.symm z),(Ne.symm x),(Ne.symm y)]
  simp only [test,←mul_sum,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,ite_eq_right i,
    ite_eq_right j,sub_zero,row]

theorem twoSum (G : Graph n) (a b : Vtx n) :
    (∑ c, ∑ d, twoMatch G a b c d)=
      miss G a b * entries G - 2*(row G a * miss G a b) -
        2*(row G b * miss G a b) + 2*miss G a b := by
  simp only [firstSum,←mul_sum,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,column,
    ←show entries G=∑ i, row G i from rfl]
  rw [missSym G b a]
  linear_combination 2 * missSq G a b

theorem matchCount (G : Graph n) :
    (∑ a, ∑ b, ∑ c, ∑ d, twoMatch G a b c d)=
      entries G ^2 -4*squares G+2*entries G := by
  have s (b) : (∑ a, row G b * miss G a b)=row G b ^ 2 := by
    rw [←mul_sum,column,pow_two]
  simp only [twoSum,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul]
  have e : (∑ a, ∑ b, row G b * miss G a b)=squares G := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => s i
  rw [e]
  simp only [squares,entries,row,pow_two]
  ring

theorem lineSym (G : Graph n) (i j) : line G i j=line G j i := by
  simp [line,G.adj_comm]
theorem sumLine (G : Graph n) (i) : (∑ j, line G i j) = degreeN G i := by
  simp [line,degreeN]
theorem lineColumn (G : Graph n) (i) : (∑ j, line G j i) = degreeN G i :=
  (sum_congr rfl (fun j _ => lineSym G j i)).trans (sumLine _ _)

theorem countComplement (G : Graph n) (i : Vtx n) :
    (degreeN G i:ℤ)=n-1-row G i := by
  have t (j : Vtx n) : line G i j + miss G i j = 1-(if j=i then 1 else 0) := by
    by_cases l : i=j
    · subst j;simp [line,miss]
    by_cases h : G.Adj i j <;> simp [line,miss,l,Ne.symm l,h]
  have z := sum_congr (s₁:=univ) rfl fun j _ => t j
  rw [sum_add_distrib,sumLine,sum_sub_distrib] at z
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin,
    sum_ite_eq',mem_univ,ite_true] at z
  unfold row
  linarith

theorem sumFormula (G : Graph n) :
    (∑ i, (degreeN G i : ℤ)) = (n:ℤ)*(n-1) - entries G := by
  simp only [countComplement,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,entries]
  ring
theorem secondMoment (G : Graph n) :
    (squareSum G:ℤ) = (n:ℤ)*(n-1)^2 - 2*(n-1)*entries G + squares G := by
  simp only [squareSum,Nat.cast_sum,Nat.cast_pow,countComplement,sub_sq,
    sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,squares,entries]
  ring

theorem prove_claim_4 : claim_4 := by
  intro n G H h
  have e : entries G=entries H := missTotal h
  have m := sameDouble h
  rw [matchCount,matchCount,e] at m
  have s : squares G=squares H := by linarith
  apply Nat.cast_injective (R:=ℤ)
  rw [secondMoment,secondMoment,e,s]

noncomputable def edgeSum (G : Graph n) := ∑ i, (degreeN G i : ℤ)
noncomputable def three (G : Graph n) :=
  ∑ a, ∑ b, ∑ c, line G a b * line G a c * line G b c

theorem triFormula (G : Graph n) :
    (∑ a, ∑ b, ∑ c, independent3 G a b c)=
      (n:ℤ)^3 - 3*n*edgeSum G + 3*squareSum G - three G := by
  have exp (a b c : Vtx n) : independent3 G a b c =
      1-line G a b-line G a c-line G b c +
        line G a b * line G a c + line G a b * line G b c + line G a c * line G b c -
        line G a b * line G a c * line G b c := by unfold independent3;ring
  have mid : (∑ a, ∑ b, ∑ c, line G a b * line G b c) = (squareSum G:ℤ) := by
    rw [sum_comm]
    simp only [←mul_sum,←sum_mul,sumLine,lineColumn,squareSum,Nat.cast_sum,Nat.cast_mul,pow_two]
  have last : (∑ a, ∑ b, ∑ c, line G a c * line G b c) = (squareSum G:ℤ) := by
    rw [sum_comm]
    simp_rw [show ∀ b, (∑ a, ∑ c, line G a c * line G b c) =
      ∑ c, ∑ a, line G a c * line G b c from fun b => sum_comm]
    rw [sum_comm]
    simp only [←mul_sum,←sum_mul,lineColumn,squareSum,Nat.cast_sum,Nat.cast_mul,pow_two]
  simp only [exp,sum_sub_distrib,sum_add_distrib,mid,last]
  simp only [←mul_sum,←sum_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sumLine,edgeSum,squareSum,Nat.cast_sum,Nat.cast_pow,three]
  simp only [pow_two]
  ring

theorem prove_claim_5 : claim_5 := by
  intro n G H h
  have e : entries G=entries H := missTotal h
  have ed : edgeSum G=edgeSum H := by unfold edgeSum;rw [sumFormula,sumFormula,e]
  have q := tripleTotal h
  rw [triFormula,triFormula,ed,prove_claim_4 n G H h] at q
  exact congrArg (fun x : ℤ => x/6) (show three G=three H by linarith)

theorem degEq (G : Graph n) (i) : degreeN G i=G.degree i := by
  have t : (univ.filter (G.Adj i))=G.neighborFinset i := by ext;simp
  rw [degreeN,t,card_neighborFinset_eq_degree]

theorem isolated {i j : Vtx n} (l : degreeN G i=0) (h : G.Reachable i j) : i=j := by
  by_contra ne
  obtain ⟨p⟩ := h
  have e := p.adj_snd (p.not_nil_of_ne ne)
  have t : 0 < degreeN G i := card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  omega

theorem isolatedCount (G : Graph n) :
    (univ.filter fun i => degreeN G i=0).card +
      ((comps G).filter fun c => 2 ≤ Nat.card c.supp).card ≤ Nat.card G.ConnectedComponent := by
  let P := fun c : G.ConnectedComponent => 2 ≤ Nat.card c.supp
  have le : (univ.filter fun i => degreeN G i=0).card ≤
      ((comps G).filter fun c => ¬ P c).card := by
    apply card_le_card_of_injOn G.connectedComponentMk
    · intro i hi
      have d := (mem_filter.mp hi).2
      let c := G.connectedComponentMk i
      have eq : c.supp = {i} := by
        ext j
        rw [ConnectedComponent.mem_supp_iff]
        exact ⟨fun e => (isolated d (ConnectedComponent.exact e.symm)).symm,
          fun h => by rw [Set.mem_singleton_iff] at h;rw [h]⟩
      apply mem_filter.mpr
      exact ⟨by simp [comps],show ¬ P c by unfold P;rw [eq];simp⟩
    exact fun _ u _ _ e => isolated (mem_filter.mp u).2 (ConnectedComponent.exact e)
  have sz : (comps G).card=Nat.card G.ConnectedComponent := by
    simpa [sizes] using sizeCount G
  have q := card_filter_add_card_filter_not (s:=comps G) P
  unfold P at *
  omega

theorem prove_claim_1 : claim_1 := by
  intro n G
  constructor
  · intro h
    refine ⟨h.existsUnique_path,by simpa using h.card_edgeFinset,?_⟩
    intro hn
    have : Nontrivial (Vtx n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨u,v,ne,a,b⟩ := h.exists_ne_and_degree_eq_one
    have sub : {u,v} ⊆ univ.filter (fun i => degreeN G i=1) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl <;> simp [degEq] <;> assumption
    simpa [leaves,card_pair ne] using card_le_card sub
  intro h
  have count : G.edgeFinset.card+Nat.card G.ConnectedComponent=n := by
    have w := h.ncard_edgeSet_add_card_connectedComponent
    rw [← Set.ncard_coe_finset,coe_edgeFinset]
    simpa [Vtx] using w
  refine ⟨count,?_⟩
  have bound (i : Vtx n) : 2 ≤ G.degree i +
      (if degreeN G i=0 then 2 else 0) + (if degreeN G i=1 then 1 else 0) := by
    rw [degEq]
    split_ifs <;> omega
  have b := sum_le_sum (s:=univ) fun i _ => bound i
  simp only [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,←sum_filter,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at b
  unfold leaves
  have := isolatedCount G
  omega

variable {T : Graph n} {e f : Edge n} {L R : Finset (Vtx n)}

structure Shore (T : Graph n) (e : Edge n) (L : Finset (Vtx n)) : Prop where
  mem : e ∈ T.edgeSet
  ends : ∃ a b, e=s(a,b) ∧ a ∈ L ∧ b ∉ L
  same (a b) : (T.deleteEdges {e}).Reachable a b ↔ (a ∈ L ↔ b ∈ L)

def avoids (L : Finset (Vtx n)) (e : Edge n) := ∀ x ∈ e, x ∉ L
theorem pathCut (t : T.IsTree) (p : T.Walk u v) (h : p.IsPath) (e : Edge n) :
    (T.deleteEdges {e}).Reachable u v ↔ e ∉ p.edges := by
  constructor
  · intro link
    obtain ⟨q,b⟩ := link.exists_isPath
    have le := T.deleteEdges_le {e}
    have eq : p=q.mapLe le := congrArg Subtype.val ((t.isAcyclic.subsingleton_path u v).elim
      ⟨p,h⟩ ⟨_,b.mapLe le⟩)
    rw [eq]
    have edges : (q.mapLe le).edges=q.edges := by
      clear eq h p link b
      induction q with
      | nil => rfl
      | cons a _ ih => simp [SimpleGraph.Walk.mapLe,ih] at *
    rw [edges]
    intro m
    have r := q.edges_subset_edgeSet m
    simp at r
  intro h
  exact (p.toDeleteEdges {e} (by rintro g hg rfl';rw [Set.mem_singleton_iff] at rfl';exact h (rfl' ▸ hg))).reachable

theorem chooseShore (t : T.IsTree) (a : e ∈ T.edgeSet) (x : Vtx n) :
    Shore T e (far T e x) := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    let D := T.deleteEdges {s(i,j)}
    have cut : ¬D.Reachable i j := isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp t.isAcyclic a)
    have either (z : Vtx n) : D.Reachable z i ∨ D.Reachable z j := by
      suffices ∀ y, T.Reachable z y → (D.Reachable y i ∨ D.Reachable y j) →
          D.Reachable z i ∨ D.Reachable z j from this i (t.connected.preconnected _ _) (Or.inl .rfl)
      rintro y ⟨p⟩ l
      clear a
      induction p with
      | nil => exact l
      | @cons b c w adj p ih =>
        by_cases eq : s(b,c)=s(i,j)
        · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact Or.inl .rfl
          exact Or.inr .rfl
        have conn : D.Reachable b c := (show D.Adj b c from deleteEdges_adj.mpr ⟨adj,eq⟩).reachable
        exact (ih l).imp conn.trans conn.trans
    have complement (z : Vtx n) : ¬D.Reachable z i ↔ D.Reachable z j := by
      exact ⟨(either z).resolve_left,fun h b => cut (b.symm.trans h)⟩
    have equal (y z : Vtx n) : D.Reachable y z ↔ (D.Reachable y i ↔ D.Reachable z i) := by
      constructor
      · exact fun h => ⟨h.symm.trans,h.trans⟩
      intro e
      by_cases m : D.Reachable y i
      · exact m.trans (e.mp m).symm
      exact ((complement y).mp m).trans ((complement z).mp (mt e.mpr m)).symm
    have out (z : Vtx n) : z ∈ far T s(i,j) x ↔ ¬D.Reachable x z := by simp [far,D]
    refine ⟨a,?_,?_⟩
    · rcases either x with b|b
      · exact ⟨j,i,Sym2.eq_swap,(out j).mpr (fun l => cut (b.symm.trans l)),fun l => (out i).mp l b⟩
      exact ⟨i,j,rfl,(out i).mpr (fun l => cut (l.symm.trans b)),fun l => (out j).mp l b⟩
    intro y z
    rw [out,out z,equal y z,equal x y,equal x z]
    tauto

theorem away (t : T.IsTree) (a : e ∈ T.edgeSet) (b : f ∈ T.edgeSet) (ne : e≠f) :
    ∃ L, Shore T e L ∧ avoids L f := by
  induction f using Sym2.inductionOn with
  | _ x y =>
    have link : (T.deleteEdges {e}).Adj x y := deleteEdges_adj.mpr ⟨T.mem_edgeSet.mp b,ne.symm⟩
    refine ⟨_,chooseShore t a x,?_⟩
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl|rfl <;> simp [far,link.reachable]

theorem Shore.flip (s : Shore T e L) : Shore T e Lᶜ := by
  obtain ⟨x,y,r,a,b⟩ := s.ends
  refine ⟨s.mem,⟨y,x,r.trans Sym2.eq_swap,by simpa,by simpa⟩,?_⟩
  intro u v
  simp [s.same];tauto

theorem Shore.ne (s : Shore T e L) : L.Nonempty := by
  obtain ⟨x,_,_,m,_⟩ := s.ends
  exact ⟨x,m⟩
theorem Shore.out (s : Shore T e L) (a : u ∉ L) : far T e u=L := by
  ext j;simp [far,s.same,a]
theorem Shore.inside (s : Shore T e L) (a : u ∈ L) : far T e u=Lᶜ := by
  ext j;simp [far,s.same,a]

theorem Shore.uniform (s : Shore T f R) (d : avoids R e)
    (x y) (m : x ∈ R) (l : y ∈ R) : (T.deleteEdges {e}).Reachable x y := by
  obtain ⟨p⟩ := (s.same x y).mpr (by simp [m,l])
  clear l
  induction p with
  | nil => exact .rfl
  | @cons a b c h q ih =>
    have n : s(a,b)≠e := fun eq => d _ (eq ▸ Sym2.mem_mk_left a b) m
    have r : (T.deleteEdges {e}).Adj a b := deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp h).1,n⟩
    exact r.reachable.trans (ih (((s.same a b).mp h.reachable).mp m))

theorem Shore.nesting (s : Shore T e L) (r : Shore T f R) (d : avoids R e) :
    R ⊆ L ∨ Disjoint R L := by
  by_cases e : R ⊆ L
  · exact Or.inl e
  obtain ⟨i,a,b⟩ := not_subset.mp e
  exact Or.inr (disjoint_left.mpr (fun j c g => b (((s.same i j).mp (r.uniform d i j a c)).mpr g)))

theorem Shore.shrink (s : Shore T e L) (r : Shore T f R) (d : avoids R e) :
    R.card < L.card ∨ R.card < n-L.card := by
  obtain ⟨x,y,eq,a,b⟩ := s.ends
  rcases s.nesting r d with l|l
  · exact Or.inl (card_lt_card ⟨l,fun w => d x (by rw [eq];simp) (w a)⟩)
  have h : R ⊆ Lᶜ := fun _ i => mem_compl.mpr (disjoint_left.mp l i)
  have lt := card_lt_card (show R ⊂ Lᶜ from ⟨h,fun w =>
    d y (by rw [eq];simp) (w (mem_compl.mpr b))⟩)
  exact Or.inr (by simpa [card_compl] using lt)

theorem cap (L : Finset (Vtx n)) : L.card ≤ n := by
  simpa [Vtx] using card_le_card (subset_univ L)
theorem branchLe (a : e ∈ T.edgeSet) (u) :
    (far T e u).card ≤ weight T u := Finset.le_sup (f:=fun e => (far T e u).card) (mem_edgeFinset.mpr a)

theorem otherSide (t : T.IsTree) (s : Shore T e L) (a : f ∈ T.edgeSet) (ne : f≠e)
    (b : u ∈ e) : (far T f u).card < L.card ∨ (far T f u).card < n-L.card := by
  obtain ⟨R,r,d⟩ := away t a s.mem ne
  rw [r.out (d _ b)]
  exact s.shrink r d

theorem centerTest (t : T.IsTree) (x) :
    x ∈ centroids T ↔ 2*weight T x ≤ n := by
  constructor
  · intro m
    by_contra! bad
    obtain ⟨e,b,eq⟩ : ∃ e ∈ T.edgeFinset, weight T x=(far T e x).card := by
      by_cases ne : T.edgeFinset.Nonempty
      · exact exists_mem_eq_sup _ ne _
      have z : weight T x=0 := by simp [weight,not_nonempty_iff_eq_empty.mp ne]
      omega
    have s := chooseShore t (mem_edgeFinset.mp b) x
    obtain ⟨u,v,r,p,_⟩ := s.ends
    have le : weight T u ≤ (far T e x).card-1 := by
      refine Finset.sup_le fun f a => ?_
      by_cases same : f=e
      · subst f
        rw [s.inside p,card_compl,Fintype.card_fin]
        omega
      have := otherSide t s (mem_edgeFinset.mp a) same (show u ∈ e by rw [r];simp)
      omega
    have := m u
    omega
  intro b y
  refine Finset.sup_le fun e h => ?_
  have r := mem_edgeFinset.mp h
  have s := chooseShore t r x
  have l := branchLe r y
  by_cases hy : y ∈ far T e x
  · rw [s.inside hy,card_compl,Fintype.card_fin] at l
    have := branchLe r x
    omega
  rwa [s.out hy] at l

theorem centeredEndpoint (t : T.IsTree) (s : Shore T e L) (h : 2*L.card=n) (x) (b : x ∈ e) :
    x ∈ centroids T := by
  have bound : weight T x ≤ L.card := by
    refine Finset.sup_le fun f g => ?_
    by_cases ne : f=e
    · subst f
      by_cases p : x ∈ L
      · rw [s.inside p,card_compl,Fintype.card_fin];omega
      rw [s.out p]
    have := otherSide t s (mem_edgeFinset.mp g) ne b
    omega
  exact (centerTest t x).mpr (by omega)

theorem someCenter (t : T.IsTree) : ∃ u, u ∈ centroids T := by
  have := t.connected.nonempty
  obtain ⟨u,_,h⟩ := exists_min_image univ (weight T) univ_nonempty
  exact ⟨u,fun i => h i (mem_univ _)⟩

theorem uniqueHalf (t : T.IsTree) (s : Shore T e L) (r : Shore T f R)
    (l : 2*L.card=n) (h : 2*R.card=n) : e=f := by
  by_contra ne
  obtain ⟨x,_,b,_,_⟩ := s.ends
  have z := otherSide t s r.mem (Ne.symm ne) (show x ∈ e by rw [b];simp)
  by_cases q : x ∈ R
  · rw [r.inside q,card_compl,Fintype.card_fin] at z
    omega
  rw [r.out q] at z
  omega

theorem separatedCenters (t : T.IsTree) (a : u ∈ centroids T) (b : v ∈ centroids T) (ne : u≠v) :
    ∃ e ∈ T.edgeSet, ¬(T.deleteEdges {e}).Reachable u v ∧ 2*(far T e u).card=n := by
  obtain ⟨p,h⟩ := t.connected.exists_isPath u v
  have ex : ∃ e, e ∈ p.edges := by
    cases p with
    | nil => contradiction
    | cons e w => exact ⟨_,List.mem_cons_self⟩
  obtain ⟨e,m⟩ := ex
  have edge := p.edges_subset_edgeSet m
  have out : ¬(T.deleteEdges {e}).Reachable u v := fun r => (pathCut t p h e).mp r m
  refine ⟨e,edge,out,?_⟩
  have c := chooseShore t edge u
  have hv : v ∈ far T e u := mem_filter.mpr ⟨mem_univ _,out⟩
  have l := branchLe edge u
  have r := branchLe edge v
  rw [c.inside hv,card_compl,Fintype.card_fin] at r
  have := (centerTest t u).mp a
  have := (centerTest t v).mp b
  omega

theorem halfEnds (t : T.IsTree) (r : Shore T e L) (l : 2*L.card=n) :
    centroids T = {x | x ∈ e} := by
  ext x
  refine ⟨?_,centeredEndpoint t r l x⟩
  intro a
  obtain ⟨u,v,eq,h,g⟩ := r.ends
  have pick : ∃ y ∈ e, (T.deleteEdges {e}).Reachable x y := by
    by_cases c : x ∈ L
    · exact ⟨u,by rw [eq];simp,(r.same x u).mpr (by simp [c,h])⟩
    exact ⟨v,by rw [eq];simp,(r.same x v).mpr (by simp [c,g])⟩
  obtain ⟨y,d,q⟩ := pick
  by_cases z : x=y
  · subst x;exact d
  obtain ⟨f,b,p,m⟩ := separatedCenters t a (centeredEndpoint t r l _ d) z
  have k := uniqueHalf t r (chooseShore t b x) l m
  exact (p (k ▸ q)).elim

theorem prove_claim_2 : claim_2 := by
  intro n T t
  obtain ⟨x,h⟩ := someCenter t
  by_cases all : ∀ y ∈ centroids T, y=x
  · exact Or.inl ⟨x,h,all⟩
  push Not at all
  obtain ⟨y,g,ne⟩ := all
  obtain ⟨e,m,_,l⟩ := separatedCenters t g h ne
  have eq := halfEnds t (chooseShore t m y) l
  induction e using Sym2.inductionOn with
  | _ i j =>
    right
    refine ⟨i,j,T.mem_edgeSet.mp m,?_⟩
    rw [eq];ext;simp

theorem cutMeans (G : Graph n) (A : Finset (Edge n)) :
    cuts G A = sizes (G.deleteEdges (↑A : Set (Edge n))) := by
  have e : sub (G.edgeFinset \ A) = G.deleteEdges (↑A : Set (Edge n)) := by
    ext i j
    simp [sub,fromEdgeSet_adj]
    intro a; simp [a.ne]
  exact congrArg sizes e

theorem lenPart (G : Graph n) (x : Vtx n) (S : Finset (Vtx n))
    (h : ∀ y, G.Reachable y x ↔ y ∈ S) :
    Nat.card (G.connectedComponentMk x).supp = S.card := by
  have eq : (G.connectedComponentMk x).supp = (S : Set (Vtx n)) := by
    ext y
    rw [ConnectedComponent.mem_supp_iff,ConnectedComponent.eq,h]
    rfl
  rw [eq,Nat.card_coe_set_eq,Set.ncard_coe_finset]

theorem sizeOne (s : Shore T e L) :
    cuts T {e} = ({L.card,n-L.card} : Multiset ℕ) := by
  obtain ⟨x,y,_,a,b⟩ := s.ends
  let H := T.deleteEdges {e}
  let g := H.connectedComponentMk
  have eq : comps H = {g x,g y} := by
    ext c
    have all : c ∈ comps H := by simp [comps]
    simp only [all,true_iff,mem_insert,mem_singleton]
    induction c using ConnectedComponent.ind with
    | h i =>
      change H.connectedComponentMk i=H.connectedComponentMk x ∨
        H.connectedComponentMk i=H.connectedComponentMk y
      rw [ConnectedComponent.eq,ConnectedComponent.eq,s.same,s.same]
      tauto
  have ne : g x ∉ ({g y} : Finset H.ConnectedComponent) := by
    rw [mem_singleton];exact fun h => b (((s.same _ _).mp (ConnectedComponent.exact h)).mp a)
  have X := lenPart H x L (fun i => by rw [s.same];tauto)
  have Y := lenPart H y Lᶜ (fun i => by rw [s.same,mem_compl];tauto)
  rw [cutMeans,coe_singleton,sizes]
  change (comps H).val.map _=_
  rw [eq,←cons_eq_insert _ _ ne]
  change ({Nat.card (g x).supp,Nat.card (g y).supp} : Multiset ℕ)=_
  unfold g
  rw [X,Y,card_compl,Fintype.card_fin]

theorem equalParts {a b c d : ℕ} (h : ({a,b} : Multiset ℕ)={c,d}) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have t : a=c ∨ a=d := by
    have : a ∈ ({c,d} : Multiset ℕ) := h ▸ (show a ∈ ({a,b} : Multiset ℕ) by simp)
    simpa using this
  have e : a+b=c+d := by simpa using congrArg Multiset.sum h
  omega

theorem halfSide (t : T.IsTree) (h : bisects T e) :
    ∃ L, Shore T e L ∧ 2*L.card=n := by
  obtain ⟨x,_⟩ := someCenter t
  have s := chooseShore t h.1 x
  exact ⟨_,s,by have := equalParts ((sizeOne s).symm.trans h.2);have := cap (far T e x);omega⟩

theorem prove_claim_11 : claim_11 := by
  intro n T t _
  constructor
  · intro a b h g
    obtain ⟨_,l,u⟩ := halfSide t h
    obtain ⟨_,r,v⟩ := halfSide t g
    exact uniqueHalf t l r u v
  intro i j h
  obtain ⟨_,l,u⟩ := halfSide t h
  rw [halfEnds t l u];simp

theorem both (t : T.IsTree) (s : Shore T e L) (r : Shore T f R) (i j) :
    (T.deleteEdges {e,f}).Reachable i j ↔ ((i ∈ L ↔ j ∈ L) ∧ (i ∈ R ↔ j ∈ R)) := by
  rw [←s.same,←r.same]
  constructor
  · intro h
    exact ⟨h.mono (by intro x y; simp [deleteEdges_adj];tauto),
      h.mono (by intro x y; simp [deleteEdges_adj];tauto)⟩
  rintro ⟨i',j'⟩
  obtain ⟨p,hp⟩ := t.connected.exists_isPath i j
  have a := (pathCut t p hp e).mp i'
  have b := (pathCut t p hp f).mp j'
  apply Walk.reachable (p.toDeleteEdges {e,f} ?_)
  intro x h
  simp;grind

structure Fork (T : Graph n) (e f : Edge n) (L R : Finset (Vtx n)) : Prop where
  left : Shore T e L
  right : Shore T f R
  sep : Disjoint L R
  mid : ((L ∪ R)ᶜ).Nonempty

theorem forks (t : T.IsTree) (a : e ∈ T.edgeSet) (b : f ∈ T.edgeSet) (ne : e≠f) :
    ∃ L R, Fork T e f L R := by
  obtain ⟨L,l,A⟩ := away t a b ne
  obtain ⟨R,r,B⟩ := away t b a ne.symm
  obtain ⟨x,y,k,i,j⟩ := l.ends
  refine ⟨L,R,l,r,?_,y,mem_compl.mpr (fun m => ?_)⟩
  · exact (r.nesting l A).resolve_left (fun h => B x (by rw [k];simp) (h i))
  exact B y (by rw [k];simp) ((mem_union.mp m).resolve_left j)

theorem Fork.room (q : Fork T e f L R) : L.card+R.card<n := by
  have p := card_pos.mpr q.mid
  rw [card_compl,Fintype.card_fin,card_union_of_disjoint q.sep] at p
  omega

theorem twoSizes (t : T.IsTree) (q : Fork T e f L R) :
    cuts T {e,f}=({L.card,R.card,n-L.card-R.card} : Multiset ℕ) := by
  obtain ⟨x,a⟩ := q.left.ne
  obtain ⟨y,b⟩ := q.right.ne
  obtain ⟨z,c⟩ := q.mid
  have ac := disjoint_left.mp q.sep a
  have bd := disjoint_right.mp q.sep b
  let G := T.deleteEdges {e,f}
  let g := G.connectedComponentMk
  have P (i) : G.Reachable i x ↔ i ∈ L := by
    rw [both t q.left q.right]
    have : i ∈ L → i ∉ R := fun h => disjoint_left.mp q.sep h
    tauto
  have Q (i) : G.Reachable i y ↔ i ∈ R := by
    rw [both t q.left q.right]
    have : i ∈ R → i ∉ L := fun h => disjoint_right.mp q.sep h
    tauto
  have U (i) : G.Reachable i z ↔ i ∈ (L ∪ R)ᶜ := by
    rw [both t q.left q.right,mem_compl,mem_union]
    rw [mem_compl,mem_union] at c
    tauto
  have eq : comps G={g x,g y,g z} := by
    ext d
    have : d ∈ comps G := by simp [comps]
    simp only [this,true_iff,mem_insert,mem_singleton]
    induction d using ConnectedComponent.ind with
    | h i =>
      unfold g
      rw [ConnectedComponent.eq,ConnectedComponent.eq,ConnectedComponent.eq,P,Q,U,mem_compl,mem_union]
      tauto
  have ex : g x ∉ ({g y,g z} : Finset G.ConnectedComponent) := by
    unfold g
    rw [mem_insert,mem_singleton,ConnectedComponent.eq,ConnectedComponent.eq,Q,U,mem_compl,mem_union]
    tauto
  have ey : g y ∉ ({g z} : Finset G.ConnectedComponent) := by
    unfold g
    rw [mem_singleton,ConnectedComponent.eq,U,mem_compl,mem_union]
    tauto
  rw [cutMeans,coe_insert,coe_singleton,sizes]
  change (comps G).val.map _ = _
  rw [eq,←cons_eq_insert _ _ ex]
  change Multiset.map _ (g x ::ₘ ({g y,g z} : Finset _).val) = _
  rw [←cons_eq_insert _ _ ey]
  change ({Nat.card (g x).supp,Nat.card (g y).supp,Nat.card (g z).supp} : Multiset ℕ)=_
  unfold g
  rw [lenPart G x L P,lenPart G y R Q,lenPart G z _ U,card_compl,Fintype.card_fin,
    card_union_of_disjoint q.sep,Nat.sub_sub]

theorem hasCenter (t : T.IsTree) (s : Shore T e L) (h : n ≤ 2*L.card) :
    ∃ x ∈ centroids T, x ∈ L := by
  by_cases eq : 2*L.card=n
  · obtain ⟨x,_,k,m,_⟩ := s.ends
    exact ⟨x,centeredEndpoint t s eq _ (by rw [k];simp),m⟩
  obtain ⟨x,g⟩ := someCenter t
  refine ⟨x,g,?_⟩
  by_contra out
  have p := branchLe s.mem x
  rw [s.out out] at p
  have := (centerTest t x).mp g
  omega

theorem attraction (t : T.IsTree) (q : Fork T e f L R) :
    attracts T e f ↔ n ≤ 2*L.card ∨ n ≤ 2*R.card := by
  have large {e : Edge n} {L : Finset (Vtx n)} (s : Shore T e L)
      {x} (c : x ∈ centroids T) (i : x ∈ L) : n ≤ 2*L.card := by
    have p := branchLe s.mem x
    rw [s.inside i,card_compl,Fintype.card_fin] at p
    have := (centerTest t x).mp c
    omega
  constructor
  · rintro ⟨x,center,y,p,h,a,b⟩
    by_cases l : x ∈ L
    · exact Or.inl (large q.left center l)
    by_cases r : x ∈ R
    · exact Or.inr (large q.right center r)
    have yl : y ∈ L := by
      by_contra d
      exact (pathCut t p h e).mp ((q.left.same x y).mpr (by tauto)) a
    have yr : y ∈ R := by
      by_contra d
      exact (pathCut t p h f).mp ((q.right.same x y).mpr (by tauto)) b
    exact (disjoint_left.mp q.sep yl yr).elim
  have cross {x y} (c : x ∈ centroids T) (l : ¬(x ∈ L ↔ y ∈ L)) (r : ¬(x ∈ R ↔ y ∈ R)) :
      attracts T e f := by
    obtain ⟨p,h⟩ := t.connected.exists_isPath x y
    exact ⟨x,c,y,p,h,p.mem_edges_of_not_reachable_deleteEdges (mt (q.left.same x y).mp l),
      p.mem_edges_of_not_reachable_deleteEdges (mt (q.right.same x y).mp r)⟩
  rintro (u|u)
  · obtain ⟨x,c,a⟩ := hasCenter t q.left u
    obtain ⟨y,b⟩ := q.right.ne
    exact cross (y:=y) c (fun k => disjoint_left.mp q.sep (k.mp a) b)
      (fun k => disjoint_left.mp q.sep a (k.mpr b))
  obtain ⟨x,c,b⟩ := hasCenter t q.right u
  obtain ⟨y,a⟩ := q.left.ne
  exact cross (y:=y) c (fun k => disjoint_left.mp q.sep (k.mpr a) b)
    (fun k => disjoint_left.mp q.sep a (k.mp b))

theorem flipThree (i k p : ℕ) :
    ({i,k,p} : Multiset ℕ) = {p,i,k} := by
  exact (congrArg (Multiset.cons i) (Multiset.pair_comm k p)).trans (Multiset.cons_swap i p {k})

theorem orderedCuts (t : T.IsTree) (q : Fork T e f L R)
    {i k : ℕ} (s : splitSize T e i) (r : splitSize T f k) (h : k ≤ i) :
    (L.card=i ∧ R.card=k ∧ cuts T {e,f}=({n-i-k,i,k} : Multiset ℕ)) ∨
    (k < i ∧ L.card=n-i ∧ R.card=k ∧ cuts T {e,f}=({n-i,i-k,k} : Multiset ℕ)) := by
  have d := q.room
  obtain ⟨pi,li,a⟩ := s
  obtain ⟨pk,lk,b⟩ := r
  have x := equalParts ((sizeOne q.left).symm.trans a)
  have y := equalParts ((sizeOne q.right).symm.trans b)
  have ry : R.card=k := by omega
  by_cases l : L.card=i
  · left
    refine ⟨l,ry,?_⟩
    rw [twoSizes t q,l,ry,flipThree]
  have ll : L.card=n-i := by omega
  right
  refine ⟨by omega,ll,ry,?_⟩
  rw [twoSizes t q,ll,ry,show n-(n-i)-k=i-k by omega]
  exact congrArg (Multiset.cons (n-i)) (Multiset.pair_comm _ _)

theorem prove_claim_12 : claim_12 := by
  intro n T t a h b g ne i k x y le
  obtain ⟨L,R,q⟩ := forks t h g ne
  rcases orderedCuts t q x y le with ⟨_,_,w⟩|⟨lt,_,_,w⟩
  · refine ⟨?_,fun _ => Or.inl w⟩
    rintro rfl
    rwa [show n-2*k=n-k-k by omega]
  exact ⟨fun eq => (lt.ne eq).elim,fun _ => Or.inr w⟩

theorem prove_claim_13 : claim_13 := by
  intro n T t a h b g ne i k x y le
  obtain ⟨L,R,q⟩ := forks t h g ne
  rw [attraction t q]
  have room := q.room
  have hi := x.2.1
  have hk := y.2.1
  have pk := y.1
  rcases orderedCuts t q x y le with ⟨l,r,w⟩|⟨_,l,_,w⟩
  · constructor
    · intro e
      have mem : n-i ∈ ({n-i-k,i,k} : Multiset ℕ) := by rw [←w,e];simp
      simp at mem
      omega
    intro u
    rw [w,show n-i-k=i-k by omega,show n-i=i by omega]
    exact Multiset.cons_swap _ _ _
  exact ⟨fun _ => Or.inl (by omega),fun _ => w⟩

theorem prove_claim_14 : claim_14 := by
  intro n T t a h b g ne e
  obtain ⟨L,R,q⟩ := forks t h g ne
  have r := q.room
  have z := equalParts (((sizeOne q.left).symm.trans e).trans (sizeOne q.right))
  rw [attraction t q]
  omega

end Audit.A8297
