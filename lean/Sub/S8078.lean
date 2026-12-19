import Mathlib
import Audit.A3887

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8078

open Audit.A3887 SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V} {a b c x : V}
abbrev Triple (V : Type) := V × V × V
abbrev Quad (V : Type) := V × V × V × V

-- For an ordered triangle a,b,c meeting the closed neighborhood of x,
-- swap x with one adjacent triangle vertex. If there is a choice, take
-- the first after a missing adjacency in cyclic order (use a for all three).
-- The inverse uses the opposite cyclic order on the three leaf edges.
def swapIn (G : SimpleGraph V) [DecidableRel G.Adj] : Quad V → Quad V
  | (x,a,b,c) =>
    if G.Adj x a ∧ (¬G.Adj x c ∨ G.Adj x b) then (a,x,b,c)
    else if G.Adj x b ∧ ¬G.Adj x a then (b,a,x,c)
    else (c,a,b,x)

def undo (G : SimpleGraph V) [DecidableRel G.Adj] : Quad V → Quad V
  | (x,a,b,c) =>
    if G.Adj b c ∧ (¬G.Adj a c ∨ G.Adj a b) then (a,x,b,c)
    else if G.Adj a c ∧ ¬G.Adj a b then (b,a,x,c)
    else (c,a,b,x)

omit [Fintype V] [DecidableEq V] in
theorem undoSwap (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
    (hit : G.Adj x a ∨ G.Adj x b ∨ G.Adj x c) :
    undo G (swapIn G (x,a,b,c)) = (x,a,b,c) := by
  have xa := G.adj_comm (u:=a) (v:=x)
  have xb := G.adj_comm (u:=b) (v:=x)
  by_cases l : G.Adj x a <;> by_cases m : G.Adj x b <;> by_cases r : G.Adj x c <;>
    simp [swapIn,undo,l,m,r,ab,ac,bc,xa,xb] at hit ⊢

def triples (T : Finset V) : Finset (Triple V) :=
  univ.filter (fun z : Triple V => T={z.1,z.2.1,z.2.2})

theorem six (h : T.card=3) : 6 ≤ (triples T).card := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp h
  let D : Finset (Triple V) :=
    {(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)}
  have card : D.card=6 := by simp [D,ab,ac,bc,ab.symm,ac.symm,bc.symm]
  rw [←card]
  apply card_le_card
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simp only [D,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> ext v <;>
    simp [or_comm,or_left_comm]

def nei (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) := S.filter (G.Adj x)
def hood (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) := insert x (nei G S x)
noncomputable def triangles (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  (G.cliqueFinset 3).filter fun T : Finset V => T ⊆ S
noncomputable def touched (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :=
  (triangles G S).filter fun T => ¬Disjoint T (hood G S x)

noncomputable def orders (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :=
  (touched G S x).biUnion triples

theorem orderCount (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    6*(touched G S x).card ≤ (orders G S x).card := by
  have apart : (touched G S x : Set (Finset V)).PairwiseDisjoint triples := by
    intro U _ W _ ne
    refine Finset.disjoint_left.mpr ?_
    intro z hu hw
    exact ne ((mem_filter.mp hu).2.trans (mem_filter.mp hw).2.symm)
  rw [orders,card_biUnion apart]
  have count (T) (ht : T∈touched G S x) : 6 ≤ (triples T).card :=
    six (mem_cliqueFinset_iff.mp (mem_filter.mp (mem_filter.mp ht).1).1).card_eq
  simpa [mul_comm] using sum_le_sum count

def indexed (S : Finset V) (B : V → Finset (Triple V)) : Finset (Quad V) :=
  S.biUnion fun x => (B x).image (Prod.mk x)

omit [Fintype V] in
theorem indexedMem {B : V → Finset (Triple V)} {u : Triple V} :
    (x,u)∈indexed S B ↔ x∈S ∧ u∈B x := by
  simp [indexed]

omit [Fintype V] in
theorem indexedCard (S : Finset V) (B : V → Finset (Triple V)) :
    (indexed S B).card = ∑ x∈S, (B x).card := by
  unfold indexed
  rw [card_biUnion]
  · exact sum_congr rfl fun x _ => card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)
  · intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro z hi hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨v,_,e⟩ := mem_image.mp hj
    exact ne (Prod.mk.inj e).1.symm

def stars (D : Finset V) : Finset (Triple V) :=
  (D ×ˢ (D ×ˢ D)) \ D.image fun x => (x,x,x)

omit [Fintype V] in
theorem starMem {D : Finset V} (ha : a∈D) (hb : b∈D) (hc : c∈D)
    (diff : a≠b ∨ b≠c ∨ a≠c) : (a,b,c)∈stars D := by
  refine mem_sdiff.mpr ⟨mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hc⟩⟩,?_⟩
  intro bad
  obtain ⟨x,_,eq⟩ := mem_image.mp bad
  simp only [Prod.mk.injEq] at eq
  rcases eq with ⟨rfl,rfl,rfl⟩
  simp at diff

theorem cubeCount (d : ℕ) : d^3 = 6*(d+1).choose 3+d := by
  rw [show 6=(3:ℕ).factorial by decide,←Nat.descFactorial_eq_factorial_mul_choose]
  cases d with
  | zero => decide
  | succ d =>
    simp [Nat.descFactorial_succ]
    ring

omit [Fintype V] in
theorem starCount (D : Finset V) : (stars D).card = 6*(D.card+1).choose 3 := by
  have sub : (D.image fun x => (x,x,x)) ⊆ D ×ˢ (D ×ˢ D) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨hx,mem_product.mpr ⟨hx,hx⟩⟩
  have e := card_sdiff_add_card_eq_card sub
  rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),card_product,card_product,
    show D.card*(D.card*D.card)=D.card^3 by ring,cubeCount] at e
  exact Nat.add_right_cancel e

theorem transfer {z : Quad V} (mem : z∈indexed S (orders G S)) :
    undo G (swapIn G z) = z ∧
    swapIn G z ∈ indexed S (fun u => stars (nei G S u)) := by
  obtain ⟨x,a,b,c⟩ := z
  obtain ⟨xs,m⟩ := indexedMem.mp mem
  obtain ⟨T,hT,tri⟩ := mem_biUnion.mp m
  have e : T={a,b,c} := (mem_filter.mp tri).2
  subst T
  obtain ⟨h,meet⟩ := mem_filter.mp hT
  obtain ⟨cl,sub⟩ := mem_filter.mp h
  obtain ⟨ab,ac,bc⟩ := is3Clique_triple_iff.mp (mem_cliqueFinset_iff.mp cl)
  have as := sub (show a∈({a,b,c} : Finset V) by simp)
  have bs := sub (show b∈({a,b,c} : Finset V) by simp)
  have cs := sub (show c∈({a,b,c} : Finset V) by simp)
  have hit : G.Adj x a ∨ G.Adj x b ∨ G.Adj x c := by
    obtain ⟨u,hu,hx⟩ := Finset.not_disjoint_iff.mp meet
    simp only [mem_insert,mem_singleton] at hu
    rcases mem_insert.mp hx with eq|mem
    · subst u
      rcases hu with rfl|rfl|rfl
      · exact Or.inr (Or.inl ab)
      · exact Or.inl ab.symm
      · exact Or.inl ac.symm
    · have g := (mem_filter.mp mem).2
      rcases hu with rfl|rfl|rfl
      · exact Or.inl g
      · exact Or.inr (Or.inl g)
      · exact Or.inr (Or.inr g)
  refine ⟨undoSwap ab ac bc hit,?_⟩
  rw [swapIn]
  split
  next ha =>
    exact indexedMem.mpr ⟨as,starMem (mem_filter.mpr ⟨xs,ha.1.symm⟩)
      (mem_filter.mpr ⟨bs,ab⟩) (mem_filter.mpr ⟨cs,ac⟩) (Or.inr (Or.inl bc.ne))⟩
  next ha =>
    split
    next hb =>
      exact indexedMem.mpr ⟨bs,starMem (mem_filter.mpr ⟨as,ab.symm⟩)
        (mem_filter.mpr ⟨xs,hb.1.symm⟩) (mem_filter.mpr ⟨cs,bc⟩) (Or.inr (Or.inr ac.ne))⟩
    next hb =>
      have hc : G.Adj x c := by tauto
      exact indexedMem.mpr ⟨cs,starMem (mem_filter.mpr ⟨as,ac.symm⟩)
        (mem_filter.mpr ⟨bs,bc.symm⟩) (mem_filter.mpr ⟨xs,hc.symm⟩) (Or.inl ab.ne)⟩

theorem cheapVertex (G : SimpleGraph V) [DecidableRel G.Adj] (ne : S.Nonempty) :
    ∃ x∈S, (touched G S x).card ≤ ((nei G S x).card+1).choose 3 := by
  have inj : (indexed S (orders G S)).card ≤
      (indexed S (fun u => stars (nei G S u))).card := by
    refine card_le_card_of_injOn (swapIn G) (fun _ h => (transfer h).2) ?_
    intro u hu v hv e
    rw [←(transfer hu).1,←(transfer hv).1,e]
  rw [indexedCard,indexedCard] at inj
  simp_rw [starCount] at inj
  by_contra! all
  apply inj.not_gt
  exact sum_lt_sum_of_nonempty ne fun x hx => lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left (all x hx) (by decide : 0<6)) (orderCount G S x)

def score (k n : ℕ) := n/k*k.choose 3+(n%k).choose 3

theorem fullBlocks {k : ℕ} (hk : 0<k) (n q : ℕ) :
    score k (n+q*k)=q*k.choose 3+score k n := by
  rw [score,score,Nat.add_mul_div_right _ _ hk,Nat.add_mul_mod_self_right]
  ring

theorem partialBlock {k n : ℕ} (h : n < k) : score k n=n.choose 3 := by
  rw [score,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,zero_mul,zero_add]

theorem carry {k n j : ℕ} (hj : 0 < j) (le : j ≤ k) :
    score k n+j.choose 3 ≤ score k (n+j) := by
  have hk := hj.trans_le le
  let r := n%k
  have hr : r < k := Nat.mod_lt _ hk
  have add : r.choose 3+j.choose 3 ≤ score k (r+j) := by
    rcases lt_or_ge (r+j) k with small|big
    · rw [partialBlock small]
      by_cases z : r=0
      · rw [z];simp
      · have u := Audit.A3887.prove_claim_2 r j (r+j) (by omega) hj (by omega) le_rfl
        simpa using u
    · have eq : r+j=(r+j-k)+1*k := by omega
      rw [eq,fullBlocks hk,partialBlock (by omega : r+j-k < k),one_mul]
      by_cases z : r=0
      · rw [z,show j=k by omega]
        simp
      · exact Audit.A3887.prove_claim_2 r j k (by omega) hj (by omega) big
  have eq : n+j=r+j+n/k*k := by
    unfold r
    linarith [Nat.mod_add_div' n k]
  rw [eq,fullBlocks hk]
  exact (add_assoc _ _ _).trans_le (Nat.add_le_add_left add _)

theorem removeHood (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    (triangles G S).card ≤
      (triangles G (S \ hood G S x)).card+(touched G S x).card := by
  have sub : triangles G S ⊆ triangles G (S \ hood G S x) ∪ touched G S x := by
    intro U hu
    by_cases h : Disjoint U (hood G S x)
    · apply mem_union_left
      obtain ⟨cl,inc⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨cl,fun v hv => mem_sdiff.mpr
        ⟨inc hv,Finset.disjoint_left.mp h hv⟩⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨hu,h⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

theorem allSubsets (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (degrees : ∀ x, G.degree x ≤ d) (S : Finset V) :
    (triangles G S).card ≤ score (d+1) S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases zero : S=∅
    · have eq : triangles G S=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro U h
        obtain ⟨cl,sub⟩ := mem_filter.mp h
        have bound := card_le_card sub
        rw [zero,card_empty,(mem_cliqueFinset_iff.mp cl).card_eq] at bound
        omega
      rw [eq,card_empty];exact Nat.zero_le _
    obtain ⟨x,hx,cheap⟩ := cheapVertex G (nonempty_iff_ne_empty.mpr zero)
    have sub : hood G S x ⊆ S := insert_subset hx (filter_subset _ _)
    have ne : (hood G S x).Nonempty := ⟨x,mem_insert_self _ _⟩
    have fewer := ih (S \ hood G S x) (sdiff_ssubset sub ne)
    have card : (hood G S x).card = (nei G S x).card+1 := by
      apply card_insert_of_notMem
      intro h
      exact (mem_filter.mp h).2.ne rfl
    have le : (hood G S x).card ≤ d+1 := by
      rw [card]
      apply Nat.succ_le_succ
      apply le_trans _ (degrees x)
      rw [←card_neighborFinset_eq_degree]
      exact card_le_card (fun y hy => (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2)
    rw [←card] at cheap
    refine (removeHood G S x).trans ((Nat.add_le_add fewer cheap).trans ?_)
    exact (carry (card_pos.mpr ne) le).trans_eq
      (congrArg (score (d+1)) (card_sdiff_add_card_eq_card sub))

theorem prove_claim_3 : Audit.A3887.claim_3 := by
  intro n d _ _ G dec h
  simpa [triangles,score] using allSubsets G h univ

end Sub.S8078
