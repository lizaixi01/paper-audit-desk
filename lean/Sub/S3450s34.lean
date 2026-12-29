import Mathlib
import Audit.A3450
import Audit.A3450s34

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s34

open Audit.A3450 Audit.A3450s34 Finset
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {k : ℕ}

private theorem ceil34 (n : ℕ) (hk : 0 < k) :
    Nat.ceil ((n:ℝ) / (k:ℝ)) = (n+k-1)/k := by
  rw [← Nat.ceilDiv_eq_add_pred_div]
  apply eq_of_forall_ge_iff
  intro t
  rw [Nat.ceil_le,div_le_iff₀ (by exact_mod_cast hk : (0:ℝ) < k),ceilDiv_le_iff_le_mul hk,mul_comm k]
  exact_mod_cast Iff.rfl

private theorem ordered34 (F : Finset (Sym2 V)) (R : V → V → Prop)
    (eq : ∀ x y, R x y ↔ s(x,y) ∈ F) (hn : ∀ x, ¬ R x x) :
    (claim1OrderedEdgeCount R : ℝ) / 2 = (F.card : ℝ) := by
  classical
  let D := (univ : Finset (V × V)).filter fun p => R p.1 p.2
  let f := fun p : V × V => s(p.1,p.2)
  have maps : Set.MapsTo f (↑D) (↑F) :=
    fun p hp => (eq _ _).mp (mem_filter.mp hp).2
  have two (z : Sym2 V) (hz : z ∈ F) : (D.filter fun p => f p = z).card = 2 := by
    induction z using Sym2.inductionOn with
    | _ x y =>
      have ne : x ≠ y := by
        rintro rfl
        exact hn x ((eq _ _).mpr hz)
      have e : (D.filter fun p => f p = s(x,y)) = {(x,y),(y,x)} := by
        ext ⟨a,b⟩
        simp only [D,mem_filter,mem_univ,true_and,eq,f,mem_insert,mem_singleton,Prod.mk.injEq]
        constructor
        · exact fun h => Sym2.eq_iff.mp h.2
        · intro t
          have m := Sym2.eq_iff.mpr t
          exact ⟨m.symm ▸ hz,m⟩
      rw [e];simp [ne]
  have d := card_eq_sum_card_fiberwise maps
  rw [sum_congr rfl two,sum_const,smul_eq_mul] at d
  change (D.card : ℝ) / 2 = _
  rw [d]
  push_cast
  ring

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem has34 (A B : Finset V) :
    (edgesBetween G A B).Nonempty ↔ claim1HasEdgeBetween G.Adj A B := by
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨a,x,hx,y,hy,rfl⟩ := mem_filter.mp he
    exact ⟨_,hx,_,hy,(G.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp a)⟩
  · rintro ⟨x,hx,y,hy,t⟩
    exact ⟨s(x,y),mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr t),x,hx,y,hy,rfl⟩⟩

private theorem tri34 (U : Fin k → Finset V) (h i j : Fin k) :
    ((U h ×ˢ (U i ×ˢ U j)).filter
      (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2)).card =
      claim1TriangleCount G.Adj U h i j := by
  rw [claim1TriangleCount]
  congr 1
  ext a
  simp [and_assoc]

private noncomputable def del34 (U : Fin k → Finset V) (P : Finset (Fin k × Fin k)) :=
  P.biUnion (fun q => edgesBetween G (U q.1) (U q.2))

private theorem blocks34 (U : Fin k → Finset V) (P : Finset (Fin k × Fin k)) (x y : V) :
    s(x,y) ∈ del34 G U P ↔ G.Adj x y ∧
      ∃ p q, ((p,q) ∈ P ∨ (q,p) ∈ P) ∧ x ∈ U p ∧ y ∈ U q := by
  constructor
  · intro h
    obtain ⟨⟨p,q⟩,a,t⟩ := mem_biUnion.mp h
    obtain ⟨b,u,hu,v,hv,m⟩ := mem_filter.mp t
    refine ⟨G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp b),?_⟩
    rcases Sym2.eq_iff.mp m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨p,q,Or.inl a,hu,hv⟩
    · exact ⟨q,p,Or.inr a,hv,hu⟩
  · rintro ⟨a,p,q,b,hx,hy⟩
    have h := SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr a)
    rcases b with b|b
    · exact mem_biUnion.mpr ⟨(p,q),b,mem_filter.mpr ⟨h,x,hx,y,hy,rfl⟩⟩
    · exact mem_biUnion.mpr ⟨(q,p),b,mem_filter.mpr ⟨h,y,hy,x,hx,Sym2.eq_swap⟩⟩

private def rel34 (a : ℝ) (K n : ℕ) (G : SimpleGraph V) : Prop :=
      ∃ (k : ℕ) (part : Fin k → Finset V)
        (E : V → V → Prop),
        1 ≤ k ∧ k ≤ K ∧
        (∀ p q : Fin k, p ≠ q →
          ∀ x : V, x ∈ part p → x ∈ part q → False) ∧
        (∀ x : V, ∃ p : Fin k, x ∈ part p) ∧
        (∀ p : Fin k,
          (part p).card = n / k ∨
          (part p).card = (n + k - 1) / k) ∧
        (∀ x y : V, E x y ↔ E y x) ∧
        (∀ x : V, ¬ E x x) ∧
        (claim1OrderedEdgeCount E : ℝ) / 2 ≤ a * (n : ℝ) ^ 2 ∧
        claim1IsUnionOfBlockPairs G part E ∧
        (∀ p : Fin k, ∀ x y : V,
          x ∈ part p → y ∈ part p → G.Adj x y → E x y) ∧
        (let G' : V → V → Prop :=
            (fun x y => G.Adj x y ∧ ¬ E x y);
          ∀ p q r : Fin k,
            claim1HasEdgeBetween G' (part p) (part q) →
            claim1HasEdgeBetween G' (part q) (part r) →
            claim1HasEdgeBetween G' (part p) (part r) →
            (claim1TriangleCount G' part p q r : ℝ) ≥
              a ^ 3 * ((part p).card : ℝ) * ((part q).card : ℝ) *
                ((part r).card : ℝ) / 128)


private theorem move34 {a : ℝ} {K n : ℕ} (e : W ≃ V)
    (h : rel34 a K n (SimpleGraph.comap e G)) : rel34 a K n G := by
  classical
  obtain ⟨k,U,R,hk,hK,dis,cov,sz,sy,lo,num,⟨C,cs,u⟩,inside,t⟩ := h
  let A := fun i => (U i).map e.toEmbedding
  let F := fun x y => R (e.symm x) (e.symm y)
  have ge (x y : V) : (SimpleGraph.comap e G).Adj (e.symm x) (e.symm y) ↔ G.Adj x y := by
    simp [SimpleGraph.comap_adj]
  have card (i) : (A i).card = (U i).card := card_map _
  have ma (i x) : x ∈ A i ↔ e.symm x ∈ U i := mem_map_equiv
  refine ⟨k,A,F,hk,hK,?_,?_,?_,fun _ _ => sy _ _,fun _ => lo _,?_,⟨C,cs,?_⟩,?_,?_⟩
  · intro p q ne x s r
    exact dis p q ne _ ((ma _ _).mp s) ((ma _ _).mp r)
  · intro x
    obtain ⟨i,hi⟩ := cov (e.symm x)
    exact ⟨i,(ma _ _).mpr hi⟩
  · intro i;rw [card]; exact sz i
  · have z : claim1OrderedEdgeCount F = claim1OrderedEdgeCount R := by
      unfold claim1OrderedEdgeCount
      apply card_equiv (e.symm.prodCongr e.symm)
      intro x
      simp only [mem_filter,mem_univ,true_and]
      rfl
    rw [z];exact num
  · intro x y
    simpa only [ma,ge] using u (e.symm x) (e.symm y)
  · intro i x y hx hy t
    exact inside i _ _ ((ma _ _).mp hx) ((ma _ _).mp hy) ((ge x y).mpr t)
  · let L := fun x y => G.Adj x y ∧ ¬ F x y
    let M := fun x y => (SimpleGraph.comap e G).Adj x y ∧ ¬ R x y
    have eq (x y) : L x y ↔ M (e.symm x) (e.symm y) := and_congr (ge x y).symm Iff.rfl
    have r (i j) : claim1HasEdgeBetween L (A i) (A j) → claim1HasEdgeBetween M (U i) (U j) := by
      rintro ⟨x,hx,y,hy,z⟩
      exact ⟨_,(ma _ _).mp hx,_,(ma _ _).mp hy,(eq _ _).mp z⟩
    intro _ p q l b c d
    have z : claim1TriangleCount L A p q l = claim1TriangleCount M U p q l := by
      unfold claim1TriangleCount
      apply card_equiv (e.symm.prodCongr (e.symm.prodCongr e.symm))
      intro x
      simp only [mem_filter,mem_univ,true_and,ma,eq,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd]
    change (claim1TriangleCount L A p q l : ℝ) ≥ _
    rw [z,card,card,card]
    exact t p q l (r _ _ b) (r _ _ c) (r _ _ d)

private theorem forward34 (T : Audit.A3450.claim_34) : Audit.A3450s34.claim_1 := by
  classical
  intro a ha
  obtain ⟨K,hK,h⟩ := T a ha
  refine ⟨K,?_⟩
  intro n G
  obtain ⟨k,U,P,hk,kK,u,sz,diag,bnd,t⟩ := h (Fin n) G
  let E := del34 G U P
  let F := fun x y => s(x,y) ∈ E
  have opt (x) : ¬ F x x := by
    intro z
    exact ((blocks34 G U P x x).mp z).1.ne rfl
  have cnt := ordered34 E F (fun _ _ => Iff.rfl) opt
  refine ⟨k,U,F,hk,kK,?_,fun x => (u x).exists,?_,?_,opt,?_,?_,?_,?_⟩
  · intro p q ne x hx hy
    exact ne ((u x).unique hx hy)
  · intro i
    simpa only [Fintype.card_fin,Nat.floor_div_eq_div,ceil34 _ hk] using sz i
  · intro x y
    unfold F
    rw [Sym2.eq_swap (a := x) (b := y)]
  · rw [cnt]
    rw [Fintype.card_fin] at bnd
    exact bnd
  · exact ⟨fun i j => (i,j) ∈ P ∨ (j,i) ∈ P,fun _ _ v => v.symm,blocks34 G U P⟩
  · intro p x y hx hy e
    exact (blocks34 G U P _ _).mpr ⟨e,p,p,Or.inl (diag p),hx,hy⟩
  · let D := G.deleteEdges (↑E)
    have q : D.Adj = (fun x y => G.Adj x y ∧ ¬ F x y) := by
      funext x y
      exact propext SimpleGraph.deleteEdges_adj
    have v := t D (fun _ _ => SimpleGraph.deleteEdges_adj)
    dsimp only
    rw [← q]
    intro p r s e f g
    have w := v p r s ((has34 D _ _).mpr e) ((has34 D _ _).mpr f) ((has34 D _ _).mpr g)
    rw [tri34 D U] at w
    exact w

private theorem back34 (T : Audit.A3450s34.claim_1) : Audit.A3450.claim_34 := by
  classical
  intro a ha
  obtain ⟨K,h⟩ := T a ha
  have pos : 0 < K := by
    obtain ⟨k,_,_,hk,hK,_⟩ := h 1 ⊥
    exact le_trans hk hK
  refine ⟨K,pos,?_⟩
  intro V _ _ G _
  let e := (Fintype.equivFin V).symm
  have r : rel34 a K (Fintype.card V) G := move34 G e (h _ _)
  obtain ⟨k,U,R,hk,hK,dis,cov,sz,sy,lo,num,⟨C,cs,u⟩,inside,t⟩ := r
  let P := (univ : Finset (Fin k × Fin k)).filter fun p => C p.1 p.2 ∨ p.1 = p.2
  have diag (i) : (i,i) ∈ P := mem_filter.mpr ⟨mem_univ _,Or.inr rfl⟩
  have eq (x y : V) : R x y ↔ s(x,y) ∈ del34 G U P := by
    rw [blocks34]
    constructor
    · intro hr
      obtain ⟨ag,i,j,hc,hx,hy⟩ := (u x y).mp hr
      exact ⟨ag,i,j,Or.inl (mem_filter.mpr ⟨mem_univ _,Or.inl hc⟩),hx,hy⟩
    · rintro ⟨ag,i,j,p,hx,hy⟩
      have d : C i j ∨ i = j := by
        rcases p with p|p
        · exact (mem_filter.mp p).2
        · exact ((mem_filter.mp p).2).imp (cs _ _) Eq.symm
      rcases d with d|rfl
      · exact (u x y).mpr ⟨ag,i,j,d,hx,hy⟩
      · exact inside i x y hx hy ag
  refine ⟨k,U,P,hk,hK,?_,?_,diag,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := cov x
    exact ⟨i,hi,fun j hj => by by_contra n;exact dis j i n x hj hi⟩
  · intro i
    rw [Nat.floor_div_eq_div,ceil34 _ hk]
    exact sz i
  · refine ⟨?_,?_⟩
    · rw [ordered34 _ R eq lo] at num
      exact num
    · intro D _ hd p q l b c d
      have e' : D.Adj = (fun x y => G.Adj x y ∧ ¬ R x y) := by
        funext x y
        rw [eq]
        exact propext (hd _ _)
      rw [tri34 D]
      have j := (has34 D _ _).mp b
      have m := (has34 D _ _).mp c
      have w := (has34 D _ _).mp d
      rw [e'] at j m w ⊢
      exact t p q l j m w

theorem solution : Audit.A3450.claim_34 ↔ Audit.A3450s34.claim_1 := by
  exact ⟨forward34,back34⟩

end Sub.S3450s34
