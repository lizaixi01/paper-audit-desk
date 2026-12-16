import Audit.A4292
import Audit.A4292s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4382

open Audit.A4292.Friedman0405020LateReadback Audit.A4292s18
open scoped ENNReal Classical
open Set

variable {V E : Type}

def intoRoads (G : DirectedVLG V E) : Roads V E :=
  ⟨G.origin,G.destination,G.length,G.positive⟩

def intoGraph (G : Roads V E) : DirectedVLG V E :=
  ⟨G.src,G.dst,G.len,G.positive⟩

theorem run_eq (G : DirectedVLG V E) (u v : V) (es : List E) :
    G.isWalk u es v ↔ runs (intoRoads G) u v es := by
  induction es generalizing u with
  | nil => simp [DirectedVLG.isWalk,runs]
  | cons e l ih =>
    rw [DirectedVLG.isWalk,runs,ih]
    rfl

theorem walks_match (G : DirectedVLG V E) (u v : V) (k : ℕ) :
    G.walkCount u v k = walkCount (intoRoads G) u v k := by
  have p : (fun l => G.isWalk u l v ∧ (l.map G.length).sum = k) =
      (fun l => runs (intoRoads G) u v l ∧ walkSize (intoRoads G) l = k) := by
    funext l
    exact propext (and_congr (run_eq G _ _ _) Iff.rfl)
  unfold DirectedVLG.walkCount walkCount
  rw [p]

theorem strong_eq (G : DirectedVLG V E) :
    G.stronglyConnected ↔ strong (intoRoads G) := by
  unfold DirectedVLG.stronglyConnected strong
  simp only [run_eq]

theorem on_countable (h : Audit.A4292s18.claim_1) : Audit.A4292.claim_18 := by
  intro V E _ _ G c v r s
  rw [walks_match,walks_match,walks_match]
  exact h _ _ _ ((strong_eq G).mp c) v r s

abbrev Trails (G : Roads V E) (v : V) (k : ℕ) :=
  {l : List E // runs G v v l ∧ walkSize G l = k}

def vertices (G : Roads V E) (v : V) (S : Set E) :=
  insert v ((G.src '' S) ∪ (G.dst '' S))

def traces (A : Set V) (p : V → V → List E) :=
  ⋃ u ∈ A, ⋃ w ∈ A, {e | e ∈ p u w}

theorem countable_hull (G : Roads V E) (hg : strong G) (v : V) (S : Set E)
    (hs : S.Countable) :
    ∃ A : Set E, S ⊆ A ∧ A.Countable ∧
      ∀ u ∈ vertices G v A, ∀ w ∈ vertices G v A,
        ∃ p, runs G u w p ∧ ∀ e ∈ p, e ∈ A := by
  unfold strong at hg
  choose path hp using hg
  let X : ℕ → Set E := fun n => Nat.rec S
    (fun _ a => a ∪ traces (vertices G v a) path) n
  have step (n : ℕ) : X (n+1) = X n ∪ traces (vertices G v (X n)) path := rfl
  have mx : Monotone X :=
    monotone_nat_of_le_succ fun n => (show X n ⊆ X (n+1) by rw [step];exact subset_union_left)
  have count (n) : (X n).Countable := by
    induction n with
    | zero => exact hs
    | succ n ih =>
      have vc : (vertices G v (X n)).Countable := ((ih.image _).union (ih.image _)).insert _
      rw [step]
      exact ih.union (vc.biUnion fun u _ => vc.biUnion fun w _ => (path u w).finite_toSet.countable)
  let A := ⋃ n, X n
  refine ⟨A,subset_iUnion X 0,countable_iUnion count,?_⟩
  have stage (u) (hu : u ∈ vertices G v A) : ∃ m, u ∈ vertices G v (X m) := by
    rcases hu with rfl | (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · exact ⟨0,mem_insert _ _⟩
    · obtain ⟨m,hm⟩ := mem_iUnion.mp he
      exact ⟨m,.inr (.inl ⟨_,hm,rfl⟩)⟩
    obtain ⟨m,hm⟩ := mem_iUnion.mp he
    exact ⟨m,.inr (.inr ⟨_,hm,rfl⟩)⟩
  have vc : Monotone (fun n => vertices G v (X n)) :=
    fun _ _ le => insert_subset_insert (union_subset_union
      (image_mono (mx le)) (image_mono (mx le)))
  intro u hu w hw
  obtain ⟨i,hi⟩ := stage u hu
  obtain ⟨j,hj⟩ := stage w hw
  refine ⟨path u w,hp u w,fun e he => mem_iUnion.mpr ⟨max i j+1,?_⟩⟩
  rw [step]
  exact .inr (mem_iUnion₂.mpr ⟨u,vc (le_max_left i j) hi,
    mem_iUnion₂.mpr ⟨w,vc (le_max_right i j) hj,he⟩⟩)

def onEdges (G : Roads V E) (v : V) (S : Set E) : Roads (vertices G v S) S where
  src e := ⟨G.src e,.inr (.inl ⟨e,e.property,rfl⟩)⟩
  dst e := ⟨G.dst e,.inr (.inr ⟨e,e.property,rfl⟩)⟩
  len e := G.len e
  positive e := G.positive e

def baseV (G : Roads V E) (v : V) (S : Set E) : vertices G v S := ⟨v,mem_insert _ _⟩

theorem run_on (G : Roads V E) (v : V) (S : Set E)
    (a b : vertices G v S) (p : List S) :
    runs (onEdges G v S) a b p ↔ runs G a.val b.val (p.map Subtype.val) := by
  induction p generalizing a with
  | nil => simp [runs,Subtype.ext_iff]
  | cons e p ih =>
    simp only [runs,List.map_cons,ih,Subtype.ext_iff]
    rfl

theorem size_on (G : Roads V E) (v : V) (S : Set E) (p : List S) :
    walkSize (onEdges G v S) p = walkSize G (p.map Subtype.val) := by
  rw [walkSize,walkSize,List.map_map]
  rfl

theorem lift_list (S : Set E) (l : List E) (h : ∀ e ∈ l, e ∈ S) :
    ∃ p : List S, p.map Subtype.val = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons e t ih =>
    obtain ⟨p,hp⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨⟨e,h e List.mem_cons_self⟩::p,by rw [List.map_cons,hp]⟩

def back (G : Roads V E) (v : V) (S : Set E) (k : ℕ)
    (p : Trails (onEdges G v S) (baseV G v S) k) : Trails G v k :=
  ⟨p.val.map Subtype.val,(run_on _ _ _ _ _ _).mp p.property.1,
    (size_on G v S p.val).symm.trans p.property.2⟩

theorem back_inj (G : Roads V E) (v : V) (S : Set E) (k : ℕ) :
    Function.Injective (back G v S k) := by
  intro p q e
  apply Subtype.ext
  apply (List.map_injective_iff.mpr (Subtype.val_injective (p := fun x => x ∈ S)))
  exact congrArg (fun z : Trails G v k => z.val) e

theorem sub_bound (G : Roads V E) (v : V) (S : Set E) (k : ℕ) :
    walkCount (onEdges G v S) (baseV G v S) (baseV G v S) k ≤ walkCount G v v k :=
  tsum_comp_le_tsum_of_injective (back_inj G v S k) (fun _ => 1)

theorem carries_all (G : Roads V E) (v : V) (S : Set E) (k : ℕ)
    (s : Finset (Trails G v k)) (hs : ∀ p ∈ s, ∀ e ∈ p.val, e ∈ S) :
    (∑ _p ∈ s, (1 : ℝ≥0∞)) ≤ walkCount (onEdges G v S) (baseV G v S) (baseV G v S) k := by
  have lift (p : ↥s) : ∃ q, back G v S k q = p.val := by
    obtain ⟨l,hl⟩ := lift_list S p.val.val (hs p.val p.property)
    refine ⟨⟨l,(run_on _ _ _ _ _ _).mpr ?_,?_⟩,Subtype.ext hl⟩
    · rw [hl]; exact p.val.property.1
    · rw [size_on,hl]; exact p.val.property.2
  choose f h using lift
  have inj : Function.Injective f := fun a b he =>
    Subtype.ext ((h a).symm.trans ((congrArg (back G v S k) he).trans (h b)))
  rw [← Finset.sum_attach]
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective inj (fun _ => 1))
  exact sum_le_tsum _

theorem via_subgraphs (h : Audit.A4292.claim_18) : Audit.A4292s18.claim_1 := by
  intro V E G conn v a b
  change (∑' _ : Trails G v (a+b), (1 : ℝ≥0∞)) ≤ _
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let S := ⋃ p ∈ (s : Set (Trails G v (a+b))), {e | e ∈ p.val}
  have cs : S.Countable := s.finite_toSet.countable.biUnion
    fun p _ => p.val.finite_toSet.countable
  obtain ⟨A,sub,ca,cl⟩ := countable_hull G conn v S cs
  have cv : (vertices G v A).Countable := ((ca.image _).union (ca.image _)).insert _
  let _ := ca.to_subtype
  let _ := cv.to_subtype
  have inc : ∀ p ∈ s, ∀ e ∈ p.val, e ∈ A :=
    fun p hp e he => sub (mem_iUnion₂.mpr ⟨p,hp,he⟩)
  let H := onEdges G v A
  have hc : strong H := by
    intro x y
    obtain ⟨p,hp,hq⟩ := cl _ x.property _ y.property
    obtain ⟨q,eq⟩ := lift_list A p hq
    exact ⟨q,(run_on G v A _ _ _).mpr (by rw [eq]; exact hp)⟩
  have hs := h _ _ (intoGraph H) ((strong_eq _).mpr hc) (baseV G v A) a b
  rw [walks_match,walks_match,walks_match] at hs
  exact (carries_all G v A _ s inc).trans
    (hs.trans (mul_le_mul' (sub_bound G v A a) (sub_bound G v A b)))

theorem solution : Audit.A4292.claim_18 ↔ Audit.A4292s18.claim_1 :=
  ⟨via_subgraphs,on_countable⟩

end Sub.S4382
