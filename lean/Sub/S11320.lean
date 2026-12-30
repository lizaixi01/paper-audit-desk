import Mathlib
import Audit.A7273

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11320

open scoped Classical
open Audit.A7273

def arcs {V : Type} (G : SimpleGraph V) : Set (V × V) := {e | G.Adj e.1 e.2}

open SimpleGraph
variable {V : Type} {G : SimpleGraph V}
theorem erase_iff {T : Set V} {x y : V} :
    (outside G T).Adj x y ↔ x ∉ T ∧ y ∉ T ∧ G.Adj x y := by
  rw [outside,keep,SimpleGraph.fromRel_adj]
  exact ⟨fun h => h.2.elim id (fun e => ⟨e.2.1,e.1,e.2.2.symm⟩),
    fun h => ⟨h.2.2.ne, Or.inl h⟩⟩
theorem pairEq {n : ℕ} (e : Edge n) (a b : Fin n) :
    pairEdge e a b ↔ (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1) := by
  rcases e with ⟨r,s⟩
  simp only [pairEdge,Prod.mk.injEq]
  grind

open SimpleGraph

variable {n d : ℕ} {G : Net n} {o : Fin n} {l : ℕ}
  {u : Swap n} {i j : Edge n} {x y : Fin n}

/-- Order the boundary indices for the conditional exposure in the last part of the proof. -/
noncomputable def rankEdge (i : Edge n) : ℕ := (Fintype.equivFin (Edge n) i).val

theorem rankInj : Function.Injective (rankEdge (n := n)) := by
  intro i j h
  exact (Fintype.equivFin (Edge n)).injective (Fin.ext h)

def picks (u : Swap n) (i : Edge n) : Set (Fin n) := {u.b i,u.c i}

/-- Include the one-neighbourhoods of the original endpoints and all earlier sampled endpoints. This covers the first two bad classes and oriented repeats. -/
noncomputable def forbiddenAt (u : Swap n) (i j : Edge n) : Set (Fin n) :=
  ballV u.G j.1 1 ∪ ballV u.G j.2 1 ∪
    (if rankEdge j < rankEdge i then picks u j else ∅)

noncomputable def restrictedSites (u : Swap n) (i : Edge n) : Set (Fin n) :=
  ⋃ j ∈ u.B, forbiddenAt u i j

def collision (u : Swap n) (i : Edge n) : Prop :=
  ∃ x ∈ picks u i, x ∈ restrictedSites u i

def hits (u : Swap n) := {i ∈ u.B | collision u i}
def cleanDraw (u : Swap n) := {i ∈ u.B | ¬ collision u i}

theorem earlierTips (hi : i ∈ cleanDraw u) (hj : j ∈ u.B)
    (hr : rankEdge j < rankEdge i) (hx : x ∈ picks u i) : x ∉ picks u j := by
  intro h
  refine hi.2 ⟨x,hx,Set.mem_iUnion₂.mpr ⟨j,hj,Or.inr ?_⟩⟩
  simpa only [hr,ite_true] using h

theorem noSharedTips (hi : i ∈ cleanDraw u) (hj : j ∈ cleanDraw u) (hne : i ≠ j)
    (hx : x ∈ picks u i) : x ∉ picks u j := by
  rcases lt_or_gt_of_ne (show rankEdge i ≠ rankEdge j from fun h => hne (rankInj h)) with h|h
  · exact fun a => earlierTips hj hi.1 h a hx
  · exact earlierTips hi hj.1 h hx

theorem noSeed (hi : i ∈ cleanDraw u) (hj : j ∈ u.B) (hx : x ∈ picks u i) :
    x ≠ j.1 ∧ x ≠ j.2 ∧ ¬u.G.Adj j.1 x ∧ ¬u.G.Adj j.2 x := by
  have h1 : x ∉ ballV u.G j.1 1 := fun h => hi.2 ⟨x,hx,
    Set.mem_iUnion₂.mpr ⟨j,hj,Or.inl (Or.inl h)⟩⟩
  have h2 : x ∉ ballV u.G j.2 1 := fun h => hi.2 ⟨x,hx,
    Set.mem_iUnion₂.mpr ⟨j,hj,Or.inl (Or.inr h)⟩⟩
  simp only [ballV,Set.mem_ofPred_eq,Nat.cast_one,SimpleGraph.edist_le_one_iff_adj_or_eq] at h1 h2
  exact ⟨fun e => h1 (.inr e.symm),fun e => h2 (.inr e.symm),fun e => h1 (.inl e),fun e => h2 (.inl e)⟩

theorem chosenAdj (hu : u.valid) (hj : j ∈ u.B) :
    u.b j ∉ u.T ∧ u.c j ∉ u.T ∧ u.G.Adj (u.b j) (u.c j) :=
  erase_iff.mp (hu.1 j hj)

theorem cleanFour (hu : u.valid) (hi : i ∈ cleanDraw u) : (u.support i).ncard = 4 := by
  have ha := hi.1.1.ne
  have hb := noSeed hi hi.1 (show u.b i ∈ picks u i by simp [picks])
  have hc := noSeed hi hi.1 (show u.c i ∈ picks u i by simp [picks])
  have he := (chosenAdj hu hi.1).2.2.ne
  have hl : [i.1,i.2,u.b i,u.c i].Nodup := by simp; grind
  have hcard := List.toFinset_card_of_nodup hl
  have hset : (u.support i).toFinset = [i.1,i.2,u.b i,u.c i].toFinset := by
    ext x
    rw [Set.mem_toFinset,List.mem_toFinset]
    simp [Swap.support]
  rw [Set.ncard_eq_toFinset_card',hset,hcard]
  rfl

theorem cleanInduced (hu : u.valid) (hi : i ∈ cleanDraw u) (hx : x ∈ u.support i)
    (hy : y ∈ u.support i) : u.G.Adj x y ↔ pairEdge i x y ∨ pairEdge (u.s i) x y := by
  have h1 := hi.1.1
  have h2 := (chosenAdj hu hi.1).2.2
  have hb := noSeed hi hi.1 (show u.b i ∈ picks u i by simp [picks])
  have hc := noSeed hi hi.1 (show u.c i ∈ picks u i by simp [picks])
  have hx1 : ¬u.G.Adj (u.b i) i.1 := fun h => hb.2.2.1 h.symm
  have hx2 : ¬u.G.Adj (u.b i) i.2 := fun h => hb.2.2.2 h.symm
  have hy1 : ¬u.G.Adj (u.c i) i.1 := fun h => hc.2.2.1 h.symm
  have hy2 : ¬u.G.Adj (u.c i) i.2 := fun h => hc.2.2.2 h.symm
  change _ ↔ pairEdge i x y ∨ pairEdge (u.b i,u.c i) x y
  simp only [Swap.support,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  simp only [pairEq]
  constructor
  · intro h
    have hn := h.ne
    grind
  · rintro ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩))
    · exact h1
    · exact h1.symm
    · exact h2
    · exact h2.symm

/-- Each hit can spoil earlier choices through at most its two sampled endpoints, including the shared-inner-endpoint case of class A₃. -/
def victim (u : Swap n) (j : Edge n) (x : Fin n) : Set (Edge n) :=
  {i ∈ cleanDraw u | x ∈ picks u i ∨ (i.1 = j.1 ∧ x = i.2)}

theorem singleVictim (u : Swap n) (j : Edge n) (x : Fin n) : (victim u j x).ncard ≤ 1 := by
  apply (Set.ncard_le_one (by toFinite_tac)).mpr
  intro i hi k hk
  by_contra hn
  rcases hi with ⟨a,ha|⟨ha,ha'⟩⟩ <;> rcases hk with ⟨b,hb|⟨hb,hb'⟩⟩
  · exact noSharedTips a b hn ha hb
  · exact (noSeed a b.1 ha).2.1 hb'
  · exact (noSeed b a.1 hb).2.1 ha'
  · exact hn (Prod.ext (ha.trans hb.symm) (ha'.symm.trans hb'))

theorem spoiled (hu : u.valid) (hi : i ∈ cleanDraw u) (hj : j ∈ u.B) (hn : i ≠ j)
    (hbad : 1 < (u.support i ∩ u.support j).ncard) :
    j ∈ hits u ∧ (i ∈ victim u j (u.b j) ∨ i ∈ victim u j (u.c j)) := by
  obtain ⟨x,hx,y,hy,hne⟩ := (Set.one_lt_ncard (by toFinite_tac)).mp hbad
  have hpair : ∃ z ∈ picks u j, z ∈ picks u i ∨ (i.1 = j.1 ∧ z = i.2) := by
    by_cases h : ∃ z ∈ picks u j, z ∈ picks u i
    · obtain ⟨z,hj',hi'⟩ := h
      exact ⟨z,hj',.inl hi'⟩
    have hm : ∀ z ∈ u.support i ∩ u.support j, z = i.1 ∨ z = i.2 := by
      intro z hz
      by_contra! hzz
      have hp : z ∈ picks u i := by
        have hv := hz.1
        simp only [Swap.support,Set.mem_insert_iff,Set.mem_singleton_iff] at hv
        simp only [picks,Set.mem_insert_iff,Set.mem_singleton_iff]
        tauto
      have h0 := noSeed hi hj hp
      have hv := hz.2
      simp only [Swap.support,Set.mem_insert_iff,Set.mem_singleton_iff] at hv
      exact h ⟨z,by simp only [picks,Set.mem_insert_iff,Set.mem_singleton_iff];tauto,hp⟩
    have hhx := hm x hx
    have hhy := hm y hy
    have h1 : i.1 ∈ u.support j := by grind
    have h2 : i.2 ∈ u.support j := by grind
    have hout := chosenAdj hu hj
    have hc : i.1 ∈ u.T := hi.1.2.1
    have hd : j.2 ∉ u.T := hj.2.2
    have hd' : i.2 ∉ u.T := hi.1.2.2
    have he : j.1 ∈ u.T := hj.2.1
    simp only [Swap.support,Set.mem_insert_iff,Set.mem_singleton_iff] at h1 h2
    have hh : i.1 = j.1 := by grind
    have h2ne : i.2 ≠ j.2 := fun e => hn (Prod.ext hh e)
    refine ⟨i.2,?_,Or.inr ⟨hh,rfl⟩⟩
    simp only [picks,Set.mem_insert_iff,Set.mem_singleton_iff]
    grind
  obtain ⟨z,hz,hz'⟩ := hpair
  have hhit : j ∈ hits u := by
    refine ⟨hj,?_⟩
    by_contra h
    have hclean : j ∈ cleanDraw u := ⟨hj,h⟩
    rcases hz' with h'|⟨_,h'⟩
    · exact noSharedTips hi hclean hn h' hz
    · exact (noSeed hclean hi.1 hz).2.1 h'
  refine ⟨hhit,?_⟩
  simp only [picks,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl
  · exact .inl ⟨hi,hz'⟩
  · exact .inr ⟨hi,hz'⟩

theorem lossCovered (hu : u.valid) :
    u.B \ u.W ⊆ hits u ∪ ⋃ j ∈ hits u, (victim u j (u.b j) ∪ victim u j (u.c j)) := by
  intro i h
  by_cases hh : collision u i
  · exact .inl ⟨h.1,hh⟩
  have hi : i ∈ cleanDraw u := ⟨h.1,hh⟩
  have he : ¬∀ j ∈ u.B, j ≠ i → (u.support i ∩ u.support j).ncard ≤ 1 :=
    fun hj => h.2 ⟨h.1,cleanFour hu hi,fun _ hx _ hy => cleanInduced hu hi hx hy,hj⟩
  push Not at he
  obtain ⟨j,hj,hne,hbad⟩ := he
  obtain ⟨hit,rel⟩ := spoiled hu hi hj (Ne.symm hne) hbad
  exact .inr (Set.mem_iUnion₂.mpr ⟨j,hit,rel⟩)

/-- Charge a lost edge to its own hit or to one of the two endpoints of another hit. This gives the factor three in the paper. -/
theorem discardBound (hu : u.valid) : u.mu ≤ u.nu + 3 * (hits u).ncard := by
  have hsub : u.W ⊆ u.B := fun _ h => h.1
  have hl := Set.ncard_le_ncard (lossCovered hu)
  have hb : (⋃ j ∈ hits u, (victim u j (u.b j) ∪ victim u j (u.c j))).ncard ≤
       2 * (hits u).ncard := by
    let S := hits u
    have hf := Set.toFinite S
    have hh := hf.ncard_biUnion_le (fun j => victim u j (u.b j) ∪ victim u j (u.c j))
    rw [finsum_mem_eq_finite_toFinset_sum _ hf] at hh
    apply hh.trans
    calc
      _ ≤ ∑ _ ∈ hf.toFinset, 2 := by
        apply Finset.sum_le_sum
        intro j _
        exact (Set.ncard_union_le _ _).trans
          (Nat.add_le_add (singleVictim u j _) (singleVictim u j _))
      _ = _ := by rw [Finset.sum_const,smul_eq_mul,mul_comm,← Set.ncard_eq_toFinset_card _ hf]
  have h := hl.trans (Set.ncard_union_le _ _)
  have hsum := Set.ncard_sdiff_add_ncard_of_subset hsub
  unfold Swap.mu Swap.nu
  omega

theorem unionBoundNat {A B : Type} [Finite A] [Finite B]
    (S : Set A) (f : A → Set B) (m : ℕ) (h : ∀ a ∈ S, (f a).ncard ≤ m) :
    (⋃ i ∈ S, f i).ncard ≤ S.ncard * m := by
  have hf := Set.toFinite S
  have hs := hf.ncard_biUnion_le f
  rw [finsum_mem_eq_finite_toFinset_sum _ hf] at hs
  refine hs.trans ?_
  rw [Set.ncard_eq_toFinset_card _ hf, ← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ (fun a ha => h a (hf.mem_toFinset.mp ha))

theorem smallZone (hG : regular G d) (v : Fin n) :
    (ballV G v 1).ncard ≤ d+1 := by
  have hs : ballV G v 1 ⊆ insert v (G.neighborSet v) := by
    intro x hx
    change G.edist v x ≤ (↑(1 : ℕ) : ℕ∞) at hx
    rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq] at hx
    exact hx.elim (fun e => Or.inr e) (fun e => Or.inl e.symm)
  exact (Set.ncard_le_ncard hs).trans
    ((Set.ncard_insert_le _ _).trans_eq (congrArg (·+1) (hG v)))

theorem restrictedBound (hG : regular u.G d) (i : Edge n) :
    (restrictedSites u i).ncard ≤ u.mu * (2*d+4) := by
  apply unionBoundNat
  intro j _
  have h₁ := smallZone hG j.1
  have h₂ := smallZone hG j.2
  have hp : (picks u j).ncard ≤ 2 := by
    apply (Set.ncard_insert_le (u.b j) {u.c j}).trans
    simp
  unfold forbiddenAt
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add (Set.ncard_union_le _ _) le_rfl |>.trans ?_)
  split
  · omega
  · rw [Set.ncard_empty]; omega

def startsIn (G : Net n) (U : Set (Fin n)) := {e ∈ arcs G | e.1 ∈ U}
def touchesSet (G : Net n) (U : Set (Fin n)) := {e ∈ arcs G | e.1 ∈ U ∨ e.2 ∈ U}

theorem startCount (hG : bounded G d) (U : Set (Fin n)) :
    (startsIn G U).ncard ≤ U.ncard * d := by
  let f := fun x : Fin n => (fun y => (x,y)) '' G.neighborSet x
  have hsub : startsIn G U ⊆ ⋃ x ∈ U, f x := by
    intro e he
    exact Set.mem_iUnion₂.mpr ⟨e.1,he.2,e.2,he.1,rfl⟩
  apply (Set.ncard_le_ncard hsub).trans
  exact unionBoundNat U f d (fun x _ => (Set.ncard_image_le (by toFinite_tac)).trans (hG x).2)

theorem touchCount (hG : bounded G d) (U : Set (Fin n)) :
    (touchesSet G U).ncard ≤ U.ncard * (2*d) := by
  have sub : touchesSet G U ⊆ startsIn G U ∪ Prod.swap '' startsIn G U := by
    rintro e ⟨he,h|h⟩
    · exact Or.inl ⟨he,h⟩
    · exact Or.inr ⟨e.swap,⟨(show G.Adj _ _ from he).symm,h⟩,rfl⟩
  have h := startCount hG U
  have hi : (Prod.swap '' startsIn G U).ncard ≤ (startsIn G U).ncard := Set.ncard_image_le
  apply (Set.ncard_le_ncard sub).trans
  apply (Set.ncard_union_le _ _).trans
  rw [mul_left_comm, two_mul]
  omega

theorem regDeg (hG : regular G d) : bounded G d :=
  fun x => ⟨Set.toFinite _,(hG x).le⟩

theorem deletedDeg (hG : regular G d) (T : Set (Fin n)) : bounded (outside G T) d := by
  intro v
  refine ⟨Set.toFinite _, ?_⟩
  rw [←hG v]
  exact Set.ncard_le_ncard (fun x h => (erase_iff.mp h).2.2)

theorem boundarySize (hG : regular G d) (T : Set (Fin n)) :
    (boundaryE G T).ncard ≤ T.ncard * d :=
  (Set.ncard_le_ncard (show boundaryE G T ⊆ startsIn G T from fun _ h => ⟨h.1,h.2.1⟩)).trans
    (startCount (regDeg hG) T)

theorem enlargeBall (G : Net n) (o : Fin n) (k : ℕ) :
    ballV G o (k+1) ⊆ ⋃ v ∈ ballV G o k, ballV G v 1 := by
  intro y h
  have h' : G.edist y o ≤ ↑(k+1) := by rw [SimpleGraph.edist_comm]; exact h
  obtain ⟨q,hq⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (show G.edist y o ≠ ⊤ by intro he; rw [he] at h'; simp at h')
  have hc : q.length ≤ k+1 := by exact_mod_cast hq.trans_le h'
  cases q with
  | nil => exact Set.mem_iUnion₂.mpr ⟨o,by simp [ballV],by simp [ballV]⟩
  | @cons _ v _ h p =>
    rw [SimpleGraph.Walk.length_cons] at hc
    refine Set.mem_iUnion₂.mpr ⟨v,?_,?_⟩
    · change G.edist o v ≤ ↑k
      rw [SimpleGraph.edist_comm]
      exact p.edist_le.trans (Nat.cast_le.mpr (by omega))
    · change G.edist v _ ≤ ↑(1 : ℕ)
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr h.symm,Nat.cast_one]

theorem ballUpper (hG : regular G d) (o : Fin n) (k : ℕ) :
    (ballV G o k).ncard ≤ (d+1)^k := by
  induction k with
  | zero =>
    have h0 : ballV G o 0 = {o} := by ext; simp [ballV]
    rw [h0,Set.ncard_singleton,pow_zero]
  | succ k ih =>
    rw [pow_succ]
    exact (Set.ncard_le_ncard (enlargeBall G o k)).trans
      ((unionBoundNat _ _ _ (fun i _ => smallZone hG i)).trans (Nat.mul_le_mul_right _ ih))

theorem fibreCard {A B : Type} [Fintype A] [Finite B] (s : Set A) (f : A → Set B)
    (disj : s.PairwiseDisjoint f) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s.toFinset, (f i).ncard := by
  rw [(Set.toFinite s).ncard_biUnion (fun i _ => Set.toFinite (f i)) disj,
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite s)]
  congr 1
  ext i
  simp only [Set.mem_toFinset,Set.Finite.mem_toFinset]

theorem countColumns (E : Set (Edge n)) (U : Set (Fin n)) (h : ∀ e ∈ E, e.2 ∈ U) :
    E.ncard = ∑ i ∈ U.toFinset, ({x | (x,i) ∈ E} : Set (Fin n)).ncard := by
  let f := fun i => (fun x => (x,i)) '' {x : Fin n | (x,i) ∈ E}
  have he : E = ⋃ i ∈ U, f i := by
    ext e
    constructor
    · intro he
      exact Set.mem_iUnion₂.mpr ⟨e.2,h e he,e.1,he,rfl⟩
    · intro he
      obtain ⟨i,_,x,hx,rfl⟩ := Set.mem_iUnion₂.mp he
      exact hx
  have hd : U.PairwiseDisjoint f := by
    intro i _ j _ hn
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,ha⟩
    exact hn (Prod.mk.inj ha).2.symm
  calc
    _ = (⋃ i ∈ U, f i).ncard := congrArg Set.ncard he
    _ = _ := by
      rw [fibreCard U f hd]
      apply Finset.sum_congr rfl
      intro i _
      have hi : Function.Injective (fun x : Fin n => (x,i)) := fun _ _ h => (Prod.mk.inj h).1
      exact hi.injOn.ncard_image

theorem columnSum (U : Set (Fin n)) (d : ℕ) (f : Fin n → ℕ)
    (h : ∀ i ∈ U, f i = d) : (∑ i ∈ U.toFinset, f i) = U.ncard * d := by
  calc
    _ = ∑ _i ∈ U.toFinset, d :=
      Finset.sum_congr rfl (fun i hi => h i (Set.mem_toFinset.mp hi))
    _ = _ := by rw [Finset.sum_const,smul_eq_mul, ← Set.ncard_eq_toFinset_card']

theorem divideArcs {d : ℕ} {G : Net n} (hG : regular G d) (T : Set (Fin n)) :
    (arcs (outside G T)).ncard + (boundaryE G T).ncard = Tᶜ.ncard * d := by
  rw [countColumns (arcs (outside G T)) Tᶜ (fun _ he => (erase_iff.mp he).2.1),
    countColumns (boundaryE G T) Tᶜ (fun _ he => he.2.2), ← Finset.sum_add_distrib]
  apply columnSum
  intro i hn
  change i ∉ T at hn
  have h1 : {x | (x,i) ∈ arcs (outside G T)} = G.neighborSet i \ T := by
    ext x
    simp only [arcs, Set.mem_ofPred_eq,erase_iff,Set.mem_sdiff,SimpleGraph.mem_neighborSet,
      SimpleGraph.adj_comm (u := x) (v := i)]
    tauto
  have h2 : {x | (x,i) ∈ boundaryE G T} = G.neighborSet i ∩ T := by
    ext x
    simp only [boundaryE,Set.mem_ofPred_eq,Set.mem_inter_iff,SimpleGraph.mem_neighborSet,
      SimpleGraph.adj_comm (u := x) (v := i)]
    tauto
  rw [h1,h2,add_comm,Set.ncard_inter_add_ncard_sdiff_eq_ncard]
  exact hG i


noncomputable def drawEquiv (G : Net n) (o : Fin n) (l : ℕ) :
    (samples G o l) ≃ ((boundaryE G (ballV G o l)) → arcs (outside G (ballV G o l))) where
  toFun s := fun i => ⟨s.val i.val,s.property.1 i.val i.property⟩
  invFun f := ⟨fun i => if h : i ∈ boundaryE G (ballV G o l) then (f ⟨i,h⟩).val else i,
    fun i hi => by simp only [hi,dite_true]; exact (f ⟨i,hi⟩).property,
    fun i hi => by simp only [hi,dite_false]⟩
  left_inv s := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ boundaryE G (ballV G o l)
    · simp only [h,dite_true]
    · simp only [h,dite_false]
      exact (s.property.2 i h).symm
  right_inv f := by
    funext i
    apply Subtype.ext
    simp only [i.property,dite_true]

theorem countDraws (G : Net n) (o : Fin n) (l : ℕ) :
    (samples G o l).ncard =
      (arcs (outside G (ballV G o l))).ncard ^ (boundaryE G (ballV G o l)).ncard := by
  rw [← Nat.card_coe_set_eq,Nat.card_congr (drawEquiv G o l),Nat.card_fun,
    Nat.card_coe_set_eq,Nat.card_coe_set_eq]

variable {s t : Draw n} {e : Edge n}

/-- In the product of oriented-edge choices, exchange one coordinate with a free outside edge. This counts conditional probabilities without division. -/
def exchange (i : Edge n) (p : Draw n × Edge n) : Draw n × Edge n :=
  (Function.update p.1 i p.2, p.1 i)

theorem exchange_twice (i : Edge n) : Function.Involutive (exchange i) := by
  rintro ⟨s,e⟩
  simp [exchange]

theorem updateDraw (hs : s ∈ samples G o l) (hi : i ∈ boundaryE G (ballV G o l))
    (he : e ∈ arcs (outside G (ballV G o l))) :
    Function.update s i e ∈ samples G o l := by
  constructor
  · intro j hj
    by_cases hj' : j = i
    · subst j
      rw [Function.update_self]
      exact he
    · rw [Function.update_of_ne hj']
      exact hs.1 j hj
  · intro j hj
    rw [Function.update_of_ne (show j ≠ i from fun h => hj (h.symm ▸ hi))]
    exact hs.2 j hj

theorem restrictedStable (G : Net n) (o : Fin n) (l : ℕ) (s : Draw n) (e : Edge n)
    (hi : rankEdge j ≤ rankEdge i) :
    restrictedSites ⟨G,o,l,Function.update s i e⟩ j = restrictedSites ⟨G,o,l,s⟩ j := by
  unfold restrictedSites Swap.B Swap.T
  apply congrArg (fun f : Edge n → Set (Fin n) => ⋃ k ∈ boundaryE G (ballV G o l), f k)
  funext k
  by_cases h : rankEdge k < rankEdge j
  · have hn : k ≠ i := fun he => (not_lt.mpr hi) (he ▸ h)
    simp only [forbiddenAt,h,ite_true,picks,Swap.b,Swap.c,Function.update_of_ne hn]
  · simp only [forbiddenAt,h,ite_false]

theorem earlierCollision (G : Net n) (o : Fin n) (l : ℕ) (s : Draw n) (e : Edge n)
    (hi : rankEdge j < rankEdge i) :
    collision ⟨G,o,l,Function.update s i e⟩ j ↔ collision ⟨G,o,l,s⟩ j := by
  have hn : j ≠ i := fun h => ne_of_lt hi (congrArg rankEdge h)
  unfold collision
  rw [restrictedStable G o l s e hi.le]
  simp only [picks, Swap.b, Swap.c, Function.update_of_ne hn]

theorem exchangeBound (S T : Set (Draw n)) (A : Set (Edge n))
    (i : Edge n) (f : Draw n → Set (Edge n)) (m : ℕ)
    (h : ∀ s ∈ S, ∀ e ∈ A, Function.update s i e ∈ T ∧ s i ∈ f (Function.update s i e))
    (hm : ∀ t ∈ T, (f t).ncard ≤ m) :
    S.ncard * A.ncard ≤ T.ncard * m := by
  let F := fun t : Draw n => ({t} : Set (Draw n)) ×ˢ f t
  rw [← Set.ncard_prod]
  refine le_trans (b := (⋃ t ∈ T, F t).ncard) ?_ ?_
  · apply Set.ncard_le_ncard_of_injOn (exchange i) _ (exchange_twice i).injective.injOn
    rintro ⟨s,e⟩ ⟨hs,he⟩
    obtain ⟨ht,hi⟩ := h s hs e he
    exact Set.mem_iUnion₂.mpr ⟨_,ht,Set.mem_singleton _,hi⟩
  · apply unionBoundNat
    intro t ht
    unfold F
    rw [Set.ncard_prod,Set.ncard_singleton,one_mul]
    exact hm t ht


def hitDraws (G : Net n) (o : Fin n) (l : ℕ) (J : Finset (Edge n)) :=
  {s ∈ samples G o l | ∀ j ∈ J, collision ⟨G,o,l,s⟩ j}

noncomputable def riskSize (G : Net n) (o : Fin n) (l d : ℕ) : ℕ :=
  (boundaryE G (ballV G o l)).ncard * (2*d+4) * (2*d)

/-- Expose the largest index last. Changing that draw leaves every earlier collision test unchanged. -/
theorem peelHit (hG : regular G d) (J : Finset (Edge n))
    (hi : i ∈ boundaryE G (ballV G o l)) (hiJ : i ∈ J)
    (ht : ∀ j ∈ J, rankEdge j ≤ rankEdge i) :
    (hitDraws G o l J).ncard * (arcs (outside G (ballV G o l))).ncard ≤
      (hitDraws G o l (J.erase i)).ncard * riskSize G o l d := by
  let f := fun t : Draw n => touchesSet G (restrictedSites ⟨G,o,l,t⟩ i)
  apply exchangeBound _ _ _ i f
  · intro s hs e he
    refine ⟨⟨updateDraw hs.1 hi he,?_⟩,?_⟩
    · intro j hj
      obtain ⟨hn,hj'⟩ := Finset.mem_erase.mp hj
      have hr := lt_of_le_of_ne (ht j hj') (fun h => hn (rankInj h))
      exact (earlierCollision G o l s e hr).mpr (hs.2 j hj')
    · have hsi : (s i) ∈ arcs G := (erase_iff.mp (hs.1.1 i hi)).2.2
      refine ⟨hsi,?_⟩
      rw [restrictedStable G o l s e (le_refl (rankEdge i))]
      obtain ⟨x,hx,hx'⟩ := hs.2 i hiJ
      simp only [picks, Swap.b, Swap.c,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl
      · exact .inl hx'
      · exact .inr hx'
  · intro t _
    apply (touchCount (regDeg hG) _).trans
    exact Nat.mul_le_mul_right _ (restrictedBound (u := ⟨G,o,l,t⟩) hG i)

theorem hitDrawCount (hG : regular G d) (J : Finset (Edge n))
    (hJ : ∀ j ∈ J, j ∈ boundaryE G (ballV G o l)) :
    (hitDraws G o l J).ncard * (arcs (outside G (ballV G o l))).ncard ^ J.card ≤
      (samples G o l).ncard * riskSize G o l d ^ J.card := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases h : J.Nonempty
    · obtain ⟨i,hi,hm⟩ := J.exists_max_image rankEdge h
      have hi' := ih _ (Finset.erase_ssubset hi) (fun j hj => hJ j (Finset.mem_erase.mp hj).2)
      have hn : J.card = (J.erase i).card + 1 := by
        have := Finset.card_pos.mpr h
        rw [Finset.card_erase_of_mem hi];omega
      rw [hn,pow_succ',pow_succ,←mul_assoc,←mul_assoc]
      apply (Nat.mul_le_mul_right _ (peelHit hG J (hJ i hi) hi hm)).trans
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ hi'
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      subst J
      simp [hitDraws]


def nonSwitching (G : Net n) (o : Fin n) (l k : ℕ) :=
  {s ∈ samples G o l | ¬ (Swap.mk G o l s).mu < (Swap.mk G o l s).nu + 3*k}

/-- Sum over the k witnesses from the boundary. Multiplying by the free choices first avoids rounding cardinality bounds. -/
theorem riskCount (hG : regular G d) (o : Fin n) (l k : ℕ) :
    (nonSwitching G o l k).ncard * (arcs (outside G (ballV G o l))).ncard ^ k ≤
      (samples G o l).ncard *
        ((boundaryE G (ballV G o l)).ncard * riskSize G o l d) ^ k := by
  let B := boundaryE G (ballV G o l)
  let A := arcs (outside G (ballV G o l))
  let K := (B.toFinset.powersetCard k : Set (Finset (Edge n)))
  let U := (Set.univ : Set (Fin (A.ncard ^ k)))
  let F := fun J : Finset (Edge n) => hitDraws G o l J ×ˢ U
  have hu : U.ncard = A.ncard ^ k := by simp [U]
  have ht : (nonSwitching G o l k ×ˢ U) ⊆ ⋃ J ∈ K, F J := by
    rintro ⟨s,e⟩ ⟨⟨hs,hbad⟩,he⟩
    let u : Swap n := ⟨G,o,l,s⟩
    have hd := discardBound (u := u) hs
    change ¬u.mu < u.nu + 3*k at hbad
    have hh : k ≤ (hits u).toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card']
      omega
    obtain ⟨J,hJ,hk⟩ := Finset.exists_subset_card_eq hh
    refine Set.mem_iUnion₂.mpr ⟨J,?_,⟨hs,?_⟩,he⟩
    · apply Finset.mem_powersetCard.mpr
      exact ⟨fun j hj => Set.mem_toFinset.mpr (Set.mem_toFinset.mp (hJ hj)).1,hk⟩
    · exact fun j hj => (Set.mem_toFinset.mp (hJ hj)).2
  have hF : ∀ J ∈ K, (F J).ncard ≤ (samples G o l).ncard * riskSize G o l d ^ k := by
    intro J hJ
    obtain ⟨hB,hk⟩ := Finset.mem_powersetCard.mp hJ
    unfold F
    rw [Set.ncard_prod,hu,←hk]
    exact hitDrawCount hG J (fun j hj => Set.mem_toFinset.mp (hB hj))
  have hn : K.ncard ≤ B.ncard ^ k := by
    unfold K
    rw [Set.ncard_coe_finset,Finset.card_powersetCard,← Set.ncard_eq_toFinset_card']
    exact Nat.choose_le_pow _ _
  have hc := (Set.ncard_le_ncard ht).trans (unionBoundNat K F _ hF)
  rw [Set.ncard_prod,hu] at hc
  refine hc.trans ((Nat.mul_le_mul_right _ hn).trans_eq ?_)
  rw [mul_pow,mul_left_comm]


/-- At most d times the ball size edges are removed. The ball is polylogarithmic, so eventually at least Nd/2 oriented edges survive. -/
theorem halfArcs (hG : regular G d) (T : Set (Fin n)) (hT : 4*T.ncard ≤ n) :
    n*d ≤ 2 * (arcs (outside G T)).ncard := by
  have h := divideArcs hG T
  have hb := boundarySize hG T
  have ht := Set.ncard_add_ncard_compl T
  rw [Nat.card_fin] at ht
  have hn : 4*(T.ncard*d) ≤ n*d := by
    rw [←mul_assoc];exact Nat.mul_le_mul_right _ hT
  have he : T.ncard*d + Tᶜ.ncard*d = n*d := by rw [←add_mul, ht]
  omega

theorem sampleExists (hd : 0 < d) (hn : 0 < n)
    (ha : n*d ≤ 2 * (arcs (outside G (ballV G o l))).ncard) :
    (samples G o l).Nonempty := by
  apply (Set.ncard_pos (by toFinite_tac)).mp
  rw [countDraws]
  apply pow_pos
  have := Nat.mul_pos hn hd
  omega

def turnEdge (i : Edge n) (s : Draw n) : Draw n := Function.update s i (s i).swap

theorem turnEdge_twice (i : Edge n) : Function.Involutive (turnEdge i) := by
  intro s
  simp [turnEdge]

theorem turnEdge_mem (hi : i ∈ boundaryE G (ballV G o l)) (hs : s ∈ samples G o l) :
    turnEdge i s ∈ samples G o l := updateDraw hs hi (hs.1 i hi).symm

/-- Reversal at one index exchanges the two endpoint events bijectively. -/
theorem turnEdge_mass (hi : i ∈ boundaryE G (ballV G o l)) (x : Fin n) :
    chance (samples G o l) (fun s => (s i).1 = x) =
      chance (samples G o l) (fun s => (s i).2 = x) := by
  unfold chance
  congr 2
  refine Set.ncard_congr (fun s _ => turnEdge i s) ?_ ?_ ?_
  · intro s hs
    refine ⟨turnEdge_mem hi hs.1,?_⟩
    simpa only [turnEdge, Function.update_self, Prod.snd_swap] using hs.2
  · exact fun a b _ _ h => (turnEdge_twice i).injective h
  · intro s hs
    refine ⟨turnEdge i s,⟨turnEdge_mem hi hs.1,?_⟩,turnEdge_twice i s⟩
    simpa only [turnEdge,Function.update_self,Prod.fst_swap] using hs.2

theorem endpointCount (hG : regular G d) (hi : i ∈ boundaryE G (ballV G o l)) (x : Fin n) :
    {s ∈ samples G o l | (s i).1 = x}.ncard * (arcs (outside G (ballV G o l))).ncard ≤
      (samples G o l).ncard * d := by
  apply exchangeBound _ _ _ i (fun _ => startsIn G {x})
  · intro s hs e he
    exact ⟨updateDraw hs.1 hi he,(erase_iff.mp (hs.1.1 i hi)).2.2,hs.2⟩
  · intro t _
    simpa using startCount (regDeg hG) {x}

theorem endpointMass (hG : regular G d) (hd : 0 < d) (hn : 0 < n)
    (ha : n*d ≤ 2 * (arcs (outside G (ballV G o l))).ncard)
    (hi : i ∈ boundaryE G (ballV G o l)) (x : Fin n) :
    chance (samples G o l) (fun s => (s i).2 = x) ≤ 2 / (n : ℝ) := by
  rw [← turnEdge_mass hi x]
  have hs := (Set.ncard_pos (by toFinite_tac)).mpr (sampleExists hd hn ha)
  unfold chance
  apply (div_le_div_iff₀ (by exact_mod_cast hs) (by exact_mod_cast hn)).mpr
  let U := {s ∈ samples G o l | (s i).1 = x}
  have hu : U.ncard * n ≤ 2 * (samples G o l).ncard := by
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      _ = U.ncard * (n*d) := mul_assoc _ _ _
      _ ≤ U.ncard * (2 * (arcs (outside G (ballV G o l))).ncard) := Nat.mul_le_mul_left _ ha
      _ = 2 * (U.ncard * (arcs (outside G (ballV G o l))).ncard) := mul_left_comm _ _ _
      _ ≤ _ := by rw [mul_assoc 2];exact Nat.mul_le_mul_left _ (endpointCount hG hi x)
  exact_mod_cast hu


def prefactor (d : ℕ) := 2 * d^2 * (2*d+4) * (2*d)

theorem riskEnvelope (hG : regular G d) (o : Fin n) (l : ℕ) :
    2 * ((boundaryE G (ballV G o l)).ncard * riskSize G o l d) ≤
      prefactor d * ((d+1)^l)^2 := by
  let B := (boundaryE G (ballV G o l)).ncard
  have hb : B ≤ (d+1)^l * d := (boundarySize hG _).trans
    (Nat.mul_le_mul_right _ (ballUpper hG o l))
  change 2 * (B * (B * (2*d+4) * (2*d))) ≤ _
  refine le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hb
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)))) ?_
  unfold prefactor
  exact le_of_eq (by ring)

theorem countScaled (hG : regular G d) (hd : 0 < d) (k : ℕ)
    (ha : n*d ≤ 2 * (arcs (outside G (ballV G o l))).ncard) :
    (nonSwitching G o l k).ncard * n^k ≤
      (samples G o l).ncard * ((prefactor d)^k * ((d+1)^l)^(2*k)) := by
  let A := (arcs (outside G (ballV G o l))).ncard
  let B := (boundaryE G (ballV G o l)).ncard
  let S := (samples G o l).ncard
  let F := (nonSwitching G o l k).ncard
  have hn : n ≤ 2*A := le_trans (Nat.le_mul_of_pos_right _ hd) ha
  calc
    _ ≤ F * (2*A)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn k)
    _ = 2^k * (F * A^k) := by rw [mul_pow,mul_left_comm]
    _ ≤ 2^k * (S * (B * riskSize G o l d)^k) := Nat.mul_le_mul_left _ (riskCount hG o l k)
    _ = S * (2 * (B * riskSize G o l d))^k := by rw [mul_pow 2,mul_left_comm]
    _ ≤ S * (prefactor d * ((d+1)^l)^2)^k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (riskEnvelope hG o l) k)
    _ = _ := by rw [mul_pow,←pow_mul]

theorem scaledProbability (hG : regular G d) (hd : 0 < d) (hn : 0 < n)
    (ha : n*d ≤ 2 * (arcs (outside G (ballV G o l))).ncard) (k : ℕ) :
    chance (samples G o l) (fun s => ¬ (Swap.mk G o l s).mu < (Swap.mk G o l s).nu + 3*k) ≤
      ((prefactor d : ℝ)^k * ((d+1 : ℝ)^l)^(2*k)) / (n : ℝ)^k := by
  have hs := (Set.ncard_pos (by toFinite_tac)).mpr (sampleExists hd hn ha)
  unfold chance
  apply (div_le_div_iff₀ (by exact_mod_cast hs) (by positivity)).mpr
  rw [mul_comm _ ((samples G o l).ncard : ℝ)]
  exact_mod_cast countScaled hG hd k ha


open Filter Asymptotics

theorem atLeastThree {p : Params} (hp : p.ok) : 3 ≤ p.d := by
  have hw : (8 : ℝ) ≤ p.w := by exact_mod_cast hp.2.2.1
  have ht : (1 : ℝ) ≤ 2 ^ (2*p.w+45) := one_le_pow₀ (by norm_num)
  have h := hp.2.2.2
  by_contra! hsmall
  have hd : (p.d : ℝ) ≤ 2 := by exact_mod_cast (show p.d ≤ 2 by omega)
  have hscale : scale p.d ≤ 1 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
  nlinarith

noncomputable def polyDeg (p : Params) : ℕ := 4 * (⌈p.a⌉₊+1)

/-- Use the prescribed logarithmic radius to bound the ball by a fixed power of log N. -/
theorem growthBall {p : Params} (hp : p.ok) (hl : p.admits n l)
    (hn : (p.d : ℝ)-1 ≤ logN n) :
    ((p.d : ℝ)+1)^l ≤ logN n ^ (polyDeg p) := by
  let b := (p.d : ℝ)-1
  have hd : (3 : ℝ) ≤ p.d := by exact_mod_cast atLeastThree hp
  have hb : 1 < b := by dsimp [b];linarith
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hn' : 0 < logN n := lt_of_lt_of_le hb0 hn
  have hself : Real.logb b b = 1 := by
    have h := Real.logb_rpow hb0 hb.ne' (x := (1 : ℝ))
    rwa [Real.rpow_one] at h
  have hy : 1 ≤ Real.logb b (logN n) := hself ▸
    ((Real.logb_le_logb hb hb0 hn').mpr hn)
  have h2 : Real.logb b (p.d+1 : ℝ) ≤ 2 := by
    have he : (p.d : ℝ)+1 ≤ b^2 := by dsimp [b];nlinarith
    have ht := (Real.logb_le_logb hb (by positivity) (by positivity)).mpr he
    rw [Real.logb_pow,hself,mul_one] at ht
    exact_mod_cast ht
  have ha : 0 ≤ p.a := le_trans (by norm_num : (0:ℝ) ≤ 4) hp.1.1.le
  have hstart : (p.start n : ℝ) ≤ (⌈p.a⌉₊+1 : ℝ) * Real.logb b (logN n) := by
    have hy0 : 0 ≤ Real.logb b (logN n) := le_trans zero_le_one hy
    refine le_trans (Nat.ceil_lt_add_one (mul_nonneg ha hy0)).le ?_
    rw [add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (Nat.le_ceil p.a) hy0) hy
  have hl' : (l : ℝ) ≤ 2 * (p.start n : ℝ) := by exact_mod_cast hl.2
  apply (Real.logb_le_logb hb (by positivity) (by positivity)).mp
  rw [Real.logb_pow,Real.logb_pow]
  calc
    _ ≤ (l : ℝ) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ (polyDeg p : ℝ) * Real.logb b (logN n) := by
      unfold polyDeg
      push_cast
      linarith

theorem logBound (m : ℕ) (C δ ε : ℝ) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (logN n)^m ≤ ε * (n : ℝ)^δ := by
  have ho := ((isLittleO_log_rpow_rpow_atTop (m : ℝ) hd).const_mul_left C).bound he
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually ho] with n h
  simp only [Real.norm_eq_abs,Real.rpow_natCast] at h
  rw [abs_of_nonneg (Real.rpow_nonneg (by positivity : (0:ℝ) ≤ n) δ)] at h
  exact le_trans (le_abs_self _) h


theorem eventualLog (d : ℕ) : ∀ᶠ n : ℕ in atTop, (d : ℝ)-1 ≤ logN n := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop _)

theorem eventualArc {p : Params} (hp : p.ok) :
    ∀ᶠ n : ℕ in atTop, ∀ (o : Fin n) (l : ℕ), p.admits n l →
      ∀ G ∈ graphs n p.d, n*p.d ≤ 2 * (arcs (outside G (ballV G o l))).ncard := by
  filter_upwards [eventualLog p.d,logBound (polyDeg p) 4 1 1 zero_lt_one zero_lt_one] with n hn hm
  intro o l hl G hG
  apply halfArcs hG
  have hs : ((ballV G o l).ncard : ℝ) ≤ ((p.d : ℝ)+1)^l := by
    exact_mod_cast ballUpper (G := G) (d := p.d) hG o l
  have hu := hs.trans (growthBall hp hl hn)
  rw [Real.rpow_one,one_mul] at hm
  exact_mod_cast (show 4 * ((ballV G o l).ncard : ℝ) ≤ n by linarith)

/-- Proposition 7.6. Local sampling marginals and the switchability tail. -/
-- [REPAIR] GENERALIZATION: Relabel vertex 1 to any centre. The uniform regular law, distances and conditional sampling counts are invariant under relabelling.
-- [REPAIR] GUARD: Nonempty sampling is proved on the eventual tail with d<N and N≥2 for fixed d. μ−3k<ν is written μ<ν+3k, without truncated subtraction.
-- [REPAIR] CONTEXT: Both endpoint probabilities use the same conditional fibre, since the proof at L2857–2864 fixes the graph and samples an oriented outside edge.
theorem prove_claim_19 : Audit.A7273.claim_19 := by
  intro p hp δ hδ
  have hd : 0 < p.d := lt_of_lt_of_le (by decide : 0 < 3) (atLeastThree hp)
  constructor
  · obtain ⟨n₀,ha⟩ := eventually_atTop.mp (eventualArc hp)
    refine ⟨n₀,?_⟩
    intro n hn hn2 _ _ o l hl G hG
    have hn' : 0 < n := by omega
    have hm := ha n hn o l hl G hG
    refine ⟨sampleExists hd hn' hm,?_⟩
    intro i hi x _
    exact ⟨turnEdge_mass hi x,endpointMass hG hd hn' hm hi x⟩
  · intro k _ ε hε
    have ht := (eventualArc hp).and ((eventualLog p.d).and
      (logBound (polyDeg p * (2*k)) ((prefactor p.d : ℝ)^k) δ ε hδ hε))
    obtain ⟨n₀,ha⟩ := eventually_atTop.mp ht
    refine ⟨n₀,?_⟩
    intro n hn hn2 _ _ o l hl G hG
    have hn' : 0 < n := by omega
    obtain ⟨hm,hs,hu⟩ := ha n hn
    have harc := hm o l hl G hG
    refine ⟨sampleExists hd hn' harc,(scaledProbability hG hd hn' harc k).trans ?_⟩
    rw [Real.rpow_sub_natCast (by positivity : (n : ℝ) ≠ 0), ← mul_div_assoc]
    apply (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < (n : ℝ)^k)).mpr
    apply le_trans _ hu
    rw [pow_mul (logN n) (polyDeg p)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (growthBall hp hl hs) _) (by positivity)

end Sub.S11320
