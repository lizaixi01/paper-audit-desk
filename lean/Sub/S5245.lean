import Audit.A4401
import Audit.A4401s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5245

open Audit.A4401
open Finset

universe u v

variable {V : Type u} {W : Type v}

def edgesAlong (e : V ≃ W) : Sym2 V ≃ Sym2 W where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv := by intro s; simp [Sym2.map_map]
  right_inv := by intro s; simp [Sym2.map_map]

def pull (e : V ≃ W) (T : Finset (Sym2 W)) : Finset (Sym2 V) :=
  T.map (edgesAlong e).symm.toEmbedding

theorem belongs (e : V ≃ W) (T : Finset (Sym2 W)) (x : Sym2 V) :
    x ∈ pull e T ↔ edgesAlong e x ∈ T := by
  rw [pull,mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  intro h
  exact ⟨_,h,(edgesAlong e).symm_apply_apply _⟩

theorem cut_map (e : V ≃ W) (G : SimpleGraph W) (T : Finset (Sym2 W)) :
    cutGraph (G.comap e) (pull e T) = (cutGraph G T).comap e := by
  ext a b
  simp only [cutGraph,SimpleGraph.deleteEdges_adj,SimpleGraph.comap_adj,mem_coe,belongs]
  rfl

theorem cc_map (e : V ≃ W) [Fintype V] [Fintype W] (G : SimpleGraph W) :
    cc (G.comap e) = cc G := Nat.card_congr (SimpleGraph.Iso.comap e G).connectedComponentEquiv

theorem inGraph (e : V ≃ W) (G : SimpleGraph W) (x : Sym2 V) :
    edgesAlong e x ∈ G.edgeSet ↔ x ∈ (G.comap e).edgeSet :=
  (SimpleGraph.Iso.comap e G).map_mem_edgeSet_iff

theorem good_map (e : V ≃ W) (G : SimpleGraph W) (w : Sym2 W → ℝ)
    (h : ∀ x ∈ G.edgeSet, 0 < w x) :
    ∀ x ∈ (G.comap e).edgeSet, 0 < (w ∘ edgesAlong e) x :=
  fun x hx => h _ ((inGraph e G x).mpr hx)

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem pullSum (e : V ≃ W) (w : Sym2 W → ℝ) (T : Finset (Sym2 W)) :
    ew (w ∘ edgesAlong e) (pull e T) = ew w T := by
  simp [ew,pull]

theorem split_map (e : V ≃ W) (G : SimpleGraph W) (r : ℕ) (T : Finset (Sym2 W)) :
    IsSplit (G.comap e) r (pull e T) ↔ IsSplit G r T := by
  unfold IsSplit
  rw [cut_map,cc_map,cc_map]
  apply and_congr_left'
  constructor
  · intro h y hy
    obtain ⟨x,rfl⟩ := (edgesAlong e).surjective y
    exact (inGraph e G x).mpr (h ((belongs e _ _).mpr hy))
  intro h x hx
  exact (inGraph e G x).mp (h ((belongs e _ _).mp hx))

theorem minimal_map (e : V ≃ W) (G : SimpleGraph W) (w : Sym2 W → ℝ) (r : ℕ) (T : Finset (Sym2 W)) :
    IsMinSplit (w ∘ edgesAlong e) (G.comap e) r (pull e T) ↔ IsMinSplit w G r T := by
  unfold IsMinSplit
  rw [split_map,pullSum]
  apply and_congr_right'
  constructor
  · intro h S hs
    simpa only [pullSum] using h (pull e S) ((split_map e G r S).mpr hs)
  intro h S hs
  let A := S.map (edgesAlong e).toEmbedding
  have a : pull e A = S := by ext x; simp [belongs,A]
  rw [← a] at hs ⊢
  rw [pullSum]
  exact h A ((split_map e G r A).mp hs)


theorem sumSeq {M : Type} [AddCommMonoid M] {q : ℕ} (a : ℕ → M) :
    (∑ i ∈ Icc 1 q, a i) = ∑ i : Fin q, a (i.val+1) := by
  symm
  apply Finset.sum_bij (fun i _ => i.val + 1)
  · intro i _
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i _ j _ e
    exact Fin.ext (by omega)
  · intro j hj
    obtain ⟨_,_⟩ := mem_Icc.mp hj
    exact ⟨⟨j-1,by omega⟩,mem_univ _,by simp;omega⟩
  · intros
    rfl

def fromZero {M : Type} [Inhabited M] {q : ℕ} (a : Fin q → M) (i : ℕ) : M :=
  if h : 1 ≤ i ∧ i ≤ q then a ⟨i-1,by omega⟩ else default

theorem evalFromZero {M : Type} [Inhabited M] {q : ℕ} (a : Fin q → M) (i : Fin q) :
    fromZero a (i.val+1) = a i := by
  simp [fromZero,i.isLt]

theorem orderedFromZero {q : ℕ} {h : Fin q → ℕ} (hm : Monotone h)
    {i j : ℕ} (a : 1 ≤ i) (b : i ≤ j) (c : j ≤ q) : fromZero h i ≤ fromZero h j := by
  simp only [fromZero,dite_eq_left (show 1 ≤ i ∧ i ≤ q by omega),dite_eq_left (show 1 ≤ j ∧ j ≤ q by omega)]
  apply hm
  exact Nat.sub_le_sub_right b 1

theorem shiftFirst {q : ℕ} (h : Fin q → ℕ) (hq : 1 ≤ q) :
    fromZero h 1 = h ⟨0,by omega⟩ := evalFromZero h ⟨0,by omega⟩

omit [Fintype V] [Fintype W] in
theorem pullUnion (e : V ≃ W) (C : ℕ → Finset (Sym2 W)) (s : Finset ℕ) :
    pull e (s.biUnion C) = s.biUnion (fun i => pull e (C i)) := by
  ext x
  simp only [belongs,mem_biUnion]

theorem seq_map (e : V ≃ W) (G : SimpleGraph W) (w : Sym2 W → ℝ) {h : ℕ → ℕ}
    {q : ℕ} {C : ℕ → Finset (Sym2 W)} (a : IsNondecreasingMinSeq w G q h C) :
    IsNondecreasingMinSeq (w ∘ edgesAlong e) (G.comap e) q h (fun i => pull e (C i)) := by
  refine ⟨a.1,a.2.1,a.2.2.1,?_⟩
  intro i hi
  have z := (minimal_map e (cutGraph G (previousCuts C i)) w (h i) (C i)).mpr (a.2.2.2 i hi)
  rw [← cut_map] at z
  unfold previousCuts at z ⊢
  rw [pullUnion] at z
  exact z

theorem before {M : Type} [DecidableEq M] {q : ℕ} (C : ℕ → Finset M) (i : Fin q) :
    (Icc 1 (i.val+1-1)).biUnion C = (Iio i).biUnion (fun j => C (j.val+1)) := by
  ext x
  simp only [mem_biUnion,mem_Icc,mem_Iio]
  constructor
  · rintro ⟨j,⟨hj,hj'⟩,hx⟩
    refine ⟨⟨j-1,by omega⟩,?_,?_⟩
    · exact show j-1 < i.val by omega
    simpa only [Nat.sub_add_cancel hj] using hx
  rintro ⟨j,hj,hx⟩
  exact ⟨j.val+1,⟨by omega,by omega⟩,hx⟩

theorem allCuts {M : Type} [DecidableEq M] {q : ℕ} (C : ℕ → Finset M) :
    (Icc 1 q).biUnion C = univ.biUnion (fun i : Fin q => C (i.val+1)) := by
  ext x
  simp only [mem_biUnion,mem_Icc,mem_univ,true_and]
  constructor
  · rintro ⟨j,⟨hj,hj'⟩,hx⟩
    refine ⟨⟨j-1,by omega⟩,?_⟩
    simpa only [Nat.sub_add_cancel hj] using hx
  rintro ⟨i,hi⟩
  exact ⟨i.val+1,⟨by omega,by omega⟩,hi⟩

open Audit.A4401s5

theorem Sbridge {n : ℕ} {G : SimpleGraph (Fin n)} {r : ℕ} (hr : 1 ≤ r) (C : Finset (EdgePair n)) :
    Split G r C ↔ IsSplit G r C := and_iff_right hr

theorem Mbridge {n : ℕ} {G : SimpleGraph (Fin n)} {w : EdgePair n → ℝ} {r : ℕ}
    (hr : 1 ≤ r) (C : Finset (EdgePair n)) :
    Minimum G w r C ↔ IsMinSplit w G r C := by
  unfold Minimum IsMinSplit
  simp only [Sbridge hr]
  rfl

theorem runFin {n q : ℕ} {w : EdgePair n → ℝ} {G : SimpleGraph (Fin n)} {h : ℕ → ℕ}
    {C : ℕ → Finset (EdgePair n)} :
    IsNondecreasingMinSeq w G q h C ↔
      1 ≤ q ∧ (∀ i : Fin q, 2 ≤ h (i.val+1)) ∧ Monotone (fun i : Fin q => h (i.val+1)) ∧
        Iteration G w (fun i : Fin q => h (i.val+1)) (fun i => C (i.val+1)) := by
  constructor
  · rintro ⟨hq,lo,mo,mi⟩
    have lo' (i : Fin q) := lo (i.val+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
    refine ⟨hq,lo',fun i j hij => mo _ _ (by omega) (by omega) (by omega),?_⟩
    intro i
    have z := mi (i.val+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
    unfold previousCuts at z
    rw [before (q:=q) C i] at z
    exact (Mbridge (le_trans (by decide : 1 ≤ 2) (lo' i)) _).mpr z
  rintro ⟨hq,lo,mo,mi⟩
  have eq : ∀ j ∈ Icc 1 q, ∃ i : Fin q, j = i.val+1 := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
    exact ⟨⟨j-1,by omega⟩,(Nat.sub_add_cancel hj).symm⟩
  refine ⟨hq,?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,rfl⟩ := eq j hj
    exact lo i
  · intro i j hi hij hj
    obtain ⟨a,rfl⟩ := eq i (mem_Icc.mpr ⟨hi,by omega⟩)
    obtain ⟨b,rfl⟩ := eq j (mem_Icc.mpr ⟨by omega,hj⟩)
    exact mo (a:=a) (b:=b) (by omega)
  intro j hj
  obtain ⟨i,rfl⟩ := eq j hj
  unfold previousCuts
  rw [before (q:=q) C i]
  exact (Mbridge (le_trans (by decide : 1 ≤ 2) (lo i)) _).mp (mi i)

theorem transport5 (h : Audit.A4401.claim_5.{u}) : Audit.A4401.claim_5.{v} := by
  intro X _ _ G w pos q k a C S ha hs b
  let e : ULift.{u} (Fin (Fintype.card X)) ≃ X :=
    Equiv.ulift.trans (Fintype.equivFin X).symm
  have z := h (G.comap e) (w ∘ edgesAlong e) (good_map e G w pos) q k a
    (fun i => pull e (C i)) (pull e S) (seq_map e G w ha) ((split_map e G k S).mpr hs) b
  simpa only [← pullUnion,pullSum] using z

theorem common : Audit.A4401.claim_5.{0} ↔ Audit.A4401s5.claim_1 := by
  constructor
  · intro p n q k G w h pos hq lo mo hs C S hC hS
    have hrun : IsNondecreasingMinSeq w G q (fromZero h) (fromZero C) := by
      rw [runFin]
      simpa only [evalFromZero] using And.intro hq (And.intro lo (And.intro mo hC))
    have b : (∑ i ∈ Icc 1 q, (fromZero h i-1)) ≤ k-1 := by
      simpa only [sumSeq,evalFromZero] using hs
    have z := p G w pos q k (fromZero h) (fromZero C) S hrun hS.2 b
    rw [sumSeq,allCuts] at z
    simp only [evalFromZero] at z
    exact z
  intro p X _ _ G w pos q k h C S hc hs b
  have hi : 1 ∈ Icc 1 q := mem_Icc.mpr ⟨le_rfl,hc.1⟩
  have hlo := hc.2.1 1 hi
  have hb := single_le_sum (f := fun i => h i-1) (fun i _ => Nat.zero_le _) hi
  have hk : 1 ≤ k := by omega
  let e := (Fintype.equivFin X).symm
  obtain ⟨hq,lo,mo,it⟩ := runFin.mp (seq_map e G w hc)
  have A := (Sbridge hk _).mpr ((split_map e G k S).mpr hs)
  have a := b
  rw [sumSeq] at a
  have z := p _ q k (G.comap e) (w ∘ edgesAlong e) _ (good_map e G w pos) hq lo mo a _ _ it A
  unfold weight at z
  rw [← allCuts (fun i => pull e (C i)),← pullUnion] at z
  unfold ew
  rw [sumSeq]
  simpa only [f,ratioF,pull,sum_map,Function.comp_apply,Function.Embedding.coeFn_mk,
    Equiv.coe_toEmbedding,Equiv.apply_symm_apply] using z

theorem solution : Audit.A4401.claim_5.{u} ↔ Audit.A4401s5.claim_1 :=
  (show Audit.A4401.claim_5.{u} ↔ Audit.A4401.claim_5.{0} from ⟨transport5,transport5⟩).trans common

end Sub.S5245
