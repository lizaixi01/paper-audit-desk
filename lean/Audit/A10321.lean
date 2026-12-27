import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10321

open Finset Filter
open scoped Classical Topology
variable {m n r k : ℕ}

abbrev Block := Finset ℕ
def ordered (A : Fin m → Block) := (∀ i, (A i).Nonempty) ∧
  ∀ i j, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y

-- Any colouring of P([N]) extends to all finite sets, for example by
-- intersecting the input with [1,N]. The statement only queries it there.
-- [REPAIR] TYPO_FIX: L399 prints I ⊆ [n]; only m sets are indexed,
-- as confirmed by the construction in L407–411. Use Fin m for these indices.
-- [REPAIR] SAFE_GENERALIZATION: prove all blocks nonempty even when m=1
-- (no adjacent pair), and separate every pair in order, hence adjacent pairs.
-- [REPAIR] SAFE_GENERALIZATION: k and m may even be zero in this formulation.
def claim_1 : Prop := ∀ k m : ℕ, ∃ N : ℕ, 0 < N ∧
  ∀ f : Block → Fin k, ∃ A : Fin m → Block, ordered A ∧ (∀ i, A i ⊆ Icc 1 N) ∧
    ∃ c, ∀ S : Finset (Fin m), S.Nonempty → f (S.biUnion A)=c

theorem subseq {X : Type} [Countable X] (F : ℕ → X → Fin k) :
    ∃ (g : X → Fin k) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ x, ∀ᶠ i in atTop, F (φ i) x=g x := by
  obtain ⟨g,φ,h,v⟩ := SeqCompactSpace.tendsto_subseq F
  refine ⟨g,φ,h,fun x => ?_⟩
  have p := tendsto_pi_nhds.mp v x
  exact p.eventually (show ∀ᶠ a in 𝓝 (g x), a=g x by simp [nhds_discrete])

abbrev Word := FreeMonoid ℕ
def letters (w : Word) : Block := w.toList.toFinset
def good (w : Word) (d : ℕ) :=
  (letters w).Nonempty ∧ (∀ x ∈ w.toList, d < x) ∧ w.toList.Pairwise (· < ·)

theorem building {a : Stream' Word} {w} (h : Hindman.FP a w) :
    ∀ d, (∀ i, a.get i=FreeMonoid.of (i+d+1)) → good w d := by
  induction h with
  | head a =>
    intro d e
    rw [show a.head=a.get 0 from rfl,e]
    simp [good,letters]
  | of_tail a b _ ih =>
    intro d e
    obtain ⟨p,t,s⟩ := ih (d+1) (by intro i;rw [Stream'.get_tail,e];congr 1;omega)
    exact ⟨p,fun x g => lt_trans (by omega) (t x g),s⟩
  | cons a b _ ih =>
    intro d e
    obtain ⟨_,t,s⟩ := ih (d+1) (by intro i;rw [Stream'.get_tail,e];congr 1;omega)
    rw [show a.head=a.get 0 from rfl,e]
    unfold good letters
    simp only [Nat.zero_add,FreeMonoid.toList_mul,FreeMonoid.toList_of,List.singleton_append]
    refine ⟨⟨d+1,by simp⟩,?_,List.pairwise_cons.mpr ⟨t,s⟩⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · omega
    exact lt_trans (by omega : d < d+1) (t i hi)

theorem wordsMono (f : Block → Fin k) : ∃ (c : Fin k) (b : Stream' Word),
    ∀ w, Hindman.FP b w → good w 0 ∧ f (letters w)=c := by
  let a : Stream' Word := fun i => FreeMonoid.of (i+1)
  let S := fun c => {w | good w 0 ∧ f (letters w)=c}
  have cov : ∀ w, Hindman.FP a w → w ∈ ⋃₀ Set.range S := by
    intro w h
    exact Set.mem_sUnion.mpr ⟨_,⟨f (letters w),rfl⟩,building h 0 (by intro;rfl),rfl⟩
  obtain ⟨_,⟨c,rfl⟩,b,u⟩ := Hindman.FP_partition_regular a _ (Set.finite_range S) cov
  exact ⟨c,b,u⟩

theorem selected {b : Stream' Word} (S : Finset (Fin m)) (p : S.Nonempty) :
    ∀ x, (∀ i ∈ S, x ≤ i.val) →
      ∃ w, Hindman.FP (b.drop x) w ∧ letters w=S.biUnion (fun i => letters (b.get i.val)) := by
  induction S using Finset.eraseInduction with
  | H S ih =>
    obtain ⟨i,w,l⟩ := exists_min_image S Fin.val p
    intro x g
    have e : b.drop i.val=(b.drop x).drop (i.val-x) := by
      rw [Stream'.drop_drop,Nat.add_sub_of_le (g i w)]
    have sub : ∀ y, Hindman.FP (b.drop i.val) y → Hindman.FP (b.drop x) y := by
      rw [e]
      exact fun _ h => Hindman.FP_drop_subset_FP _ _ h
    rw [←insert_erase w,biUnion_insert]
    rcases (S.erase i).eq_empty_or_nonempty with t|t
    · refine ⟨(b.drop i.val).head,sub _ (.head _),?_⟩
      simp [t]
    have h (j) (m : j ∈ S.erase i) : i.val+1 ≤ j.val :=
      lt_of_le_of_ne (l j (mem_erase.mp m).2) (fun eq => (mem_erase.mp m).1 (Fin.ext eq.symm))
    obtain ⟨r,q,d⟩ := ih i w t _ h
    have u : b.drop (i.val+1)=(b.drop i.val).tail := by
      rw [Stream'.tail_drop,Stream'.drop_succ]
    rw [u] at q
    refine ⟨_,sub _ (.cons _ _ q),?_⟩
    rw [Stream'.head_drop,←d]
    simp [letters]

theorem unlimited (f : Block → Fin k) (m : ℕ) :
    ∃ A : Fin m → Block, ordered A ∧ (∀ i, ∀ x ∈ A i, 0 < x) ∧
      ∃ c, ∀ S : Finset (Fin m), S.Nonempty → f (S.biUnion A)=c := by
  obtain ⟨c,b,v⟩ := wordsMono f
  let A := fun i : Fin m => letters (b.get i.val)
  have g (i : Fin m) := (v _ (Hindman.FP.singleton b i.val)).1
  refine ⟨A,⟨fun i => (g i).1,?_⟩,fun i x h => (g i).2.1 x (List.mem_toFinset.mp h),c,?_⟩
  · intro i j h x p y q
    have bnd := (v _ (Hindman.FP.mul_two b i.val j.val h)).1.2.2
    rw [FreeMonoid.toList_mul] at bnd
    exact (List.pairwise_append.mp bnd).2.2 x (List.mem_toFinset.mp p) y (List.mem_toFinset.mp q)
  intro S d
  obtain ⟨w,u,e⟩ := selected (b:=b) S d 0 (fun _ _ => Nat.zero_le _)
  simpa only [e,A] using (v w ((Hindman.FP_drop_subset_FP b 0) u)).2

theorem prove_claim_1 : claim_1 := by
  intro k m
  by_contra! no
  choose F h using fun i : ℕ => no (i+1) (Nat.succ_pos _)
  obtain ⟨f,φ,s,g⟩ := subseq F
  obtain ⟨A,a,p,c,v⟩ := unlimited f m
  obtain ⟨r,b⟩ := (univ.biUnion A).finite_toSet.bddAbove
  have e : ∀ᶠ i in atTop, ∀ S : Finset (Fin m), F (φ i) (S.biUnion A)=f (S.biUnion A) :=
    eventually_all.mpr fun _ => g _
  obtain ⟨i,z,u⟩ := (e.and (eventually_ge_atTop r)).exists
  have l (j) : A j ⊆ Icc 1 (φ i+1) := by
    intro x hx
    have t : x ≤ r := b (mem_biUnion.mpr ⟨j,mem_univ _,hx⟩)
    exact mem_Icc.mpr ⟨p j x hx,t.trans ((u.trans (s.id_le i)).trans (Nat.le_succ _))⟩
  obtain ⟨S,d,w⟩ := h (φ i) A a l c
  exact w ((z S).trans (v S d))

end Audit.A10321
