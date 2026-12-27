import Audit.A9803
import Audit.A9803s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9970

open Audit.A9803 Audit.A9803s1
open Relation

abbrev Scheme := ℕ × List (ℕ × ℕ)

def layout (k : Fin 6) : Scheme :=
  diagrams.getD k.val (0, [])

def toShape (k : Fin 6) (i : ℕ) : Fin 11 :=
  let rows : List (List (Fin 11)) :=
   [[0,8,4,9,10,7,6,5,3,1,2],
   [0,8,4,9,10,7,6,5],
   [0,8,4,9,10,7,6,5,1],
   [0,8,4,9,10,3,1,2],
   [0,8,4,9,10,6,3,1,2],
   [0,8,4,9,10,7,1]]
  (rows.getD k.val []).getD i 0

def localIdx (k : Fin 6) : Fin 11 → ℕ :=
  ![![0,9,10,8,2,7,6,5,1,3,4],
    ![0,0,0,0,2,7,6,5,1,3,4],
    ![0,8,0,0,2,7,6,5,1,3,4],
    ![0,6,7,5,2,0,0,0,1,3,4],
    ![0,7,8,6,2,0,5,0,1,3,4],
    ![0,6,0,0,2,0,0,5,1,3,4]] k

def depthInShape : Fin 11 → ℕ := ![0,1,1,2,3,4,5,5,6,2,2]

theorem layoutsAll : ∀ d ∈ diagrams, ∃ k : Fin 6, d = layout k := by decide +kernel
theorem layoutsValid : ∀ k : Fin 6, layout k ∈ diagrams := by decide +kernel

theorem oldIndex : ∀ k : Fin 6, ∀ i ∈ shapeIndex k,
    localIdx k i < (layout k).1 ∧ toShape k (localIdx k i) = i := by decide +kernel

theorem newIndex (k : Fin 6) (i : ℕ) (hi : i < (layout k).1) :
    toShape k i ∈ shapeIndex k ∧ localIdx k (toShape k i) = i := by
  have b : ∀ k, (layout k).1 ≤ 11 := by decide +kernel
  have cert : ∀ k, ∀ j : Fin 11, j.val < (layout k).1 →
      toShape k j.val ∈ shapeIndex k ∧ localIdx k (toShape k j.val) = j.val := by decide +kernel
  exact cert k ⟨i, lt_of_lt_of_le hi (b k)⟩ hi

theorem marked : ∀ k, toShape k 2 = 4 ∧ localIdx k 4 = 2 := by decide +kernel

theorem edgeValid : ∀ k, ∀ e ∈ (layout k).2, shapeLe (toShape k e.1) (toShape k e.2) = true := by
  decide +kernel

theorem orderRefl : ∀ i, shapeLe i i = true := by decide +kernel
theorem orderStep : ∀ i j l, shapeLe i j = true → shapeLe j l = true → shapeLe i l = true := by
  decide +kernel

theorem oldLink : ∀ k : Fin 6, ∀ i ∈ shapeIndex k, ∀ j ∈ shapeIndex k,
    shapeLe i j = true → i = j ∨
    ∃ l ∈ shapeIndex k, shapeLe i l = true ∧ depthInShape l < depthInShape j ∧
      (localIdx k l,localIdx k j) ∈ (layout k).2 := by
  decide +kernel

theorem localPath (k : Fin 6) (i : Fin 11) (hi : i ∈ shapeIndex k)
    (j : Fin 11) (hj : j ∈ shapeIndex k) (he : shapeLe i j = true) :
    ReflTransGen (fun x y : ℕ => (x,y) ∈ (layout k).2) (localIdx k i) (localIdx k j) := by
  suffices ∀ n : ℕ, ∀ j ∈ shapeIndex k, shapeLe i j = true → depthInShape j < n →
      ReflTransGen (fun x y : ℕ => (x,y) ∈ (layout k).2) (localIdx k i) (localIdx k j) from
    this _ j hj he (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro l _ _ hl; omega
  | succ n ih =>
    intro l hl ha hd
    rcases oldLink k i hi l hl ha with rfl | ⟨m,hm,hm',hlt,e⟩
    · exact .refl
    · exact (ih m hm hm' (by omega)).tail e

theorem pathOrder (k : Fin 6) (i : ℕ) (hi : i < (layout k).1)
    (j : ℕ) (hj : j < (layout k).1) :
    ReflTransGen (fun x y : ℕ => (x,y) ∈ (layout k).2) i j ↔
      shapeLe (toShape k i) (toShape k j) = true := by
  constructor
  · intro h
    clear hi hj
    induction h with
    | refl => exact orderRefl _
    | tail _ he ih => exact orderStep _ _ _ ih (edgeValid k (_,_) he)
  · intro h
    have hu := localPath k _ (newIndex k i hi).1 _ (newIndex k j hj).1 h
    rwa [(newIndex k i hi).2,(newIndex k j hj).2] at hu

theorem maps (L : Type) [Lattice L] [BoundedOrder L] (a : L) (k : Fin 6) :
    (∃ e : Fin 11 → L, diagramAt a k e) ↔ appears a (layout k).1 (layout k).2 := by
  constructor
  · rintro ⟨e, h4, hin, ho, hm, hj⟩
    refine ⟨fun i => e (toShape k i), ?_, ?_, ?_, ?_⟩
    · exact (congrArg e (marked k).1).trans h4
    · intro i hi j h eij
      obtain ⟨ai,bi⟩ := newIndex k i hi
      obtain ⟨aj,bj⟩ := newIndex k j h
      exact bi.symm.trans ((congrArg (localIdx k) (hin _ ai _ aj eij)).trans bj)
    · intro i hi j h
      exact (ho _ (newIndex k i hi).1 _ (newIndex k j h).1).trans (pathOrder k i hi j h).symm
    · intro i hi j h
      obtain ⟨m,hmt,me⟩ := hm _ (newIndex k i hi).1 _ (newIndex k j h).1
      obtain ⟨u,hut,ue⟩ := hj _ (newIndex k i hi).1 _ (newIndex k j h).1
      exact ⟨⟨localIdx k m,(oldIndex k m hmt).1,(congrArg e (oldIndex k m hmt).2).trans me⟩,
        ⟨localIdx k u,(oldIndex k u hut).1,(congrArg e (oldIndex k u hut).2).trans ue⟩⟩
  · rintro ⟨f,h2,hin,ho,hops⟩
    refine ⟨fun i => f (localIdx k i), (congrArg f (marked k).2).trans h2, ?_, ?_, ?_, ?_⟩
    · intro i hi j hj eij
      obtain ⟨ai,bi⟩ := oldIndex k i hi
      obtain ⟨aj,bj⟩ := oldIndex k j hj
      exact bi.symm.trans ((congrArg (toShape k) (hin _ ai _ aj eij)).trans bj)
    · intro i hi j hj
      obtain ⟨ai,bi⟩ := oldIndex k i hi
      obtain ⟨aj,bj⟩ := oldIndex k j hj
      have h := (ho _ ai _ aj).trans (pathOrder k _ ai _ aj)
      rwa [bi,bj] at h
    · intro i hi j hj
      obtain ⟨m,hmt,me⟩ := (hops _ (oldIndex k i hi).1 _ (oldIndex k j hj).1).1
      obtain ⟨a1,b1⟩ := newIndex k m hmt
      exact ⟨toShape k m,a1,(congrArg f b1).trans me⟩
    · intro i hi j hj
      obtain ⟨m,hmt,me⟩ := (hops _ (oldIndex k i hi).1 _ (oldIndex k j hj).1).2
      obtain ⟨a1,b1⟩ := newIndex k m hmt
      exact ⟨toShape k m,a1,(congrArg f b1).trans me⟩

theorem laws (L : Type) [Lattice L] [BoundedOrder L] (a : L) (V : L → L → L) :
    nullLaw a V ↔ interior a ∧ IdNull a V := by
  constructor
  · rintro ⟨ha,hb,hc,hs,hm,h0,h1,hi⟩
    exact ⟨⟨ha,hb⟩,⟨⟨hc,fun x y z => (hs x y z).symm,fun x y z h => (hm x y z h).1,h0,h1⟩,hi⟩⟩
  · rintro ⟨⟨ha,hb⟩,h⟩
    refine ⟨ha,hb,h.comm,fun x y z => (h.assoc x y z).symm,?_,h.bot,h.top,h.idem⟩
    intro x y z e
    exact ⟨h.mono x y z e, by rw [h.comm z x, h.comm z y]; exact h.mono x y z e⟩

theorem solution : Audit.A9803.claim_1 ↔ Audit.A9803s1.claim_1 := by
  constructor
  · intro orig L lat bo a d hd ap
    obtain ⟨k,rfl⟩ := layoutsAll d hd
    obtain ⟨e,h⟩ := (maps L a k).mpr ap
    rintro ⟨V,hV⟩
    obtain ⟨ha,hI⟩ := (laws L a V).mp hV
    exact orig L a ha ⟨k,e,h⟩ ⟨V,hI⟩
  · rintro alt L lat bo a ha ⟨k,e,h⟩ ⟨V,hV⟩
    exact alt L a (layout k) (layoutsValid k) ((maps L a k).mp ⟨e,h⟩)
      ⟨V,(laws L a V).mpr ⟨ha,hV⟩⟩

end Sub.S9970
