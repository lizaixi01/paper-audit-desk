import Audit.A4368
import Audit.A4368s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5507

open Audit.A4368 Audit.A4368s17 Finset
open scoped Classical

variable {V : Type}

def boolGraph (side : V → Bool) (adj : V → V → Bool)
    (hs : ∀ x y, adj x y = true → adj y x = true)
    (hc : ∀ x y, adj x y = true → side y ≠ side x) : Bigraph V where
  side := side
  adj x y := adj x y = true
  symm := hs
  cross x y h := (hc x y h).symm

noncomputable def flag (g : Bigraph V) (x y : V) := decide (g.adj x y)

theorem antiEq [DecidableEq V] (g : Bigraph V) (a : V → V → Bool)
    (ha : ∀ x y, a x y = true ↔ g.adj x y) (B : Finset V) (u : V) :
    AntiSet g.side a B u = anti g B u := by
  unfold AntiSet anti
  apply filter_congr
  intro v _
  rw [ne_comm,← ha]
  simp

theorem bipEq [DecidableEq V] (g : Bigraph V) (a : V → V → Bool)
    (ha : ∀ x y, a x y = true ↔ g.adj x y) (s : ℕ) (B : Finset V) :
    IsBipU g.side a s B ↔ Bip g s B := by
  unfold Bip IsBipU
  simp only [antiEq g a ha]

theorem flagOk (g : Bigraph V) (x y : V) : flag g x y = true ↔ g.adj x y :=
  by simp [flag]

theorem flagSymm (g : Bigraph V) (x y : V) (h : flag g x y = true) : flag g y x = true :=
  (flagOk g y x).mpr (g.symm x y ((flagOk g x y).mp h))

theorem flagCross (g : Bigraph V) (x y : V) (h : flag g x y = true) : g.side y ≠ g.side x :=
  (g.cross x y ((flagOk g x y).mp h)).symm

theorem rankedList (A : Finset V) (f : V → ℕ)
    (inj : ∀ y ∈ A, ∀ z ∈ A, f y = f z → y = z) (lt : ∀ x ∈ A, f x < A.card) :
    ∃ L : List V, L.Nodup ∧ L.toFinset = A ∧ ∀ x ∈ A, L.idxOf x = f x := by
  let a : ↥A → Fin A.card := fun x => ⟨f x.val,lt x.val x.property⟩
  have ha : Function.Bijective a := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨fun x y e => Subtype.ext (inj _ x.property _ y.property (congrArg Fin.val e)),by simp⟩
  let e := Equiv.ofBijective a ha
  let u := fun i : Fin A.card => (e.symm i).val
  let L := List.ofFn u
  have nd : L.Nodup :=
    List.nodup_ofFn.mpr fun _ _ h => e.symm.injective (Subtype.ext h)
  have ev (x : V) (hx : x ∈ A) : u (e ⟨x,hx⟩) = x :=
    congrArg Subtype.val (e.symm_apply_apply _)
  refine ⟨L,nd,?_,?_⟩
  · ext x
    rw [List.mem_toFinset,List.mem_ofFn]
    exact ⟨fun ⟨i,h⟩ => h ▸ (e.symm i).property,fun h => ⟨_,ev x h⟩⟩
  · intro x hx
    have he : f x < L.length := by simpa [L] using lt x hx
    have hg : L[f x] = x := by
      unfold L
      rw [List.getElem_ofFn]
      exact ev x hx
    exact (congrArg (fun y => L.idxOf y) hg.symm).trans (nd.idxOf_getElem _ he)

theorem dropMember (L : List V) (nd : L.Nodup) (i : ℕ) (x : V) :
    x ∈ L.drop i ↔ x ∈ L ∧ i ≤ L.idxOf x := by
  constructor
  · intro h
    refine ⟨List.mem_of_mem_drop h,?_⟩
    obtain ⟨j,hj,e⟩ := List.mem_drop_iff_getElem.mp h
    rw [← e,nd.idxOf_getElem]
    omega
  · rintro ⟨h,le⟩
    have lt := List.idxOf_lt_length_of_mem h
    apply List.mem_drop_iff_getElem.mpr
    refine ⟨L.idxOf x-i,by omega,?_⟩
    simp only [Nat.add_sub_of_le le]
    exact List.getElem_idxOf lt

theorem nextMember (L : List V) (nd : L.Nodup) (i : ℕ) (x : V) :
    x ∈ (L.drop i).take 1 ↔ x ∈ L ∧ L.idxOf x = i := by
  constructor
  · intro h
    refine ⟨List.mem_of_mem_drop (List.mem_of_mem_take h),?_⟩
    obtain ⟨j,hj,e⟩ := List.mem_take_iff_getElem.mp h
    have hj0 : j = 0 := by omega
    subst j
    rw [List.getElem_drop] at e
    rw [← e,nd.idxOf_getElem,Nat.add_zero]
  · rintro ⟨hm,e⟩
    have lt := List.idxOf_lt_length_of_mem hm
    apply List.mem_take_iff_getElem.mpr
    refine ⟨0,by rw [List.length_drop]; omega,?_⟩
    simp only [List.getElem_drop,Nat.add_zero,← e]
    exact List.getElem_idxOf lt

def intervalRule (A B : Finset V) (f : V → ℕ) (q i : ℕ) : Prop :=
    i ≤ q ∧ (∀ y ∈ A, f y < i → y ∈ B) ∧
    (i < q → ∀ y ∈ A, f y = i → y ∉ B) ∧
    (i = q → ∀ y ∈ A, q ≤ f y → y ∉ B)

theorem childSets (P C X B : Finset V) (L : List V) (q i : ℕ)
    (within : Within P C B) (dx : Disjoint B X) :
    InChild P C X L q i B ↔ picked L i ⊆ B ∧ Disjoint B (dropped L q i) := by
  constructor
  · rintro ⟨⟨h,_⟩,d⟩
    exact ⟨subset_union_right.trans h,(disjoint_union_right.mp d).2⟩
  · rintro ⟨p,d⟩
    refine ⟨⟨union_subset within.1 p,?_⟩,disjoint_union_right.mpr ⟨dx,d⟩⟩
    intro x hx
    by_cases h : x ∈ P ∪ picked L i
    · exact mem_union_left _ h
    · rw [mem_union,not_or] at h
      exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_union.mp (within.2 hx)).resolve_left h.1,
        fun z => (mem_union.mp z).elim h.2 (disjoint_left.mp d hx)⟩)

theorem childRule (P C X A B : Finset V) (L : List V) (f : V → ℕ) (q : ℕ)
    (nd : L.Nodup) (set : L.toFinset = A) (fr : ∀ x ∈ A, L.idxOf x = f x)
    (within : Within P C B) (dx : Disjoint B X) (i : ℕ) (hi : i ≤ q) :
    InChild P C X L q i B ↔ intervalRule A B f q i := by
  have mem (x : V) : x ∈ L ↔ x ∈ A := by rw [← set,List.mem_toFinset]
  have pick (x : V) : x ∈ picked L i ↔ x ∈ A ∧ f x < i := by
    rw [picked,List.mem_toFinset]
    constructor
    · intro h
      have hl := List.mem_of_mem_take h
      have ha := (mem _).mp hl
      exact ⟨ha,(fr x ha) ▸ (List.mem_take_iff_idxOf_lt hl).mp h⟩
    · rintro ⟨ha,h⟩
      exact (List.mem_take_iff_idxOf_lt ((mem _).mpr ha)).mpr (by rwa [fr x ha])
  have drop (x : V) : x ∈ dropped L q i ↔
      x ∈ A ∧ ((i < q ∧ f x = i) ∨ (i = q ∧ q ≤ f x)) := by
    unfold dropped
    split_ifs with l
    · rw [List.mem_toFinset,nextMember L nd,mem]
      by_cases hx : x ∈ A
      · simp [hx,fr x hx,l,l.ne]
      · simp [hx]
    · have e := hi.antisymm (le_of_not_gt l)
      rw [List.mem_toFinset,dropMember L nd,mem]
      by_cases hx : x ∈ A
      · simp [hx,fr x hx,e]
      · simp [hx]
  rw [childSets _ _ _ _ _ _ _ within dx]
  constructor
  · rintro ⟨p,d⟩
    exact ⟨hi,fun y hy t => p ((pick _).mpr ⟨hy,t⟩),
      fun l y hy e h => disjoint_left.mp d h ((drop _).mpr ⟨hy,.inl ⟨l,e⟩⟩),
      fun l y hy e h => disjoint_left.mp d h ((drop _).mpr ⟨hy,.inr ⟨l,e⟩⟩)⟩
  · rintro ⟨_,p,l,r⟩
    constructor
    · intro x hx
      exact p x ((pick _).mp hx).1 ((pick _).mp hx).2
    · apply disjoint_left.mpr
      intro x hb h
      obtain ⟨hx,t⟩ := (drop _).mp h
      exact t.elim (fun z => l z.1 x hx z.2 hb) (fun z => r z.1 x hx z.2 hb)

theorem uniqueBridge (P C X A B : Finset V) (L : List V) (f : V → ℕ) (q : ℕ)
    (nd : L.Nodup) (set : L.toFinset = A) (fr : ∀ x ∈ A, L.idxOf x = f x)
    (within : Within P C B) (dx : Disjoint B X) :
    (∃! i : Fin (q+1), InChild P C X L q i.val B) ↔ (∃! i : ℕ, intervalRule A B f q i) := by
  have eq := childRule P C X A B L f q nd set fr within dx
  constructor
  · rintro ⟨i,h,uniq⟩
    refine ⟨i.val,(eq i (Nat.le_of_lt_succ i.isLt)).mp h,?_⟩
    intro j hj
    exact congrArg Fin.val (uniq ⟨j,Nat.lt_succ_of_le hj.1⟩ ((eq j hj.1).mpr hj))
  · rintro ⟨i,h,uniq⟩
    refine ⟨⟨i,Nat.lt_succ_of_le h.1⟩,(eq i h.1).mpr h,?_⟩
    intro j hj
    exact Fin.ext (uniq j.val ((eq j (Nat.le_of_lt_succ j.isLt)).mp hj))

theorem splitCard (g : Bigraph V) (P C : Finset V) (u : V) (d : Disjoint P C) :
    (anti g (P ∪ C) u).card = (anti g P u).card + (anti g C u).card := by
  unfold anti
  rw [filter_union,card_union_of_disjoint (disjoint_filter_filter d)]

theorem slotCount (g : Bigraph V) (P C B : Finset V) (p : V) (q s : ℕ)
    (d : Disjoint P C) (pp : p ∈ P) (lo : P ⊆ B) (b : Bip g s B)
    (hq : q + (anti g P p).card = s) : (anti g C p ∩ B).card ≤ q := by
  have inc : anti g P p ∪ (anti g C p ∩ B) ⊆ anti g B p := by
    intro v hv
    rcases mem_union.mp hv with hp|hc
    · exact filter_subset_filter _ lo hp
    · exact mem_filter.mpr ⟨(mem_inter.mp hc).2,(mem_filter.mp (mem_inter.mp hc).1).2⟩
  have dz : Disjoint (anti g P p) (anti g C p ∩ B) :=
    Disjoint.mono_right inter_subset_left (disjoint_filter_filter d)
  have t := (card_le_card inc).trans (b p (lo pp))
  rw [card_union_of_disjoint dz] at t
  omega

noncomputable def starModel (A : Finset V) : Bigraph V where
  side x := decide (x ∈ A)
  adj _ _ := False
  symm _ _ := id
  cross _ _ := False.elim

theorem oneVertex (g : Bigraph V) (p : V) (q : ℕ) (h : 0 < q) :
    Bip g q {p} := by
  intro u _
  exact (card_le_card (filter_subset _ {p})).trans (by rw [card_singleton]; exact h)

theorem twoVertices (g : Bigraph V) (p x : V) (q : ℕ) (h : 0 < q) :
    Bip g q (insert x {p}) := by
  intro v hv
  have sub : anti g (insert x {p}) v ⊆ (insert x {p} : Finset V).erase v := by
    intro w hw
    obtain ⟨m,ne,_⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨fun e => ne (congrArg g.side e.symm),m⟩
  apply (card_le_card sub).trans
  rw [card_erase_of_mem hv]
  have a := card_insert_le x ({p} : Finset V)
  rw [card_singleton] at a
  omega

theorem oneNode [Fintype V] (g : Bigraph V) (q : ℕ) (hq : 0 < q) (p : V)
    (A : Finset V) (out : p ∉ A) :
    Node g q {p} A (univ \ (insert p A)) := by
  refine ⟨oneVertex g p q hq,by simp [out],by simp,?_,?_⟩
  · exact disjoint_left.mpr fun x hx ht => (mem_sdiff.mp ht).2 (mem_insert_of_mem hx)
  · intro u
    rw [mem_union,mem_sdiff,mem_insert,mem_singleton]
    have b := twoVertices g p u q hq
    by_cases he : u = p
    · subst u
      simp [out]
    by_cases hm : u ∈ A <;> simp [he,b,hm]

theorem starCount (A : Finset V) (p : V) (np : p ∉ A) :
    anti (starModel A) {p} p = ∅ ∧ anti (starModel A) A p = A ∧
    anti (starModel A) ({p} ∪ A) p = A := by
  have h0 : anti (starModel A) {p} p = ∅ := by simp [anti,starModel]
  have hu : anti (starModel A) A p = A := by
    apply filter_true_of_mem
    intro x hx
    simp [starModel,np,hx]
  refine ⟨h0,hu,?_⟩
  unfold anti at *
  rw [filter_union,h0,empty_union,hu]

theorem starSolution (A B : Finset V) (p : V) (np : p ∉ A) (q : ℕ)
    (hq : 0 < q) (hb : (A ∩ B).card ≤ q) :
    Bip (starModel A) q (insert p (A ∩ B)) := by
  intro x hx
  rcases mem_insert.mp hx with rfl|hm
  · refine (card_le_card ?_).trans hb
    intro y hy
    obtain ⟨mem,ne,_⟩ := mem_filter.mp hy
    exact (mem_insert.mp mem).resolve_left (fun e => ne (congrArg _ e.symm))
  · have sub : anti (starModel A) (insert p (A ∩ B)) x ⊆ {p} := by
      intro y hy
      obtain ⟨m,ne,_⟩ := mem_filter.mp hy
      rcases mem_insert.mp m with e|h
      · exact mem_singleton.mpr e
      · exact False.elim (ne (by simp [starModel,(mem_inter.mp hm).1,(mem_inter.mp h).1]))
    exact (card_le_card sub).trans (by rw [card_singleton]; exact hq)

theorem rankedChoice [Fintype V] (t : Audit.A4368s17.claim_1)
    (A B : Finset V) (p : V) (np : p ∉ A) (q : ℕ) (sm : (A ∩ B).card ≤ q)
    (room : q+1 ≤ A.card) (f : V → ℕ)
    (inj : ∀ y ∈ A, ∀ z ∈ A, f y = f z → y = z) (lt : ∀ x ∈ A, f x < A.card) :
    ∃! i : ℕ, intervalRule A B f q i := by
  by_cases z : q = 0
  · subst q
    refine ⟨0,⟨le_rfl,fun _ _ h => False.elim (Nat.not_lt_zero _ h),
      fun h => False.elim (lt_irrefl _ h),?_⟩,fun i h => Nat.eq_zero_of_le_zero h.1⟩
    intro _ y hy _ hb
    exact (Nat.not_lt_of_ge sm) (card_pos.mpr ⟨y,mem_inter.mpr ⟨hy,hb⟩⟩)
  have pos := Nat.pos_of_ne_zero z
  let g := starModel A
  let X := univ \ (insert p A)
  let D := insert p (A ∩ B)
  obtain ⟨e0,e1,e2⟩ := starCount A p np
  have nd := oneNode g q pos p A np
  have overfull : q+1 ≤ (anti g ({p} ∪ A) p).card := by rw [show g = starModel A from rfl,e2]; exact room
  obtain ⟨u,mem,_,_,claim⟩ := t g q pos _ _ _ nd ⟨p,mem_singleton_self _,overfull⟩
  rw [mem_singleton] at mem
  subst u
  dsimp only [g] at claim
  rw [e0,e1,card_empty,Nat.sub_zero] at claim
  obtain ⟨L,unique,set,ranks⟩ := rankedList A f inj lt
  have wr : Within {p} A D := by
    unfold D
    refine ⟨singleton_subset_iff.mpr (mem_insert_self _ _),?_⟩
    rw [singleton_union]
    exact insert_subset_insert p inter_subset_left
  have dx : Disjoint D X := disjoint_left.mpr fun y hy hx =>
    (mem_sdiff.mp hx).2 (by simpa only [singleton_union] using wr.2 hy)
  have h := claim.2.2.2 L unique set D wr (starSolution A B p np q pos sm)
  have r := (uniqueBridge {p} A X A D L f q unique set ranks wr dx).mp h
  have conv (i : ℕ) : intervalRule A D f q i ↔ intervalRule A B f q i := by
    have mem (x : V) (hx : x ∈ A) : x ∈ D ↔ x ∈ B := by
      have ne : x ≠ p := fun e => np (e ▸ hx)
      simp [D,hx,ne]
    unfold intervalRule
    simp +contextual only [mem]
  obtain ⟨i,hc,hi⟩ := r
  exact ⟨i,(conv i).mp hc,fun j hj => hi j ((conv j).mpr hj)⟩

theorem choiceList (A : Finset V) : ∃ L : List V, L.Nodup ∧ L.toFinset = A :=
  ⟨A.toList,A.nodup_toList,A.toList_toFinset⟩

theorem solution : Audit.A4368.claim_17 ↔ Audit.A4368s17.claim_1 := by
  constructor
  · intro t V _ g s hs P C X node ex
    obtain ⟨u,hu,overfull⟩ := ex
    obtain ⟨p,hp,mx⟩ := exists_max_image P (fun v => (anti g (P ∪ C) v).card) ⟨u,hu⟩
    have above : s+1 ≤ (anti g (P ∪ C) p).card := overfull.trans (mx u hu)
    let q := s - (anti g P p).card
    let A := anti g C p
    have main (L : List V) (nd : L.Nodup) (ha : L.toFinset = A) :
        (q + 1 ≤ A.card ∧ (anti g (P ∪ C) p).card = (anti g P p).card + A.card) ∧
        ∀ B : Finset V, P ⊆ B → B ⊆ P ∪ C → Bip g s B →
          (A ∩ B).card ≤ q ∧ ∃! i : ℕ, intervalRule A B (fun x => L.idxOf x) q i := by
      have el (x : V) (hx : x ∈ A) : x ∈ L := List.mem_toFinset.mp (ha.symm ▸ hx)
      have f := t V g.side (flag g) (flagSymm g) (flagCross g) s q hs P C X p
        (fun x => L.idxOf x) (disjoint_iff_inter_eq_empty.mp node.2.1)
        (disjoint_iff_inter_eq_empty.mp node.2.2.1) (disjoint_iff_inter_eq_empty.mp node.2.2.2.1)
        hp ((bipEq g _ (flagOk g) _ _).mpr node.1)
      simp only [antiEq g _ (flagOk g),bipEq g _ (flagOk g)] at f
      apply f mx above (Nat.sub_add_cancel (node.1 p hp))
      · intro y hy z _ h
        exact (List.idxOf_inj (el y hy)).mp h
      · intro y hy
        change L.idxOf y < A.card
        rw [← ha,List.toFinset_card_of_nodup nd]
        exact List.idxOf_lt_length_of_mem (el _ hy)
    obtain ⟨L,nd,eq⟩ := choiceList A
    obtain ⟨⟨room,add⟩,res⟩ := main L nd eq
    refine ⟨p,hp,above,mx,?_,room,?_,?_⟩
    · change A.card = _ - _
      rw [add,Nat.add_sub_cancel_left]
    · intro B w b
      rw [inter_comm]
      exact (res B w.1 w.2 b).1
    · intro W nw ew B w b
      have dx := Disjoint.mono_left w.2 (disjoint_union_left.mpr ⟨node.2.2.1,node.2.2.2.1⟩)
      exact (uniqueBridge P C X A B W (fun x => W.idxOf x) q nw ew
        (fun _ _ => rfl) w dx).mpr ((main W nw ew).2 B w.1 w.2 b).2
  · intro t V _ d side adj sy cr s q hs P C X p f pc _ _ hp _ _ ab eq inj lt
    have de : d = Classical.typeDecidableEq _ := Subsingleton.elim _ _
    subst d
    let g := boolGraph side adj sy cr
    have he : ∀ x y, adj x y = true ↔ g.adj x y := fun _ _ => Iff.rfl
    have same (D : Finset V) (x : V) : AntiSet side adj D x = anti g D x := antiEq g adj he D x
    have sep := disjoint_iff_inter_eq_empty.mpr pc
    let A := anti g C p
    have room : q+1 ≤ A.card := by
      have a : s < (anti g (P ∪ C) p).card := (same _ _).symm ▸ ab
      have b : q + (anti g P p).card = s := by rw [← same]; exact eq
      rw [splitCard g P C p sep] at a
      unfold A
      omega
    have num : q + (anti g P p).card = s := by rw [← same]; exact eq
    have out : p ∉ A := fun h => disjoint_left.mp sep hp (mem_filter.mp h).1
    have inj' : ∀ y ∈ A, ∀ z ∈ A, f y = f z → y = z := by
      unfold A
      rw [← same]
      exact inj
    have lt' : ∀ x ∈ A, f x < A.card := by unfold A; rw [← same]; exact lt
    have rule : (q+1 ≤ A.card ∧ (anti g (P ∪ C) p).card = (anti g P p).card + A.card) ∧
        ∀ B : Finset V, P ⊆ B → B ⊆ P ∪ C → IsBipU side adj s B →
          (A ∩ B).card ≤ q ∧ ∃! i : ℕ, intervalRule A B f q i := by
      refine ⟨⟨room,splitCard g P C p sep⟩,?_⟩
      intro B lo _ hb
      have cap := slotCount g P C B p q s sep hp lo ((bipEq g adj he s B).mp hb) num
      exact ⟨cap,rankedChoice t A B p out q cap room f inj' lt'⟩
    unfold A at rule
    simp only [← same] at rule
    exact rule

end Sub.S5507
