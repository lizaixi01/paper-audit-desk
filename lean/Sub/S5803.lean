import Audit.A4292
import Audit.A4292s47

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5803

open Audit.A4292.Friedman0405020WalkReadback Audit.A4292s47 Finset
open scoped Classical
variable {n k d s v e : ℕ}

-- The two records of first visits: sorted first indices and the list
-- obtained by erasing repeated visits from left to right.
def new17 {α : Type} [DecidableEq α] : List α → List α → List α
  | [],_ => []
  | a :: l, seen => if a ∈ seen then new17 l seen else a :: new17 l (a :: seen)

theorem loop17 {α : Type} [DecidableEq α] (l seen : List α) :
    List.eraseDupsBy.loop (· == ·) l seen = seen.reverse ++ new17 l seen := by
  induction l generalizing seen with
  | nil => simp [List.eraseDupsBy.loop,new17]
  | cons a l ih =>
    have hh : (seen.any (a == ·)) = true ↔ a ∈ seen := by simp
    by_cases ha : a ∈ seen
    · simp [List.eraseDupsBy.loop,new17,ha,ih,hh.mpr ha]
    · have h : (seen.any (a == ·)) = false := by simp [← Bool.not_eq_true,hh,ha]
      simp [List.eraseDupsBy.loop,new17,ha,ih,h]

theorem newMem17 {α : Type} [DecidableEq α] (l seen : List α) (x : α) :
    x ∈ new17 l seen ↔ x ∈ l ∧ x ∉ seen := by
  induction l generalizing seen with
  | nil => simp [new17]
  | cons a l ih =>
    rw [new17]
    by_cases h : x = a
    · subst a
      split <;> simp_all only [List.mem_cons,not_true_eq_false,true_or,and_true,not_false_eq_true,and_false]
    · split <;> simp [h,ih]

theorem firstOrd17 {α : Type} [DecidableEq α] (l seen : List α) :
    (new17 l seen).Pairwise (fun x y => l.idxOf x < l.idxOf y) := by
  induction l generalizing seen with
  | nil => simp [new17]
  | cons a l ih =>
    have h (s : List α) (ha : a ∈ s) :
        (new17 l s).Pairwise (fun x y => (a::l).idxOf x < (a::l).idxOf y) := by
      refine List.Pairwise.imp_of_mem ?_ (ih s)
      intro x y hx hy hh
      have h1 : a ≠ x := fun e => (newMem17 _ _ _ |>.mp hx).2 (e ▸ ha)
      have h2 : a ≠ y := fun e => (newMem17 _ _ _ |>.mp hy).2 (e ▸ ha)
      simpa [List.idxOf_cons,h1,h2] using hh
    rw [new17]
    split
    · exact h _ (by assumption)
    · refine List.pairwise_cons.mpr ⟨?_,h _ (by simp)⟩
      intro y hy
      have hn : a ≠ y := fun e => (newMem17 _ _ _ |>.mp hy).2 (by simp [e])
      simp [hn]

theorem indexLe17 {α : Type} [DecidableEq α] (l : List α) (i : ℕ) (hi : i < l.length) :
    l.idxOf l[i] ≤ i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.getElem_cons_succ,List.idxOf_cons]
      split
      · omega
      · exact Nat.succ_le_succ (ih i _)


def visits17 (f : Fin k → Fin n) : Prop :=
  ∃ p : Fin n → Fin k, StrictMono p ∧ ∀ j, f (p j) = j ∧ ∀ i, f i = j → p j ≤ i

theorem list17 (f : Fin k → Fin n) : (List.ofFn f).eraseDups = List.finRange n ↔ visits17 f := by
  let L := List.ofFn f
  have eq : (List.ofFn f).eraseDups = new17 L [] := by
    simp only [List.eraseDups,List.eraseDupsBy,loop17,List.reverse_nil,List.nil_append,L]
  rw [eq]
  have hidx (i : Fin k) : L.idxOf (f i) ≤ i.val := by
    simpa [L] using indexLe17 L i.val (by simp [L])
  have hv (j : Fin n) (h : j ∈ L) : L.idxOf j < k := by
    simpa [L] using List.idxOf_lt_length_iff.mpr h
  have hval (j : Fin n) (h : j ∈ L) : f ⟨L.idxOf j,hv j h⟩ = j := by
    simpa only [L,List.getElem_ofFn] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h)
  constructor
  · intro he
    have hm (j : Fin n) : j ∈ L :=
      ((newMem17 _ _ _).mp (he.symm ▸ List.mem_finRange j)).1
    let p : Fin n → Fin k := fun j => ⟨_,hv j (hm j)⟩
    refine ⟨p,?_,fun j => ⟨hval j (hm j),?_⟩⟩
    · intro i j hij
      have hp := firstOrd17 L []
      rw [he] at hp
      have hij' := List.pairwise_iff_getElem.mp hp i.val j.val
        (by simp) (by simp) hij
      simpa [p,Fin.lt_def] using hij'
    · rintro i rfl
      exact hidx i
  · rintro ⟨p,hp,h⟩
    have key (j : Fin n) : L.idxOf j = (p j).val := by
      have hm : j ∈ L := List.mem_ofFn.mpr ⟨p j,(h j).1⟩
      refine le_antisymm ?_ ((h j).2 _ (hval j hm))
      simpa only [(h j).1] using hidx (p j)
    refine List.Pairwise.eq_of_mem_iff ?_ ((List.sortedLT_finRange n).pairwise) ?_
    · apply (firstOrd17 L []).imp
      intro i j hij
      rw [key,key] at hij
      exact hp.lt_iff_lt.mp hij
    · intro a
      rw [newMem17]
      have hm : a ∈ L := List.mem_ofFn.mpr ⟨p a,(h a).1⟩
      simp [hm]


-- Forget the generator names but retain every edge id, its orientation,
-- the vertex sequence and first-occurrence order.
def trace17 (a b : Fin e → Fin v) (w : FormWalk v e k) : Prop :=
  (w.1 0).val = 0 ∧
  (∀ i, (w.1 i.castSucc = if (w.2 i).2 then b (w.2 i).1 else a (w.2 i).1) ∧
    w.1 i.succ = if (w.2 i).2 then a (w.2 i).1 else b (w.2 i).1) ∧
  visits17 w.1 ∧ visits17 (fun j => (w.2 j).1) ∧
  ∀ i, (∀ j, j < i → (w.2 j).1 ≠ (w.2 i).1) → (w.2 i).2 = false

theorem first17 {w : Fin k → Fin e × Bool} :
    (∃ p : Fin e → Fin k, StrictMono p ∧
      ∀ x, w (p x) = (x,false) ∧ ∀ i, (w i).1 = x → p x ≤ i) ↔
    visits17 (fun j => (w j).1) ∧
      ∀ i, (∀ j, j < i → (w j).1 ≠ (w i).1) → (w i).2 = false := by
  constructor
  · rintro ⟨p,hp,h⟩
    have fst (x) : (w (p x)).1 = x := congrArg Prod.fst (h x).1
    refine ⟨⟨p,hp,fun x => ⟨fst x,(h x).2⟩⟩,?_⟩
    intro i hi
    have he : p (w i).1 = i := le_antisymm ((h _).2 i rfl)
      (le_of_not_gt (fun hlt => hi _ hlt (fst _)))
    exact congrArg Prod.snd (show w i = ((w i).1,false) from
      (congrArg w he.symm).trans (h _).1)
  · rintro ⟨⟨p,hp,h⟩,hs⟩
    refine ⟨p,hp,fun x => ⟨Prod.ext (h x).1 (hs _ ?_),(h x).2⟩⟩
    intro i hi he
    exact hi.not_ge ((h x).2 i (he.trans (h x).1))

abbrev Orig17 := Audit.A4292.Friedman0405020WalkReadback.Form
abbrev ListForm17 := Audit.A4292s47.Form

theorem origLegal17 (F : Orig17 s v e) (w : FormWalk v e k) :
    F.legal w ↔ trace17 F.src F.dst w := by
  unfold Audit.A4292.Friedman0405020WalkReadback.Form.legal trace17
  exact and_congr_right (fun _ => and_congr_right (fun _ =>
    and_congr_right (fun _ => first17)))

def admissible17 (G : ListForm17 d) :=
  ∀ t ∈ G.2, t.2.1 < G.1 ∧ t.2.2 < G.1

def listSrc17 (G : ListForm17 d) (h : admissible17 G) (i : Fin G.2.length) : Fin G.1 :=
  ⟨(G.2.get i).2.1,(h _ (G.2.get_mem i)).1⟩

def listDst17 (G : ListForm17 d) (h : admissible17 G) (i : Fin G.2.length) : Fin G.1 :=
  ⟨(G.2.get i).2.2,(h _ (G.2.get_mem i)).2⟩

def rev17 (G : ListForm17 d) (w : Audit.A4292s47.Walk G k) :
    FormWalk G.1 G.2.length k := (w.1,fun i => ((w.2 i).1,!(w.2 i).2))

theorem listLegal17 (G : ListForm17 d) (h : admissible17 G) (w : Audit.A4292s47.Walk G k) :
    legal G w ↔ trace17 (listSrc17 G h) (listDst17 G h) (rev17 G w) := by
  unfold legal trace17 rev17
  simp only [list17]
  have he (i : Fin k) :
      (let x := G.2.get (w.2 i).1
       let y := if (w.2 i).2 then x else opposite x
       (w.1 i.castSucc).val = y.2.1 ∧ (w.1 i.succ).val = y.2.2) ↔
      w.1 i.castSucc = (if !(w.2 i).2 then listDst17 G h (w.2 i).1 else listSrc17 G h (w.2 i).1) ∧
      w.1 i.succ = (if !(w.2 i).2 then listSrc17 G h (w.2 i).1 else listDst17 G h (w.2 i).1) := by
    cases h' : (w.2 i).2 <;> simp [opposite,listSrc17,listDst17,Fin.ext_iff]
  constructor
  · rintro ⟨hz,hv,he',h⟩
    refine ⟨hz,fun i => (he i).mp ⟨(h i).1,(h i).2.1⟩,hv,he',?_⟩
    intro i hi
    simp only [(h i).2.2 hi,Bool.not_true]
  · rintro ⟨hz,he',hv,hd,hf⟩
    refine ⟨hz,hv,hd,?_⟩
    intro i
    have hh := (he i).mpr (he' i)
    exact ⟨hh.1,hh.2,fun hi => by simpa using hf i hi⟩


open Audit.A4292.Friedman0405020LateReadback
-- A change of name does not affect the unlabelled legal-walk count.
-- Assigning a separate generator to each edge makes every such traversal
-- realizable by a product of transpositions (including loops).
def label17 (a b : Fin e → Fin v) : Orig17 (e+2) v e where
  src := a
  dst := b
  label i := (Fin.castLE (by omega) i,false)

theorem well17 {a b : Fin e → Fin v} {w : FormWalk v e k} (h : trace17 a b w) :
    (label17 a b).isForm := by
  let g : Fin (e+2) → Equiv.Perm (Fin v) := fun j =>
    if hj : j.val < e then Equiv.swap (a ⟨_,hj⟩) (b ⟨_,hj⟩) else 1
  constructor
  · rintro ⟨i,u⟩ ⟨j,t⟩ he
    have hh := congrArg Prod.snd he
    obtain ⟨hi,ht⟩ := Prod.mk.inj hh
    have ij : i = j := Fin.castLE_injective (by omega) hi
    have ut : u = t := by
      cases u <;> cases t <;> simp [label17] at ht ⊢
    subst j t
    rfl
  · refine ⟨k,w,(origLegal17 _ _).mpr h,(positiveConstraints24 _).mpr ⟨g,?_⟩⟩
    intro i
    obtain ⟨hs,ht⟩ := h.2.1 i
    cases hu : (w.2 i).2 <;> simp [hu] at hs ht <;>
      simp [source,target,Audit.A4292.Friedman0405020WalkReadback.Form.trace,label17,
        g,hu,hs,ht,Equiv.swap_apply_left]

def emptyF17 (s : ℕ) : Collection s := fun _ _ => ∅

theorem originalZero17 (H : Audit.A4292.claim_47) (hs : 0 < s) (hk : 0 < k)
    (F : Orig17 s v e) (hf : F.isForm) : (F.legalWalks k).card = 0 := by
  have hh := H s v e k hs hk F hf (emptyF17 s)
    (fun _ _ _ h => h.elim) (fun _ _ _ _ h => h.elim) (fun _ _ _ _ _ _ => Iff.rfl)
  simpa [emptyF17,Audit.A4292.Friedman0405020WalkReadback.Form.classCount] using hh.symm

theorem noCode17 (H : Audit.A4292.claim_47) (hs : 0 < s) (hk : 0 < k)
    (F : Orig17 s v e) (hf : F.isForm) (w : FormWalk v e k) : ¬F.legal w := by
  have he := card_eq_zero.mp (originalZero17 H hs hk F hf)
  intro h
  have hw : w ∈ F.legalWalks k := mem_filter.mpr ⟨mem_univ _,h⟩
  rw [he] at hw
  exact notMem_empty _ hw

theorem originalToList17 (H : Audit.A4292.claim_47) : Audit.A4292s47.claim_1 := by
  intro d hd _ W hv k hk G hG
  have hl : (univ.filter fun w : Audit.A4292s47.Walk G k => legal G w) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro w _ hw
    have ht := (listLegal17 G hG w).mp hw
    exact noCode17 H (by omega) hk _ (well17 ht) _ ((origLegal17 _ _).mpr ht)
  rw [hl,card_empty,Wcount,card_eq_zero]
  apply filter_eq_empty_iff.mpr
  rintro ⟨w,R⟩ _ ⟨hw,_⟩
  obtain ⟨m,t,g,_,hg⟩ := hv k hk w R hw
  let x : WalkPair (d/2) m k := (fun i => ((w i).1,!(w i).2),t)
  have he : walkConstraints24 g x := by
    intro i
    have hp := hg i
    cases hh : (w i).2 <;> simpa [x,entry,exitPos,source,target,hh] using hp
  exact noCode17 H (by omega) hk _ (numberedIsForm24 he) _ (numberedLegal24 he)


-- Every numbered incidence table has a list presentation. Doing this
-- first for an arbitrary list avoids any transport across its length.
theorem existsList17 (a b : Fin e → Fin v) :
    ∃ L : List (Audit.A4292s47.Triple 4), ∃ h : L.length = e,
      ∀ i : Fin L.length, (L.get i).2.1 = (a (Fin.cast h i)).val ∧
        (L.get i).2.2 = (b (Fin.cast h i)).val := by
  refine ⟨List.ofFn (fun j => ((0,true),(a j).val,(b j).val)),List.length_ofFn,?_⟩
  intro i
  rw [List.get_ofFn]
  exact ⟨rfl,rfl⟩

theorem toList17 {a b : Fin e → Fin v} {w : FormWalk v e k} (hw : trace17 a b w) :
    ∃ G : ListForm17 4, admissible17 G ∧
      ∃ z : Audit.A4292s47.Walk G k, legal G z := by
  obtain ⟨L,h,hL⟩ := existsList17 a b
  subst e
  let G : ListForm17 4 := (v,L)
  have hg : admissible17 G := by
    intro t ht
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
    change (L.get i).2.1 < v ∧ (L.get i).2.2 < v
    rw [(hL i).1,(hL i).2]
    exact ⟨Fin.isLt _,Fin.isLt _⟩
  let z : Audit.A4292s47.Walk G k := (w.1,fun i => ((w.2 i).1,!(w.2 i).2))
  have he : rev17 G z = w := by simp [rev17,z]
  have ha : listSrc17 G hg = a := funext (fun i => Fin.ext (hL i).1)
  have hb : listDst17 G hg = b := funext (fun i => Fin.ext (hL i).2)
  refine ⟨G,hg,z,(listLegal17 G hg z).mpr ?_⟩
  rw [he,ha,hb]
  exact hw

theorem listToOriginal17 (H : Audit.A4292s47.claim_1) : Audit.A4292.claim_47 := by
  intro s v e k _ hk F _ W _ _ _
  have he : F.legalWalks k = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro w _ hw
    obtain ⟨G,hg,z,hz⟩ := toList17 ((origLegal17 F w).mp hw)
    let Z : Family 4 := fun _ _ _ => False
    have hh := H 4 (by decide) (by decide) Z (fun _ _ _ _ h => False.elim h) k hk G hg
    have hz0 : Wcount Z k G = 0 := by simp [Wcount,Z]
    have hz1 := card_eq_zero.mp (hh.symm.trans hz0)
    have hm : z ∈ univ.filter (fun t : Audit.A4292s47.Walk G k => legal G t) :=
      mem_filter.mpr ⟨mem_univ _,hz⟩
    rw [hz1] at hm
    exact notMem_empty _ hm
  simp [Audit.A4292.Friedman0405020WalkReadback.Form.classCount,he]

theorem solution : Audit.A4292.claim_47 ↔ Audit.A4292s47.claim_1 :=
  ⟨originalToList17,listToOriginal17⟩

end Sub.S5803
