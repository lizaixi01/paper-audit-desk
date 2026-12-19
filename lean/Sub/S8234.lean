import Mathlib
import Audit.A2353

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8234

open Audit.A2353

open Finset
open scoped Classical

abbrev Parts := List ℕ
def legal (j : ℕ) (w : Parts) := w.Pairwise (· > ·) ∧ ∀ x∈w, 0<x ∧ x≤j

theorem peel (j x : ℕ) (w : Parts) :
    legal (j+1) (x::w) ↔ legal j (x::w) ∨ x=j+1 ∧ legal j w := by
  simp only [legal,List.pairwise_cons,List.forall_mem_cons]
  constructor
  · rintro ⟨⟨lt,sort⟩,⟨p,h⟩,tail⟩
    have smaller (y) (hy : y∈w) : 0<y ∧ y≤j := ⟨(tail y hy).1,by have := lt y hy;omega⟩
    by_cases eq : x=j+1
    · exact Or.inr ⟨eq,sort,smaller⟩
    · exact Or.inl ⟨⟨lt,sort⟩,⟨p,by omega⟩,smaller⟩
  · rintro (⟨⟨lt,sort⟩,⟨p,h⟩,tail⟩|⟨rfl,sort,tail⟩)
    · exact ⟨⟨lt,sort⟩,⟨p,by omega⟩,fun y hy => ⟨(tail y hy).1,(tail y hy).2.trans (by omega)⟩⟩
    · refine ⟨⟨fun y hy => ?_,sort⟩,⟨by omega,le_rfl⟩,fun y hy => ?_⟩
      · have := tail y hy;omega
      · have := tail y hy;omega

theorem listed {j n : ℕ} {w : Parts} : w∈distinctParts j n ↔ legal j w ∧ w.sum=n := by
  induction j generalizing n w with
  | zero =>
    cases w with
    | nil => simp [distinctParts,legal,eq_comm]
    | cons x w =>
      have h : ¬legal 0 (x::w) := by intro ok;have := ok.2 x (by simp);omega
      simp [distinctParts,h]
  | succ j ih =>
    rw [distinctParts,List.mem_append,ih]
    cases w with
    | nil => split <;> simp [legal]
    | cons x w =>
      rw [peel,List.sum_cons]
      split
      · rename_i le
        simp only [List.mem_map,List.cons.injEq]
        constructor
        · rintro (⟨ok,s⟩|⟨u,hu,eq,rfl⟩)
          · exact ⟨Or.inl ok,s⟩
          · obtain ⟨ok,s⟩ := ih.mp hu
            exact ⟨Or.inr ⟨eq.symm,ok⟩,by omega⟩
        · rintro ⟨ok,s⟩
          rcases ok with ok|⟨eq,tail⟩
          · exact Or.inl ⟨ok,s⟩
          · exact Or.inr ⟨w,ih.mpr ⟨tail,by omega⟩,eq.symm,rfl⟩
      · rename_i bad
        simp only [List.not_mem_nil,or_false]
        constructor
        · exact fun h => ⟨Or.inl h.1,h.2⟩
        · rintro ⟨ok,s⟩
          rcases ok with ok|⟨eq,_⟩
          · exact ⟨ok,s⟩
          · omega

theorem once (j n : ℕ) : (distinctParts j n).Nodup := by
  induction j generalizing n with
  | zero => rw [distinctParts];split <;> simp
  | succ j ih =>
    rw [distinctParts]
    split
    · refine List.nodup_append.mpr ⟨ih _,List.Nodup.map (by intro a b e;exact (List.cons.inj e).2) (ih _),?_⟩
      intro a ha b hb eq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb
      subst a
      have := (listed.mp ha).1.2 (j+1) (by simp)
      omega
    · simpa using ih n

theorem unlimited {n : ℕ} {w : Parts} : w∈distinctParts n n ↔
    w.Pairwise (·>·) ∧ (∀ x∈w, 0<x) ∧ w.sum=n := by
  rw [listed]
  constructor
  · exact fun h => ⟨h.1.1,fun x hx => (h.1.2 x hx).1,h.2⟩
  · rintro ⟨sort,pos,rfl⟩
    exact ⟨⟨sort,fun x hx => ⟨pos x hx,List.le_sum_of_mem hx⟩⟩,rfl⟩

def oneColor (b : ℕ) (w : Parts) := ∀ x∈w, x%2=b
def monochrome (b : ℕ) (w : Parts) := w.all (fun x => x%2==b)
def separate (w : Parts) := ∀ x∈w, x%2=1 → ∀ y∈w, y%2=0 → y<x

theorem colorTest {b : ℕ} {w : Parts} : monochrome b w=true ↔ oneColor b w := by
  simp [oneColor,monochrome]

theorem sepTest {w : Parts} : oddOverEven w=true ↔ separate w := by
  simp only [oddOverEven,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro h x hx odd y hy even
    rcases h x hx with e|tail
    · omega
    · rcases tail y hy with c|lt
      · omega
      · exact lt
  · intro h x hx
    by_cases e : x%2=0
    · exact Or.inl e
    · refine Or.inr fun y hy => ?_
      by_cases o : y%2=1
      · exact Or.inl o
      · exact Or.inr (h x hx (by omega) y hy (by omega))

def candidates (m n : ℕ) :=
  ((distinctParts n n).filter (fun w => w.length==m && oddOverEven w)).toFinset
noncomputable def mixed (m n b : ℕ) := (candidates m n).filter (fun w => ¬oneColor b w)

theorem mixedMem {m n b : ℕ} {w : Parts} :
    w∈mixed m n b ↔ w.Pairwise (·>·) ∧ (∀ x∈w, 0<x) ∧ w.sum=n ∧
      w.length=m ∧ separate w ∧ ¬oneColor b w := by
  simp only [mixed,candidates,mem_filter,List.mem_toFinset,List.mem_filter,
    unlimited,Bool.and_eq_true,beq_iff_eq,sepTest,and_assoc]

theorem remainderCount (m n b : ℕ) :
    partitionsWith m n oddOverEven - partitionsWith m n (monochrome b) = ((mixed m n b).card:ℤ) := by
  have pure : (candidates m n).filter (oneColor b) =
      ((distinctParts n n).filter (fun w => w.length==m && monochrome b w)).toFinset := by
    ext w
    simp only [candidates,mem_filter,List.mem_toFinset,List.mem_filter,
      Bool.and_eq_true,beq_iff_eq,sepTest,colorTest]
    constructor
    · exact fun h => ⟨h.1.1,h.1.2.1,h.2⟩
    · rintro ⟨mem,len,mono⟩
      refine ⟨⟨mem,len,?_⟩,mono⟩
      intro x hx odd y hy even
      have := mono x hx
      have := mono y hy
      omega
  have eq := card_filter_add_card_filter_not (s:=candidates m n) (oneColor b)
  rw [pure] at eq
  unfold mixed partitionsWith
  rw [←List.toFinset_card_of_nodup ((once n n).filter _),
    ←List.toFinset_card_of_nodup ((once n n).filter _)]
  rw [show ((distinctParts n n).filter
      (fun w => w.length==m && oddOverEven w)).toFinset=candidates m n from rfl]
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm]
  exact (congrArg Int.ofNat eq.symm).trans (Int.natCast_add _ _)

-- Peel off the maximal initial block of one parity.
theorem firstChange (w : Parts) (b : ℕ) (nb : ¬oneColor b w) :
    ∃ L x R, w=L++x::R ∧ oneColor b L ∧ x%2≠b := by
  induction w with
  | nil => exact (nb (by simp [oneColor])).elim
  | cons x w ih =>
    by_cases hx : x%2=b
    · have tail : ¬oneColor b w := by
        intro all
        exact nb (by simpa only [oneColor,List.forall_mem_cons] using And.intro hx all)
      obtain ⟨L,y,R,rfl,col,other⟩ := ih tail
      exact ⟨x::L,y,R,rfl,by simpa only [oneColor,List.forall_mem_cons] using And.intro hx col,other⟩
    · exact ⟨[],x,w,rfl,by simp [oneColor],hx⟩

theorem adjacent (L R : Parts) (x : ℕ) :
    (L++x::R).Pairwise (·>·) ↔ L.Pairwise (·>·) ∧ R.Pairwise (·>·) ∧
      (∀ a∈L, x<a) ∧ (∀ b∈R, b<x) := by
  rw [List.pairwise_append,List.pairwise_cons]
  constructor
  · exact fun h => ⟨h.1,h.2.1.2,fun a ha => h.2.2 a ha x (by simp),h.2.1.1⟩
  · rintro ⟨l,r,left,right⟩
    refine ⟨l,⟨right,r⟩,?_⟩
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl|mem
    · exact left _ ha
    · exact (right _ mem).trans (left _ ha)

-- The middle part may have either parity. The left and right
-- blocks have only odd and only even parts, respectively.
theorem middle {L R : Parts} {x : ℕ} (odd : oneColor 1 L) (even : oneColor 0 R)
    (sort : (L++x::R).Pairwise (·>·)) : separate (L++x::R) := by
  obtain ⟨_,_,left,right⟩ := (adjacent _ _ _).mp sort
  intro a ha pa b hb pb
  simp only [List.mem_append,List.mem_cons] at ha hb
  rcases ha with ha|rfl|ha
  · rcases hb with hb|rfl|hb
    · have := odd _ hb;omega
    · exact left _ ha
    · exact (right _ hb).trans (left _ ha)
  · rcases hb with hb|rfl|hb
    · have := odd _ hb;omega
    · omega
    · exact right _ hb
  · have := even _ ha;omega

theorem shiftMiddle {L R : Parts} {x : ℕ} (odd : oneColor 1 L)
    (even : oneColor 0 R) (hx : x%2=1) :
    (L++(x+1)::R).Pairwise (·>·) ↔ (L++x::R).Pairwise (·>·) := by
  rw [adjacent,adjacent]
  constructor
  · rintro ⟨l,r,a,b⟩
    exact ⟨l,r,fun z hz => by have := a z hz;omega,
      fun z hz => by have := b z hz;have := even z hz;omega⟩
  · rintro ⟨l,r,a,b⟩
    exact ⟨l,r,fun z hz => by have := a z hz;have := odd z hz;omega,
      fun z hz => by have := b z hz;omega⟩

-- Decrease the largest even part by one. Inverse: increase the
-- smallest odd part by one, working from the back of the list.
def down : Parts → Parts
  | [] => []
  | x::w => if x%2=1 then x::down w else (x-1)::w
def revUp : Parts → Parts
  | [] => []
  | x::w => if x%2=0 then x::revUp w else (x+1)::w
def up (w : Parts) := (revUp w.reverse).reverse

theorem downOn {L : Parts} (R : Parts) (x : ℕ) (odd : oneColor 1 L) (hx : x%2=1) :
    down (L++(x+1)::R) = L++x::R := by
  induction L with
  | nil => simp [down,show (x+1)%2≠1 by omega]
  | cons a L ih =>
    have c := odd a (by simp)
    simp only [List.cons_append,down,ite_eq_left c]
    rw [ih (fun z hz => odd z (by simp [hz]))]

theorem upOn {R : Parts} (L : Parts) (x : ℕ) (even : oneColor 0 R) (hx : x%2=1) :
    up (L++x::R) = L++(x+1)::R := by
  have step (U : Parts) (ok : oneColor 0 U) :
      revUp (U++x::L.reverse)=U++(x+1)::L.reverse := by
    induction U with
    | nil => simp [revUp,hx]
    | cons a U ih =>
      have c := ok a (by simp)
      simp only [List.cons_append,revUp,ite_eq_left c]
      rw [ih (fun z hz => ok z (by simp [hz]))]
  have er : oneColor 0 R.reverse := fun z hz => even z (List.mem_reverse.mp hz)
  simp [up,step _ er]

theorem downValid {m n : ℕ} {w : Parts} (hw : w∈mixed m n 1) :
    down w∈mixed m (n-1) 0 ∧ up (down w)=w := by
  obtain ⟨sort,pos,size,len,sep,bad⟩ := mixedMem.mp hw
  obtain ⟨L,q,R,rfl,odd,pq⟩ := firstChange _ _ bad
  have posq := pos q (by simp)
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero posq.ne'
  have hx : x%2=1 := by omega
  have even : oneColor 0 R := by
    intro z hz
    have le := (adjacent _ _ _).mp sort |>.2.2.2 z hz
    by_contra ne
    have := sep z (by simp [hz]) (by omega) (x+1) (by simp) (by omega)
    omega
  have new := (shiftMiddle odd even hx).mp sort
  rw [downOn R x odd hx,upOn L x even hx,mixedMem]
  refine ⟨⟨new,?_,?_,?_,middle odd even new,?_⟩,rfl⟩
  · intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact pos _ (by simp [h])
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · exact pos _ (by simp [h])
  · simp only [List.sum_append,List.sum_cons] at size ⊢;omega
  · simpa using len
  · intro no
    have := no x (by simp)
    omega

theorem upValid {m n : ℕ} {w : Parts} (hn : 1 ≤ n) (hw : w∈mixed m (n-1) 0) :
    up w∈mixed m n 1 ∧ down (up w)=w := by
  obtain ⟨sort,pos,size,len,sep,bad⟩ := mixedMem.mp hw
  have ex : ∃ L x R, w=L++x::R ∧ oneColor 0 R ∧ x%2=1 := by
    obtain ⟨l,x,r,eq,col,p⟩ := firstChange w.reverse 0
      (fun h => bad (fun z hz => h z (List.mem_reverse.mpr hz)))
    have rep := congrArg List.reverse eq
    exact ⟨r.reverse,x,l.reverse,by simpa using rep,
      fun z hz => col z (List.mem_reverse.mp hz),by omega⟩
  obtain ⟨L,x,R,rfl,even,hx⟩ := ex
  have odd : oneColor 1 L := by
    intro z hz
    have le := (adjacent _ _ _).mp sort |>.2.2.1 z hz
    by_contra ne
    have := sep x (by simp) hx z (by simp [hz]) (by omega)
    omega
  have new := (shiftMiddle odd even hx).mpr sort
  rw [upOn L x even hx,downOn R x odd hx,mixedMem]
  refine ⟨⟨new,?_,?_,?_,middle odd even new,?_⟩,rfl⟩
  · intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact pos _ (by simp [h])
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · exact pos _ (by simp [h])
  · simp only [List.sum_append,List.sum_cons] at size ⊢;omega
  · simpa using len
  · intro no
    have := no (x+1) (by simp)
    omega

theorem prove_claim_1 : Audit.A2353.claim_1 := by
  intro m n _ hn
  have bij : (mixed m n 1).card=(mixed m (n-1) 0).card :=
    Finset.card_bij' (fun w _ => down w) (fun w _ => up w)
      (fun _ h => (downValid h).1) (fun _ h => (upValid hn h).1)
      (fun _ h => (downValid h).2) (fun _ h => (upValid hn h).2)
  have matchCounts := (remainderCount m n 1).trans
    ((congrArg (Nat.cast : ℕ → ℤ) bij).trans (remainderCount m (n-1) 0).symm)
  change partitionsWith m n oddOverEven - partitionsWith m (n-1) oddOverEven =
    partitionsWith m n (monochrome 1) - partitionsWith m (n-1) (monochrome 0)
  omega

end Sub.S8234
