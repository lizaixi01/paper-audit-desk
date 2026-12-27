import Mathlib
import Audit.A8337

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10419

open Finset Filter Audit.A8337
open scoped Classical
variable {q : Data} {S U : Gaps} {r : ℕ}

theorem row23 {k : ℕ} (hr : r < q.M) (hk : 0 < k) :
    r + q.M*k ∈ line q r ↔ k ≤ len q r := by
  rw [quotient hr, Nat.le_div_iff_mul_le q.pm, mul_comm k q.M]
  have h := Nat.mul_le_mul_left q.M hk
  have h' := q.pm
  simp [line, Nat.mod_eq_of_lt hr]
  omega

theorem rows23 {x : ℕ} (hx : x ∈ line q r) :
    0 < x / q.M ∧ r + q.M*(x/q.M) = x := by
  obtain ⟨u,v⟩ := mem_filter.mp hx
  have e := Nat.mod_add_div x q.M
  rw [v] at e
  exact ⟨(Nat.le_div_iff_mul_le q.pm).mpr (by simpa using (mem_Icc.mp u).1),e⟩

-- On a fixed residue the occupied rows form the final segment.
theorem final23 (g : good q S U) (ss : S ⊆ Icc q.M q.f) (hr : r < q.M)
    (sub : line q r ⊆ S) {k : ℕ} (hk : 0 < k) :
    r + q.M*k ∈ U ↔ k ≤ len q r ∧ len q r - (U ∩ line q r).card < k := by
  constructor
  · intro h
    have mem : r + q.M*k ∈ line q r :=
      mem_filter.mpr ⟨ss (g.1 h), by simp [Nat.mod_eq_of_lt hr]⟩
    have hl := (row23 hr hk).mp mem
    have le : (Icc k (len q r)).card ≤ (U ∩ line q r).card := by
      refine card_le_card_of_injOn (fun j => r + q.M*j) ?_ ?_
      · intro j hj
        obtain ⟨a,b⟩ := mem_Icc.mp hj
        exact upTail g sub (mem_inter.mpr ⟨h,mem⟩) ((row23 hr (hk.trans_le a)).mpr b)
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ a) r)
      intro i _ j _ e
      exact Nat.eq_of_mul_eq_mul_left q.pm (Nat.add_left_cancel e)
    rw [Nat.card_Icc] at le
    omega
  rintro ⟨a,b⟩
  by_contra ne
  have le : (U ∩ line q r).card ≤ (Ioc k (len q r)).card := by
    refine card_le_card_of_injOn (fun x => x/q.M) ?_ ?_
    · intro x hx
      have xm := (mem_inter.mp hx).2
      obtain ⟨p,e⟩ := rows23 xm
      refine mem_Ioc.mpr ⟨?_, (row23 hr p).mp (e.symm ▸ xm : r + q.M*(x/q.M) ∈ line q r)⟩
      by_contra! le
      apply ne
      exact (mem_inter.mp (upTail g sub hx ((row23 hr hk).mpr a)
        (e ▸ Nat.add_le_add_left (Nat.mul_le_mul_left _ le) r : x ≤ r+q.M*k))).1
    intro x hx y hy e
    dsimp at e
    exact (rows23 (mem_inter.mp hx).2).2.symm.trans
      ((congrArg (fun j => r+q.M*j) e).trans (rows23 (mem_inter.mp hy).2).2)
  rw [Nat.card_Ioc] at le
  omega

theorem ecount23 (g : good q S U) (ss : S ⊆ Icc q.M q.f)
    {a b l : ℕ} (sb : b < q.M) (ab : a+q.d=b)
    (la : len q a=l) (lb : len q b=l) (sa : line q a ⊆ S) (st : line q b ⊆ S) :
    ((E q S U).filter fun x => x%q.M=b).card =
      (U ∩ line q a).card - (U ∩ line q b).card -
        (if (U ∩ line q b).card = 0 then 0 else 1) := by
  have ha : a < q.M := by omega
  let u := (U ∩ line q a).card
  let v := (U ∩ line q b).card
  have hu : u ≤ l := (card_le_card inter_subset_right).trans la.le
  have hv : v ≤ l := (card_le_card inter_subset_right).trans lb.le
  let top := l - v - (if v = 0 then 0 else 1)
  have row (k : ℕ) (hk : 0 < k) (kl : k ≤ l) :
      b + q.M*k ∈ E q S U ↔ k ∈ Ioc (l-u) top := by
    have member := st ((row23 sb hk).mpr (kl.trans lb.ge))
    have ee : b+q.M*k-q.d = a+q.M*k := by omega
    rw [E,mem_filter,ee, show b+q.M*k+q.M = b+q.M*(k+1) by ring,
        final23 g ss sb st hk, final23 g ss sb st (Nat.succ_pos _), final23 g ss ha sa hk, la, lb,
        mem_Ioc]
    simp only [member, true_and]
    dsimp [top,u,v]
    split <;> omega
  have eq : ((E q S U).filter fun x => x%q.M=b).card = (Ioc (l-u) top).card := by
    refine card_bij' (fun x _ => x/q.M) (fun k _ => b+q.M*k) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨mem,mod⟩ := mem_filter.mp hx
      have xm : x ∈ line q b := mem_filter.mpr ⟨ss (mem_filter.mp mem).1,mod⟩
      obtain ⟨hk,e⟩ := rows23 xm
      have kl := (row23 sb hk).mp (show b+q.M*(x/q.M) ∈ line q b by rw [e]; exact xm)
      apply (row _ hk (kl.trans lb.le)).mp
      rwa [e]
    · intro k h
      have h' := mem_Ioc.mp h
      have ht : top ≤ l := by unfold top; omega
      exact mem_filter.mpr ⟨(row _ (by omega) (by omega)).mpr h,by simp [Nat.mod_eq_of_lt sb]⟩
    · intro x hx
      obtain ⟨mem,mod⟩ := mem_filter.mp hx
      exact (rows23 (q:=q) (r:=b) (x:=x) (mem_filter.mpr ⟨ss (mem_filter.mp mem).1,mod⟩)).2
    · intro k _
      rw [Nat.add_mul_div_left _ _ q.pm,Nat.div_eq_of_lt sb,zero_add]
  rw [eq,Nat.card_Ioc]
  change top-(l-u) = u-v-(if v=0 then 0 else 1)
  unfold top
  omega

theorem step23 (l : r < q.M) {i : ℕ} (t : i < steps q r) :
    r+i*q.d < q.M ∧ dual q (r+i*q.d)=dual q r-i*q.d ∧ len q (r+i*q.d)=len q r := by
  by_cases h : 0 < len q r
  · exact stepData l h t
  have a := inSteps t
  have b : dual q r < q.M := Nat.mod_lt _ q.pm
  have hr : r+i*q.d < q.M := by omega
  refine ⟨hr,?_,?_⟩
  · have h' := Nat.mod_add_div (q.f+q.M-r) q.M
    change dual q r + _ = _ at h'
    rw [dual, show q.f+q.M-(r+i*q.d) =
      (dual q r-i*q.d) + q.M*((q.f+q.M-r)/q.M) by omega]
    simp [Nat.mod_eq_of_lt (show dual q r-i*q.d < q.M by omega)]
  rw [quotient hr,quotient l]
  rw [quotient l] at h
  have := Nat.div_le_div_right (show q.f-(r+i*q.d) ≤ q.f-r by omega) (c:=q.M)
  exact le_antisymm this (le_trans (Nat.eq_zero_of_not_pos h).le (Nat.zero_le _))

theorem within23 {i : ℕ} (t : i < steps q r) :
    slab q (r+i*q.d) ⊆ strip q r := subset_biUnion_of_mem (fun j => slab q (r+j*q.d)) (mem_range.mpr t)

theorem range23 (q : Data) (r : ℕ) : strip q r ⊆ Icc q.M q.f := by
  intro x hx
  obtain ⟨i,_,p⟩ := mem_biUnion.mp hx
  exact slabRange _ _ p

theorem aux23W : Audit.A8337.claim_23 := by
  intro q r l U g i hi
  let a := r+i*q.d
  let b := r+(i+1)*q.d
  have ab : a+q.d=b := by unfold a b; ring
  have ia : i < steps q r := by omega
  obtain ⟨ha,da,la⟩ := step23 l ia
  obtain ⟨hb,db,lb⟩ := step23 l hi
  have hd : dual q b + q.d = dual q a := by
    unfold b a
    rw [da,db]
    have hh := inSteps hi
    rw [Nat.add_mul,one_mul] at hh ⊢
    omega
  have neq : b ≠ dual q a := by
    have hh := inSteps hi
    unfold b a
    rw [da]
    rw [Nat.add_mul,one_mul] at hh ⊢
    omega
  have ea : len q (dual q a)=len q r := (lineSize ha).symm.trans la
  have eb : len q (dual q b)=len q r := (lineSize hb).symm.trans lb
  have ta : slab q a ⊆ strip q r := within23 ia
  have tb : slab q b ⊆ strip q r := within23 hi
  have c := ecount23 (b:=b) g (range23 q r) hb ab la lb
    (Subset.trans subset_union_left ta) (Subset.trans subset_union_left tb)
  have d := ecount23 (b:=dual q a) g (range23 q r) (Nat.mod_lt _ q.pm) hd eb ea
    (Subset.trans subset_union_right tb) (Subset.trans subset_union_right ta)
  let T := E q (strip q r) U
  have dis : Disjoint (T.filter fun x => x%q.M=b) (T.filter fun x => x%q.M=dual q a) :=
    disjoint_left.mpr (fun _ h k => neq ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2))
  change (T.filter fun x => x%q.M=b ∨ x%q.M=dual q a).card =
    betweenCount (len q r) (signature q a U) (signature q b U)
  rw [filter_or,card_union_of_disjoint dis,c,d]
  have va : (U ∩ line q a).card ≤ len q r := (card_le_card inter_subset_right).trans la.le
  have vb : (U ∩ line q b).card ≤ len q r := (card_le_card inter_subset_right).trans lb.le
  change len q a = len q r at la
  change len q b = len q r at lb
  simp only [betweenCount,signature,la,lb]
  split_ifs <;> omega

noncomputable def cost24 (l n : ℕ) (z : ℕ → IndexS l) : ℝ :=
  phi^(((∑ i ∈ range (n+1), joined l (z i) : ℕ):ℤ) -
    (∑ i ∈ range n, betweenCount l (z i) (z (i+1)):ℕ))

theorem nextCost24 (l n : ℕ) (z : ℕ → IndexS l) :
    cost24 l (n+1) z = W l (z 0) (z 1) * cost24 l n (fun i => z (i+1)) := by
  have p := pp.ne'
  unfold cost24
  rw [sum_range_succ' _ (n+1),sum_range_succ' (fun i => betweenCount l (z i) (z (i+1))) n]
  simp only [W,Matrix.of_apply,Int.natCast_add]
  rw [← zpow_add₀ p]
  congr 1
  ring

-- Group admissible subsets by the initial state and sum over the next state.
theorem walk24 (l n : ℕ) (s : Finset Gaps) (z : Gaps → ℕ → IndexS l)
    (inj : ∀ a ∈ s, ∀ b ∈ s, (∀ i ≤ n, z a i = z b i) → a=b)
    (u : IndexS l) (ini : ∀ a ∈ s, z a 0 = u) :
    (∑ a ∈ s, cost24 l n (z a)) ≤ ((W l ^ n).mulVec (terminal l)) u := by
  induction n generalizing s z u with
  | zero =>
    have hc : s.card ≤ 1 := card_le_one.mpr fun a ha b hb => inj a ha b hb (by
      intro i h
      rw [show i=0 by omega,ini a ha,ini b hb])
    rw [pow_zero, Matrix.one_mulVec]
    have eq : (∑ a ∈ s, cost24 l 0 (z a)) = ∑ _a ∈ s, terminal l u := by
      refine sum_congr rfl fun a ha => ?_
      simp [cost24,terminal,ini a ha]
    rw [eq,sum_const,nsmul_eq_mul]
    apply mul_le_of_le_one_left
    · exact (pow_pos pp _).le
    · exact_mod_cast hc
  | succ n ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec,Matrix.mulVec_apply,dotProduct,
      ← sum_fiberwise s (fun a => z a 1)]
    refine sum_le_sum fun v _ => ?_
    let t := s.filter fun a => z a 1 = v
    have emb : ∀ a ∈ t, ∀ b ∈ t, (∀ i ≤ n, z a (i+1)=z b (i+1)) → a=b := by
      intro a ha b hb h
      have p := (mem_filter.mp ha).1
      have q' := (mem_filter.mp hb).1
      refine inj a p b q' ?_
      rintro (_|i) hi
      · rw [ini a p,ini b q']
      exact h i (by omega)
    have h := ih t (fun a i => z a (i+1)) emb v (fun a ha => (mem_filter.mp ha).2)
    have p : 0 ≤ W l u v := (zpow_pos pp _).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h p)
    rw [mul_sum]
    refine sum_le_sum fun a ha => ?_
    rw [nextCost24,ini _ (mem_filter.mp ha).1,show z a 1 = v from (mem_filter.mp ha).2]
    exact le_rfl

noncomputable def sig24 (q : Data) (r : ℕ) (U : Gaps) (i : ℕ) : IndexS (len q r) :=
  if h : signature q (r+i*q.d) U ∈ bands (len q r) then
    ⟨signature q (r+i*q.d) U,h⟩ else ⟨(0,0),by simp [bands]⟩

theorem sigVal24 (l : r < q.M) (g : good q (strip q r) U) {i : ℕ} (t : i < steps q r) :
    (sig24 q r U i).val = signature q (r+i*q.d) U := by
  obtain ⟨ha,_,e⟩ := step23 l t
  have h := halfLine ha g
  rw [e] at h
  have a : signature q (r+i*q.d) U ∈ bands (len q r) := by
    simp only [bands,signature,mem_filter,mem_product,mem_range,e]
    omega
  simp [sig24,a]

theorem decode24 (l : r < q.M) {V : Gaps} (g : good q (strip q r) U)
    (h : good q (strip q r) V)
    (e : ∀ i < steps q r, sig24 q r U i = sig24 q r V i) : U ⊆ V := by
  intro x hx
  obtain ⟨i,hi,xi⟩ := mem_biUnion.mp (g.1 hx)
  have t := mem_range.mp hi
  have eq := congrArg Subtype.val (e i t)
  rw [sigVal24 l g t,sigVal24 l h t] at eq
  have hu := halfLine (step23 l t).1 g
  have hv := halfLine (step23 l t).1 h
  simp only [signature,Prod.mk.injEq] at eq
  rcases mem_union.mp xi with m|m
  · have u := mem_inter.mpr ⟨hx,m⟩
    rw [tailUnique g h (Subset.trans subset_union_left (within23 t)) (by omega)] at u
    exact (mem_inter.mp u).1
  · have u := mem_inter.mpr ⟨hx,m⟩
    rw [tailUnique g h (Subset.trans subset_union_right (within23 t)) eq.2] at u
    exact (mem_inter.mp u).1

theorem joined24 (l : r < q.M) (g : good q (strip q r) U) {i : ℕ} (t : i < steps q r) :
    (D q U ∩ slab q (r+i*q.d)).card = joined (len q r) (sig24 q r U i) := by
  obtain ⟨ha,da,la⟩ := step23 l t
  have hh := inSteps t
  have ne : r+i*q.d ≠ dual q (r+i*q.d) := by omega
  have ds : Disjoint (D q U ∩ line q (r+i*q.d)) (D q U ∩ line q (dual q (r+i*q.d))) :=
    (lineSep ne).mono inter_subset_right inter_subset_right
  rw [slab,inter_union_distrib_left,card_union_of_disjoint ds,sigVal24 l g t,
    axisD g (Subset.trans subset_union_left (within23 t)) (range23 q r),
    axisD g (Subset.trans subset_union_right (within23 t)) (range23 q r)]
  have h := halfLine ha g
  simp only [signature,joined]
  omega

theorem dc24 (l : r < q.M) (g : good q (strip q r) U) :
    (D q U).card ≤ ∑ i ∈ range (steps q r), joined (len q r) (sig24 q r U i) := by
  let T := fun i => D q U ∩ slab q (r+i*q.d)
  have sub : D q U ⊆ (range (steps q r)).biUnion T := by
    intro x hx
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp (g.1 (mem_filter.mp hx).1)
    exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hx,h⟩⟩
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  exact le_of_eq (sum_congr rfl (fun i hi => joined24 l g (mem_range.mp hi)))

def pick24 (q : Data) (r : ℕ) (U : Gaps) (i : ℕ) : Gaps :=
  (E q (strip q r) U).filter fun x => x%q.M=r+(i+1)*q.d ∨ x%q.M=dual q (r+i*q.d)

theorem sep24 {i j : ℕ} (l : r < q.M) (a : i < j) (b : j+1 < steps q r) :
    Disjoint (pick24 q r U i) (pick24 q r U j) := by
  have x := (step23 l (show i < steps q r by omega)).2.1
  have y := (step23 l (show j < steps q r by omega)).2.1
  have z := inSteps b
  have d := Nat.mul_lt_mul_of_pos_right a q.pd
  rw [Nat.add_mul,one_mul] at z
  refine disjoint_left.mpr ?_
  intro k hi hj
  have u := (mem_filter.mp hi).2
  have v := (mem_filter.mp hj).2
  rw [Nat.add_mul,one_mul] at u v
  omega

theorem ec24 (l : r < q.M) (g : good q (strip q r) U) :
    (∑ i ∈ range (steps q r-1), betweenCount (len q r) (sig24 q r U i)
      (sig24 q r U (i+1))) ≤ (E q (strip q r) U).card := by
  have dis : (↑(range (steps q r-1)) : Set ℕ).PairwiseDisjoint (pick24 q r U) := by
    intro i hi j hj ne
    have ii := mem_range.mp hi
    have jj := mem_range.mp hj
    rcases lt_or_gt_of_ne ne with a|a
    · exact sep24 l a (by omega)
    exact (sep24 l a (by omega)).symm
  have sub : (range (steps q r-1)).biUnion (pick24 q r U) ⊆ E q (strip q r) U := by
    intro x hx
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp h).1
  have h := card_le_card sub
  rw [card_biUnion dis] at h
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro i hi
  have a := mem_range.mp hi
  have b : i+1 < steps q r := by omega
  rw [sigVal24 l g (show i < steps q r by omega),sigVal24 l g b]
  exact (aux23W q r l U g i b).symm

-- [REPAIR] L1110-1111. Resolve the state labels using the signatures of U_i = U ∩ S(r+id) as admissible U varies in T(r), as in L1040-1042 and L1127-1129.
-- [REPAIR] L1108-1118 uses N(r)>0 since the final state has index N(r)-1 and only actual states are defined. The N(r)=0 empty strip from L829 has weight 1 separately, with no inverse matrix used.
theorem aux24W : Audit.A8337.claim_24 := by
  intro q r l pos
  let n := steps q r-1
  have en : n+1 = steps q r := Nat.sub_add_cancel pos
  let s := adm q (strip q r)
  let z := sig24 q r
  refine le_trans (b := ∑ a ∈ s, cost24 (len q r) n (z a)) ?_ ?_
  · refine sum_le_sum ?_
    intro a ha
    have g := admIff.mp ha
    unfold term cost24
    rw [en]
    apply zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le
    exact sub_le_sub (Int.ofNat_le.mpr (dc24 l g)) (Int.ofNat_le.mpr (ec24 l g))
  rw [← sum_fiberwise s (fun a => z a 0)]
  refine sum_le_sum ?_
  intro u _
  refine walk24 _ _ _ z ?_ u (fun a h => (mem_filter.mp h).2)
  intro a ha b hb eq
  have ga := admIff.mp (mem_filter.mp ha).1
  have gb := admIff.mp (mem_filter.mp hb).1
  exact Subset.antisymm (decode24 l ga gb (fun i hi => eq i (by omega)))
    (decode24 l gb ga (fun i hi => (eq i (by omega)).symm))

theorem empty24 (q : Data) (r : ℕ) (e : steps q r=0) :
    weight q (strip q r)=1 ∧ (strip q r).card=0 := by
  simp [strip,e,weightZero]

theorem stripSize24 (l : r < q.M) (p : 0 < len q r) :
    (strip q r).card = 2*len q r*steps q r := by
  let A := fun i => slab q (r+i*q.d)
  have ds {i j : ℕ} (lt : i<j) (e : j < steps q r) : Disjoint (A i) (A j) :=
    disjoint_left.mpr fun x hx hy => apartSlabs l p lt e x hx x hy rfl
  have pair : (↑(range (steps q r)) : Set ℕ).PairwiseDisjoint A := by
    intro i hi j hj ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact ds h (mem_range.mp hj)
    · exact (ds h (mem_range.mp hi)).symm
  change ((range (steps q r)).biUnion A).card = _
  rw [card_biUnion pair]
  refine Eq.trans (b := ∑ _i ∈ range (steps q r), 2*len q r) (sum_congr rfl ?_) ?_
  · intro i hi
    obtain ⟨ha,da,la⟩ := stepData l p (mem_range.mp hi)
    have := inSteps (mem_range.mp hi)
    exact (slabSize ha (by omega)).trans (by rw [la])
  · simp [mul_comm]

-- Rational majorants for the one- and two-row transition matrices.
def mt25 (l : ℕ) (u : Sig) : ℚ := 1.618034 ^ joined l u

def ma25 (l : ℕ) (u v : Sig) : ℚ :=
  mt25 l u * 0.618034 ^ betweenCount l u v

def mz25 (l : ℕ) (u : Sig) : ℚ :=
  if l = 1 then
    if u.1 = 0 then 2.001 else if u.2 = 0 then 2.619 else 3
  else
    if u.1 = 0 then 6.619 else if u.1 = 1 then
      if u.2 = 0 then 4.619 else 5.855
    else if u.2 = 0 then 5.473 else if u.2 = 1 then 7.237 else 11.709

def mc25 (l : ℕ) : ℚ := if l = 1 then 1.1460 else 1.0559

theorem start25 (l : ℕ) (hl : l = 1 ∨ l = 2) :
    (∑ u ∈ bands l, mt25 l u) < mc25 l * 1.618^(2*l) := by
  rcases hl with rfl | rfl <;> decide +kernel

theorem end25 (l : ℕ) (hl : l = 1 ∨ l = 2) :
    (∑ u ∈ bands l, mz25 l u) < mc25 l * 1.618^(2*l*2) := by
  rcases hl with rfl | rfl <;> decide +kernel

theorem first25 (l : ℕ) (hl : l = 1 ∨ l = 2) :
    ∀ u ∈ bands l, (∑ v ∈ bands l, ma25 l u v * mt25 l v) ≤ mz25 l u := by
  rcases hl with rfl | rfl <;> decide +kernel

theorem later25 (l : ℕ) (hl : l = 1 ∨ l = 2) :
    ∀ u ∈ bands l, (∑ v ∈ bands l, ma25 l u v * mz25 l v) ≤ mz25 l u * 1.618^(2*l) := by
  rcases hl with rfl | rfl <;> decide +kernel

theorem inv25 : phi⁻¹ ≤ 0.618034 := by
  have e : phi ^ 2 = phi + 1 := Real.goldenRatio_sq
  have h : phi⁻¹ = phi-1 := by
    apply mul_left_cancel₀ pp.ne'
    rw [mul_inv_cancel₀ pp.ne']
    nlinarith
  rw [h]
  linarith [phiBound]

theorem terminal25 (l : ℕ) (u : IndexS l) :
    terminal l u ≤ (mt25 l u : ℝ) := by
  rw [terminal,mt25,Rat.cast_pow,Rat.cast_ofScientific]
  exact pow_le_pow_left₀ pp.le phiBound _

theorem elem25 (l : ℕ) (u v : IndexS l) :
    W l u v ≤ (ma25 l u v : ℝ) := by
  change phi ^ ((joined l u : ℤ) - (betweenCount l u v : ℤ)) ≤ _
  rw [zpow_sub₀ pp.ne',zpow_natCast,zpow_natCast,div_eq_mul_inv,←inv_pow,
      ma25,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofScientific]
  refine mul_le_mul (terminal25 l u) (pow_le_pow_left₀ (inv_pos.mpr pp).le inv25 _)
    (pow_nonneg (inv_pos.mpr pp).le _) ?_
  exact (pow_pos pp _).le.trans (terminal25 l u)

theorem sum25 (l : ℕ) (f : Sig → ℚ) (v : IndexS l → ℝ) (r : ℝ)
    (h : ∀ i, v i ≤ (f i : ℝ)*r) :
    ∑ i, v i ≤ ((∑ u ∈ bands l, f u : ℚ):ℝ)*r := by
  rw [Rat.cast_sum, sum_subtype (bands l) (fun _ => Iff.rfl), sum_mul]
  exact sum_le_sum fun i _ => h i

theorem step25 (l : ℕ) (f : Sig → ℚ) (v : IndexS l → ℝ) (r : ℝ)
    (hr : 0 ≤ r) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i, v i ≤ (f i : ℝ)*r) (u : IndexS l) :
    (W l).mulVec v u ≤ ((∑ i ∈ bands l, ma25 l u i * f i : ℚ):ℝ)*r := by
  apply sum25 l (fun i => ma25 l u i * f i) (fun i => W l u i * v i)
  intro i
  rw [Rat.cast_mul, mul_assoc]
  have hn : 0 ≤ W l u i := (zpow_pos pp _).le
  exact (mul_le_mul_of_nonneg_left (h i) hn).trans
    (mul_le_mul_of_nonneg_right (elem25 l u i)
      (mul_nonneg (Rat.cast_nonneg.mpr (hf i)) hr))

-- The majorant vector dominates the first product and is mapped
-- componentwise below its own multiple by the desired growth factor.
theorem iterate25 (l : ℕ) (hl : l = 1 ∨ l = 2) (n : ℕ) (u : IndexS l) :
    ((W l ^ (n+1)).mulVec (terminal l)) u ≤ (mz25 l u : ℝ)*(1.618:ℝ)^(2*l*n) := by
  induction n generalizing u with
  | zero =>
    rw [zero_add,pow_one,mul_zero,pow_zero]
    have h := step25 l (mt25 l) (terminal l) 1 zero_le_one
      (fun i => by unfold mt25; positivity)
      (fun i => by rw [mul_one]; exact terminal25 l i) u
    exact h.trans (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr (first25 l hl u u.property)) zero_le_one)
  | succ n ih =>
    rw [pow_succ' (W l),← Matrix.mulVec_mulVec]
    have hz : ∀ i, 0 ≤ mz25 l i := by
      intro i
      unfold mz25
      split_ifs <;> norm_num
    refine (step25 _ _ _ _ (by positivity) hz ih u).trans ?_
    have h : ((∑ i ∈ bands l, ma25 l u i * mz25 l i : ℚ):ℝ) ≤
        ((mz25 l u * 1.618^(2*l) : ℚ):ℝ) := Rat.cast_le.mpr (later25 l hl u u.property)
    rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_ofScientific] at h
    rw [Nat.mul_succ,pow_add,mul_comm ((1.618 : ℝ) ^ (2*l*n)),←mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)

theorem smallMat25 (l : ℕ) (hl : l = 1 ∨ l = 2) (n : ℕ) :
    (∑ u, ((W l ^ n).mulVec (terminal l)) u) <
      (if l = 1 then 1.1460 else 1.0559) * (1.618:ℝ)^(2*l*(n+1)) := by
  have hc : (mc25 l : ℝ) = if l = 1 then 1.1460 else 1.0559 := by
    unfold mc25
    split <;> rw [Rat.cast_ofScientific]
  rw [← hc]
  cases n with
  | zero =>
    rw [pow_zero,Matrix.one_mulVec,zero_add,mul_one]
    have h := sum25 l (mt25 l) (terminal l) 1
      (fun i => by rw [mul_one]; exact terminal25 l i)
    rw [mul_one] at h
    have k : ((∑ u ∈ bands l, mt25 l u : ℚ):ℝ) < ((mc25 l * 1.618^(2*l) : ℚ):ℝ) :=
      Rat.cast_lt.mpr (start25 l hl)
    rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_ofScientific] at k
    exact h.trans_lt k
  | succ n =>
    refine (sum25 _ _ _ _ (iterate25 l hl n)).trans_lt ?_
    have k : ((∑ u ∈ bands l, mz25 l u : ℚ):ℝ) < ((mc25 l * 1.618^(2*l*2) : ℚ):ℝ) :=
      Rat.cast_lt.mpr (end25 l hl)
    rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_ofScientific] at k
    rw [show 2*l*(n+1+1) = 2*l*2 + 2*l*n by ring,pow_add,←mul_assoc]
    exact mul_lt_mul_of_pos_right k (by positivity)


theorem short25 (l : r < q.M) (hl : len q r=1 ∨ len q r=2) :
    weight q (strip q r) <
      (if len q r=1 then 1.1460 else 1.0559) * (1.618:ℝ)^(strip q r).card := by
  rcases Nat.eq_zero_or_pos (steps q r) with e|e
  · obtain ⟨w,c⟩ := empty24 q r e
    rw [w,c]
    split <;> norm_num
  have h := smallMat25 _ hl (steps q r-1)
  rw [Nat.sub_add_cancel e, ← stripSize24 l (by omega)] at h
  exact lt_of_le_of_lt (aux24W q r l e) h

-- [REPAIR] Proof only, L1127-1167 and L1672-1687. Exact rational bounds on L1056-1061 transitions give the same estimate, avoiding the printed matrix and 2.619 < 1.618^2. Treat N(r)=0 separately.
theorem aux25W : Audit.A8337.claim_25 := by
  intro q r l h
  simpa only [ite_eq_left h] using short25 l (Or.inl h)

-- [REPAIR] Proof only, L1174-1227. Bound the matrix powers by a rational vector verified entrywise and handle N(r)=0 separately. No changes to the statement.
theorem aux26W : Audit.A8337.claim_26 := by
  intro q r l h
  simpa only [ite_eq_right (show len q r ≠ 1 by omega)] using short25 l (Or.inr h)

-- Group the shorter side of each reflected pair by length and residue mod d.
-- The first d residues pay for the two possible short-strip factors.
variable {t s x y : ℕ}

def far15 (q : Data) (r : ℕ) := q.d < r ∧ r < dual q r
noncomputable def leaders15 (q : Data) := (range q.M).filter fun r =>
  r ≤ dual q r ∧ 0 < len q r ∧
  (far15 q r → ∀ s < q.M, far15 q s → len q s = len q r → s % q.d = r % q.d → r ≤ s)

noncomputable def piece15 (q : Data) (r : ℕ) := if far15 q r then strip q r else slab q r
def rep15 (q : Data) (t : ℕ) := min t (dual q t)

theorem leader15 : r ∈ leaders15 q ↔ r < q.M ∧ r ≤ dual q r ∧ 0 < len q r ∧
    (far15 q r → ∀ s < q.M, far15 q s → len q s = len q r → s % q.d = r % q.d → r ≤ s) := by
  simp [leaders15]

theorem repProp15 (h : t < q.M) : rep15 q t < q.M ∧ rep15 q t ≤ dual q (rep15 q t) ∧
    len q (rep15 q t) = len q t ∧ slab q (rep15 q t) = slab q t := by
  unfold rep15
  rcases le_total t (dual q t) with e|e
  · rw [min_eq_left e]
    exact ⟨h,e,rfl,rfl⟩
  rw [min_eq_right e,dualDual h]
  exact ⟨e.trans_lt h,e,(lineSize h).symm,by rw [slab,slab,dualDual h,union_comm]⟩

theorem repSlab15 (h : r < q.M) (a : r ≤ dual q r) (p : x ∈ slab q r) :
    rep15 q (x % q.M) = r := by
  unfold rep15
  rcases slabMod p with e|e
  · rw [e,min_eq_left a]
  rw [e,dualDual h,min_eq_right a]

theorem leadEq15 (h : r ∈ leaders15 q) (k : s ∈ leaders15 q)
    (a : far15 q r) (b : far15 q s) (e : len q r = len q s) (j : r % q.d = s % q.d) :
    r = s := by
  obtain ⟨u,_,_,p⟩ := leader15.mp h
  obtain ⟨v,_,_,w⟩ := leader15.mp k
  exact le_antisymm (p a s v b e.symm j.symm) (w b r u a e j)

theorem pieceKey15 (h : r ∈ leaders15 q) (p : x ∈ piece15 q r) :
    let i := rep15 q (x % q.M)
    (far15 q r ∧ far15 q i ∧ len q i = len q r ∧ i % q.d = r % q.d) ∨
      (¬far15 q r ∧ i = r) := by
  obtain ⟨l,k,n,_⟩ := leader15.mp h
  unfold piece15 at p
  split at p
  next a =>
    obtain ⟨i,m,g⟩ := mem_biUnion.mp p
    have u := mem_range.mp m
    have z := inSteps u
    obtain ⟨l',b,e⟩ := stepData l n u
    have j : r+i*q.d < dual q (r+i*q.d) := by omega
    dsimp only
    rw [repSlab15 l' j.le g]
    exact Or.inl ⟨a,⟨a.1.trans_le (Nat.le_add_right _ _),j⟩,e,by simp⟩
  next a => exact Or.inr ⟨a,repSlab15 l k p⟩

theorem unique15 (h : r ∈ leaders15 q) (k : s ∈ leaders15 q)
    (p : x ∈ piece15 q r) (v : y ∈ piece15 q s) (e : x % q.M = y % q.M) :
    r = s := by
  have a := pieceKey15 h p
  have b := pieceKey15 k v
  dsimp only at a b
  rw [e] at a
  rcases a with ⟨a,f,c,d⟩|⟨a,d⟩ <;> rcases b with ⟨b,g,u,w⟩|⟨b,w⟩
  · exact leadEq15 h k a b (c.symm.trans u) (d.symm.trans w)
  · exact (b (w ▸ f)).elim
  · exact (a (d ▸ g)).elim
  exact d.symm.trans w

theorem coverStrip15 (h : t < q.M) (n : 0 < len q t) (u : far15 q t) :
    ∃ r ∈ leaders15 q, slab q t ⊆ piece15 q r := by
  let A := (range q.M).filter fun s =>
    far15 q s ∧ len q s = len q t ∧ s % q.d = t % q.d
  have a : t ∈ A := mem_filter.mpr ⟨mem_range.mpr h,u,rfl,rfl⟩
  have ne : A.Nonempty := ⟨t,a⟩
  let r := A.min' ne
  have b : r ∈ A := min'_mem _ _
  obtain ⟨c,e,f,g⟩ := mem_filter.mp b
  have l := mem_range.mp c
  have j : r ≤ t := min'_le A _ a
  have p : 0 < len q r := f.symm ▸ n
  refine ⟨r,leader15.mpr ⟨l,e.2.le,p,fun _ s m w i z =>
    min'_le A _ (mem_filter.mpr ⟨mem_range.mpr m,w,i.trans f,z.trans g⟩)⟩,?_⟩
  rw [piece15,ite_eq_left e]
  obtain ⟨i,k⟩ := (Nat.modEq_iff_dvd' j).mp g
  rw [mul_comm] at k
  have eq : t = r+i*q.d := by omega
  have w := residue h n
  have v := residue l p
  rw [f] at v
  have m := u.2
  have d := q.pd
  have iok : i < steps q r := by
    apply (Nat.le_div_iff_mul_le (show 0 < 2*q.d by omega)).mpr
    rw [show (i+1)*(2*q.d) = 2*(i*q.d)+2*q.d by ring]
    omega
  rw [eq]
  exact within23 iok

theorem pieceRange15 (q : Data) (r : ℕ) : piece15 q r ⊆ Icc q.M q.f := by
  unfold piece15
  split
  · exact range23 _ _
  exact slabRange _ _

theorem cover15 (q : Data) : (leaders15 q).biUnion (piece15 q) = Icc q.M q.f := by
  apply Subset.antisymm
  · exact biUnion_subset.mpr fun r _ => pieceRange15 _ _
  intro x hx
  have l : x ∈ line q (x%q.M) := mem_filter.mpr ⟨hx,rfl⟩
  obtain ⟨h,k,b,c⟩ := repProp15 (Nat.mod_lt x q.pm)
  have n : 0 < len q (rep15 q (x%q.M)) := b.symm ▸ (card_pos.mpr ⟨x,l⟩ : 0 < len q (x%q.M))
  have z : x ∈ slab q (rep15 q (x%q.M)) := c.symm ▸ mem_union_left _ l
  by_cases a : far15 q (rep15 q (x%q.M))
  · obtain ⟨r,w,p⟩ := coverStrip15 h n a
    exact mem_biUnion.mpr ⟨r,w,p z⟩
  exact mem_biUnion.mpr ⟨_,leader15.mpr ⟨h,k,n,fun u => (a u).elim⟩,by rw [piece15,ite_eq_right a];exact z⟩

def coins15 (q : Data) (r : ℕ) :=
  (range (min q.d q.M)).filter fun t => rep15 q t = r

theorem coinSum15 (h : q.M + q.d < q.f) :
    min q.d q.M ≤ ∑ r ∈ leaders15 q, (coins15 q r).card := by
  have u : range (min q.d q.M) ⊆ (leaders15 q).biUnion (coins15 q) := by
    intro t p
    have a := mem_range.mp p
    have l : t < q.M := by omega
    obtain ⟨b,c,e,_⟩ := repProp15 l
    have g : 0 < len q (rep15 q t) := by
      rw [e,quotient l]
      apply (Nat.le_div_iff_mul_le q.pm).mpr
      omega
    have k : ¬far15 q (rep15 q t) := by unfold far15 rep15;omega
    exact mem_biUnion.mpr ⟨_,leader15.mpr ⟨b,c,g,fun w => (k w).elim⟩,mem_filter.mpr ⟨p,rfl⟩⟩
  simpa only [card_range] using (card_le_card u).trans (card_biUnion_le)

theorem coinPair15 : coins15 q r ⊆ {r,dual q r} := by
  intro t p
  obtain ⟨a,h⟩ := mem_filter.mp p
  have := mem_range.mp a
  have l : t < q.M := by omega
  unfold rep15 at h
  rw [mem_insert,mem_singleton]
  rcases le_total t (dual q t) with e|e
  · exact Or.inl ((min_eq_left e).symm.trans h)
  right
  rw [←h,min_eq_right e,dualDual l]

theorem coinBound15 : (coins15 q r).card ≤ 2 :=
  (card_le_card coinPair15).trans ((card_insert_le _ _).trans (by simp))

theorem coinSingle15 (h : r = dual q r ∨ q.d < dual q r) :
    (coins15 q r).card ≤ 1 := by
  have s : coins15 q r ⊆ {r} := by
    intro t p
    have a := mem_range.mp (mem_filter.mp p).1
    have b := coinPair15 p
    simp only [mem_insert,mem_singleton] at b ⊢
    omega
  simpa using card_le_card s

theorem coinZero15 (h : q.d < r) : (coins15 q r).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro t p
  obtain ⟨a,b⟩ := mem_filter.mp p
  have := mem_range.mp a
  unfold rep15 at b
  omega

def shortKey15 (q : Data) (l r : ℕ) := far15 q r ∧ len q r = l

theorem shortCount15 (q : Data) (l : ℕ) :
    ((leaders15 q).filter (shortKey15 q l)).card ≤ min q.d q.M := by
  apply le_min
  · rw [←card_range q.d]
    apply card_le_card_of_injOn (fun r => r % q.d)
    · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ q.pd)
    intro r a s b e
    obtain ⟨u,w,p⟩ := mem_filter.mp a
    obtain ⟨v,z,g⟩ := mem_filter.mp b
    exact leadEq15 u v w z (p.trans g.symm) e
  rw [←card_range q.M]
  exact card_le_card ((filter_subset _ _).trans (filter_subset _ _))

def cut15 (q : Data) (S : Gaps) := S.filter fun x => q.M+q.d < x

theorem cutWeight15 (h : S ⊆ Icc q.M q.f) :
    weight q (cut15 q S) ≤ weight q S := by
  have z : 0 ∉ S := fun p => (not_lt.mpr (mem_Icc.mp (h p)).1) q.pm
  simpa only [cut15,Int.ofNat_lt] using prove_claim_16 q S z ((q.M+q.d:ℕ):ℤ)

theorem cutErase15 (h : S ⊆ Icc q.M q.f) (p : t ≤ q.d) :
    weight q (cut15 q S) ≤ weight q (S.erase (t+q.M)) := by
  have e : cut15 q S = cut15 q (S.erase (t+q.M)) := by
    ext x
    simp only [cut15,mem_filter,mem_erase]
    grind
  rw [e]
  exact cutWeight15 ((erase_subset _ _).trans h)

theorem cutBoth15 (h : S ⊆ Icc q.M q.f) (p : r ≤ q.d) (v : t ≤ q.d) :
    weight q (cut15 q S) ≤ weight q ((S.erase (r+q.M)).erase (t+q.M)) := by
  have e : cut15 q S = cut15 q (S.erase (r+q.M)) := by
    ext x
    simp only [cut15,mem_filter,mem_erase]
    grind
  rw [e]
  exact cutErase15 ((erase_subset _ _).trans h) v

theorem addTop15 (h : q.M+q.d < q.f) :
    weight q (Ioo (q.M+q.d) q.f) ≤ weight q (cut15 q (Icc q.M q.f)) := by
  let S := Ioo (q.M+q.d) q.f
  let T := cut15 q (Icc q.M q.f)
  have hi {x} (p : x ∈ S) : q.M+q.d < x ∧ x < q.f := mem_Ioo.mp p
  have ht {x} : x ∈ T ↔ q.M+q.d < x ∧ x ≤ q.f := by
    simp only [T,cut15,mem_filter,mem_Icc]
    omega
  have top (U) (u : U ∈ adm q S) : insert q.f U ∈ adm q T := by
    obtain ⟨p,b,c⟩ := admIff.mp u
    have g {x} (v : x ∈ U) := hi (p v)
    apply admIff.mpr
    refine ⟨fun x i => ht.mpr ?_,?_,?_⟩
    · rcases mem_insert.mp i with rfl|a
      · exact ⟨h,le_rfl⟩
      exact ⟨(g a).1,(g a).2.le⟩
    · intro x i y j
      rcases mem_insert.mp i with rfl|a <;> rcases mem_insert.mp j with rfl|d
      · omega
      · have := g d
        omega
      · have := g a
        omega
      exact b _ a _ d
    intro x i j
    obtain ⟨w,k⟩ := ht.mp j
    rcases k.eq_or_lt with e|e
    · exact mem_insert.mpr (Or.inl e)
    rcases mem_insert.mp i with i|i
    · omega
    exact mem_insert_of_mem (c _ i (mem_Ioo.mpr ⟨w,e⟩))
  have un (U) (u : U ∈ adm q S) : (insert q.f U).erase q.f = U :=
    erase_insert (fun v => lt_irrefl _ (hi ((admIff.mp u).1 v)).2)
  unfold weight
  refine sum_le_sum_of_injOn (insert q.f) ?_ ?_ ?_ (fun _ _ _ => (tpos _ _ _).le)
  · intro U u V v e
    rw [←un U u,←un V v,e]
  · intro U u
    obtain ⟨V,v,rfl⟩ := mem_image.mp u
    exact top _ v
  intro U u
  have a : D q U ⊆ D q (insert q.f U) := by
    intro x p
    obtain ⟨i,j⟩ := mem_filter.mp p
    exact mem_filter.mpr ⟨mem_insert_of_mem i,mem_insert_of_mem j⟩
  have b : E q T (insert q.f U) ⊆ E q S U := by
    intro x p
    obtain ⟨i,j,k,w⟩ := mem_filter.mp p
    obtain ⟨v,z⟩ := ht.mp i
    have ne : x ≠ q.f := fun e => j (mem_insert.mpr (Or.inl e))
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨v,by omega⟩,fun m => j (mem_insert_of_mem m),
      fun m => k (mem_insert_of_mem m),(mem_insert.mp w).resolve_left (by omega)⟩
  have := card_le_card a
  have := card_le_card b
  change term q S U ≤ term q T (insert q.f U)
  unfold term
  exact zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by omega)

noncomputable def oneFee15 (q : Data) : ℝ := if q.f < 3*q.M then 1.1460 else 1
noncomputable def fee15 (q : Data) : ℝ := oneFee15 q * 1.0559

theorem oneFeeMin15 (q : Data) : 1 ≤ oneFee15 q := by
  unfold oneFee15
  split <;> norm_num

theorem feeMin15 (q : Data) : 1 ≤ fee15 q := by
  unfold fee15 oneFee15
  split <;> norm_num

theorem feeMax15 (q : Data) : fee15 q ≤ 1.211 := by
  unfold fee15 oneFee15
  split <;> norm_num

theorem axisCost15 (l : r < q.M) (n : 0 < len q r) (a : r = dual q r) :
    weight q (cut15 q (slab q r)) * fee15 q ^ (coins15 q r).card ≤
      1.618^(slab q r).card := by
  have u := cutWeight15 (slabRange q r)
  have k := (sumAxis (show slab q r = line q r by simp [slab,←a]) l a.symm).trans (oneLineBound _)
  have c := coinSingle15 (Or.inl a)
  have z : fee15 q ^ (coins15 q r).card ≤ 1.211 :=
    (pow_le_pow_right₀ (feeMin15 _) c).trans (by rw [pow_one];exact feeMax15 q)
  have p : 0 ≤ fee15 q := zero_le_one.trans (feeMin15 _)
  refine (mul_le_mul (u.trans k) z (by positivity) (by positivity)).trans ?_
  rw [(prove_claim_22 q r l a).1]
  by_cases e : len q r = 1
  · rw [e]
    norm_num
  calc
    _ ≤ (2:ℝ)^(len q r / 2) * 1.211^(len q r / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [pow_one] using
        pow_le_pow_right₀ (show (1:ℝ) ≤ 1.211 by norm_num) (show 1 ≤ len q r / 2 by omega)
    _ ≤ ((1.618:ℝ)^2)^(len q r / 2) := by
      rw [←mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ _ := by
      rw [←pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem eraseCost15 (l : r < q.M) (a : r ≠ dual q r) (m : r ≤ q.d)
    (n : len q r = 1 ∨ len q r = 2) :
    weight q (cut15 q (slab q r)) ≤ 0.8198*1.618^(slab q r).card ∧
    (dual q r ≤ q.d → weight q (cut15 q (slab q r)) ≤ 0.5837*1.618^(slab q r).card) := by
  have u := cutErase15 (slabRange q r) m
  have b := prove_claim_19 q r l a
  have f := residue l (by omega)
  rcases n with n|n
  · obtain ⟨_,_,x,y,z,c⟩ := b.1 n
    rw [n,mul_one] at f
    refine ⟨(u.trans (x.trans y.le)).trans ?_,fun g => ?_⟩
    · exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have w := cutBoth15 (slabRange q r) m g
    rw [show dual q r+q.M = q.f-r by omega,z] at w
    exact (w.trans c.le).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  obtain ⟨_,_,_,x,y,z,c⟩ := b.2 n
  rw [n] at f
  refine ⟨u.trans (x.trans y.le),fun g => ?_⟩
  have w := cutBoth15 (slabRange q r) m g
  rw [show dual q r+q.M = q.f-q.M-r by omega] at w
  exact w.trans (z.trans c.le)

theorem payCost15 {w v a b : ℝ} (p : 0 ≤ v) (u : w ≤ a*v) (k : 0 ≤ a)
    (d : fee15 q ^ (coins15 q r).card ≤ b) (h : a*b ≤ 1) :
    w * fee15 q ^ (coins15 q r).card ≤ v := by
  have t : 0 ≤ fee15 q := zero_le_one.trans (feeMin15 _)
  apply (mul_le_mul u d (by positivity) (by positivity)).trans
  rw [mul_right_comm]
  exact mul_le_of_le_one_left p h

theorem pairCost15 (l : r < q.M) (a : r ≠ dual q r) (m : r ≤ q.d)
    (n : 0 < len q r) :
    weight q (cut15 q (slab q r)) * fee15 q ^ (coins15 q r).card ≤
      1.618^(slab q r).card := by
  have c : (coins15 q r).card ≤ 2 := coinBound15
  have u := pow_le_pow_right₀ (feeMin15 q) c
  by_cases v : 3 ≤ len q r
  · have d : 3*q.M ≤ q.f := by
      rw [quotient l] at v
      have := (Nat.le_div_iff_mul_le q.pm).mp v
      omega
    have e : fee15 q = 1.0559 := by simp [fee15,oneFee15,not_lt.mpr d]
    have w := (cutWeight15 (slabRange q r)).trans (prove_claim_20 q r l a v).2
    apply payCost15 (by positivity) w (by norm_num) u
    rw [e]
    norm_num
  obtain ⟨w,z⟩ := eraseCost15 l a m (by omega)
  rcases le_or_gt (dual q r) q.d with g|g
  · have t := u.trans (pow_le_pow_left₀ (zero_le_one.trans (feeMin15 q)) (feeMax15 q) _)
    exact payCost15 (by positivity) (z g) (by norm_num) t (by norm_num)
  have t := pow_le_pow_right₀ (feeMin15 q) (coinSingle15 (Or.inr g) (r:=r))
  rw [pow_one] at t
  exact payCost15 (by positivity) w (by norm_num) (t.trans (feeMax15 q)) (by norm_num)

theorem pieceCost15 (h : r ∈ leaders15 q) :
    weight q (cut15 q (piece15 q r)) * fee15 q ^ (coins15 q r).card ≤
      1.618^(piece15 q r).card *
        oneFee15 q ^ (if shortKey15 q 1 r then 1 else 0 : ℕ) *
        1.0559 ^ (if shortKey15 q 2 r then 1 else 0 : ℕ) := by
  obtain ⟨l,k,n,_⟩ := leader15.mp h
  by_cases a : far15 q r
  · have u := cutWeight15 (range23 q r)
    rw [piece15,ite_eq_left a,coinZero15 a.1,pow_zero,mul_one]
    rcases lt_trichotomy (len q r) 2 with b|b|b
    · have c : len q r = 1 := by omega
      have f := residue l n
      have := Nat.mod_lt (q.f+q.M-r) q.pm
      change dual q r < q.M at this
      rw [c,mul_one] at f
      have e : q.f < 3*q.M := by omega
      have o : oneFee15 q = 1.1460 := ite_eq_left e
      simpa [shortKey15,a,c,o,mul_comm] using u.trans (aux25W q r l c).le
    · simpa [shortKey15,a,b,mul_comm] using u.trans (aux26W q r l b).le
    have e : len q r ≠ 1 := by omega
    simpa [shortKey15,a,e,b.ne'] using u.trans (prove_claim_21 q r l a.2.ne b)
  simp only [piece15,shortKey15,a,false_and,ite_false,pow_zero,mul_one]
  rcases k.eq_or_lt with e|e
  · exact axisCost15 l n e
  exact pairCost15 l e.ne (le_of_not_gt (fun t => a ⟨t,e⟩)) n

theorem reflect15 (h : r ∈ leaders15 q) (p : x ∈ piece15 q r) :
    q.f + q.M - x ∈ piece15 q r := by
  obtain ⟨l,_,n,_⟩ := leader15.mp h
  unfold piece15 at p ⊢
  split at p
  next a =>
    obtain ⟨i,m,b⟩ := mem_biUnion.mp p
    rw [ite_eq_left a]
    exact mem_biUnion.mpr ⟨i,m,mirrorSlab (stepData l n (mem_range.mp m)).1 b⟩
  next a =>
    rw [ite_eq_right a]
    exact mirrorSlab l p

theorem combine15 {A B : Gaps} (u : A ⊆ Icc q.M q.f) (v : B ⊆ Icc q.M q.f)
    (m : ∀ x ∈ A, q.f + q.M - x ∈ A) (a : apart q A B) :
    weight q (cut15 q (A ∪ B)) ≤ weight q (cut15 q A) * weight q (cut15 q B) := by
  have z {T : Gaps} (t : T ⊆ Icc q.M q.f) : 0 ∉ cut15 q T :=
    fun p => (not_lt.mpr (mem_Icc.mp (t (mem_filter.mp p).1)).1) q.pm
  have e : cut15 q (A ∪ B) = cut15 q A ∪ cut15 q B := filter_union _ _ _
  rw [e]
  apply prove_claim_17 q _ _ (z u) (z v)
  · intro x p y g w
    have j := m x (mem_filter.mp p).1
    rw [show q.f+q.M-x = y by omega] at j
    exact a y j y (mem_filter.mp g).1 rfl
  exact fun _ p _ g => a _ (mem_filter.mp p).1 _ (mem_filter.mp g).1

theorem total15 (q : Data) (R : Gaps) (h : R ⊆ leaders15 q) :
    weight q (cut15 q (R.biUnion (piece15 q))) * fee15 q ^ (∑ r ∈ R, (coins15 q r).card) ≤
    1.618^(R.biUnion (piece15 q)).card *
      oneFee15 q ^ (∑ r ∈ R, if shortKey15 q 1 r then 1 else 0 : ℕ) *
      1.0559 ^ (∑ r ∈ R, if shortKey15 q 2 r then 1 else 0 : ℕ) := by
  induction R using Finset.induction_on with
  | empty => simp [cut15,weightZero]
  | @insert r R nr ih =>
    have k := h (mem_insert_self r R)
    have j : R ⊆ leaders15 q := (subset_insert _ _).trans h
    let A := piece15 q r
    let B := R.biUnion (piece15 q)
    have a : apart q A B := by
      intro x p y w e
      obtain ⟨s,b,t⟩ := mem_biUnion.mp w
      exact nr ((unique15 k (j b) p t e).symm ▸ b)
    have d : Disjoint A B := disjoint_left.mpr fun x p t => a x p x t rfl
    have v : B ⊆ Icc q.M q.f := biUnion_subset.mpr fun _ _ => pieceRange15 _ _
    have u := combine15 (pieceRange15 q r) v (fun _ => reflect15 k) a
    have o : 0 ≤ oneFee15 q := zero_le_one.trans (oneFeeMin15 _)
    have f : 0 ≤ fee15 q := zero_le_one.trans (feeMin15 _)
    have w : 0 ≤ weight q (cut15 q B) := zero_le_one.trans (lowerWeight _ _)
    have t := mul_le_mul (pieceCost15 k) (ih j)
      (mul_nonneg w (pow_nonneg f _)) (by positivity)
    rw [biUnion_insert,card_union_of_disjoint d,sum_insert nr,sum_insert nr,sum_insert nr,
      pow_add,pow_add,pow_add,pow_add]
    apply (mul_le_mul_of_nonneg_right u (by positivity)).trans
    rw [mul_mul_mul_comm (weight _ _) (weight _ _)]
    apply t.trans_eq
    ac_rfl

theorem interval15 (h : q.M + q.d < q.f) :
    weight q (cut15 q (Icc q.M q.f)) ≤ 1.618^(Icc q.M q.f).card := by
  have u := total15 q (leaders15 q) (Subset.refl _)
  rw [cover15,sum_boole,sum_boole] at u
  have o := oneFeeMin15 q
  have h₁ := pow_le_pow_right₀ o (shortCount15 q 1)
  have h₂ := pow_le_pow_right₀ (show (1:ℝ) ≤ 1.0559 by norm_num) (shortCount15 q 2)
  have t : 0 < fee15 q := zero_lt_one.trans_le (feeMin15 _)
  have w : 0 ≤ weight q (cut15 q (Icc q.M q.f)) := zero_le_one.trans (lowerWeight _ _)
  have p : 0 ≤ oneFee15 q := zero_le_one.trans o
  apply le_of_mul_le_mul_right _ (pow_pos t (min q.d q.M))
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (feeMin15 _) (coinSum15 h)) w).trans
  apply u.trans
  rw [fee15,mul_pow,←mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂ (by positivity) (by positivity)

-- [REPAIR] Proof only, L1239-1499. Count fixed residues once to avoid overlap. Use L903’s 0.8755 in place of L1295’s 0.8557. The first min(d,m) residues pay for short strips. Empty intervals have weight 1.
theorem aux15W : Audit.A8337.claim_15 := by
  intro q
  dsimp only
  by_cases h : q.M + q.d < q.f
  · have t := (addTop15 h).trans (interval15 h)
    rw [Nat.card_Icc] at t
    rw [Nat.card_Ioo,show q.f-(q.M+q.d)-1+q.d+2 = q.f+1-q.M by omega]
    exact t
  have e : Ioo (q.M+q.d) q.f = ∅ := Ioo_eq_empty_of_le (le_of_not_gt h)
  rw [e,weightZero]
  exact one_le_pow₀ (by norm_num)


-- The next positive semigroup element after m can be f+1.
variable {A B : Gaps} {k i j : ℕ}

def next14 (A : Gaps) := Ioc (m A) (F A+1) \ A
def dist14 (A : Gaps) :=
  if h : (next14 A).Nonempty then (next14 A).min' h - m A else 1

theorem posGap14 (l : m A < F A) : F A ∈ A := by
  apply topGap
  rintro rfl
  simp [F] at l

theorem distSpec14 (v : valid A) (l : m A < F A) :
    0 < dist14 A ∧ dist14 A < F A ∧ m A + dist14 A ≤ F A+1 ∧ m A+dist14 A ∉ A ∧
    ∀ x, m A < x → x ≤ F A → x ∉ A → m A + dist14 A ≤ x := by
  have n : (next14 A).Nonempty :=
    ⟨F A+1,mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨by omega,le_rfl⟩,notGap (by omega)⟩⟩
  have m2 : 2 ≤ m A := by
    by_contra! h
    obtain ⟨p,_,g⟩ := mSpec A
    rw [show m A = 1 by omega] at g
    have e : ∀ x, x ∉ A := by
      intro x
      induction x with
      | zero => exact v.1
      | succ x ih => exact v.2 x 1 ih g
    exact e _ (posGap14 l)
  obtain ⟨b,c⟩ := mem_sdiff.mp (min'_mem _ n)
  obtain ⟨u,w⟩ := mem_Ioc.mp b
  have e : m A+dist14 A = (next14 A).min' n := by
    rw [dist14,dite_eq_left n]
    omega
  refine ⟨by omega,by omega,by omega,by rwa [e],?_⟩
  intro x z y a
  rw [e]
  exact min'_le _ _ (mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨z,by omega⟩,a⟩)

structure Fits14 (q : Data) (A : Gaps) : Prop where
  ok : valid A
  st : strong A
  lt : m A < F A
  mu : m A = q.M
  fr : F A = q.f
  dd : dist14 A = q.d

def window14 (q : Data) := Ioo (q.M+q.d) q.f
def part14 (q : Data) (A : Gaps) := window14 q \ A
noncomputable def cost14 (A : Gaps) := phi ^ ((h A : ℤ)-A.card)

theorem second14 (a : Fits14 q A) :
    q.M ∉ A ∧ q.M+q.d ∉ A ∧
    ∀ x, q.M < x → x ≤ q.f → x ∉ A → q.M+q.d ≤ x := by
  rw [←a.mu,←a.dd,←a.fr]
  exact ⟨(mSpec A).2.2,(distSpec14 a.ok a.lt).2.2.2⟩

theorem inPart14 : x ∈ part14 q A ↔ (q.M+q.d < x ∧ x < q.f) ∧ x ∉ A := by
  simp [part14,window14]

theorem inL14 (a : Fits14 q A) : x ∈ L A ↔ x ≤ q.f ∧ (x = q.M ∨ x = q.M+q.d ∨ x ∈ part14 q A) := by
  obtain ⟨u,w,p⟩ := second14 a
  have l := a.mu
  have b := a.fr
  have c := q.pm
  constructor
  · intro t
    obtain ⟨i,j⟩ := mem_sdiff.mp t
    obtain ⟨k,v⟩ := mem_Icc.mp i
    have m0 := mLe k j
    have ne : x ≠ F A := fun e => j (e.symm ▸ posGap14 a.lt)
    refine ⟨by omega,?_⟩
    by_cases e : x = q.M
    · exact Or.inl e
    have := p x (by omega) (by omega) j
    by_cases d : x = q.M+q.d
    · exact Or.inr (Or.inl d)
    exact Or.inr (Or.inr (inPart14.mpr ⟨⟨by omega,by omega⟩,j⟩))
  rintro ⟨e,rfl|rfl|i⟩
  · exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,u⟩
  · exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,w⟩
  obtain ⟨⟨m,n⟩,z⟩ := inPart14.mp i
  exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,z⟩

theorem injPart14 (a : Fits14 q A) (b : Fits14 q B) (e : part14 q A = part14 q B) :
    A = B := by
  ext x
  by_cases z : x = 0
  · simp [z,a.ok.1,b.ok.1]
  by_cases k : x ≤ q.f
  · have l : x ∈ L A ↔ x ∈ L B := by rw [inL14 a,inL14 b,e]
    have p := mem_Icc.mpr (show 1 ≤ x ∧ x ≤ q.f by omega)
    apply not_iff_not.mp
    simpa [L,a.fr,b.fr,p,show 0 < x by omega,k] using l
  have u : x ∉ A := notGap (by rw [a.fr];omega)
  have w : x ∉ B := notGap (by rw [b.fr];omega)
  simp [u,w]

theorem goodPart14 (a : Fits14 q A) : part14 q A ∈ adm q (window14 q) := by
  have g := (prove_claim_1 A a.ok).mp a.st
  rw [a.fr,a.mu] at g
  apply admIff.mpr
  refine ⟨sdiff_subset,?_,?_⟩
  · intro x i y j e
    obtain ⟨⟨p,_⟩,u⟩ := inPart14.mp i
    obtain ⟨⟨w,_⟩,v⟩ := inPart14.mp j
    exact g.2.2 x y (by omega) (by omega) u v e.symm
  intro x i t
  exact mem_sdiff.mpr ⟨t,a.ok.2 _ _ (mem_sdiff.mp i).2 (second14 a).1⟩

theorem missing14 (a : Fits14 q A) (w : x ∈ window14 q)
    (u : x+q.M ∉ part14 q A) {b c : ℕ} (p : 0 < b) (z : 0 < c)
    (j : b ∉ A) (k : c ∉ A) (e : x+q.M=b+c) : x+q.M ∈ R A := by
  have v : x+q.M ∉ A := e.symm ▸ a.ok.2 _ _ j k
  have f : x+q.M ≠ F A := fun t => v (t.symm ▸ posGap14 a.lt)
  obtain ⟨l,h⟩ := mem_Ioo.mp w
  have d := a.fr
  have m0 := a.mu
  have g : F A < x+q.M := by
    by_contra! t
    exact u (inPart14.mpr ⟨⟨by omega,by omega⟩,v⟩)
  exact mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨g,by omega⟩,fun i => (effIff.mp i).2.2.2 b c p z j k e⟩

theorem count14 (a : Fits14 q A) :
    (E q (window14 q) (part14 q A)).card + (part14 q A).card ≤
      (R A).card + (D q (part14 q A)).card := by
  let U := part14 q A
  let V := E q (window14 q) U
  have p := q.pm
  obtain ⟨j,k,_⟩ := second14 a
  have t : Disjoint V (U \ D q U) :=
    disjoint_left.mpr fun _ i g => (mem_filter.mp i).2.1 (mem_sdiff.mp g).1
  have le : (V ∪ (U \ D q U)).card ≤ (R A).card := by
    refine card_le_card_of_injOn (fun x => x+q.M) ?_ (fun _ _ _ _ e => Nat.add_right_cancel e)
    intro x i
    rcases mem_union.mp i with l|l
    · obtain ⟨w,_,h,y⟩ := mem_filter.mp l
      have := (mem_Ioo.mp w).1
      exact missing14 a w h (b:=x-q.d) (by omega) (by omega) (mem_sdiff.mp y).2 k (by omega)
    obtain ⟨w,h⟩ := mem_sdiff.mp l
    have := (inPart14.mp w).1.1
    exact missing14 a (mem_sdiff.mp w).1 (fun g => h (mem_filter.mpr ⟨w,g⟩))
      (b:=x) (by omega) p (mem_sdiff.mp w).2 j rfl
  have b : D q U ⊆ U := filter_subset _ _
  have := card_le_card b
  rw [card_union_of_disjoint t,card_sdiff_of_subset b] at le
  change V.card + U.card ≤ (R A).card + (D q U).card
  omega

noncomputable def ratio14 : ℝ := 1.618 / phi
noncomputable def coef14 : ℝ := phi^2 * 1.618^3

theorem posRatio14 : 0 < ratio14 := div_pos (by norm_num) pp
theorem posCoef14 : 0 < coef14 := mul_pos (pow_pos pp _) (by norm_num)
theorem ltRatio14 : ‖ratio14‖ < 1 := by
  rw [Real.norm_of_nonneg posRatio14.le,ratio14,div_lt_iff₀ pp]
  have e : phi^2=phi+1 := Real.goldenRatio_sq
  nlinarith [Real.one_lt_goldenRatio,show (1:ℝ) < phi from Real.one_lt_goldenRatio]

theorem cardPart14 (a : Fits14 q A) : (L A).card ≤ (part14 q A).card + 2 := by
  have b : L A ⊆ insert q.M (insert (q.M+q.d) (part14 q A)) := by
    intro x i
    simp only [mem_insert]
    exact ((inL14 a).mp i).2
  have u := (card_le_card b).trans (card_insert_le _ _)
  have := card_insert_le (q.M+q.d) (part14 q A)
  omega

-- The disjoint sets count |E| + |U| - |D|, so the weight has exponent |D| - |E|.
theorem termPart14 (a : Fits14 q A) (e : q.f = q.M+k) :
    cost14 A * phi^k ≤ phi^2 * term q (window14 q) (part14 q A) := by
  have c := count14 a
  have u := cardPart14 a
  have w := sizeR A
  have z := sizeL a.ok
  have p := a.mu
  have g := a.fr
  rw [cost14,term,←zpow_natCast,←zpow_add₀ pp.ne',show phi^2=phi^(2:ℤ) from by norm_num,
    ←zpow_add₀ pp.ne']
  exact zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by omega)

theorem triple14 (T : Finset Gaps) (u : ∀ A ∈ T, Fits14 q A) (e : q.f=q.M+k)
    (d : q.d ≤ k+1) :
    ∑ A ∈ T, cost14 A ≤ coef14 * ratio14^k := by
  have z : ∑ A ∈ T, cost14 A * phi^k ≤
      ∑ U ∈ adm q (window14 q), phi^2 * term q (window14 q) U := by
    refine sum_le_sum_of_injOn (part14 q) ?_ ?_ (fun A a => termPart14 (u A a) e)
      (fun _ _ _ => mul_nonneg (sq_nonneg _) (tpos _ _ _).le)
    · exact fun _ a _ b w => injPart14 (u _ a) (u _ b) w
    intro U i
    obtain ⟨A,a,rfl⟩ := mem_image.mp i
    exact goodPart14 (u _ a)
  rw [←sum_mul,←mul_sum] at z
  have r : weight q (window14 q) ≤ 1.618^(k+3) := by
    apply (aux15W q).trans
    apply pow_le_pow_right₀ (by norm_num)
    rw [Nat.card_Ioo]
    omega
  apply le_of_mul_le_mul_right _ (pow_pos pp k)
  apply z.trans
  apply (mul_le_mul_of_nonneg_left r (sq_nonneg phi)).trans_eq
  rw [coef14,ratio14,div_pow (1.618:ℝ) phi k,mul_assoc (phi^2 * _),div_mul_cancel₀ _ (pow_ne_zero _ pp.ne'),pow_add]
  ring

def selected14 (A : Gaps) := valid A ∧ strong A ∧ A.card+1 ≥ 2*h A

theorem lower14 (A : Gaps) : 2*m A ≤ h A + F A + 1 := by
  have p : Ioo (F A) (2*m A) ⊆ eff A := by
    intro x i
    obtain ⟨u,w⟩ := mem_Ioo.mp i
    apply effIff.mpr
    refine ⟨u,by omega,notGap u,?_⟩
    intro b c v z k j
    have := mLe v k
    have := mLe z j
    omega
  have l := card_le_card p
  rw [Nat.card_Ioo] at l
  unfold h
  omega

theorem selectInfo14 (a : selected14 A) :
    m A < F A ∧ m A < 4+3*(F A-m A) := by
  obtain ⟨v,_,e⟩ := a
  have w := sizeL v
  have p := lower14 A
  have j := (mSpec A).2.2
  have k : m A ≠ F A := by
    intro t
    have u : A ≠ ∅ := by
      intro b
      have := (mSpec A).1
      rw [b] at t this
      simp [F] at t
      omega
    exact j (t.symm ▸ topGap u)
  omega

theorem pair14 (T : Finset Gaps) {m₀ : ℕ}
    (u : ∀ A ∈ T, selected14 A ∧ m A=m₀ ∧ F A=m₀+k) :
    ∑ A ∈ T, cost14 A ≤ (k+2:ℝ) * (coef14 * ratio14^k) := by
  have maps (A) (a : A ∈ T) : dist14 A ∈ range (k+2) := by
    obtain ⟨b,p,e⟩ := u A a
    have := (distSpec14 b.1 (selectInfo14 b).1).2.2.1
    exact mem_range.mpr (by omega)
  rw [←sum_fiberwise_of_maps_to maps]
  suffices ∀ i ∈ range (k+2), (∑ A ∈ T with dist14 A=i, cost14 A) ≤ coef14 * ratio14^k by
    simpa using sum_le_sum this
  intro i h
  rcases (T.filter (fun A => dist14 A=i)).eq_empty_or_nonempty with z|⟨A,w⟩
  · rw [z,sum_empty]
    exact mul_nonneg posCoef14.le (pow_pos posRatio14 k).le
  obtain ⟨a,f⟩ := mem_filter.mp w
  obtain ⟨b,p,e⟩ := u A a
  obtain ⟨j,d,l,_⟩ := distSpec14 b.1 (selectInfo14 b).1
  have v := (mSpec A).1
  let q₀ : Data := ⟨m₀,m₀+k,i,by omega,by omega,by omega⟩
  apply triple14 (q:=q₀) _ _ rfl (show i ≤ k+1 by have := mem_range.mp h;omega)
  intro B r
  obtain ⟨c,g⟩ := mem_filter.mp r
  obtain ⟨y,z,t⟩ := u B c
  exact ⟨y.1,y.2.1,(selectInfo14 y).1,z,t,g⟩

noncomputable def major14 (k : ℕ) := (4+3*(k:ℝ)) * ((k+2:ℝ) * (coef14 * ratio14^k))

theorem slice14 (T : Finset Gaps)
    (u : ∀ A ∈ T, selected14 A ∧ F A-m A=k) :
    ∑ A ∈ T, cost14 A ≤ major14 k := by
  have maps (A) (a : A ∈ T) : m A ∈ range (4+3*k) := by
    obtain ⟨b,p⟩ := u _ a
    exact mem_range.mpr (by rw [←p];exact (selectInfo14 b).2)
  rw [←sum_fiberwise_of_maps_to maps]
  suffices ∀ j ∈ range (4+3*k), (∑ A ∈ T with m A=j, cost14 A) ≤
      (k+2:ℝ) * (coef14 * ratio14^k) by simpa [major14] using sum_le_sum this
  intro j _
  apply pair14 (m₀:=j)
  intro A p
  obtain ⟨a,b⟩ := mem_filter.mp p
  obtain ⟨s,e⟩ := u _ a
  have := (selectInfo14 s).1
  exact ⟨s,b,by omega⟩

theorem majorSum14 : Summable major14 := by
  have z := summable_pow_mul_geometric_of_norm_lt_one 0 ltRatio14
  have o := summable_pow_mul_geometric_of_norm_lt_one 1 ltRatio14
  have t := summable_pow_mul_geometric_of_norm_lt_one 2 ltRatio14
  apply ((((t.mul_left 3).add (o.mul_left 10)).add (z.mul_left 8)).mul_left coef14).congr
  intro k
  dsimp [major14]
  ring

theorem selectedBound14 (T : Finset Gaps) (u : ∀ A ∈ T, selected14 A) :
    ∑ A ∈ T, cost14 A ≤ ∑' k, major14 k := by
  let offset := fun A => F A-m A
  have maps (A) (a : A ∈ T) : offset A ∈ T.image offset := mem_image_of_mem offset a
  rw [←sum_fiberwise_of_maps_to maps]
  apply le_trans _ (majorSum14.sum_le_tsum (T.image offset) ?_)
  · exact sum_le_sum fun k _ => slice14 _ fun A h =>
      ⟨u A (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  intro k _
  unfold major14
  have := posCoef14
  have := posRatio14
  positivity

noncomputable def group14 (i : ℕ) :=
  (level (2*(i:ℤ)+1).toNat).filter fun A =>
    (A.card:ℤ)=2*(i:ℤ)+1 ∧ strong A ∧ (h A:ℤ)=(i:ℤ)+1

theorem inGroup14 : A ∈ group14 i ↔
    valid A ∧ strong A ∧ A.card = 2*i+1 ∧ h A = i+1 := by
  simp only [group14,mem_filter,memLevel]
  constructor
  · rintro ⟨⟨v,_⟩,c,s,w⟩
    exact ⟨v,s,by omega,by omega⟩
  rintro ⟨v,s,c,w⟩
  exact ⟨⟨v,by omega⟩,by omega,s,by omega⟩

theorem costGroup14 (i : ℕ) : ∑ A ∈ group14 i, cost14 A =
    (groupSize (2*(i:ℤ)+1) ((i:ℤ)+1):ℝ)*phi^(-(i:ℤ)) := by
  have e (A) (a : A ∈ group14 i) : cost14 A = phi^(-(i:ℤ)) := by
    obtain ⟨_,_,j,k⟩ := inGroup14.mp a
    rw [cost14,show (h A:ℤ)-A.card = -(i:ℤ) by omega]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
  rfl

-- [REPAIR] L552-555 and L1565-1594. Use h-g = -i and |D|-|E| = -s from L662-668. Bound the full d range through f-m+1 with a summable quadratic times a geometric sequence, preserving the conclusion.
theorem aux14W : Audit.A8337.claim_14 := by
  apply summable_of_sum_le (c:=∑' k, major14 k)
  · intro i
    exact mul_nonneg (Nat.cast_nonneg _) (zpow_pos pp _).le
  intro T
  have d : Set.PairwiseDisjoint (T : Set ℕ) group14 := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro A p q₀
    have := (inGroup14.mp p).2.2.1
    have := (inGroup14.mp q₀).2.2.1
    omega
  simp_rw [←costGroup14]
  rw [←sum_biUnion d]
  apply selectedBound14
  intro A u
  obtain ⟨i,_,p⟩ := mem_biUnion.mp u
  obtain ⟨v,k,c,e⟩ := inGroup14.mp p
  exact ⟨v,k,by omega⟩


-- Count inherited choices on the semigroup tree.
variable {g n : ℕ}

def up3 (B : Gaps) := B.erase (F B)
noncomputable def old3 (B : Gaps) := (eff (up3 B)).filter fun x => F B < x
noncomputable def bin3 (g k : ℕ) := ∑ A ∈ level g, (h A).choose k

theorem del3 (v : valid B) (e : B ≠ ∅) :
    valid (up3 B) ∧ F B ∈ eff (up3 B) ∧ insert (F B) (up3 B) = B := by
  have w := topGap e
  have p : 0 < F B := by
    by_contra! h
    exact v.1 (show 0 ∈ B from (show F B = 0 by omega) ▸ w)
  have k : F (up3 B) < F B := by
    by_cases a : up3 B = ∅
    · simpa [a,F] using p
    obtain ⟨c,d⟩ := mem_erase.mp (topGap a)
    exact lt_of_le_of_ne (boundedGaps d) c
  have s {x} (j : x ∉ up3 B) (l : x < F B) : x ∉ B :=
    fun m => j (mem_erase.mpr ⟨l.ne,m⟩)
  refine ⟨⟨fun a => v.1 (mem_of_mem_erase a),?_⟩,
    effIff.mpr ⟨k,p,notMem_erase _ _,?_⟩,insert_erase w⟩
  · intro x y i j h
    obtain ⟨a,b⟩ := mem_erase.mp h
    have := boundedGaps b
    exact v.2 _ _ (s i (by omega)) (s j (by omega)) b
  intro x y i j u z eq
  exact v.2 _ _ (s u (by omega)) (s z (by omega)) (eq ▸ w)

theorem ins3 (v : valid A) (u : x ∈ eff A) :
    valid (insert x A) ∧ F (insert x A) = x ∧ up3 (insert x A) = A := by
  obtain ⟨k,p,t,w⟩ := effIff.mp u
  have z : F (insert x A) = x := by
    apply le_antisymm _ (boundedGaps (mem_insert_self _ _))
    apply Finset.sup_le
    intro i m
    rcases mem_insert.mp m with rfl|m
    · exact le_rfl
    exact (boundedGaps m).trans k.le
  refine ⟨⟨by simp [v.1,p.ne],?_⟩,z,by rw [up3,z,erase_insert t]⟩
  intro a b i j h
  have c : a ∉ A := fun l => i (mem_insert_of_mem l)
  have d : b ∉ A := fun l => j (mem_insert_of_mem l)
  rcases mem_insert.mp h with e|e
  · by_cases f : a = 0
    · exact j (mem_insert.mpr (Or.inl (by omega)))
    by_cases g₀ : b = 0
    · exact i (mem_insert.mpr (Or.inl (by omega)))
    exact w _ _ (by omega) (by omega) c d e.symm
  exact v.2 _ _ c d e

theorem rank3 (T : Gaps) (k : ℕ) :
    ∑ x ∈ T, (T.filter (x < ·)).card.choose k = T.card.choose (k+1) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with z|w
    · simp [z]
    let m₀ := T.min' w
    have b : m₀ ∈ T := min'_mem _ _
    have e : T.filter (m₀ < ·) = T.erase m₀ := by
      ext x
      simp only [mem_filter,mem_erase]
      have h : x ∈ T → m₀ ≤ x := min'_le _ x
      exact ⟨fun u => ⟨u.2.ne',u.1⟩,fun u => ⟨u.2,lt_of_le_of_ne (h u.2) u.1.symm⟩⟩
    have f (x) (a : x ∈ T.erase m₀) :
        T.filter (x < ·) = (T.erase m₀).filter (x < ·) := by
      have l : m₀ ≤ x := min'_le _ _ (mem_of_mem_erase a)
      ext y
      simp only [mem_filter,mem_erase]
      grind
    rw [←add_sum_erase T _ b,e,
      sum_congr rfl (fun x a => congrArg (fun S : Gaps => S.card.choose k) (f x a)),
      ih _ (erase_ssubset b),←Nat.choose_succ_succ,Nat.succ_eq_add_one,card_erase_add_one b]

theorem prevLevel3 (a : B ∈ level (g+1)) :
    up3 B ∈ level g ∧ F B ∈ eff (up3 B) ∧ insert (F B) (up3 B) = B := by
  obtain ⟨v,c⟩ := memLevel.mp a
  have e := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨u,k,t⟩ := del3 v e.ne_empty
  exact ⟨memLevel.mpr ⟨u,by rw [up3,card_erase_of_mem (topGap e.ne_empty),c];omega⟩,k,t⟩

theorem inherit3 (g k : ℕ) :
    ∑ B ∈ level (g+1), (old3 B).card.choose k = bin3 g (k+1) := by
  have maps (B) (a : B ∈ level (g+1)) : up3 B ∈ level g := (prevLevel3 a).1
  rw [←sum_fiberwise_of_maps_to maps,bin3]
  refine sum_congr rfl fun A a => ?_
  obtain ⟨v,c⟩ := memLevel.mp a
  rw [h,← rank3]
  symm
  refine sum_bij' (fun x _ => insert x A) (fun B _ => F B) ?_ ?_ ?_ ?_ ?_
  · intro x i
    obtain ⟨b,_,p⟩ := ins3 v i
    exact mem_filter.mpr ⟨memLevel.mpr ⟨b,by rw [card_insert_of_notMem (effIff.mp i).2.2.1,c]⟩,p⟩
  · intro B b
    obtain ⟨u,p⟩ := mem_filter.mp b
    exact p ▸ (prevLevel3 u).2.1
  · exact fun x i => (ins3 v i).2.1
  · intro B b
    obtain ⟨u,p⟩ := mem_filter.mp b
    exact p ▸ (prevLevel3 u).2.2
  intro x i
  obtain ⟨_,b,c⟩ := ins3 v i
  rw [old3,b,c]

theorem older3 (B : Gaps) : old3 B ⊆ eff B := by
  intro x i
  obtain ⟨t,k⟩ := mem_filter.mp i
  obtain ⟨p,_,g⟩ := (effIff.mp t).2
  refine effIff.mpr ⟨k,p,notGap k,?_⟩
  exact fun a b u v s t => g _ _ u v (fun f => s (mem_of_mem_erase f)) (fun f => t (mem_of_mem_erase f))

theorem kept3 (l : m B ≤ F B) (i : x ∈ eff B) (e : x ≠ F B + m B) :
    x ∈ old3 B := by
  obtain ⟨a,b⟩ := mem_Ioc.mp (mem_filter.mp i).1
  obtain ⟨p,u,g⟩ := (effIff.mp i).2
  have w : F (up3 B) ≤ F B := Finset.sup_le (f:=id) fun _ h => boundedGaps (mem_of_mem_erase h)
  have low (r) (k : 0 < r) (n : r ∉ up3 B) : m B ≤ r := by
    by_cases z : r=F B
    · omega
    exact mLe k (fun y => n (mem_erase.mpr ⟨z,y⟩))
  refine mem_filter.mpr ⟨effIff.mpr ⟨w.trans_lt a,p,fun t => u (mem_of_mem_erase t),?_⟩,a⟩
  intro r s j k d f eq
  have := low _ j d
  have := low _ k f
  exact g _ _ j k (fun t => d (mem_erase.mpr ⟨by omega,t⟩))
    (fun t => f (mem_erase.mpr ⟨by omega,t⟩)) eq

theorem countOld3 (l : m B ≤ F B) :
    h B = (old3 B).card + if strong B then 1 else 0 := by
  have e : B ≠ ∅ := by
    have := (mSpec B).1
    intro z
    rw [z] at l this
    simp [F] at l
    omega
  by_cases s : strong B
  · have g : ¬eff B ⊆ old3 B := fun w =>
      s.resolve_left e (w.trans (filter_subset _ _))
    obtain ⟨x,i,u⟩ := not_subset.mp g
    have b : eff B = insert x (old3 B) := by
      refine Subset.antisymm ?_ (insert_subset i (older3 _))
      intro y j
      by_cases t : y=x
      · exact mem_insert.mpr (Or.inl t)
      have qx : x=F B+m B := by_contra fun v => u (kept3 l i v)
      exact mem_insert_of_mem (kept3 l j (by omega))
    rw [h,b,card_insert_of_notMem u,ite_eq_left s]
  have b : eff B = old3 B := by
    refine Subset.antisymm ?_ (older3 _)
    intro x i
    have u : eff B ⊆ eff (up3 B) := by_contra fun v => s (Or.inr v)
    exact mem_filter.mpr ⟨u i,(effIff.mp i).1⟩
  rw [h,b,ite_eq_right s,add_zero]

def ord3 (g : ℕ) := Icc 1 g

theorem ordInfo3 (g : ℕ) :
    ord3 g ∈ level g ∧ F (ord3 g) = g ∧ m (ord3 g) = g+1 ∧ eff (ord3 g) = Ioc g (g+(g+1)) := by
  have v : valid (ord3 g) := by
    simp only [valid,ord3,mem_Icc]
    refine ⟨by omega,?_⟩
    intro a b h k
    omega
  have c : (ord3 g).card = g := by simp [ord3,Nat.card_Icc]
  have f : F (ord3 g) = g := by
    have := sizeL v
    exact le_antisymm (Finset.sup_le (f:=id) fun _ i => (mem_Icc.mp i).2) (by omega)
  have p : m (ord3 g) = g+1 := by
    obtain ⟨u,k,n⟩ := mSpec (ord3 g)
    exact le_antisymm (by omega) (by_contra fun t => n (mem_Icc.mpr ⟨u,by omega⟩))
  refine ⟨memLevel.mpr ⟨v,c⟩,f,p,?_⟩
  have s : eff (ord3 g) ⊆ Ioc g (g+(g+1)) := by
    rw [eff,f,p]
    exact filter_subset _ _
  refine Subset.antisymm s ?_
  intro x i
  obtain ⟨a,b⟩ := mem_Ioc.mp i
  refine effIff.mpr ⟨by omega,by omega,notGap (by omega),?_⟩
  intro y z t w u k
  have := mLe t u
  have := mLe w k
  omega

theorem ordH3 (g : ℕ) : h (ord3 g) = g+1 := by
  rw [h,(ordInfo3 g).2.2.2,Nat.card_Ioc]
  omega

theorem ordOld3 (g : ℕ) : (old3 (ord3 (g+1))).card = g := by
  have u : up3 (ord3 (g+1)) = ord3 g := by
    rw [up3,(ordInfo3 (g+1)).2.1]
    ext x
    simp only [ord3,mem_Icc,mem_erase]
    omega
  have e : old3 (ord3 (g+1)) = Ioc (g+1) (g+(g+1)) := by
    rw [old3,u,(ordInfo3 g).2.2.2,(ordInfo3 (g+1)).2.1]
    ext x
    simp only [mem_Ioc,mem_filter]
    omega
  rw [e,Nat.card_Ioc]
  omega

theorem notOrd3 (u : B ∈ level g) (n : B ≠ ord3 g) : m B ≤ F B ∧ h B ≤ B.card := by
  obtain ⟨v,c⟩ := memLevel.mp u
  have f := sizeL v
  have p : m B ≤ F B := by
    by_contra! w
    apply n
    have b : ord3 g ⊆ B := by
      intro x i
      obtain ⟨j,l⟩ := mem_Icc.mp i
      exact by_contra fun k => by have := mLe j k;omega
    exact (eq_of_subset_of_card_le b (by simp [ord3,Nat.card_Icc,c])).symm
  have w : B ≠ ∅ := by
    intro e
    apply n
    simp [e] at c
    simp [e,←c,ord3]
  have b : Ico 1 (m B) ⊂ B := by
    constructor
    · intro x i
      obtain ⟨j,l⟩ := mem_Ico.mp i
      exact by_contra fun k => not_lt.mpr (mLe j k) l
    intro y
    exact not_lt.mpr p (mem_Ico.mp (y (topGap w))).2
  have := card_lt_card b
  rw [Nat.card_Ico] at this
  have := effBound B
  omega

noncomputable def slow3 (g : ℕ) :=
  (level (g+1)).filter fun A => strong A ∧ 2*h A ≤ A.card
noncomputable def fast3 (g : ℕ) :=
  (level (g+1)).filter fun A => strong A ∧ A.card < 2*h A ∧ h A ≤ A.card
noncomputable def newSum3 (T : Finset Gaps) (k : ℕ) :=
  ∑ A ∈ T, (h A - 1).choose k

theorem split3 (g k : ℕ) : bin3 (g+1) (k+1) = bin3 g (k+2) +
    ((g+1).choose k + g.choose k) + newSum3 (slow3 g) k + newSum3 (fast3 g) k := by
  have ord : ∑ B ∈ level (g+1), (if B = ord3 (g+1) then (g+1).choose k + g.choose k else 0) =
      (g+1).choose k + g.choose k := by simp [(ordInfo3 (g+1)).1]
  rw [←inherit3 g (k+1),←ord,newSum3,newSum3,slow3,fast3,sum_filter,sum_filter,
    ←sum_add_distrib,←sum_add_distrib,←sum_add_distrib,bin3]
  apply sum_congr rfl
  intro B b
  have c := (memLevel.mp b).2
  by_cases e : B = ord3 (g+1)
  · subst B
    have t := ordH3 (g+1)
    have x : ¬(strong (ord3 (g+1)) ∧ 2*h (ord3 (g+1)) ≤ (ord3 (g+1)).card) := by
      rintro ⟨_,z⟩
      omega
    have y : ¬(strong (ord3 (g+1)) ∧ (ord3 (g+1)).card < 2*h (ord3 (g+1)) ∧
        h (ord3 (g+1)) ≤ (ord3 (g+1)).card) := by
      rintro ⟨_,_,z⟩
      omega
    rw [ite_eq_right x,ite_eq_right y,ite_eq_left rfl,ordOld3,t,Nat.choose_succ_succ,
      Nat.choose_succ_succ g k,Nat.succ_eq_add_one]
    omega
  obtain ⟨p,w⟩ := notOrd3 b e
  have u := countOld3 p
  rw [ite_eq_right e,add_zero]
  by_cases s : strong B
  · rw [ite_eq_left s] at u
    have t : (h B).choose (k+1) = (old3 B).card.choose k + (old3 B).card.choose (k+1) := by
      rw [u,Nat.choose_succ_succ]
    have z : (h B-1).choose k = (old3 B).card.choose k := by rw [u,Nat.add_sub_cancel]
    simp only [s,true_and,w,and_true,t,z]
    split_ifs <;> omega
  rw [ite_eq_right s,add_zero] at u
  simp [s,u]

theorem fastCard3 (g i : ℕ) :
    ((fast3 g).filter (fun A => A.card-h A=i)).card =
      if 2*i ≤ g then (group14 i).card else 0 := by
  by_cases p : 2*i ≤ g
  · rw [ite_eq_left p]
    let e := g+1-i
    have f : ((fast3 g).filter (fun A => A.card-h A=i)) =
        ((level ((g+1:ℕ):ℤ).toNat).filter fun A =>
          (A.card:ℤ)=((g+1:ℕ):ℤ) ∧ strong A ∧ (h A:ℤ)=(e:ℤ)) := by
      ext A
      dsimp [e,fast3]
      simp only [mem_filter,memLevel]
      constructor
      · rintro ⟨⟨⟨v,c⟩,s,y,k⟩,w⟩
        exact ⟨⟨v,by omega⟩,by omega,s,by omega⟩
      rintro ⟨⟨v,_⟩,c,s,w⟩
      exact ⟨⟨⟨v,by omega⟩,s,by omega,by omega⟩,by omega⟩
    rw [f]
    change groupSize ((g+1:ℕ):ℤ) e = groupSize (2*(i:ℤ)+1) ((i:ℤ)+1)
    have k : e ≤ g+1 := by unfold e;omega
    have u : g+1 < 2*e := by unfold e;omega
    rw [sameSize k u]
    unfold e
    congr 1 <;> omega
  rw [ite_eq_right p,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro A a
  obtain ⟨b,c⟩ := mem_filter.mp a
  obtain ⟨h,_,e,u⟩ := mem_filter.mp b
  have := (memLevel.mp h).2
  omega

theorem fastSum3 (g k n : ℕ) (l : g ≤ n) :
    newSum3 (fast3 g) k =
      ∑ i ∈ range (n+1), (group14 i).card * (if 2*i ≤ g then (g-i).choose k else 0) := by
  have maps (A) (a : A ∈ fast3 g) : A.card-h A ∈ range (n+1) := by
    obtain ⟨b,_,c,w⟩ := mem_filter.mp a
    have := (memLevel.mp b).2
    exact mem_range.mpr (by omega)
  rw [newSum3,←sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro i _
  have e (A) (a : A ∈ (fast3 g).filter (fun A => A.card-h A=i)) :
      (h A-1).choose k = (g-i).choose k := by
    obtain ⟨b,c⟩ := mem_filter.mp a
    obtain ⟨w,_,z,t⟩ := mem_filter.mp b
    have := (memLevel.mp w).2
    rw [show h A-1 = g-i by omega]
  rw [sum_congr rfl e,sum_const,smul_eq_mul,fastCard3]
  split <;> simp

def ordinaryPart3 (j k : ℕ) := (j+1).choose k + j.choose k
noncomputable def extra3 (j k : ℕ) :=
  ordinaryPart3 j k + newSum3 (slow3 j) k + newSum3 (fast3 j) k

theorem zeroBin3 (k : ℕ) : bin3 0 (k+2) = 0 := by
  have r : ord3 0 = ∅ := by simp [ord3]
  have p : level 0 = {ord3 0} := by
    ext A
    rw [mem_singleton]
    exact ⟨fun h => (card_eq_zero.mp (memLevel.mp h).2).trans r.symm,
      fun e => e.symm ▸ (ordInfo3 0).1⟩
  simp [bin3,p,ordH3,Nat.choose_eq_zero_of_lt (show 1 < k+2 by omega)]

theorem rows3 (g k : ℕ) :
    bin3 (g+1) (k+1) = ∑ j ∈ range (g+1), extra3 j (k+(g-j)) := by
  induction g generalizing k with
  | zero =>
    rw [split3,zeroBin3,zero_add]
    simp [extra3,ordinaryPart3]
  | succ g ih =>
    rw [split3,ih (k+1),sum_range_succ _ (g+1),Nat.sub_self,add_zero]
    have e (j) (p : j ∈ range (g+1)) : k+1+(g-j) = k+(g+1-j) := by
      have := mem_range.mp p
      omega
    rw [sum_congr rfl (fun j p => congrArg (extra3 j) (e j p))]
    unfold extra3 ordinaryPart3
    omega

theorem fibSum3 (n : ℕ) : ∑ j ∈ range (n+1), j.choose (n-j) = Nat.fib (n+1) := by
  rw [Nat.fib_succ_eq_sum_choose,Finset.Nat.sum_antidiagonal_eq_sum_range_succ]

theorem ordinarySum3 (n : ℕ) :
    ∑ j ∈ range (n+1), ordinaryPart3 j (n-j) = Nat.fib (n+3) := by
  have t := fibSum3 (n+1)
  rw [sum_range_succ',Nat.sub_zero,Nat.choose_eq_zero_of_lt (Nat.succ_pos n),add_zero] at t
  simp only [Nat.add_sub_add_right] at t
  unfold ordinaryPart3
  rw [sum_add_distrib,t,fibSum3,Nat.fib_add_two (n:=n+1),add_comm]

def diag3 (n i : ℕ) :=
  ∑ j ∈ range (n+1), if 2*i ≤ j then (j-i).choose (n-j) else 0
noncomputable def slowPart3 (n : ℕ) := ∑ j ∈ range (n+1), newSum3 (slow3 j) (n-j)
noncomputable def fastPart3 (n : ℕ) := ∑ i ∈ range (n+1), (group14 i).card * diag3 n i

theorem fromTree3 (n : ℕ) :
    (level (n+2)).card = Nat.fib (n+3) + slowPart3 n + fastPart3 n := by
  have u := inherit3 (n+1) 0
  simp only [Nat.choose_zero_right,sum_const,smul_eq_mul,mul_one] at u
  rw [u,rows3 n 0]
  simp only [zero_add,extra3,sum_add_distrib,ordinarySum3]
  have t : (∑ j ∈ range (n+1), newSum3 (fast3 j) (n-j)) = _ := sum_congr rfl
    (fun j p => fastSum3 j (n-j) n (Nat.le_of_lt_succ (mem_range.mp p)))
  rw [t]
  apply congrArg (fun z => Nat.fib (n+3) + slowPart3 n + z)
  rw [sum_comm]
  simp only [fastPart3,diag3,mul_sum]

theorem diagRow3 (l : i ≤ n) :
    diag3 n i = ∑ j ∈ range (n-i+1), if i ≤ j then j.choose (n-i-j) else 0 := by
  unfold diag3
  rw [show n+1 = i+(n-i+1) by omega,sum_range_add]
  have z : (∑ j ∈ range i, if 2*i ≤ j then (j-i).choose (n-j) else 0) = 0 := by
    apply sum_eq_zero
    intro j a
    have := mem_range.mp a
    rw [ite_eq_right (show ¬2*i ≤ j by omega)]
  rw [z,zero_add]
  refine sum_congr rfl fun j _ => ?_
  simp only [show (2*i ≤ i+j) ↔ (i ≤ j) by omega,
    show i+j-i = j by omega,show n-(i+j) = n-i-j by omega]

theorem diagBound3 (l : i ≤ n) : diag3 n i ≤ Nat.fib (n-i+1) := by
  rw [diagRow3 l,←fibSum3]
  apply sum_le_sum
  intro j _
  split <;> omega

theorem diagFib3 (l : 3*i ≤ n) : diag3 n i = Nat.fib (n-i+1) := by
  rw [diagRow3 (show i ≤ n by omega),←fibSum3]
  apply sum_congr rfl
  intro j _
  split
  · rfl
  exact (Nat.choose_eq_zero_of_lt (by omega)).symm

theorem fibBound3 : ∀ n : ℕ, (Nat.fib (n+1):ℝ) ≤ phi^n := by
  refine Nat.twoStepInduction ?_ ?_ ?_
  · simp
  · simpa using (show (1:ℝ) ≤ phi from Real.one_lt_goldenRatio.le)
  intro n h₀ h₁
  rw [Nat.fib_add_two (n:=n+1),Nat.cast_add]
  have e : phi^(n+2) - phi^(n+1) = phi^n := Real.goldenRatio_pow_sub_goldenRatio_pow n
  linarith

theorem fibLimit3 :
    Tendsto (fun n : ℕ => (Nat.fib (n+1):ℝ) / phi^n) atTop (nhds (phi / Real.sqrt 5)) := by
  let c := Real.goldenConj
  have t : |c / phi| < 1 := by
    rw [abs_div,abs_of_pos pp,div_lt_iff₀ pp,one_mul,abs_lt]
    have a : -1 < c := Real.neg_one_lt_goldenConj
    have b : c < 0 := Real.goldenConj_neg
    have p : 1 < phi := Real.one_lt_goldenRatio
    constructor <;> linarith
  have u := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one t).const_mul c).const_sub phi
  have w := u.div_const (Real.sqrt 5)
  rw [mul_zero,sub_zero] at w
  apply w.congr'
  filter_upwards with n
  rw [Real.coe_fib_eq]
  change (phi - c*(c/phi)^n) / Real.sqrt 5 = (phi^(n+1)-c^(n+1)) / Real.sqrt 5 / phi^n
  rw [div_pow c phi n,pow_succ,pow_succ]
  have := pp
  field_simp

theorem rowLimit3 (f : ℕ → ℕ → ℕ) (a b : ℕ → ℝ)
    (s : Summable b)
    (l : ∀ i, Tendsto (fun n => (f n i:ℝ) / phi^n) atTop (nhds (a i)))
    (z : ∀ i, 0 ≤ b i)
    (u : ∀ n i, i ≤ n → (f n i:ℝ) / phi^n ≤ b i) :
    Tendsto (fun n => (↑(∑ i ∈ range (n+1), f n i):ℝ) / phi^n) atTop (nhds (∑' i, a i)) := by
  let r := fun n i => if i ≤ n then (f n i:ℝ)/phi^n else 0
  have p (i) : Tendsto (fun n => r n i) atTop (nhds (a i)) := by
    apply (l i).congr'
    filter_upwards [eventually_ge_atTop i] with n v
    simp [r,v]
  have w : ∀ᶠ n in (atTop : Filter ℕ), ∀ i, ‖r n i‖ ≤ b i := by
    filter_upwards with n i
    unfold r
    split
    next e =>
      rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_pos pp _).le)]
      exact u n i e
    rw [norm_zero]
    exact z i
  apply (tendsto_tsum_of_dominated_convergence (f:=r) (g:=a) s p w).congr'
  filter_upwards with n
  change ∑' i, r n i = _
  rw [tsum_eq_sum (s:=range (n+1)),Nat.cast_sum,sum_div]
  · exact sum_congr rfl fun i h => ite_eq_left (Nat.le_of_lt_succ (mem_range.mp h))
  intro i e
  exact ite_eq_right (fun k => e (mem_range.mpr (Nat.lt_succ_of_le k)))

noncomputable def cap3 (i : ℕ) := ((group14 i).card:ℝ)*phi^(-(i:ℤ))
noncomputable def lead3 (i : ℕ) := cap3 i * (phi / Real.sqrt 5)

theorem fastLimit3 :
    Tendsto (fun n : ℕ => (fastPart3 n:ℝ)/phi^n) atTop (nhds (∑' i, lead3 i)) := by
  apply rowLimit3 (fun n i => (group14 i).card * diag3 n i) lead3 cap3 aux14W
  · intro i
    have t := (fibLimit3.comp (tendsto_sub_atTop_nat i)).const_mul (cap3 i)
    apply t.congr'
    filter_upwards [eventually_ge_atTop (3*i)] with n p
    dsimp only [Function.comp_apply,cap3]
    rw [diagFib3 p,Nat.cast_mul,zpow_neg,zpow_natCast,
      show phi^n=phi^i*phi^(n-i) by rw [←pow_add,Nat.add_sub_of_le (show i ≤ n by omega)]]
    have := pp
    field_simp
  · exact fun _ => mul_nonneg (Nat.cast_nonneg _) (zpow_pos pp _).le
  intro n i l
  dsimp only [cap3]
  have u := (Nat.cast_le (α:=ℝ)).mpr (diagBound3 l)
  have v := u.trans (fibBound3 _)
  rw [Nat.cast_mul,zpow_neg,zpow_natCast,show phi^n=phi^i*phi^(n-i) by rw [←pow_add,Nat.add_sub_of_le l]]
  calc
    _ ≤ ((group14 i).card:ℝ)*phi^(n-i)/(phi^i*phi^(n-i)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg _))
        (mul_nonneg (pow_pos pp _).le (pow_pos pp _).le)
    _ = _ := by have := pp;field_simp

noncomputable def rest3 (i : ℕ) := ∑ A ∈ slow3 i, cost14 A

theorem posRest3 (i : ℕ) : 0 ≤ rest3 i :=
  sum_nonneg fun _ _ => (zpow_pos pp _).le

theorem sumRest3 : Summable rest3 := by
  apply summable_of_sum_le (c:=∑' k, major14 k) posRest3
  intro T
  have d : Set.PairwiseDisjoint (T : Set ℕ) slow3 := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro A u v
    have := (memLevel.mp (mem_filter.mp u).1).2
    have := (memLevel.mp (mem_filter.mp v).1).2
    omega
  unfold rest3
  rw [←sum_biUnion d]
  apply selectedBound14
  intro A u
  obtain ⟨i,_,b⟩ := mem_biUnion.mp u
  obtain ⟨k,w,t⟩ := mem_filter.mp b
  exact ⟨(memLevel.mp k).1,w,by omega⟩

theorem slowBound3 (l : i ≤ n) :
    (newSum3 (slow3 i) (n-i) : ℝ) / phi^n ≤ rest3 i := by
  rw [newSum3,Nat.cast_sum,sum_div]
  apply sum_le_sum
  intro A u
  obtain ⟨b,s,_⟩ := mem_filter.mp u
  obtain ⟨v,c⟩ := memLevel.mp b
  have p := (mSpec A).1
  have st := (prove_claim_1 A v).mp s
  have e : F A + m A ∈ eff A := effIff.mpr ⟨by omega,st⟩
  have he : 0 < h A := card_pos.mpr ⟨_,e⟩
  rw [div_le_iff₀ (pow_pos pp n)]
  apply (binPower _ _).trans
  rw [cost14,←zpow_natCast,←zpow_natCast,←zpow_add₀ pp.ne']
  exact zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (by omega)

theorem slowLimit3 :
    Tendsto (fun n : ℕ => (slowPart3 n : ℝ) / phi^n) atTop (nhds 0) := by
  have e (i) : Tendsto (fun n : ℕ => (newSum3 (slow3 i) (n-i) : ℝ) / phi^n) atTop (nhds 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (2*i+2)] with n t
    have z : newSum3 (slow3 i) (n-i) = 0 := by
      apply sum_eq_zero
      intro A u
      obtain ⟨b,_,v⟩ := mem_filter.mp u
      have := (memLevel.mp b).2
      exact Nat.choose_eq_zero_of_lt (by omega)
    rw [z,Nat.cast_zero,zero_div]
  simpa only [tsum_zero,slowPart3] using rowLimit3
    (fun n i => newSum3 (slow3 i) (n-i)) (fun _ => 0) rest3 sumRest3 e posRest3
    (fun _ _ l => slowBound3 l)

-- [REPAIR] Proof only, L223-228 and L619-634. Telescope inherited choices on the full tree. Count the ordinary branch separately, then use the convergent series and Binet's formula. The original limit is unchanged.
theorem prove_claim_3 : Audit.A8337.claim_3 := by
  let a := phi / Real.sqrt 5
  let b := ∑' i, lead3 i
  refine ⟨a + b/phi^2,?_⟩
  apply (tendsto_add_atTop_iff_nat 2).mp
  have u := fibLimit3.comp (tendsto_add_atTop_nat 2)
  have w := u.add (slowLimit3.div_const (phi^2)) |>.add (fastLimit3.div_const (phi^2))
  rw [zero_div,add_zero] at w
  apply w.congr'
  filter_upwards with n
  dsimp only [Function.comp_apply]
  rw [fromTree3,Nat.cast_add,Nat.cast_add,add_div,add_div,div_div,
    div_div,pow_add]

end Sub.S10419
