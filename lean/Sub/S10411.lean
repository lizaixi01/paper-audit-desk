import Mathlib
import Audit.A8337

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10411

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
theorem prove_claim_15 : Audit.A8337.claim_15 := by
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

end Sub.S10411
