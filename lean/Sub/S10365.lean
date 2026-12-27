import Mathlib
import Audit.A8337

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10365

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

theorem prove_claim_23 : Audit.A8337.claim_23 := by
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
  exact (prove_claim_23 q r l U g i b).symm

-- [REPAIR] L1110-1111: use signatures of U_i = U ∩ S(r+id) for admissible U ⊆ T(r), as in L1040-1042 and L1127-1129, not of the fixed set T(r) ∩ S(r+id). This resolves a symbol mismatch in the definition of the states.
-- [REPAIR] L1108-1118 uses N(r)>0 since the final state has index N(r)-1 and only actual states are defined. The N(r)=0 empty strip from L829 has weight 1 separately, with no inverse matrix used.
theorem prove_claim_24 : Audit.A8337.claim_24 := by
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
  exact lt_of_le_of_lt (prove_claim_24 q r l e) h

-- [REPAIR] Proof only, L1127-1167 and L1672-1687. Use the transition entries from L1056-1061 and L1083-1087 directly in signature order, avoiding the printed example matrix and the estimate 2.619 < 1.618^2. Exact rational bounds give the same strict conclusion, including the empty strip.
theorem prove_claim_25 : Audit.A8337.claim_25 := by
  intro q r l h
  simpa only [ite_eq_left h] using short25 l (Or.inl h)

-- [REPAIR] Proof only, L1174-1227. Bound the matrix powers by a rational vector verified entrywise and handle N(r)=0 separately. No changes to the statement.
theorem prove_claim_26 : Audit.A8337.claim_26 := by
  intro q r l h
  simpa only [ite_eq_right (show len q r ≠ 1 by omega)] using short25 l (Or.inr h)

end Sub.S10365
