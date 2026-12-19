import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8447

open Finset Filter
open scoped Classical Topology Nat
variable {n k : ℕ}

-- Nonzero cube vertices by supports. An affine hyperplane missing zero
-- has a unique normalisation sum of a_i x_i equal to one.
abbrev Face (n : ℕ) := Finset (Fin n)
abbrev Normal (n : ℕ) := Fin n → ℝ
def points (n : ℕ) : Finset (Face n) := univ.erase ∅
def hit (a : Normal n) (s : Face n) := ∑ i ∈ s, a i = 1
noncomputable def countAt (L : List (Normal n)) (s : Face n) :=
  (L.filter fun a => decide (hit a s)).length
def cover (n k : ℕ) (L : List (Normal n)) :=
  (∀ a ∈ L, a ≠ 0) ∧ ∀ s ∈ points n, k ≤ countAt L s
def costs (n k : ℕ) : Set ℕ := {m | ∃ L, cover n k L ∧ L.length=m}
noncomputable def f (n k : ℕ) := sInf (costs n k)
def fractional (n k : ℕ) : Set ℝ :=
  {r | ∃ w : Normal n → ℝ, w 0=0 ∧ (∀ a, 0 ≤ w a) ∧ Summable w ∧
    (∀ s ∈ points n, k ≤ ∑' a, if hit a s then w a else 0) ∧ (∑' a, w a)=r}
noncomputable def H (n : ℕ) : ℝ := ∑ j ∈ range n, 1/((j:ℝ)+1)
noncomputable def weight (n t : ℕ) : ℝ := 1/((t:ℝ)*(n.choose t:ℝ))
noncomputable def family (a : Normal n) := (points n).filter (hit a)

def claim_1 : Prop := (∀ n, 2 ≤ n → f n 3=n+3) ∧
  ∀ n k, 3 ≤ n → 4 ≤ k → n+k+1 ≤ f n k ∧ f n k ≤ n+k.choose 2
def claim_2 : Prop := (∀ n k, IsLeast (fractional n k) (H n*k)) ∧
  ∀ n, Tendsto (fun k : ℕ => (f n k:ℝ)/k) atTop (𝓝 (H n))
def claim_3 : Prop := ∀ n (a : Normal n),
  (∑ s ∈ family a, weight n s.card) ≤ 1 ∧
  (∑ t ∈ Icc 1 n, (((family a).filter fun s => s.card=t).card:ℝ)*weight n t) ≤ 1

open MvPolynomial
abbrev Poly (n : ℕ) (K : Type) [Field K] := MvPolynomial (Fin n) K
def multAtLeast {K : Type} [Field K] (P : Poly n K) (x : Fin n → K) (t : ℕ) :=
  ∀ e ∈ (bind₁ (fun i => X i+C (x i)) P).support, t ≤ e.degree
noncomputable def axis {K : Type} [Field K] (S : Fin n → Finset K) (i : Fin n) :
    Poly n K := ∏ s ∈ S i, (X i-C s)
abbrev Indices (n t : ℕ) := {q : Fin t → Fin n // Monotone q}
def claim_4 : Prop := ∀ n t, 0 < n → 0 < t → ∀ (K : Type) [Field K]
    (P : Poly n K) (D S : Fin n → Finset K), P ≠ 0 → (∀ i, D i ⊆ S i) →
  (∀ x, (∀ i, x i ∈ S i) → (∃ i, x i ∉ D i) → multAtLeast P x t) →
  (∃ x, (∀ i, x i ∈ D i) ∧ ¬multAtLeast P x t) →
  ∃ (h : Indices n t → Poly n K) (u : Poly n K),
    (∀ q, h q=0 ∨ (h q).totalDegree+(∑ j, (S (q.val j)).card) ≤ P.totalDegree) ∧
    u ≠ 0 ∧ u.totalDegree+(∑ i, ((S i).card-(D i).card)) ≤ P.totalDegree ∧
    P=(∑ q, (∏ j, axis S (q.val j))*h q)+u*∏ i, axis (fun j => S j \ D j) i

def claim_5 : Prop := ∀ n, 2 ≤ n → f n 3=n+3
def claim_6 : Prop := ∀ n, 3 ≤ n → (f n 4=n+5 ∨ f n 4=n+6) ∧
  (n ≤ 5 → f n 4=n+5)
def multiple (n : ℕ) := n * (range n).lcm (fun i => (n-1).choose i)
def claim_7 : Prop := ∀ n k,
  (∃ c ∈ fractional n k, c ≤ H n*k) ∧ (multiple n ∣ k → (f n k:ℝ) ≤ H n*k)

noncomputable def orders (s : Face n) := s.toList.permutations.toFinset
noncomputable def partSum (a : Normal n) (l : List (Fin n)) (j : ℕ) :=
  ((l.take j).map a).sum
def firstHit (a : Normal n) (l : List (Fin n)) :=
  ∀ j < l.length, partSum a l j < 1
noncomputable def associated (a : Normal n) (s : Face n) :=
  (((orders s).filter (firstHit a)) ×ˢ orders (univ \ s)).image fun p => p.1 ++ p.2
def claim_8 : Prop := ∀ n (a : Normal n),
  Set.PairwiseDisjoint (family a : Set (Face n)) (associated a)
def claim_9 : Prop := ∀ n (a : Normal n) (s : Face n), s ∈ family a →
  (s.card-1)! * (n-s.card)! ≤ (associated a s).card
def claim_10 : Prop :=
  (∀ k, 1 ≤ k → f 2 k=⌈(3:ℝ)*k/2⌉₊) ∧
  (∀ k, 2 ≤ k → f 3 k=⌈(11:ℝ)*k/6⌉₊) ∧ f 3 1=3

variable {a : Normal n} {s t : Face n} {l p : List (Fin n)}

theorem inOrder : l ∈ orders s ↔ l.Nodup ∧ l.toFinset=s := by
  rw [orders,List.mem_toFinset,List.mem_permutations]
  constructor
  · intro h
    refine ⟨h.nodup_iff.mpr s.nodup_toList,?_⟩
    ext i
    simp only [List.mem_toFinset,h.mem_iff,Finset.mem_toList]
  rintro ⟨d,rfl⟩
  exact (List.perm_ext_iff_of_nodup d (nodup_toList _)).mpr fun i => by simp

theorem orderLength (h : l ∈ orders s) : l.length=s.card := by
  obtain ⟨d,rfl⟩ := inOrder.mp h
  exact (List.toFinset_card_of_nodup d).symm

theorem orderCard (s : Face n) : (orders s).card=s.card ! := by
  unfold orders
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ s.nodup_toList),
    List.length_permutations,length_toList]

theorem sumOfOrder (h : l ∈ orders s) (f : s ∈ family a) : (l.map a).sum=1 := by
  obtain ⟨d,rfl⟩ := inOrder.mp h
  have g := (mem_filter.mp f).2
  rwa [←List.sum_toFinset a d]

theorem orderInfo (h : p ∈ associated a s) (f : s ∈ family a) :
    (p.take s.card).toFinset=s ∧ partSum a p s.card=1 ∧
    ∀ j < s.card, partSum a p j < 1 := by
  obtain ⟨⟨l,r⟩,w,rfl⟩ := mem_image.mp h
  obtain ⟨h,e⟩ := mem_filter.mp (mem_product.mp w).1
  dsimp
  rw [← orderLength h]
  have d : (l++r).take l.length=l := by simp
  refine ⟨by rw [d];exact (inOrder.mp h).2,?_,?_⟩
  · unfold partSum
    rw [d,sumOfOrder h f]
  intro j g
  unfold partSum
  rw [List.take_append_of_le_length g.le]
  exact e _ g

theorem prove_claim_8 : claim_8 := by
  intro n a s u t v ne
  apply Finset.disjoint_left.mpr
  intro l a b
  obtain ⟨e,j,p⟩ := orderInfo a u
  obtain ⟨h,k,q⟩ := orderInfo b v
  rcases lt_trichotomy s.card t.card with x|x|x
  · exact (q _ x).ne j
  · rw [x,h] at e
    exact ne e.symm
  exact (p _ x).ne k

theorem partsPlus (a : Normal n) (l : List (Fin n)) (i j : ℕ) :
    partSum a l (i+j)=partSum a l i+partSum a (l.drop i) j := by
  simp only [partSum,List.take_add,List.map_append,List.sum_append]

-- Cut immediately after the first maximum of the running sums.
theorem cyclicCut (h : (l.map a).sum=1) :
    ∃ i, 0 < i ∧ i ≤ l.length ∧ firstHit a (l.rotate i) := by
  let P (i : ℕ) := i ≤ l.length ∧ ∀ j ≤ l.length, partSum a l j ≤ partSum a l i
  have ex : ∃ i, P i := by
    obtain ⟨i,m,w⟩ := exists_max_image (range (l.length+1)) (partSum a l)
      ⟨0,mem_range.mpr (by omega)⟩
    exact ⟨i,Nat.lt_succ_iff.mp (mem_range.mp m),
      fun j t => w j (mem_range.mpr (Nat.lt_succ_of_le t))⟩
  let i := Nat.find ex
  obtain ⟨b,top⟩ := (show P i from Nat.find_spec ex)
  have pos : 0 < i := by
    by_contra! no
    have e : i=0 := by omega
    have t := top _ le_rfl
    simp [partSum,e,h] at t
    linarith
  have earlier (j) (w : j < i) : partSum a l j < partSum a l i := by
    apply lt_of_not_ge
    intro r
    exact Nat.find_min ex w ⟨by omega,fun k m => (top k m).trans r⟩
  refine ⟨i,pos,b,?_⟩
  intro j hj
  rw [List.length_rotate] at hj
  rw [List.rotate_eq_drop_append_take b]
  by_cases m : j ≤ (l.drop i).length
  · have q := top (i+j) (by simp at m;omega)
    rw [partsPlus] at q
    unfold partSum
    rw [List.take_append_of_le_length m]
    unfold partSum at q
    linarith
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge m)
  have t : r < i := by simp at hj;omega
  have u := earlier r t
  have v := partsPlus a l i (l.drop i).length
  rw [List.length_drop, Nat.add_sub_of_le b] at v
  simp only [partSum,List.take_length,h,←List.length_drop] at v
  rw [partsPlus]
  simp only [partSum,List.take_left,List.drop_left,List.take_take,min_eq_left t.le]
  unfold partSum at u
  linarith

theorem familyPos (u : s ∈ family a) : 0 < s.card :=
  card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp (mem_filter.mp u).1).1)

theorem goodCard (u : s ∈ family a) :
    (s.card-1)! ≤ ((orders s).filter (firstHit a)).card := by
  let B := (orders s).filter (firstHit a)
  have b : orders s ⊆ (range s.card ×ˢ B).image (fun p => p.2.rotate p.1) := by
    intro l m
    obtain ⟨i,v,w,d⟩ := cyclicCut (sumOfOrder m u)
    have p : l.rotate i ∈ orders s := by
      simp only [orders,List.mem_toFinset,List.mem_permutations] at m ⊢
      exact (l.rotate_perm i).trans m
    refine mem_image.mpr ⟨(l.length-i,l.rotate i),mem_product.mpr
      ⟨mem_range.mpr (by rw [←orderLength m];omega),mem_filter.mpr ⟨p,d⟩⟩,?_⟩
    dsimp
    rw [List.rotate_rotate,Nat.add_sub_of_le w,List.rotate_length]
  have c := (card_le_card b).trans card_image_le
  rw [card_product,card_range,orderCard] at c
  have e := familyPos u
  apply le_of_mul_le_mul_left _ e
  have h := Nat.factorial_succ (s.card-1)
  rw [Nat.sub_add_cancel e] at h
  rw [←h]
  exact c

theorem associatedCard (a : Normal n) (s : Face n) :
    (associated a s).card=((orders s).filter (firstHit a)).card * (n-s.card)! := by
  unfold associated
  rw [card_image_of_injOn,card_product,orderCard,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin]
  rintro ⟨l,r⟩ d ⟨k,p⟩ e t
  change l++r=k++p at t
  have m : l.length=k.length :=
    (orderLength (mem_filter.mp (mem_product.mp d).1).1).trans
      (orderLength (mem_filter.mp (mem_product.mp e).1).1).symm
  have g : l=k := by
    have h := congrArg (List.take l.length) t
    rw [List.take_left,m,List.take_left] at h
    exact h
  subst k
  exact Prod.ext rfl (List.append_cancel_left t)

theorem prove_claim_9 : claim_9 := by
  intro n a s u
  rw [associatedCard]
  exact Nat.mul_le_mul_right _ (goodCard u)

theorem orderJoin (a : Normal n) (s : Face n) : associated a s ⊆ orders univ := by
  intro l m
  obtain ⟨⟨p,q⟩,u,rfl⟩ := mem_image.mp m
  obtain ⟨v,t⟩ := mem_product.mp u
  obtain ⟨d,e⟩ := inOrder.mp (mem_filter.mp v).1
  obtain ⟨g,f⟩ := inOrder.mp t
  apply inOrder.mpr
  dsimp
  constructor
  · refine List.nodup_append.mpr ⟨d,g,?_⟩
    intro x hx y hy eq
    subst y
    have h := List.mem_toFinset.mpr hx
    have k := List.mem_toFinset.mpr hy
    rw [e] at h
    rw [f] at k
    exact (mem_sdiff.mp k).2 h
  rw [List.toFinset_append,e,f]
  ext i
  simp

theorem weightFact {t : ℕ} (p : 0 < t) (h : t ≤ n) :
    weight n t=((t-1)!:ℝ)*(n-t)! / n ! := by
  have l : 0 < (t:ℝ) := by positivity
  have k := Nat.factorial_succ (t-1)
  rw [Nat.sub_add_cancel p] at k
  rw [weight,Nat.cast_choose ℝ h,k,Nat.cast_mul]
  field_simp

theorem lym (a : Normal n) : (∑ s ∈ family a, weight n s.card) ≤ 1 := by
  have k := card_le_card (biUnion_subset.mpr fun s (_ : s ∈ family a) => orderJoin a s)
  rw [card_biUnion (prove_claim_8 n a),orderCard,card_univ,Fintype.card_fin] at k
  have w := (sum_le_sum (fun s u => prove_claim_9 n a s u)).trans k
  have b : ∑ s ∈ family a, ((s.card-1)!:ℝ)*(n-s.card)! ≤ (n !:ℝ) := by exact_mod_cast w
  have p : 0 < (n !:ℝ) := by positivity
  rw [←div_self p.ne']
  refine le_trans ?_ (div_le_div_of_nonneg_right b p.le)
  rw [sum_div]
  apply sum_le_sum
  intro s v
  exact (weightFact (familyPos v) (by simpa using card_le_univ s)).le

theorem grouped (T : Finset (Face n)) (h : T ⊆ points n) :
    ∑ s ∈ T, weight n s.card =
    ∑ j ∈ Icc 1 n, ((T.filter fun s => s.card=j).card:ℝ)*weight n j := by
  have m (s : Face n) (u : s ∈ T) : s.card ∈ Icc 1 n := by
    exact mem_Icc.mpr ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp (h u)).1),
      by simpa using card_le_univ s⟩
  rw [←sum_fiberwise_of_maps_to m]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl (fun s (g : s ∈ T.filter (fun s => s.card=j)) =>
    congrArg (weight n) (mem_filter.mp g).2)]
  simp

theorem prove_claim_3 : claim_3 := by
  intro n a
  exact ⟨lym a,(grouped (family a) (filter_subset _ _)).symm.trans_le (lym a)⟩

theorem weightNN (n j) : 0 ≤ weight n j := by unfold weight;positivity

theorem weightTotal (n : ℕ) : ∑ s ∈ points n, weight n s.card = H n := by
  rw [grouped _ (Subset.refl _), show Icc 1 n=Ico 1 (n+1) by ext; simp,
    sum_Ico_eq_sum_range,Nat.add_sub_cancel,H]
  apply sum_congr rfl
  intro j m
  have lt := mem_range.mp m
  have h : ((points n).filter fun s => s.card=1+j)=powersetCard (1+j) univ := by
    ext t
    simp only [points,mem_filter,mem_erase,mem_univ,and_true,mem_powersetCard,subset_univ,true_and]
    exact and_iff_right_of_imp fun e => nonempty_iff_ne_empty.mp (card_pos.mp (by omega))
  rw [h,card_powersetCard,card_univ,Fintype.card_fin,weight]
  have g : 0 < (n.choose (1+j):ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  push_cast
  rw [add_comm (1:ℝ)]
  field_simp

theorem weightStep {m j : ℕ} (p : 0 < j) (q : j ≤ m) :
    weight (m+1) j+weight (m+1) (j+1)=weight m j := by
  rw [weightFact p (show j ≤ m+1 by omega),
    weightFact (Nat.succ_pos _) (Nat.succ_le_succ q),weightFact p q,
    Nat.succ_eq_add_one,Nat.succ_eq_add_one,show m+1-(j+1)=m-j by omega,Nat.add_sub_cancel,show m+1-j=m-j+1 by omega,
    Nat.factorial_succ,Nat.factorial_succ]
  have e := Nat.factorial_succ (j-1)
  rw [Nat.sub_add_cancel p] at e
  rw [e]
  push_cast [Nat.cast_sub q]
  field_simp
  ring

theorem exactAt (s t : Face n) (e : s ≠ ∅) (h : s ⊆ t) :
    ∑ p ∈ t.powerset, (if (p ∩ s).card=1 then weight t.card p.card else 0)=1 := by
  induction t using Finset.strongInductionOn with
  | _ T ih =>
   by_cases y : T=s
   · subst T
     rw [←sum_filter,show (s.powerset.filter fun p => (p ∩ s).card=1)=powersetCard 1 s by
       ext p;rw [mem_filter,mem_powerset,mem_powersetCard]
       by_cases k : p ⊆ s
       · rw [inter_eq_left.mpr k]
       simp [k]]
     rw [sum_congr rfl (fun p (u : p ∈ powersetCard 1 s) =>
       congrArg (weight s.card) (mem_powersetCard.mp u).2)]
     have pos : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr e)
     simp [weight,pos.ne']
   · obtain ⟨i,u,o⟩ := not_subset.mp (show ¬T ⊆ s from fun z => y (Subset.antisymm z h))
     let t := T.erase i
     have m : i ∉ t := notMem_erase _ _
     have sub : s ⊆ t := by
       intro j v
       exact mem_erase.mpr ⟨fun b => o (b ▸ v),h v⟩
     have prev := ih t (erase_ssubset u) sub
     rw [show T=insert i t from (insert_erase u).symm]
     rw [sum_powerset_insert m,←sum_add_distrib,←prev]
     apply sum_congr rfl
     intro u b
     have k := mem_powerset.mp b
     have q : insert i u ∩ s=u ∩ s := by
       ext j
       simp
       grind
     rw [q,card_insert_of_notMem m,card_insert_of_notMem (show i ∉ u from fun w => m (k w))]
     split
     · rename_i d
       exact weightStep (by have := card_le_card (show u ∩ s ⊆ u from inter_subset_left);omega) (card_le_card k)
     simp

noncomputable def indicator (p : Face n) : Normal n := fun i => if i ∈ p then 1 else 0

theorem indHit (p s : Face n) : hit (indicator p) s ↔ (p ∩ s).card=1 := by
  simp [hit,indicator,inter_comm]

theorem indPos {p : Face n} (w : p ∈ points n) : indicator p ≠ 0 := by
  obtain ⟨i,e⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp w).1
  exact fun h => by simpa [indicator,e] using congrFun h i

theorem exactWeight (u : s ∈ points n) :
    (∑ p ∈ points n, if hit (indicator p) s then weight n p.card else 0)=1 := by
  simp_rw [indHit]
  have h := exactAt s univ (mem_erase.mp u).1 (subset_univ s)
  rw [card_univ,Fintype.card_fin,show (univ : Face n).powerset=univ by ext;simp] at h
  unfold points
  refine Eq.trans (sum_subset (erase_subset ∅ _) ?_) h
  intro p z g
  have e : p=∅ := by_contra fun ne => g (mem_erase.mpr ⟨ne,z⟩)
  simp [e]

theorem weightInt {t : ℕ} (h : multiple n ∣ k) (p : 0 < t) (q : t ≤ n) :
    ∃ r : ℕ, (r:ℝ) = (k:ℝ)*weight n t := by
  obtain _|m := n
  · omega
  obtain _|j := t
  · omega
  have d : (m+1).choose (j+1)*(j+1) ∣ k := by
    rw [←Nat.add_one_mul_choose_eq]
    apply dvd_trans _ h
    apply mul_dvd_mul_left
    simpa using dvd_lcm (f:=fun i => m.choose i) (mem_range.mpr (by omega : j < m+1))
  obtain ⟨r,e⟩ := d
  refine ⟨r,?_⟩
  have x : 0 < ((m+1).choose (j+1):ℝ) := by exact_mod_cast Nat.choose_pos q
  unfold weight
  rw [e,Nat.cast_mul,Nat.cast_mul]
  field_simp

theorem fractionalLB {r : ℝ} (d : r ∈ fractional n k) : H n*k ≤ r := by
  obtain ⟨w,_,p,z,b,rfl⟩ := d
  let v (s : Face n) (a : Normal n) := if hit a s then w a else 0
  have summ (s) : Summable (v s) := by
    apply Summable.of_nonneg_of_le _ _ z <;> intro i <;> unfold v <;> split <;> simp [p]
  let g (s : Face n) (a : Normal n) := weight n s.card*v s a
  have t (s) (_ : s ∈ points n) : Summable (g s) := (summ s).mul_left _
  rw [←weightTotal n,sum_mul]
  calc
    _ ≤ ∑ s ∈ points n, ∑' a, g s a := by
      refine sum_le_sum fun s h => ?_
      unfold g
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (b s h) (weightNN _ _)
    _ = ∑' a, ∑ s ∈ points n, g s a := (Summable.tsum_finsetSum t).symm
    _ ≤ _ := by
      refine Summable.tsum_le_tsum ?_ (summable_sum t) z
      intro a
      have e : ∑ s ∈ points n, g s a = (∑ s ∈ family a, weight n s.card)*w a := by
        rw [sum_mul,family,sum_filter]
        simp only [g,v,mul_ite,mul_zero]
      rw [e]
      exact mul_le_of_le_one_left (p a) (lym a)

theorem indInj : Function.Injective (indicator (n:=n)) := by
  intro p q eq
  ext i
  have h := congrFun eq i
  by_cases hp : i ∈ p <;> by_cases hq : i ∈ q <;> simp_all [indicator]

theorem fractionalUB (n k : ℕ) : H n*k ∈ fractional n k := by
  let w (a : Normal n) := ∑ p ∈ points n, if indicator p=a then weight n p.card*k else 0
  let T := (points n).image indicator
  have hw (a) (v : a ∉ T) : w a=0 := sum_eq_zero fun p h =>
    ite_eq_right (fun e => v (mem_image.mpr ⟨p,h,e⟩))
  have atp (p : Face n) (u : p ∈ points n) : w (indicator p)=weight n p.card*k := by
    simp [w,indInj.eq_iff,u]
  refine ⟨w,hw _ ?_,?_,summable_of_ne_finset_zero hw,?_,?_⟩
  · intro v
    obtain ⟨p,h,e⟩ := mem_image.mp v
    exact indPos h e
  · intro a
    exact sum_nonneg fun p _ => by split;exact mul_nonneg (weightNN _ _) (by positivity);exact le_rfl
  · intro s h
    rw [tsum_eq_sum (s:=T) (fun a v => by rw [hw a v];simp)]
    unfold T
    rw [sum_image indInj.injOn]
    apply le_of_eq
    conv_lhs => rw [←one_mul (k:ℝ),←exactWeight h,sum_mul]
    refine sum_congr rfl fun p u => ?_
    rw [atp p u,ite_mul,zero_mul]
  · rw [tsum_eq_sum hw,←weightTotal n,sum_mul]
    unfold T
    rw [sum_image indInj.injOn]
    exact sum_congr rfl atp

theorem countAppend (L M : List (Normal n)) (s : Face n) :
    countAt (L++M) s=countAt L s+countAt M s := by simp [countAt]
theorem countRep (a : Normal n) (x) (s : Face n) :
    countAt (List.replicate x a) s=if hit a s then x else 0 := by
  by_cases u : hit a s <;> simp [countAt,u]

theorem copies {ι : Type} (T : Finset ι) (b : ι → Normal n) (w : ι → ℕ)
    (h : ∀ i ∈ T, b i ≠ 0) :
    ∃ L : List (Normal n), L.length=∑ i ∈ T, w i ∧ (∀ a ∈ L, a ≠ 0) ∧
      ∀ s, countAt L s=∑ i ∈ T, if hit (b i) s then w i else 0 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨[],by simp [countAt]⟩
  | @insert i T z ih =>
    obtain ⟨L,p,e,q⟩ := ih fun i v => h i (mem_insert_of_mem v)
    refine ⟨List.replicate (w i) (b i)++L,by simp [p,z],?_,?_⟩
    · intro a k
      rcases List.mem_append.mp k with m|m
      · rw [(List.mem_replicate.mp m).2]
        exact h i (mem_insert_self _ _)
      exact e a m
    intro s
    rw [countAppend,countRep,q,sum_insert z]

theorem multipleCost (v : multiple n ∣ k) : ∃ m ∈ costs n k, (m:ℝ)=H n*k := by
  have poss (p : Face n) (h : p ∈ points n) :
      ∃ r : ℕ, (r:ℝ) = (k:ℝ)*weight n p.card := by
    exact weightInt v (card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp h).1))
      (by simpa using card_le_univ p)
  choose! w hw using poss
  obtain ⟨L,q,e,b⟩ := copies (points n) indicator w (fun _ z => indPos z)
  refine ⟨L.length,⟨L,⟨e,?_⟩,rfl⟩,?_⟩
  · intro s h
    rw [b s]
    apply le_of_eq
    suffices (k:ℝ)=↑(∑ p ∈ points n, if hit (indicator p) s then w p else 0) by
      exact_mod_cast this
    rw [Nat.cast_sum]
    conv_lhs => rw [←mul_one (k:ℝ),←exactWeight h,mul_sum]
    exact sum_congr rfl fun p u => by simp [mul_ite,hw p u]
  rw [q,Nat.cast_sum,←weightTotal,mul_comm,mul_sum]
  exact sum_congr rfl hw

theorem prove_claim_7 : claim_7 := by
  intro n k
  refine ⟨⟨_,fractionalUB n k,le_rfl⟩,fun h => ?_⟩
  obtain ⟨m,g,u⟩ := multipleCost h
  rw [← u]
  exact_mod_cast (Nat.sInf_le g : f n k ≤ m)

theorem coordinateCost (n k : ℕ) : n*k ∈ costs n k := by
  have b (i : Fin n) (_ : i ∈ univ) : indicator {i} ≠ 0 := indPos (by simp [points])
  obtain ⟨L,z,e,c⟩ := copies univ _ (fun _ => k) b
  refine ⟨L,⟨e,?_⟩,by simpa using z⟩
  intro s h
  obtain ⟨i,d⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp h).1
  rw [c]
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  simp [indHit,d]

theorem attained (n k) : f n k ∈ costs n k :=
  Nat.sInf_mem ⟨_,coordinateCost n k⟩

theorem fewer (n : ℕ) {k l : ℕ} (h : k ≤ l) : f n k ≤ f n l := by
  obtain ⟨L,⟨e,q⟩,u⟩ := attained n l
  exact Nat.sInf_le (s:=costs n k) ⟨L,⟨e,fun s g => h.trans (q s g)⟩,u⟩

theorem massCount (L : List (Normal n)) :
    ∑ s ∈ points n, weight n s.card*(countAt L s:ℝ) ≤ L.length := by
  induction L with
  | nil => simp [countAt]
  | cons a L ih =>
    have step (s : Face n) : countAt (a::L) s=(if hit a s then 1 else 0)+countAt L s := by
      by_cases e : hit a s <;> simp [countAt,e,add_comm]
    simp only [step,Nat.cast_add,Nat.cast_ite,zero_add,Nat.cast_zero,mul_add,mul_ite,
      mul_zero,mul_one,sum_add_distrib,List.length_cons,Nat.cast_succ]
    rw [←sum_filter]
    exact (add_le_add (lym a) ih).trans_eq (add_comm _ _)

theorem integerLB (n k : ℕ) : H n*k ≤ (f n k:ℝ) := by
  obtain ⟨L,h,e⟩ := attained n k
  rw [←e,←weightTotal n,sum_mul]
  exact le_trans (sum_le_sum fun s m => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (h.2 s m)) (weightNN _ _)) (massCount L)

theorem multiplePos (hn : 0 < n) : 0 < multiple n := by
  apply Nat.mul_pos hn
  apply Nat.pos_of_ne_zero
  rw [ne_eq,Finset.lcm_eq_zero_iff]
  rintro ⟨i,h,z⟩
  exact (Nat.choose_pos (by have := mem_range.mp h;omega : i ≤ n-1)).ne' z

theorem roundedUB (n k : ℕ) : (f n k:ℝ) ≤ H n*((k:ℝ)+multiple n) := by
  rcases n.eq_zero_or_pos with v|p
  · subst n
    have e : f 0 k ≤ 0*k := Nat.sInf_le (coordinateCost 0 k)
    simp at e
    simp [e,H]
  let d := multiple n
  let l := d*(k/d+1)
  have m := Nat.mod_lt k (multiplePos p)
  have u := Nat.mod_add_div k d
  have a : k ≤ l ∧ l ≤ k+multiple n := by
    unfold l
    rw [mul_add,mul_one]
    change k%d < d at m
    change _ ∧ _ ≤ k+d
    omega
  refine le_trans (Nat.cast_le.mpr (fewer n a.1)) ?_
  apply ((prove_claim_7 n l).2 (dvd_mul_right d _)).trans
  apply mul_le_mul_of_nonneg_left (by exact_mod_cast a.2)
  exact sum_nonneg fun _ _ => by positivity

theorem prove_claim_2 : claim_2 := by
  refine ⟨fun n k => ⟨fractionalUB n k,fun _ h => fractionalLB h⟩,?_⟩
  intro n
  have z : Tendsto (fun k : ℕ => H n+(H n*multiple n)/(k:ℝ)) atTop (𝓝 (H n)) := by
    simpa using (tendsto_const_nhds (x:=H n)).add
      ((tendsto_const_nhds (x:=H n*multiple n)).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=H n)) z ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k t
    exact (le_div_iff₀ (by positivity : (0:ℝ)<k)).mpr (integerLB n k)
  filter_upwards [eventually_gt_atTop 0] with k t
  apply (div_le_iff₀ (by positivity : (0:ℝ)<k)).mpr
  rw [add_mul,div_mul_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),←mul_add]
  exact roundedUB n k

theorem combine {i j k l : ℕ} (h : i ∈ costs n k) (g : j ∈ costs n l) :
    i+j ∈ costs n (k+l) := by
  obtain ⟨L,⟨p,b⟩,rfl⟩ := h
  obtain ⟨T,⟨q,t⟩,rfl⟩ := g
  refine ⟨L++T,⟨?_,?_⟩,List.length_append⟩
  · intro a d
    exact (List.mem_append.mp d).elim (p a) (q a)
  intro s h
  rw [countAppend]
  exact Nat.add_le_add (b _ h) (t _ h)

theorem subadd (n k l : ℕ) : f n (k+l) ≤ f n k+f n l :=
  Nat.sInf_le (combine (attained n k) (attained n l))

theorem coord (n : ℕ) : ∃ L : List (Normal n), L.length=n ∧ (∀ a ∈ L, a ≠ 0) ∧
    ∀ s, countAt L s=s.card := by
  have b (i : Fin n) (_ : i ∈ univ) : indicator {i} ≠ 0 := indPos (by simp [points])
  obtain ⟨L,z,e,c⟩ := copies univ _ (fun _ => 1) b
  refine ⟨L,by simpa using z,e,fun s => ?_⟩
  rw [c]
  have h (i : Fin n) : hit (indicator {i}) s ↔ i ∈ s := by
    rw [indHit]
    by_cases k : i ∈ s <;> simp [k]
  simp [h]

noncomputable def layer (n t : ℕ) : Normal n := fun _ => 1/(t:ℝ)

theorem layerCount {j : ℕ} : (∑ i ∈ range j, (j-(i+1)))=j.choose 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ',Nat.choose_succ_succ]
    simp [Nat.succ_sub_succ_eq_sub,ih,Nat.choose_one_right]
    exact add_comm _ _

theorem upperCost (n k : ℕ) (p : 0 < n) : n+k.choose 2 ∈ costs n k := by
  obtain ⟨L,e,g,d⟩ := coord n
  have b (i : ℕ) (_ : i ∈ range k) : layer n (i+1) ≠ 0 := by
    intro t
    have q := congrFun t ⟨0,p⟩
    have h : (0:ℝ) < 1/((i:ℝ)+1) := by positivity
    exact h.ne' (by simpa [layer] using q)
  obtain ⟨T,z,u,v⟩ := copies (range k) _ (fun i => k-(i+1)) b
  refine ⟨L++T,⟨?_,?_⟩,by rw [List.length_append,e,z,layerCount]⟩
  · intro a h
    exact (List.mem_append.mp h).elim (g a) (u a)
  intro s m
  have h := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp m).1)
  rw [countAppend,d,v]
  by_cases t : s.card ≤ k
  · have f : hit (layer n (s.card-1+1)) s := by
      have pos : 0 < (s.card:ℝ) := by positivity
      simp [hit,layer,Nat.sub_add_cancel h,pos.ne']
    have q := single_le_sum (s:=range k)
      (f:=fun i => if hit (layer n (i+1)) s then k-(i+1) else 0)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : s.card-1 < k))
    rw [ite_eq_left f] at q
    omega
  omega

theorem needThree : f 3 1=3 := by
  have u : f 3 1 ≤ 3 := Nat.sInf_le (s:=costs 3 1) (coordinateCost 3 1)
  by_contra bad
  obtain ⟨L,h,e⟩ := attained 3 1
  have pair : ∃ a b : Normal 3, ∀ x ∈ L, x=a ∨ x=b := by
    match L with
    | [] => exact ⟨0,0,by simp⟩
    | [a] => exact ⟨a,a,by simp⟩
    | [a,b] => exact ⟨a,b,by simp⟩
    | a::b::c::r => simp at e;omega
  obtain ⟨a,b,g⟩ := pair
  have z (s : Face 3) (d : s ≠ ∅) :
      (1 - ∑ i ∈ s, a i)*(1 - ∑ i ∈ s, b i)=0 := by
    have l := h.2 s (mem_erase.mpr ⟨d,mem_univ _⟩)
    have t : (L.filter fun x => decide (hit x s)) ≠ [] :=
      List.ne_nil_of_length_pos l
    obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ t
    obtain ⟨mem,p⟩ := List.mem_filter.mp m
    have q : hit x s := of_decide_eq_true p
    unfold hit at q
    rcases g x mem with rfl|rfl <;> simp [q]
  have l := z {0} (by simp)
  have m := z {1} (by simp)
  have w := z {2} (by simp)
  have lm := z {0,1} (by simp)
  have lw := z {0,2} (by simp)
  have mw := z {1,2} (by simp)
  have p := z {0,1,2} (by simp)
  norm_num [Finset.sum_insert,-mul_eq_zero] at l m w lm lw mw p
  have r : (1:ℝ)=0 := by linear_combination l+m+w-lm-lw-mw+p
  exact one_ne_zero r

abbrev Zvec (n : ℕ) := Fin n → ℤ
noncomputable def toR (a : Zvec n) : Normal n := fun i => a i
def zTest (L : List (Zvec n)) (k : ℕ) : Bool :=
  L.all (fun a => decide (∃ i, a i ≠ 0)) &&
    decide (∀ s : Face n, s ≠ ∅ →
      k ≤ (L.filter fun a => decide ((∑ i ∈ s, a i)=1)).length)
theorem tab (L : List (Zvec n)) (v : zTest L k=true) : f n k ≤ L.length := by
  simp only [zTest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at v
  apply Nat.sInf_le (s:=costs n k)
  refine ⟨L.map toR,⟨?_,?_⟩,List.length_map _⟩
  · intro a m
    obtain ⟨x,p,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,h⟩ := v.1 x p
    intro u
    exact h (by exact_mod_cast (show (x i:ℝ)=0 from congrFun u i))
  intro s d
  have g : (fun a : Zvec n => decide (hit (toR a) s)) =
      (fun a : Zvec n => decide ((∑ i ∈ s, a i)=1)) := by
    funext a
    simp [hit,toR,←Int.cast_sum]
  unfold countAt
  rw [List.filter_map,List.length_map]
  simp only [Function.comp_def,g]
  exact v.2 s (mem_erase.mp d).1

theorem seven : f 3 7 ≤ 13 :=
  tab (k:=7) (n:=3) [![1,0,0],![0,1,0],![0,0,1],![1,1,0],![1,0,1],
    ![1,0,0],![0,1,0],![0,0,1],![1,1,0],![1,0,1],![0,1,1],![-1,1,1],![1,1,1]] (by decide)

theorem four : f 4 4 ≤ 9 :=
  tab (k:=4) (n:=4) [![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![1,0,0,1],
    ![0,1,0,1],![0,0,1,1],![1,1,1,0],![1,1,1,1]] (by decide)

theorem five : f 5 4 ≤ 10 :=
  tab (k:=4) (n:=5) [![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,1],
    ![1,1,1,0,0],![0,1,1,1,0],![0,0,1,1,1],![1,0,0,1,1],![1,1,0,0,1]] (by decide)

theorem coarse (hn : 0 < n) (k : ℕ) : f n k ≤ n + k.choose 2 :=
  Nat.sInf_le (upperCost n k hn)

theorem periodic (n b d m : ℕ) (pos : 0 < d) (dv : multiple n ∣ d) (e : H n*d=(m:ℝ))
    (small : ∀ j, b ≤ j → j < b+d → f n j ≤ ⌈H n*j⌉₊) :
    ∀ k, b ≤ k → f n k=⌈H n*k⌉₊ := by
  have step : f n d ≤ m := by
    exact_mod_cast (((prove_claim_7 n d).2 dv).trans_eq e)
  have hn : 0 ≤ H n := sum_nonneg fun j _ => by positivity
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    apply le_antisymm _ (Nat.ceil_le.mpr (integerLB n k))
    by_cases h : k < b+d
    · exact small k hk h
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ k)
    have p := ih l (by omega) (by omega)
    rw [add_comm d l,Nat.cast_add,mul_add,e,Nat.ceil_add_natCast (by positivity),←p]
    exact (subadd n l d).trans (Nat.add_le_add_left step _)

theorem twoH : H 2=3/2 := by norm_num [H,sum_range_succ]
theorem threeH : H 3=11/6 := by norm_num [H,sum_range_succ]

theorem tightSix : f 3 6 ≤ 11 := by
  have q := (prove_claim_7 3 6).2 (by decide)
  rw [threeH] at q
  norm_num at q
  exact_mod_cast q

theorem prove_claim_10 : claim_10 := by
  have h : f 3 2 ≤ 4 := coarse (by decide) _
  have q : f 3 3 ≤ 6 := coarse (by decide) _
  have r : f 3 4 ≤ 8 := (subadd 3 2 2).trans (Nat.add_le_add h h)
  have s : f 3 5 ≤ 10 := (subadd 3 2 3).trans (Nat.add_le_add h q)
  refine ⟨fun k p => ?_,fun k p => ?_,needThree⟩
  · rw [show (3:ℝ)*k/2=H 2*k by rw [twoH];ring]
    refine periodic 2 1 2 3 (by decide) (by decide) (by rw [twoH];norm_num) ?_ k p
    intro j g u
    interval_cases j <;> norm_num [twoH] <;> exact coarse (by decide) _
  rw [show (11:ℝ)*k/6=H 3*k by rw [threeH];ring]
  refine periodic 3 2 6 11 (by decide) (by decide) (by rw [threeH];norm_num) ?_ k p
  intro j g u
  interval_cases j <;> norm_num [threeH] <;> first | assumption | exact tightSix | exact seven

-- A moment functional on polynomials in three variables. We multiply it
-- by each affine factor by transposing multiplication on monomials.
abbrev Moment := ℕ → ℕ → ℕ → ℝ
structure Frame (n : ℕ) where
  A : Face n
  B : Face n
  C : Face n
  ab : Disjoint A B
  ac : Disjoint A C
  bc : Disjoint B C

def freeCoords (v : Frame n) := univ \ (v.A ∪ v.B ∪ v.C)
noncomputable def value (a : Normal n) (S : Face n) := ∑ i ∈ S, a i
def upX (g : Moment) : Moment := fun i j k => g (i+1) j k
def upY (g : Moment) : Moment := fun i j k => g i (j+1) k
def upZ (g : Moment) : Moment := fun i j k => g i j (k+1)

noncomputable def step (v : Frame n) (S : Face n) (a : Normal n) : Moment →ₗ[ℝ] Moment where
  toFun g := (1-value a S) • g - value a v.A • upX g -
    value a v.B • upY g - value a v.C • upZ g
  map_add' := by
    intro g h
    funext i j k
    simp only [upX,upY,upZ,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  map_smul' := by
    intro r g
    funext i j k
    simp only [upX,upY,upZ,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

noncomputable def probe (v : Frame n) (S : Face n) :
    List (Normal n) → Moment →ₗ[ℝ] ℝ
  | [] => { toFun := fun g => g 0 0 0, map_add' := by intros;rfl, map_smul' := by intros;rfl }
  | a::L => (probe v S L).comp (step v S a)

variable {v : Frame n} {L : List (Normal n)} {S T U : Face n}

theorem probeStep (v : Frame n) (S : Face n) (a : Normal n)
    (L : List (Normal n)) (g : Moment) :
    probe v S (a::L) g = (1-value a S)*probe v S L g -
       value a v.A*probe v S L (upX g) - value a v.B*probe v S L (upY g) -
         value a v.C*probe v S L (upZ g) := by
  simp [probe,step]

noncomputable def alt (U : Face n) : (Face n → ℝ) →ₗ[ℝ] ℝ where
  toFun F := ∑ s ∈ U.powerset, (-1:ℝ)^s.card*F s
  map_add' := by intro F G;simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro c F
    simp [mul_sum,mul_left_comm]

theorem altLinear (U : Face n) (a : Normal n) (F : Face n → ℝ)
    (h : ∀ i ∈ U, alt (U.erase i) (fun t => F (insert i t))=0) :
    alt U (fun t => value a t * F t)=0 := by
  change ∑ t ∈ U.powerset, (-1:ℝ)^t.card*(value a t*F t)=0
  have r (t) (u : t ∈ U.powerset) :
      value a t = ∑ i ∈ U, if i ∈ t then a i else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_powerset.mp u)]
    rfl
  rw [sum_congr rfl (fun t u => congrArg (fun x => (-1:ℝ)^t.card*(x*F t)) (r t u))]
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i w
  rw [show U=insert i (U.erase i) by simp [w],sum_powerset_insert (notMem_erase i U),
      ←sum_add_distrib]
  have z := h i w
  change (∑ t ∈ (U.erase i).powerset, (-1:ℝ)^t.card*F (insert i t))=0 at z
  conv_rhs => rw [←mul_zero (-a i),←z,mul_sum]
  refine sum_congr rfl fun t g => ?_
  have v : i ∉ t := fun e => notMem_erase i U (mem_powerset.mp g e)
  simp [v,pow_succ]
  ring

theorem altNil (g : Moment) (v : Frame n) (S U : Face n)
    (h : U.card ≤ 0 → g 0 0 0=0) :
    alt U (fun t => probe v (S ∪ t) [] g)=0 := by
  change (∑ t ∈ U.powerset, (-1:ℝ)^t.card*g 0 0 0)=0
  rw [←sum_mul]
  rcases U.eq_empty_or_nonempty with e|e
  · simp [h (by simp [e])]
  obtain ⟨i,w⟩ := e
  rw [show U=insert i (U.erase i) by simp [w],sum_powerset_insert (notMem_erase i U),
      ←sum_add_distrib]
  apply mul_eq_zero_of_left
  refine sum_eq_zero fun t g => ?_
  have z : i ∉ t := fun d => notMem_erase i U (mem_powerset.mp g d)
  simp [z,pow_succ]

theorem altDegree (v : Frame n) (L : List (Normal n)) (S U : Face n) (g : Moment)
    (d : Disjoint S U)
    (h : ∀ i j k, i+j+k+U.card ≤ L.length → g i j k=0) :
    alt U (fun t => probe v (S ∪ t) L g)=0 := by
  induction L generalizing S U g with
  | nil => exact altNil g v S U (by simpa using h 0 0 0)
  | cons a L ih =>
    rw [List.length_cons] at h
    let F := fun f t => probe v (S ∪ t) L f
    have c : alt U (F g)=0 := ih S U g d (fun i j k w => h i j k (by omega))
    have x : alt U (F (upX g))=0 := ih S U _ d (fun i j k w => h (i+1) j k (by omega))
    have y : alt U (F (upY g))=0 := ih S U _ d (fun i j k w => h i (j+1) k (by omega))
    have z : alt U (F (upZ g))=0 := ih S U _ d (fun i j k w => h i j (k+1) (by omega))
    have r : alt U (fun t => value a t*F g t)=0 := by
      apply altLinear
      intro i m
      have w : Disjoint (insert i S) (U.erase i) :=
        disjoint_insert_left.mpr ⟨notMem_erase _ _,d.mono_right (erase_subset _ _)⟩
      have t := ih _ _ g w (fun i' j k p => h _ _ _ (by rw [card_erase_of_mem m] at p;omega))
      simpa only [F,insert_union,union_insert] using t
    let R := (1-value a S) • F g - (fun t => value a t*F g t) -
      value a v.A • F (upX g) - value a v.B • F (upY g) - value a v.C • F (upZ g)
    have eq : alt U (fun t => probe v (S ∪ t) (a::L) g)=alt U R := by
      simp only [alt,LinearMap.coe_mk,AddHom.coe_mk]
      refine sum_congr rfl fun t m => ?_
      have b : value a (S ∪ t)=value a S+value a t :=
        sum_union (d.mono_right (mem_powerset.mp m))
      simp only [probeStep,b,R,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,F]
      ring
    rw [eq]
    unfold R
    simp only [map_sub,map_smul,x,y,z,c,r,smul_zero,sub_zero]

-- Hasse derivatives of a monomial at a Boolean vertex.
noncomputable def bitR (x : ℕ) : ℝ := if x=0 then 0 else 1
def atom (x i t : ℕ) : ℕ := if x=0 then (if t=i then 1 else 0) else t.choose i
noncomputable def jet (x y z i j k : ℕ) : Moment := fun l m r =>
  (atom x i l:ℝ)*atom y j m*atom z k r

theorem pascal (x i t : ℕ) : (atom x i (t+1):ℝ)=
    bitR x*atom x i t+(if i=0 then 0 else (atom x (i-1) t:ℝ)) := by
  cases i <;> by_cases u : x=0 <;> simp [bitR,atom,u,Nat.choose_succ_succ,add_comm]

theorem jetX (x y z i j k : ℕ) : upX (jet x y z i j k) =
    bitR x • jet x y z i j k + if i=0 then 0 else jet x y z (i-1) j k := by
  funext a b c
  by_cases h : i=0 <;>
    simp [upX,jet,pascal,h] <;> ring

theorem jetY (x y z i j k : ℕ) : upY (jet x y z i j k) =
    bitR y • jet x y z i j k + if j=0 then 0 else jet x y z i (j-1) k := by
  funext a b c
  by_cases h : j=0 <;>
    simp [upY,jet,pascal,h] <;> ring

theorem jetZ (x y z i j k : ℕ) : upZ (jet x y z i j k) =
    bitR z • jet x y z i j k + if k=0 then 0 else jet x y z i j (k-1) := by
  funext a b c
  by_cases h : k=0 <;>
    simp [upZ,jet,pascal,h] <;> ring

def selected (x : ℕ) (A : Face n) := if x=0 then ∅ else A
def site (v : Frame n) (S : Face n) (x y z : ℕ) :=
  S ∪ (selected x v.A ∪ selected y v.B ∪ selected z v.C)

theorem valueSite (a : Normal n) (d : S ⊆ freeCoords v) (x y z : ℕ) :
    value a (site v S x y z) = value a S+
      (bitR x*value a v.A+bitR y*value a v.B+bitR z*value a v.C) := by
  have w (x : ℕ) (T : Face n) : selected x T ⊆ T := by unfold selected;split <;> simp
  have u (x : ℕ) (T : Face n) : value a (selected x T) = bitR x*value a T := by
    unfold selected bitR value;split <;> simp
  have r {P Q : Face n} (h : Disjoint P Q) :
      value a (P ∪ Q)=value a P+value a Q := sum_union h
  have h : Disjoint S (v.A ∪ v.B ∪ v.C) :=
    disjoint_left.mpr fun i p q => (mem_sdiff.mp (d p)).2 q
  unfold site
  rw [r (h.mono_right (union_subset_union (union_subset_union (w x _) (w y _)) (w z _))),
    r (disjoint_union_left.mpr ⟨v.ac.mono (w _ _) (w _ _),v.bc.mono (w _ _) (w _ _)⟩),
    r (v.ab.mono (w _ _) (w _ _)),u,u,u]

theorem stepAt (v : Frame n) (S : Face n) (d : S ⊆ freeCoords v) (a : Normal n)
    (L : List (Normal n)) (x y z i j k : ℕ) :
    probe v S (a::L) (jet x y z i j k)=
    (1-value a (site v S x y z))*probe v S L (jet x y z i j k) -
    value a v.A*(if i=0 then 0 else probe v S L (jet x y z (i-1) j k)) -
    value a v.B*(if j=0 then 0 else probe v S L (jet x y z i (j-1) k)) -
    value a v.C*(if k=0 then 0 else probe v S L (jet x y z i j (k-1))) := by
  rw [probeStep,valueSite a d,jetX,jetY,jetZ]
  have u (p : Prop) [Decidable p] (g : Moment) :
      probe v S L (if p then 0 else g) = if p then 0 else probe v S L g := by
    split <;> simp
  simp only [map_add,map_smul,smul_eq_mul,u]
  ring

theorem jetZero (d : S ⊆ freeCoords v) (x y z i j k : ℕ)
    (h : i+j+k < countAt L (site v S x y z)) : probe v S L (jet x y z i j k)=0 := by
  induction L generalizing i j k with
  | nil => simp [countAt] at h
  | cons a L ih =>
    let R := site v S x y z
    have q : countAt (a::L) R = countAt L R + if hit a R then 1 else 0 := by
      by_cases u : hit a R <;> simp [countAt,u]
    change i+j+k < countAt (a::L) R at h
    rw [q] at h
    have lower (l m r : ℕ) (e : l+m+r < i+j+k) : probe v S L (jet x y z l m r)=0 := by
      apply ih
      change l+m+r < countAt L R
      split at h <;> omega
    have mid (u : ℕ) (l m r : ℕ) (e : u ≠ 0 → l+m+r < i+j+k) :
        (if u=0 then 0 else probe v S L (jet x y z l m r))=0 := by
      split
      · rfl
      exact lower _ _ _ (e (by assumption))
    rw [stepAt v S d,mid i _ _ _ (by intros;omega),mid j _ _ _ (by intros;omega),
      mid k _ _ _ (by intros;omega)]
    by_cases w : hit a R
    · change value a (site v S x y z)=1 at w
      simp [w]
    rw [ite_eq_right w,add_zero] at h
    simp [ih _ _ _ h]

theorem atOrigin (v : Frame n) (L : List (Normal n)) :
    probe v ∅ L (jet 0 0 0 0 0 0)=1 := by
  induction L with
  | nil => simp [probe,jet,atom]
  | cons a L ih =>
    rw [stepAt v ∅ (empty_subset _)]
    simp [site,selected,value,ih]

-- An integer certificate records the evaluation point, derivative orders
-- and coefficient. The two finite tables below cancel low-degree moments.
structure Charge where
  x : ℕ
  y : ℕ
  z : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  w : ℤ

def massZ : List Charge → ℕ → ℕ → ℕ → ℤ
  | [],_,_,_ => 0
  | q::l,i,j,k => q.w*atom q.x q.i i*atom q.y q.j j*atom q.z q.k k + massZ l i j k
noncomputable def testJet (P : List Charge) : Moment := fun i j k => massZ P i j k
theorem testCons (q : Charge) (l : List Charge) :
    testJet (q::l)=(q.w:ℝ) • jet q.x q.y q.z q.i q.j q.k+testJet l := by
  funext a b c
  simp [testJet,massZ,jet]
  ring

def valid (q : Charge) (k : ℕ) (useZ : Bool) :=
  decide (q.i+q.j+q.k < k ∧ (q.x ≠ 0 ∨ q.y ≠ 0 ∨ (q.z ≠ 0 ∧ useZ=true)))
theorem testZero (c : cover n k L) (d : S ⊆ freeCoords v)
    (a : v.A.Nonempty) (b : v.B.Nonempty) {useZ : Bool} (e : useZ=true → v.C.Nonempty)
    {P : List Charge} (w : P.all (fun q => valid q k useZ)=true) :
    probe v S L (testJet P)=0 := by
  induction P with
  | nil =>
    rw [show testJet []=0 by funext i j k;simp [testJet,massZ],map_zero]
  | cons q P ih =>
    simp only [List.all_cons,valid,Bool.and_eq_true,decide_eq_true_eq] at w
    have m : site v S q.x q.y q.z ∈ points n := by
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rcases w.1.2 with x|y|⟨z,h⟩
      · obtain ⟨i,f⟩ := a
        exact nonempty_iff_ne_empty.mp ⟨i,by simp [site,selected,x,f]⟩
      · obtain ⟨i,f⟩ := b
        exact nonempty_iff_ne_empty.mp ⟨i,by simp [site,selected,y,f]⟩
      obtain ⟨i,f⟩ := e h
      exact nonempty_iff_ne_empty.mp ⟨i,by simp [site,selected,z,f]⟩
    have t := jetZero d _ _ _ _ _ _ (w.1.1.trans_le (c.2 _ m))
    rw [testCons,map_add,map_smul,t,smul_zero,ih w.2,add_zero]

def anchor (w : ℤ) := Charge.mk 0 0 0 0 0 0 w

theorem exclude (v : Frame n) (d : ℕ) (w : ℤ) (P : List Charge) (nz : w ≠ 0)
    (a : v.A.Nonempty) (b : v.B.Nonempty) (useZ : Bool) (e : useZ=true → v.C.Nonempty)
    (validP : P.all (fun q => valid q k useZ)=true)
    (ann : ∀ i j l, i+j+l ≤ d → massZ (anchor w::P) i j l=0)
    (kp : 0 < k) (c : cover n k L) : d+(freeCoords v).card < L.length := by
  by_contra! h
  let V := freeCoords v
  let g := testJet (anchor w::P)
  have t := altDegree v L ∅ V g (by simp) (fun i j l r => by
    have m : i+j+l ≤ d := by unfold V at r;omega
    simp [g,testJet,ann i j l m])
  have ev (S : Face n) (h : S ⊆ V) :
      probe v S L g = (w:ℝ)*probe v S L (jet 0 0 0 0 0 0) := by
    rw [show g=_ from testCons (anchor w) P,map_add,map_smul,testZero c h a b e validP,
      add_zero]
    rfl
  change (∑ s ∈ V.powerset, (-1:ℝ)^s.card*probe v (∅ ∪ s) L g)=0 at t
  rw [sum_eq_single_of_mem ∅ (by simp)] at t
  · simp only [empty_union,card_empty,pow_zero,one_mul,ev ∅ (empty_subset _),atOrigin,mul_one] at t
    exact nz (by exact_mod_cast t)
  intro s m u
  have r := mem_powerset.mp m
  rw [empty_union,ev _ r]
  have l := kp.trans_le (c.2 s (mem_erase.mpr ⟨u,mem_univ _⟩))
  have j : probe v s L (jet 0 0 0 0 0 0)=0 :=
    jetZero r _ _ _ _ _ _ (by simpa [site,selected] using l)
  rw [j,mul_zero,mul_zero]

def row (P : List Charge) (i d : ℕ) : Bool :=
  (List.range (d+1)).all fun j =>
    (List.range (d-j+1)).all fun k => decide (massZ P i j k=0)

theorem verifyRows (P : List Charge) (d : ℕ)
    (check : ∀ i ≤ d, row P i (d-i)=true) : ∀ i j k, i+j+k ≤ d → massZ P i j k=0 := by
  intro i j k h
  have a := check i (by omega)
  simp only [row,List.all_eq_true,List.mem_range,decide_eq_true_eq] at a
  exact a j (by omega) k (by omega)

def bank3 : List Charge :=
  [⟨1,1,0,0,0,0,-10⟩,⟨0,1,0,0,0,0,4⟩,⟨1,0,0,0,0,0,4⟩,⟨0,1,0,0,1,0,-1⟩,⟨1,0,0,1,0,0,-1⟩,
   ⟨0,1,0,1,0,0,3⟩,⟨1,0,0,0,1,0,3⟩,⟨1,1,0,0,1,0,4⟩,⟨1,1,0,1,0,0,4⟩,⟨1,1,0,1,1,0,-2⟩,
   ⟨0,1,0,0,2,0,-1⟩,⟨1,0,0,2,0,0,-1⟩,⟨0,1,0,1,1,0,-1⟩,⟨1,0,0,1,1,0,-1⟩,⟨0,1,0,2,0,0,1⟩,
   ⟨1,0,0,0,2,0,1⟩]

theorem cancel3 : ∀ i j k, i+j+k ≤ 4 → massZ (anchor 2::bank3) i j k=0 := by
  apply verifyRows
  intro i e
  interval_cases i <;> decide +kernel

def bank4 : List Charge :=
  [⟨1,1,1,0,0,0,84⟩,⟨0,0,1,0,0,0,20⟩,⟨0,1,0,0,0,0,20⟩,⟨1,0,0,0,0,0,20⟩,⟨0,1,1,0,0,0,-52⟩,
   ⟨1,0,1,0,0,0,-52⟩,⟨1,1,0,0,0,0,-52⟩,⟨0,0,1,0,0,1,-4⟩,⟨0,1,0,0,1,0,-4⟩,⟨1,0,0,1,0,0,-4⟩,
   ⟨0,1,1,1,0,0,8⟩,⟨1,0,1,0,1,0,8⟩,⟨1,1,0,0,0,1,8⟩,⟨1,1,1,0,0,1,4⟩,⟨1,1,1,0,1,0,4⟩,
   ⟨1,1,1,1,0,0,4⟩,⟨0,0,1,0,1,0,-4⟩,⟨0,1,0,0,0,1,-4⟩,⟨0,0,1,1,0,0,-4⟩,⟨0,1,0,1,0,0,-4⟩,
   ⟨1,0,0,0,0,1,-4⟩,⟨1,0,0,0,1,0,-4⟩,⟨0,0,1,1,1,0,-12⟩,⟨0,1,0,1,0,1,-12⟩,⟨1,0,0,0,1,1,-12⟩,
   ⟨0,1,1,2,0,0,-8⟩,⟨1,0,1,0,2,0,-8⟩,⟨1,1,0,0,0,2,-8⟩,⟨1,1,1,0,0,2,8⟩,⟨1,1,1,0,2,0,8⟩,
   ⟨1,1,1,2,0,0,8⟩,⟨1,1,1,0,1,1,-12⟩,⟨1,1,1,1,0,1,-12⟩,⟨1,1,1,1,1,0,-12⟩,⟨0,0,1,0,2,0,4⟩,
   ⟨0,1,0,0,0,2,4⟩,⟨0,0,1,2,0,0,4⟩,⟨0,1,0,2,0,0,4⟩,⟨1,0,0,0,0,2,4⟩,⟨1,0,0,0,2,0,4⟩,
   ⟨0,1,1,0,0,2,-4⟩,⟨0,1,1,0,2,0,-4⟩,⟨1,0,1,0,0,2,-4⟩,⟨1,1,0,0,2,0,-4⟩,⟨1,0,1,2,0,0,-4⟩,
   ⟨1,1,0,2,0,0,-4⟩,⟨0,1,1,1,0,1,-12⟩,⟨0,1,1,1,1,0,-12⟩,⟨1,0,1,0,1,1,-12⟩,⟨1,1,0,0,1,1,-12⟩,
   ⟨1,0,1,1,1,0,-12⟩,⟨1,1,0,1,0,1,-12⟩,⟨1,1,1,1,1,1,6⟩,⟨0,0,1,0,0,3,2⟩,⟨0,1,0,0,3,0,2⟩,
   ⟨1,0,0,3,0,0,2⟩,⟨0,0,1,1,1,1,2⟩,⟨0,1,0,1,1,1,2⟩,⟨1,0,0,1,1,1,2⟩,⟨0,1,1,1,1,1,4⟩,
   ⟨1,0,1,1,1,1,4⟩,⟨1,1,0,1,1,1,4⟩,⟨0,1,1,3,0,0,-4⟩,⟨1,0,1,0,3,0,-4⟩,⟨1,1,0,0,0,3,-4⟩,
   ⟨1,1,1,0,0,3,-2⟩,⟨1,1,1,0,3,0,-2⟩,⟨1,1,1,3,0,0,-2⟩,⟨0,0,1,0,1,2,1⟩,⟨0,1,0,0,2,1,1⟩,
   ⟨0,0,1,1,0,2,1⟩,⟨0,1,0,1,2,0,1⟩,⟨1,0,0,2,0,1,1⟩,⟨1,0,0,2,1,0,1⟩,⟨0,0,1,0,2,1,-1⟩,
   ⟨0,1,0,0,1,2,-1⟩,⟨0,0,1,2,0,1,-1⟩,⟨0,1,0,2,1,0,-1⟩,⟨1,0,0,1,0,2,-1⟩,⟨1,0,0,1,2,0,-1⟩,
   ⟨0,0,1,0,3,0,2⟩,⟨0,1,0,0,0,3,2⟩,⟨0,0,1,3,0,0,2⟩,⟨0,1,0,3,0,0,2⟩,⟨1,0,0,0,0,3,2⟩,
   ⟨1,0,0,0,3,0,2⟩,⟨0,0,1,1,2,0,-2⟩,⟨0,1,0,1,0,2,-2⟩,⟨0,0,1,2,1,0,-2⟩,⟨0,1,0,2,0,1,-2⟩,
   ⟨1,0,0,0,1,2,-2⟩,⟨1,0,0,0,2,1,-2⟩,⟨0,1,1,0,1,2,2⟩,⟨0,1,1,0,2,1,2⟩,⟨1,0,1,1,0,2,2⟩,
   ⟨1,1,0,1,2,0,2⟩,⟨1,0,1,2,0,1,2⟩,⟨1,1,0,2,1,0,2⟩,⟨0,1,1,1,0,2,1⟩,⟨0,1,1,1,2,0,1⟩,
   ⟨1,0,1,0,1,2,1⟩,⟨1,1,0,0,2,1,1⟩,⟨1,0,1,2,1,0,1⟩,⟨1,1,0,2,0,1,1⟩,⟨0,1,1,2,0,1,-1⟩,
   ⟨0,1,1,2,1,0,-1⟩,⟨1,0,1,0,2,1,-1⟩,⟨1,1,0,0,1,2,-1⟩,⟨1,0,1,1,2,0,-1⟩,⟨1,1,0,1,0,2,-1⟩]

theorem cancel4 : ∀ i j k, i+j+k ≤ 7 → massZ (anchor 12::bank4) i j k=0 := by
  apply verifyRows
  intro i e
  interval_cases i <;> decide +kernel

theorem lower3 (hn : 2 ≤ n) (h : cover n 3 L) : n+3 ≤ L.length := by
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨1,by omega⟩
  have a : x ≠ y := by simp [x,y]
  let v : Frame n := ⟨{x},{y},∅,by simp [a],by simp,by simp⟩
  have b : (freeCoords v).card=n-2 := by
    unfold freeCoords
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    simp [v,a]
  have r := exclude v 4 2 bank3 (by decide) (singleton_nonempty _) (singleton_nonempty _)
    false (by simp) (by decide +kernel) cancel3 (by decide) h
  omega

theorem lower4 (hn : 3 ≤ n) (h : cover n 4 L) : n+5 ≤ L.length := by
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨1,by omega⟩
  let z : Fin n := ⟨2,by omega⟩
  have a : x ≠ y := by simp [x,y]
  have b : x ≠ z := by simp [x,z]
  have c : y ≠ z := by simp [y,z]
  let v : Frame n := ⟨{x},{y},{z},by simp [a],by simp [b],by simp [c]⟩
  have s : (freeCoords v).card=n-3 := by
    unfold freeCoords
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    simp [v,a,b,c]
  have r := exclude v 7 12 bank4 (by decide) (singleton_nonempty _) (singleton_nonempty _)
    true (fun _ => singleton_nonempty _) (by decide +kernel) cancel4 (by decide) h
  omega

theorem prove_claim_5 : claim_5 := by
  intro n p
  obtain ⟨L,u,e⟩ := attained n 3
  have b : f n 3 ≤ n+3 := coarse (by omega) 3
  exact le_antisymm b ((lower3 p u).trans_eq e)

theorem fourLB (p : 3 ≤ n) : n+5 ≤ f n 4 := by
  obtain ⟨L,u,e⟩ := attained n 4
  exact (lower4 p u).trans_eq e

theorem prove_claim_6 : claim_6 := by
  intro n h
  have t := fourLB h
  have b : f n 4 ≤ n+6 := coarse (by omega) 4
  refine ⟨by omega,fun q => le_antisymm ?_ t⟩
  interval_cases n
  · change f 3 4 ≤ 4+4
    exact (subadd 3 2 2).trans (Nat.add_le_add (coarse (n:=3) (by decide) 2) (coarse (n:=3) (by decide) 2))
  · exact four
  exact five

theorem removeOne (p : 0 < n) (k : ℕ) : f n k+1 ≤ f n (k+1) := by
  obtain ⟨_|⟨a,L⟩,⟨u,h⟩,e⟩ := attained n (k+1)
  · have t := h {⟨0,p⟩} (by simp [points])
    simp [countAt] at t
  rw [←e,List.length_cons]
  apply Nat.succ_le_succ
  refine Nat.sInf_le (s:=costs n k) ⟨L,⟨fun y m => u y (List.mem_cons_of_mem _ m),?_⟩,rfl⟩
  intro s w
  have b := h s w
  by_cases d : hit a s <;> simp [countAt,d] at b ⊢ <;> omega

theorem prove_claim_1 : claim_1 := by
  refine ⟨prove_claim_5,?_⟩
  intro n k h p
  refine ⟨?_,coarse (by omega) k⟩
  induction k,p using Nat.le_induction with
  | base => have := fourLB h;omega
  | succ k _ ih => have := removeOne (n:=n) (by omega) k;omega

end Audit.A8447
