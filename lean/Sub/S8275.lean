import Mathlib
import Audit.A2424

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8275

open Audit.A2424

theorem triple (n : ℕ) :
    (n.choose 3:ℝ) = (n:ℝ)*(n-1)*(n-2)/6 := by
  by_cases lo : n<2
  · interval_cases n <;> norm_num [Nat.choose]
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.descFactorial_eq_factorial_mul_choose n 3)
  have one : 1≤n := by omega
  have two : 2≤n := by omega
  norm_num [Nat.descFactorial,Nat.factorial,Nat.cast_sub one,Nat.cast_sub two] at h
  linarith

theorem prove_claim_1 : Audit.A2424.claim_1 := by
  intro b d pb le
  dsimp only
  have p : 0 < (b:ℝ) := by exact_mod_cast pb
  have diff : 0 < (d:ℝ)+1-b := by
    have : (b:ℝ) ≤ d := by exact_mod_cast le
    linarith
  simp only [triple,Nat.cast_add,Nat.cast_one]
  refine ⟨by ring,?_⟩
  nlinarith [mul_pos p diff]

open Finset
open scoped Classical
variable {x y : ℝ} {k : ℕ}

-- Elementary properties of the falling-factorial polynomial.
theorem chooseLast (x : ℝ) (k : ℕ) :
    ((k:ℝ)+1)*realChoose x (k+1) = (x-k)*realChoose x k := by
  unfold realChoose
  rw [prod_range_succ,Nat.factorial_succ]
  push_cast
  have p : (k:ℝ)+1 ≠ 0 := by positivity
  field_simp

theorem chooseFirst (x : ℝ) (k : ℕ) :
    ((k:ℝ)+1)*realChoose x (k+1) = x*realChoose (x-1) k := by
  unfold realChoose
  rw [prod_range_succ',Nat.factorial_succ]
  have eq : ∀ i : ℕ, x-↑(i+1:ℕ)=(x-1)-(i:ℝ) := by intro i;push_cast;ring
  simp only [eq]
  push_cast
  rw [sub_zero]
  have p : (k:ℝ)+1 ≠ 0 := by positivity
  field_simp

theorem stepChoose (x : ℝ) (k : ℕ) :
    realChoose x (k+1)=realChoose (x-1) (k+1)+realChoose (x-1) k := by
  apply mul_left_cancel₀ (by positivity : (k:ℝ)+1≠0)
  rw [mul_add,chooseFirst x,chooseLast (x-1)]
  ring

theorem natChoose (n k : ℕ) : realChoose n k=n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [realChoose]
    | succ k =>
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp [realChoose,prod_range_succ']
  | succ n ih =>
    cases k with
    | zero => simp [realChoose]
    | succ k =>
      rw [stepChoose,Nat.cast_succ,add_sub_cancel_right,ih,ih,Nat.choose_succ_succ,Nat.cast_add,add_comm]

theorem chooseNonneg (hx : (k:ℝ)-1 ≤ x) : 0 ≤ realChoose x k := by
  apply div_nonneg _ (by positivity : 0 ≤ (k.factorial:ℝ))
  apply prod_nonneg
  intro i hi
  have le : (i:ℝ)+1 ≤ k := by exact_mod_cast (show i+1 ≤ k from mem_range.mp hi)
  linarith

theorem chooseMono (hx : (k:ℝ)-1 ≤ x) (le : x≤y) :
    realChoose x k ≤ realChoose y k := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply prod_le_prod₀
  · intro i hi
    have l : (i:ℝ)+1 ≤ k := by exact_mod_cast (show i+1 ≤ k from mem_range.mp hi)
    linarith
  · intro i _
    exact sub_le_sub_right le _

theorem scaledMono (hk : 1 ≤ k) (hx : (k:ℝ)-1 ≤ x) (le : x≤y) :
    y*realChoose x k ≤ x*realChoose y k := by
  obtain _|k := k
  · omega
  push_cast at hx
  have hp : 0 ≤ x := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)+1)
  rw [mul_left_comm _ y,chooseFirst,mul_left_comm _ x (realChoose y _),chooseFirst,
    ←mul_assoc,←mul_assoc,mul_comm y x]
  exact mul_le_mul_of_nonneg_left (chooseMono (by linarith) (by linarith))
    (mul_nonneg hp (hp.trans le))

theorem chooseTwo (x : ℝ) : realChoose x 2 = x*(x-1)/2 := by
  norm_num [realChoose,Finset.prod_range_succ,Nat.factorial]

-- Convexity as a function of the number of edges, proved entirely
-- by finite differences of the generalized binomial coefficient.
theorem chord {z : ℝ} (hk : 2 ≤ k) (hz : (k:ℝ)-1 ≤ z) (lo : z ≤ y) (hi : y ≤ x) :
    (realChoose x 2-realChoose y 2)*(realChoose x k-realChoose z k) ≤
      (realChoose x 2-realChoose z 2)*(realChoose x k-realChoose y k) := by
  induction k,hk using Nat.le_induction with
  | base => rw [mul_comm]
  | succ k hk ih =>
    push_cast at hz
    have old := ih (by linarith)
    have base : (k:ℝ)-1 ≤ z := by linarith
    have two : (2:ℝ) ≤ k := by exact_mod_cast hk
    have right := mul_le_mul_of_nonneg_left (chooseMono base lo) (show 0 ≤ x-1 by linarith)
    have cross : (x+y-1)*realChoose z k ≤ (x+z-1)*realChoose y k := by
      linarith only [right,scaledMono (by omega : 1 ≤ k) base lo]
    have extra :
        (realChoose x 2-realChoose y 2)*((x-z)*realChoose z k) ≤
        (realChoose x 2-realChoose z 2)*((x-y)*realChoose y k) := by
      rw [chooseTwo,chooseTwo,chooseTwo]
      have p : 0 ≤ (x-y)*(x-z) := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (lo.trans hi))
      linarith only [mul_le_mul_of_nonneg_left cross p]
    have split (a : ℝ) :
        ((k:ℝ)+1)*(realChoose x (k+1)-realChoose a (k+1)) =
        (x-k)*(realChoose x k-realChoose a k)+(x-a)*realChoose a k := by
      rw [mul_sub,chooseLast,chooseLast];ring
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)+1)
    rw [mul_left_comm _ (realChoose x 2-realChoose y 2),split,
      mul_left_comm ((k:ℝ)+1) (realChoose x 2-realChoose z 2),split]
    linarith only [mul_le_mul_of_nonneg_left old (show 0 ≤ x-k by linarith),extra]

theorem secant (hk : 2 ≤ k) (hx : (k:ℝ) ≤ x) (lo : x-1 ≤ y) (hi : y ≤ x) :
    (realChoose x 2-realChoose y 2)*(realChoose x k-realChoose (x-1) k) ≤
      (x-1)*(realChoose x k-realChoose y k) := by
  have h := chord hk (sub_le_sub_right hx 1) lo hi
  rwa [show realChoose x 2-realChoose (x-1) 2=x-1 by rw [chooseTwo,chooseTwo];ring] at h

theorem dropBound {d : ℕ} (hk : 2 ≤ k) (hx : (k:ℝ) ≤ x)
    (lo : x-1 ≤ y) (hi : y≤x) (de : (d:ℝ)=realChoose x 2-realChoose y 2)
    (dd : (d:ℝ) ≤ x-1) :
    realChoose y k+(d.choose (k-1):ℝ) ≤ realChoose x k := by
  obtain _|t := k
  · omega
  have s := secant hk hx lo hi
  rw [stepChoose x t,add_sub_cancel_left,←de] at s
  rw [Nat.succ_sub_one]
  have a : (2:ℝ) ≤ (t.succ:ℝ) := by exact_mod_cast hk
  have p : 0 < x-1 := by linarith
  have cost : (x-1)*(d.choose t:ℝ) ≤ (d:ℝ)*realChoose (x-1) t := by
    rcases lt_or_ge d t with short|tall
    · rw [Nat.choose_eq_zero_of_lt short,Nat.cast_zero,mul_zero]
      apply mul_nonneg (Nat.cast_nonneg _)
      apply chooseNonneg
      push_cast at hx
      linarith
    · rw [←natChoose]
      have dt : (t:ℝ) ≤ d := by exact_mod_cast tall
      exact scaledMono (by omega) (by linarith) dd
  rw [←stepChoose x t] at s
  linarith only [le_of_mul_le_mul_left (cost.trans s) p]

variable {V : Type} [DecidableEq V]
noncomputable def family (G : SimpleGraph V) (S : Finset V) (k : ℕ) :=
  (S.powersetCard k).filter fun T : Finset V => G.IsClique (T:Set V)
noncomputable def near (G : SimpleGraph V) (S : Finset V) (v : V) :=
  S.filter (G.Adj v)

theorem belongs {G : SimpleGraph V} {S T : Finset V} :
    T∈family G S k ↔ T ⊆ S ∧ T.card=k ∧ G.IsClique (T:Set V) := by
  simp only [family,mem_filter,mem_powersetCard,and_assoc]

theorem singletons (G : SimpleGraph V) (S : Finset V) :
    (family G S 1).card=S.card := by
  have eq : family G S 1=S.powersetCard 1 := by
    unfold family
    apply filter_eq_self.mpr
    intro T h
    obtain ⟨v,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp h).2
    rw [coe_singleton];exact SimpleGraph.isClique_singleton _
  rw [eq,card_powersetCard,Nat.choose_one_right]

theorem familyMax (G : SimpleGraph V) (S : Finset V) (k : ℕ) :
    (family G S k).card ≤ S.card.choose k :=
  (card_filter_le _ _).trans_eq (card_powersetCard k S)

-- Delete a marked vertex to identify its cliques with cliques among
-- its neighbors. This yields both the incidence count and the exact
-- change under deletion.
theorem through (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v∈S) (k : ℕ) :
    ((family G S (k+1)).filter (v∈·)).card=(family G (near G S v) k).card := by
  have miss (T : Finset V) (h : T∈family G (near G S v) k) : v∉T := by
    intro mem
    exact G.loopless.irrefl _ (mem_filter.mp ((belongs.mp h).1 mem)).2
  refine card_bij' (fun T _ => T.erase v) (fun T _ => insert v T) ?_ ?_ ?_ ?_
  · intro T h
    obtain ⟨a,mem⟩ := mem_filter.mp h
    obtain ⟨sub,len,clique⟩ := belongs.mp a
    refine belongs.mpr ⟨?_,by rw [card_erase_of_mem mem,len];omega,
      SimpleGraph.IsClique.subset (coe_subset.mpr (erase_subset _ _)) clique⟩
    intro z hz
    obtain ⟨ne,inT⟩ := mem_erase.mp hz
    exact mem_filter.mpr ⟨sub inT,clique mem inT ne.symm⟩
  · intro T h
    obtain ⟨sub,len,clique⟩ := belongs.mp h
    refine mem_filter.mpr ⟨belongs.mpr ⟨insert_subset hv (sub.trans (filter_subset _ _)),
      by rw [card_insert_of_notMem (miss T h),len],?_⟩,mem_insert_self _ _⟩
    rw [coe_insert]
    exact clique.insert (fun z hz _ => (mem_filter.mp (sub hz)).2)
  · exact fun _ h => insert_erase (mem_filter.mp h).2
  · exact fun T h => erase_insert (miss T h)

theorem removeVertex (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v∈S) (k : ℕ) :
    (family G S (k+1)).card =
    (family G (S.erase v) (k+1)).card+(family G (near G S v) k).card := by
  have sub : ((family G S (k+1)).filter (fun T => v∉T))=family G (S.erase v) (k+1) := by
    ext T
    rw [mem_filter,belongs,belongs,subset_erase]
    tauto
  have eq := card_filter_add_card_filter_not (s:=family G S (k+1)) (v∈·)
  rw [sub,through G hv] at eq
  exact eq.symm.trans (add_comm _ _)

theorem incidence (G : SimpleGraph V) (S : Finset V) (k : ℕ) :
    ∑ v∈S, (family G (near G S v) k).card = (k+1)*(family G S (k+1)).card := by
  calc
    _ = ∑ v∈S, ∑ T∈family G S (k+1), if v∈T then 1 else 0 := by
      exact sum_congr rfl fun v hv => by rw [←through G hv,sum_boole,Nat.cast_id]
    _ = ∑ T∈family G S (k+1), (k+1) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro T h
      obtain ⟨sub,len,_⟩ := belongs.mp h
      rw [sum_boole,Nat.cast_id,show S.filter (·∈T)=T by ext;exact mem_filter.trans ⟨And.right,fun m => ⟨sub m,m⟩⟩,len]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm,Nat.cast_id]

theorem degreeSum (G : SimpleGraph V) (S : Finset V) :
    ∑ v∈S, (near G S v).card = 2*(family G S 2).card := by
  simpa only [singletons] using incidence G S 1

theorem sparseCase (G : SimpleGraph V) (S : Finset V) (hk : 3 ≤ k)
    (hx : (k:ℝ)-1 ≤ x) (lt : x < k) (edges : ((family G S 2).card:ℝ)=realChoose x 2) :
    family G S k = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro T ht
  obtain ⟨sub,len,complete⟩ := belongs.mp ht
  have all : T.powersetCard 2 ⊆ family G S 2 := by
    intro U hu
    obtain ⟨inc,c⟩ := mem_powersetCard.mp hu
    exact belongs.mpr ⟨inc.trans sub,c,SimpleGraph.IsClique.subset (coe_subset.mpr inc) complete⟩
  have le := card_le_card all
  rw [card_powersetCard,len] at le
  have cast : (k.choose 2:ℝ) ≤ ((family G S 2).card:ℝ) := by exact_mod_cast le
  rw [←natChoose,edges,chooseTwo,chooseTwo] at cast
  have p : (3:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [mul_pos (sub_pos.mpr lt) (show 0 < (k:ℝ)+x-1 by linarith)]

theorem findSmall (G : SimpleGraph V) (S : Finset V) (hx : 1 < x)
    (big : x < S.card) (edges : ((family G S 2).card:ℝ)=realChoose x 2) :
    ∃ v∈S, ((near G S v).card:ℝ) ≤ x-1 := by
  by_contra! all
  have ne : S.Nonempty := card_pos.mp (by exact_mod_cast (show (0:ℝ) < S.card by linarith))
  have sum := sum_lt_sum_of_nonempty ne all
  rw [sum_const,nsmul_eq_mul,←Nat.cast_sum,degreeSum,Nat.cast_mul,Nat.cast_ofNat,edges,
    chooseTwo] at sum
  nlinarith [mul_pos (sub_pos.mpr big) (sub_pos.mpr hx)]

theorem familyBound (G : SimpleGraph V) (S : Finset V) (hk : 3 ≤ k)
    (hx : (k:ℝ)-1 ≤ x) (edges : ((family G S 2).card:ℝ)=realChoose x 2) :
    ((family G S k).card:ℝ) ≤ realChoose x k := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases lt : x < k
    · rw [sparseCase G S hk hx lt edges,card_empty,Nat.cast_zero]
      exact chooseNonneg hx
    have limit : (k:ℝ) ≤ x := le_of_not_gt lt
    rcases le_or_gt (S.card:ℝ) x with small|large
    · have h : ((family G S k).card:ℝ) ≤ S.card.choose k := by exact_mod_cast familyMax G S k
      apply h.trans
      rcases lt_or_ge S.card k with short|long
      · rw [Nat.choose_eq_zero_of_lt short,Nat.cast_zero]
        exact chooseNonneg hx
      · rw [←natChoose]
        have : (k:ℝ) ≤ S.card := by exact_mod_cast long
        exact chooseMono (by linarith) small
    have k3 : (3:ℝ) ≤ k := by exact_mod_cast hk
    obtain ⟨v,hv,low⟩ := findSmall G S (by linarith) large edges
    let d := (near G S v).card
    let E := ((family G (S.erase v) 2).card:ℝ)
    have drop : realChoose x 2=E+d := by
      rw [←edges,removeVertex G hv 1,singletons,Nat.cast_add]
    have cont : Continuous (fun z : ℝ => realChoose z 2) := by
      simp only [chooseTwo]
      fun_prop
    have mem : E ∈ Set.Icc (realChoose (x-1) 2) (realChoose x 2) := by
      have diff : realChoose x 2-realChoose (x-1) 2=x-1 := by rw [chooseTwo,chooseTwo];ring
      change (d:ℝ) ≤ x-1 at low
      exact ⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) d]⟩
    obtain ⟨y,⟨lo,hi⟩,hy⟩ := intermediate_value_Icc
      (show x-1≤x by linarith) cont.continuousOn mem
    have old := ih _ (erase_ssubset hv) (x:=y) (by linarith) hy.symm
    have eq : (d:ℝ)=realChoose x 2-realChoose y 2 := by linarith
    have step := dropBound (show 2 ≤ k by omega) limit lo hi eq low
    have add : (family G S k).card ≤ (family G (S.erase v) k).card + d.choose (k-1) := by
      have dec := removeVertex G hv (k-1)
      rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at dec
      rw [dec]
      exact Nat.add_le_add_left (familyMax _ _ _) _
    apply le_trans _ step
    exact (show ((family G S k).card:ℝ) ≤ ((family G (S.erase v) k).card:ℝ)+d.choose (k-1)
      by exact_mod_cast add).trans (add_le_add old le_rfl)

theorem countAll [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    countCliques G k=(family G univ k).card := by
  have eq : G.cliqueFinset k=family G univ k := by
    ext T
    rw [SimpleGraph.mem_cliqueFinset_iff,SimpleGraph.isNClique_iff,belongs]
    exact ⟨fun h => ⟨subset_univ _,h.2,h.1⟩,fun h => ⟨h.2.2,h.2.1⟩⟩
  unfold countCliques
  rw [show (fun a b : V => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq V)
    from Subsingleton.elim _ _,eq]

theorem countPairs [Fintype V] (G : SimpleGraph V) :
    countEdges G=(family G univ 2).card := by
  have card (v) : (near G univ v).card=G.degree v := by
    have eq : near G univ v=G.neighborFinset v := by
      ext w
      simp [near,G.mem_neighborFinset]
    exact (congrArg Finset.card eq).trans (G.card_neighborFinset_eq_degree v)
  have h := degreeSum G univ
  simp only [card,G.sum_degrees_eq_twice_card_edges] at h
  unfold countEdges
  omega

theorem prove_claim_6 : Audit.A2424.claim_6 := by
  intro k x hk hx n G edges
  rw [countAll]
  rw [countPairs] at edges
  exact familyBound G univ hk (by linarith) edges

-- A mixed triple has a vertex with precisely one neighbor among
-- the other two. Count such marked vertices by both projections.
def focus (G : SimpleGraph V) (v : V) (T : Finset V) :=
  v∈T ∧ (near G T v).card=1

theorem nearSubset (G : SimpleGraph V) (S : Finset V) (v : V) :
    near G S v ⊆ S.erase v := by
  intro x hx
  obtain ⟨mem,adj⟩ := mem_filter.mp hx
  exact mem_erase.mpr ⟨adj.ne.symm,mem⟩

theorem completeNeighbors {G : SimpleGraph V} {T : Finset V}
    (cl : G.IsClique (T:Set V)) {v : V} (hv : v∈T) :
    near G T v=T.erase v := by
  apply Subset.antisymm (nearSubset _ _ _)
  intro x hx
  obtain ⟨ne,mem⟩ := mem_erase.mp hx
  exact mem_filter.mpr ⟨mem,cl hv mem ne.symm⟩

theorem centerLower (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v∈S) :
    (near G S v).card*(S.card-1-(near G S v).card) ≤
      ((S.powersetCard 3).filter (focus G v)).card := by
  let A := near G S v
  let B := S.erase v \ A
  have size : B.card = S.card-1-A.card := by
    rw [show B=S.erase v \ A from rfl,card_sdiff_of_subset (nearSubset G S v),card_erase_of_mem hv]
  have row (a : V) (ha : a∈A) (b : V) (hb : b∈B) :
      near G {v,a,b} v={a} := by
    have ab := (mem_filter.mp ha).2
    obtain ⟨ins,no⟩ := mem_sdiff.mp hb
    have miss : ¬G.Adj v b := fun e => no (mem_filter.mpr ⟨(mem_erase.mp ins).2,e⟩)
    ext x
    simp only [near,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨rfl|rfl|rfl,h⟩
      · exact (h.ne rfl).elim
      · rfl
      · exact (miss h).elim
    · rintro rfl
      exact ⟨Or.inr (Or.inl rfl),ab⟩
  change A.card*(S.card-1-A.card) ≤ _
  rw [←size,←card_product]
  apply card_le_card_of_injOn (fun z => ({v,z.1,z.2}:Finset V))
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨av,as⟩ := mem_erase.mp (nearSubset G S v ha)
    obtain ⟨ins,no⟩ := mem_sdiff.mp hb
    obtain ⟨bv,bs⟩ := mem_erase.mp ins
    have ne : a≠b := fun e => no (e ▸ ha)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,mem_insert_self _ _,?_⟩
    · exact insert_subset hv (insert_subset as (singleton_subset_iff.mpr bs))
    · change ({v,a,b}:Finset V).card=3
      simp [card_insert_of_notMem,av.symm,bv.symm,ne]
    · exact (congrArg Finset.card (row a ha b hb)).trans (card_singleton _)
  · rintro ⟨a,b⟩ h ⟨c,d⟩ h' eq
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨hc,hd⟩ := mem_product.mp h'
    change ({v,a,b}:Finset V)={v,c,d} at eq
    have single : ({a}:Finset V)={c} := by rw [←row a ha b hb,eq,row c hc d hd]
    have same := singleton_inj.mp single
    subst c
    have mem : b∈({v,a,d}:Finset V) := by rw [←eq];simp
    have ne := (mem_erase.mp (mem_sdiff.mp hb).1).1
    have ne' : b≠a := fun e => (mem_sdiff.mp hb).2 (e.symm ▸ ha)
    simp [ne,ne'] at mem
    rw [mem]

theorem centerUpper (G : SimpleGraph V) (S : Finset V) (T : Finset V) (len : T.card=3) :
    (S.filter (fun v => focus G v T)).card + (if G.IsClique (T:Set V) then 2 else 0) ≤ 2 := by
  split
  · rename_i complete
    have eq : S.filter (fun v => focus G v T)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v h
      obtain ⟨mem,degree⟩ := (mem_filter.mp h).2
      rw [completeNeighbors complete mem,card_erase_of_mem mem,len] at degree
      omega
    rw [eq,card_empty]
  · by_contra! big
    have sub : S.filter (fun v => focus G v T) ⊆ T := fun v h => (mem_filter.mp h).2.1
    have eq := eq_of_subset_of_card_le sub (by omega)
    have all : ∀ v∈T, (near G T v).card=1 :=
      fun v hv => (mem_filter.mp (show v∈S.filter (fun w => focus G w T) by rw [eq];exact hv)).2.2
    have count := degreeSum G T
    rw [sum_congr rfl all,sum_const,len] at count
    norm_num at count
    omega

theorem mixedBound (G : SimpleGraph V) (S : Finset V) :
    (∑ v∈S, (near G S v).card*(S.card-1-(near G S v).card)) +
      2*(family G S 3).card ≤ 2*S.card.choose 3 := by
  let F := S.powersetCard 3
  have incidenceSum :
      (∑ v∈S, ((S.powersetCard 3).filter (focus G v)).card) =
      ∑ T∈F, (S.filter (fun v => focus G v T)).card := by
    rw [show (∑ v∈S, ((S.powersetCard 3).filter (focus G v)).card) =
        ∑ v∈S, ∑ T∈F, if focus G v T then 1 else 0 from
        sum_congr rfl fun _ _ => by rw [sum_boole,Nat.cast_id],sum_comm]
    exact sum_congr rfl fun _ _ => by rw [sum_boole,Nat.cast_id]
  have upper := sum_le_sum (s:=F) fun T h => centerUpper G S T (mem_powersetCard.mp h).2
  rw [sum_add_distrib,←incidenceSum,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_id,Nat.cast_id,mul_comm _ 2,mul_comm _ 2] at upper
  unfold F at upper
  rw [card_powersetCard] at upper
  exact le_trans (Nat.add_le_add_right (sum_le_sum (fun _ hv => centerLower G hv)) _) upper

theorem strictTriangles (G : SimpleGraph V) (S : Finset V) {b d : ℕ}
    (size : S.card=d+1+(b+1)) (le : b+1 ≤ d)
    (degrees : ∀ v∈S, b+1 ≤ (near G S v).card ∧ (near G S v).card ≤ d) :
    (∑ v∈S, (family G (near G S v) 2).card) <
      (d+1)*d.choose 2+(b+1)*b.choose 2 := by
  have row (v) (hv : v∈S) : (b+1)*d ≤
      (near G S v).card*(S.card-1-(near G S v).card) := by
    obtain ⟨low,high⟩ := degrees v hv
    have eq : S.card-1-(near G S v).card+(near G S v).card=d+(b+1) := by omega
    have e := congrArg (fun a => a*(near G S v).card) eq
    zify at low high e ⊢
    nlinarith only [e,mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high)]
  have bound := le_trans (Nat.add_le_add_right (sum_le_sum row) _) (mixedBound G S)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,size] at bound
  have strict := (prove_claim_1 (b+1) d (by omega) le).2
  have cast := (Nat.cast_le (α:=ℝ)).mpr bound
  push_cast at cast strict
  have lt : (family G S 3).card < (d+1).choose 3+(b+1).choose 3 := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    push_cast
    linarith only [cast,strict]
  rw [incidence,Nat.add_one_mul_choose_eq,Nat.add_one_mul_choose_eq]
  norm_num
  linarith only [lt]

theorem localDeficit (G : SimpleGraph V) (S : Finset V) {b d : ℕ}
    (hk : 2 ≤ k) (cap : S.card ≤ d) (many : b.choose k < (family G S k).card) :
    ((d.choose 2:ℝ)-(family G S 2).card)*((d.choose k:ℝ)-b.choose k) ≤
    ((d.choose 2:ℝ)-b.choose 2)*((d.choose k:ℝ)-(family G S k).card) := by
  rcases hk.eq_or_lt with rfl|k3
  · exact le_of_eq (mul_comm _ _)
  have high (t : ℕ) := (familyMax G S t).trans (Nat.choose_le_choose _ cap)
  have dk : k ≤ d := by
    by_contra! lt
    have := many.trans_le (high k)
    rw [Nat.choose_eq_zero_of_lt lt] at this
    omega
  have low : k.choose 2 ≤ (family G S 2).card := by
    obtain ⟨T,h⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) many)
    obtain ⟨sub,len,complete⟩ := belongs.mp h
    have inc : T.powersetCard 2 ⊆ family G S 2 := by
      intro U hu
      obtain ⟨a,s⟩ := mem_powersetCard.mp hu
      exact belongs.mpr ⟨a.trans sub,s,SimpleGraph.IsClique.subset (coe_subset.mpr a) complete⟩
    simpa only [card_powersetCard,len] using card_le_card inc
  have cont : Continuous (fun z : ℝ => realChoose z 2) := by
    simp only [chooseTwo]
    fun_prop
  have rangeE : ((family G S 2).card:ℝ) ∈ Set.Icc (realChoose k 2) (realChoose d 2) := by
    rw [natChoose,natChoose]
    exact ⟨by exact_mod_cast low,by exact_mod_cast high 2⟩
  obtain ⟨y,⟨ky,yd⟩,repr⟩ := intermediate_value_Icc
    (show (k:ℝ) ≤ d by exact_mod_cast dk) cont.continuousOn rangeE
  have fit := familyBound G S (show 3 ≤ k by omega) (x:=y) (by linarith) repr.symm
  have large : realChoose b k < realChoose y k := by
    rw [natChoose]
    exact lt_of_lt_of_le (by exact_mod_cast many) fit
  have by' : (b:ℝ) ≤ y := by
    by_contra! gt
    exact large.not_ge (chooseMono (by linarith) gt.le)
  let a := max b (k-1)
  have ka : (k:ℝ)-1 ≤ a := by
    have z : ((k-1:ℕ):ℝ) ≤ a := by exact_mod_cast (le_max_right b (k-1))
    simpa [Nat.cast_sub (show 1 ≤ k by omega)] using z
  have ay : (a:ℝ) ≤ y := by
    unfold a
    rw [Nat.cast_max,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
    exact max_le by' (by linarith)
  have eq : a.choose k=b.choose k := by
    by_cases z : k-1 ≤ b
    · exact congrArg (fun n : ℕ => n.choose k) (max_eq_left z)
    · rw [Nat.choose_eq_zero_of_lt (show a < k by unfold a;omega),
        Nat.choose_eq_zero_of_lt (show b < k by omega)]
  change realChoose y 2=((family G S 2).card:ℝ) at repr
  have c := chord hk ka ay yd
  rw [natChoose,natChoose,natChoose,natChoose,eq,repr] at c
  have l : (b.choose 2:ℝ) ≤ a.choose 2 := by exact_mod_cast Nat.choose_le_choose 2 (le_max_left _ _)
  have h : realChoose y k ≤ (d.choose k:ℝ) := by
    rw [←natChoose]
    exact chooseMono (by linarith) yd
  have r : (a.choose 2:ℝ) ≤ d.choose 2 := by
    exact_mod_cast Nat.choose_le_choose 2 (show a≤d by exact_mod_cast ay.trans yd)
  exact c.trans (mul_le_mul (sub_le_sub_left l _) (sub_le_sub_left fit _)
    (sub_nonneg.mpr h) (sub_nonneg.mpr (l.trans r)))

-- If deletion of every vertex loses too many cliques, then every
-- degree is at least b+1. Sum the secant inequalities and use the
-- strict triangle deficit. This works for all clique sizes at once.
theorem highCase (G : SimpleGraph V) (S : Finset V) {b d : ℕ} (hk : 2 ≤ k)
    (size : S.card=d+1+(b+1)) (degree : ∀ v∈S, (near G S v).card ≤ d)
    (all : ∀ v∈S, b.choose k < (family G (near G S v) k).card) :
    (family G S (k+1)).card < (d+1).choose (k+1)+(b+1).choose (k+1) := by
  have low (v) (hv : v∈S) : b+1 ≤ (near G S v).card := by
    by_contra! bad
    exact (all v hv).not_ge ((familyMax G _ k).trans (Nat.choose_le_choose k (by omega)))
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<S.card by omega)
  have le := (low v hv).trans (degree v hv)
  have strict := strictTriangles G S size le (fun i hi => ⟨low i hi,degree i hi⟩)
  have deficit := sum_le_sum (s:=S)
    (fun i hi => localDeficit G (near G S i) hk (degree i hi) (all i hi))
  rw [←sum_mul,←mul_sum,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,size,←Nat.cast_sum,←Nat.cast_sum] at deficit
  by_contra! bad
  have excess : (d+1)*d.choose k+(b+1)*b.choose k ≤
      ∑ i∈S, (family G (near G S i) k).card := by
    rw [incidence,Nat.add_one_mul_choose_eq,Nat.add_one_mul_choose_eq,←add_mul,mul_comm _ (k+1)]
    exact Nat.mul_le_mul_left _ bad
  have pos : (b.choose k:ℝ) < d.choose k := by
    exact_mod_cast (all v hv).trans_le ((familyMax G _ k).trans (Nat.choose_le_choose k (degree v hv)))
  have nn : (b.choose 2:ℝ) ≤ d.choose 2 :=
    Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))
  have lt := (Nat.cast_lt (α:=ℝ)).mpr strict
  have often := (Nat.cast_le (α:=ℝ)).mpr excess
  push_cast only [Nat.cast_add,Nat.cast_one,Nat.cast_mul] at deficit lt often
  linarith only [deficit,mul_pos (sub_pos.mpr lt) (sub_pos.mpr pos),
    mul_nonneg (sub_nonneg.mpr often) (sub_nonneg.mpr nn)]

theorem completeOfMax {G : SimpleGraph V} {S : Finset V} (hk : 2 ≤ k) (small : k ≤ S.card)
    (eq : (family G S k).card=S.card.choose k) : G.IsClique (S:Set V) := by
  have all : family G S k=S.powersetCard k :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_powersetCard,eq])
  intro a ha b hb ne
  have sub : ({a,b}:Finset V) ⊆ S := insert_subset ha (singleton_subset_iff.mpr hb)
  obtain ⟨T,pair,inc,len⟩ := exists_subsuperset_card_eq sub
    (show ({a,b}:Finset V).card ≤ k by simp [ne];omega) small
  have mem : T∈family G S k := by rw [all];exact mem_powersetCard.mpr ⟨inc,len⟩
  exact (belongs.mp mem).2.2 (pair (by simp)) (pair (by simp)) ne

theorem extremal (G : SimpleGraph V) (S : Finset V) {b d : ℕ} (hk : 2 ≤ k)
    (size : S.card=d+1+b) (degree : ∀ v∈S, (near G S v).card ≤ d) :
    (family G S (k+1)).card ≤ (d+1).choose (k+1)+b.choose (k+1) ∧
    (k+1 ≤ d+1 → (family G S (k+1)).card=(d+1).choose (k+1)+b.choose (k+1) →
      ∃ T ⊆ S, T.card=d+1 ∧ G.IsClique (T:Set V)) := by
  induction b generalizing S with
  | zero =>
    rw [Nat.choose_zero_succ,add_zero]
    rw [add_zero] at size
    refine ⟨(familyMax _ _ _).trans_eq (by rw [size]),?_⟩
    intro le eq
    exact ⟨S,Subset.rfl,size,completeOfMax (k:=k+1) (by omega) (by omega) (by rw [size,eq])⟩
  | succ b ih =>
    by_cases low : ∃ v∈S, (family G (near G S v) k).card ≤ b.choose k
    · obtain ⟨v,hv,few⟩ := low
      have size' : (S.erase v).card=d+1+b := by rw [card_erase_of_mem hv];omega
      have cap (u) (hu : u∈S.erase v) : (near G (S.erase v) u).card ≤ d := by
        apply le_trans _ (degree u (mem_erase.mp hu).2)
        exact card_le_card (filter_subset_filter _ (erase_subset _ _))
      obtain ⟨smaller,shape⟩ := ih _ size' cap
      rw [removeVertex G hv,Nat.choose_succ_succ' b k]
      refine ⟨by omega,?_⟩
      intro le eq
      obtain ⟨T,sub,len,cl⟩ := shape le (by omega)
      exact ⟨T,sub.trans (erase_subset _ _),len,cl⟩
    · push Not at low
      have strict := highCase G S hk size degree low
      exact ⟨strict.le,fun _ eq => (strict.ne eq).elim⟩

variable [Fintype V] {G : SimpleGraph V} {T : Finset V} {a b d : ℕ}

def isolated (G : SimpleGraph V) (T : Finset V) :=
  ∀ v∈T, ∀ w, G.Adj v w → w∈T

theorem fullBlock (complete : G.IsClique (T:Set V)) (size : T.card=d+1)
    (cap : ∀ v, (near G univ v).card ≤ d) : isolated G T := by
  intro v hv w adj
  have sub : near G T v ⊆ near G univ v := filter_subset_filter _ (subset_univ _)
  have eq := eq_of_subset_of_card_le sub (by
    rw [completeNeighbors complete hv,card_erase_of_mem hv,size,Nat.add_sub_cancel]
    exact cap v)
  have mem : w∈near G univ v := mem_filter.mpr ⟨mem_univ _,adj⟩
  rw [←eq] at mem
  exact (mem_filter.mp mem).1

omit [Fintype V] in
theorem fullCount (complete : G.IsClique (T:Set V)) (k : ℕ) :
    (family G T k).card=T.card.choose k := by
  have eq : family G T k=T.powersetCard k := by
    apply filter_eq_self.mpr
    exact fun _ h => SimpleGraph.IsClique.subset
      (coe_subset.mpr (mem_powersetCard.mp h).1) complete
  rw [eq,card_powersetCard]

theorem splitCount (iso : isolated G T) (pk : 0 < k) :
    (family G univ k).card=(family G T k).card+(family G Tᶜ k).card := by
  have eq : family G univ k=family G T k ∪ family G Tᶜ k := by
    ext X
    rw [belongs,mem_union,belongs,belongs]
    constructor
    · rintro ⟨_,len,cl⟩
      by_cases sub : X ⊆ Tᶜ
      · exact Or.inr ⟨sub,len,cl⟩
      obtain ⟨x,hx,no⟩ := not_subset.mp sub
      have mem : x∈T := by simpa using no
      refine Or.inl ⟨?_,len,cl⟩
      intro y hy
      by_cases e : x=y
      · rwa [←e]
      · exact iso x mem y (cl hx hy e)
    · rintro (⟨_,len,cl⟩|⟨_,len,cl⟩) <;> exact ⟨subset_univ _,len,cl⟩
  rw [eq,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro X h h'
  obtain ⟨sub,len,_⟩ := belongs.mp h
  obtain ⟨x,hx⟩ := card_pos.mp (pk.trans_eq len.symm)
  exact mem_compl.mp ((belongs.mp h').1 hx) (sub hx)

theorem templateCount (a b k : ℕ) (pk : 0 < k) :
    countCliques (cliqueWith (a:=a) (⊤ : SimpleGraph (Fin b))) k =
      a.choose k+b.choose k := by
  let K := cliqueWith (a:=a) (⊤ : SimpleGraph (Fin b))
  let S : Finset (Fin a ⊕ Fin b) := univ.image Sum.inl
  have left : K.IsClique (S:Set (Fin a ⊕ Fin b)) := by
    intro v hv w hw ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    exact fun h : i=j => ne (congrArg Sum.inl h)
  have right : K.IsClique (↑(Sᶜ):Set (Fin a ⊕ Fin b)) := by
    intro v hv w hw ne
    change v∈Sᶜ at hv
    change w∈Sᶜ at hw
    rcases v with i|i <;> rcases w with j|j <;> simp [S] at hv hw
    exact SimpleGraph.top_adj _ _ |>.mpr (fun h => ne (congrArg Sum.inr h))
  have shut : isolated K S := by
    intro v hv w adj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    rcases w with j|j
    · exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
    · exact False.elim adj
  have size : S.card=a := by
    rw [show S=univ.image Sum.inl from rfl,card_image_of_injective _ Sum.inl_injective,
      card_univ,Fintype.card_fin]
  rw [countAll,splitCount shut pk,fullCount left,fullCount right,card_compl,size,
    Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.add_sub_cancel_left]

-- The full clique is a connected component. Relabel its vertices
-- and the complement separately, preserving the entire residual graph.
theorem relabel (complete : G.IsClique (T:Set V)) (size : T.card=a)
    (rest : Fintype.card V=a+b) (shut : isolated G T) :
    ∃ H : SimpleGraph (Fin b), Nonempty (G ≃g cliqueWith (a:=a) H) ∧
      (G.IsClique (↑(Tᶜ):Set V) → H=⊤) := by
  let L : Fin a ≃ {v // v∈T} := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans size)).symm
  have q : Fintype.card {v // v∉T}=b := by
    rw [Fintype.card_subtype_compl (fun v => v∈T),Fintype.card_coe,size,rest,Nat.add_sub_cancel_left]
  let R : Fin b ≃ {v // v∉T} := (Fintype.equivFinOfCardEq q).symm
  let e : (Fin a ⊕ Fin b) ≃ V := (Equiv.sumCongr L R).trans (Equiv.sumCompl (fun v => v∈T))
  let H := SimpleGraph.comap (fun i => (R i).val) G
  have l (i : Fin a) : e (.inl i)∈T := (L i).property
  have r (i : Fin b) : e (.inr i)∉T := (R i).property
  have adj (i j : Fin a ⊕ Fin b) :
      G.Adj (e i) (e j) ↔ (cliqueWith (a:=a) H).Adj i j := by
    rcases i with i|i <;> rcases j with j|j
    · change _ ↔ i≠j
      refine ⟨fun h eq => h.ne (by rw [eq]),fun h => complete (l i) (l j) ?_⟩
      exact fun he => h (Sum.inl.inj (e.injective he))
    · exact iff_false_intro (fun h => r _ (shut _ (l i) _ h))
    · exact iff_false_intro (fun h => r _ (shut _ (l j) _ h.symm))
    · rfl
  let iso : cliqueWith (a:=a) H ≃g G := { toEquiv := e, map_rel_iff' := adj _ _ }
  refine ⟨H,⟨iso.symm⟩,?_⟩
  intro right
  apply SimpleGraph.ext
  funext i j
  rw [eq_iff_iff,SimpleGraph.top_adj]
  refine ⟨fun h => h.ne,fun ne => ?_⟩
  change G.Adj (e (.inr i)) (e (.inr j))
  exact right (mem_compl.mpr (r i)) (mem_compl.mpr (r j))
    (fun h => ne (Sum.inr.inj (e.injective h)))

theorem lowerIso (H : SimpleGraph (Fin b)) (e : G ≃g cliqueWith (a:=a) H) (k : ℕ) :
    a.choose k ≤ countCliques G k := by
  let g := fun i : Fin a => e.symm (Sum.inl i)
  let F := univ.image g
  have len : F.card=a := by
    unfold F
    rw [card_image_of_injective _ (show Function.Injective g from
      fun _ _ h => Sum.inl.inj (e.symm.injective h)),card_univ,Fintype.card_fin]
  have cl : G.IsClique (F:Set V) := by
    intro v hv w hw ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    exact e.symm.map_adj_iff.mpr (show i≠j from fun h => ne (congrArg g h))
  rw [countAll,←len,←fullCount cl]
  apply card_le_card
  intro U h
  exact belongs.mpr ⟨subset_univ _,(belongs.mp h).2⟩

omit [DecidableEq V] in
theorem degreeAll (G : SimpleGraph V) (v : V) :
    (near G univ v).card=vertexDegree G v := by
  have eq : near G univ v=G.neighborFinset v := by
    ext w
    simp [near,G.mem_neighborFinset]
  exact (congrArg Finset.card eq).trans (G.card_neighborFinset_eq_degree v)

theorem prove_claim_4 : Audit.A2424.claim_4 := by
  intro t ht d b _ cap G bound
  obtain _|k := t
  · omega
  have deg (v) : (near G univ v).card ≤ d := (degreeAll G v).trans_le (bound v)
  have size : (univ : Finset (Fin (d+1+b))).card=d+1+b := by simp
  obtain ⟨upper,rigid⟩ := extremal (k:=k) G univ (by omega) size (fun v _ => deg v)
  dsimp only
  rw [templateCount _ _ _ (Nat.succ_pos _),countAll]
  refine ⟨upper,?_,?_⟩
  · intro kb eq
    obtain ⟨T,_,len,cl⟩ := rigid (kb.trans cap) eq
    have shut := fullBlock cl len deg
    obtain ⟨H,iso,all⟩ := relabel (b:=b) cl len (by simp) shut
    have rem : (Tᶜ).card=b := by rw [card_compl,Fintype.card_fin,len,Nat.add_sub_cancel_left]
    rw [splitCount shut (Nat.succ_pos k),fullCount cl,len] at eq
    have full : H=⊤ := all (completeOfMax (k:=k+1) (by omega) (kb.trans_eq rem.symm)
      (by rw [rem];exact Nat.add_left_cancel eq))
    rwa [full] at iso
  · intro bk kd
    constructor
    · intro eq
      obtain ⟨T,_,len,cl⟩ := rigid kd eq
      obtain ⟨H,iso,_⟩ := relabel (b:=b) cl len (by simp) (fullBlock cl len deg)
      exact ⟨H,iso⟩
    · rintro ⟨H,⟨e⟩⟩
      apply le_antisymm upper
      rw [Nat.choose_eq_zero_of_lt bk,add_zero,←countAll]
      exact lowerIso H e _

theorem prove_claim_5 : Audit.A2424.claim_5 := prove_claim_4 3 le_rfl

-- The deletion and incidence argument above proves the larger
-- cases simultaneously with the triangle case.
theorem prove_claim_7 : Audit.A2424.claim_7 :=
  fun _ t ht => prove_claim_4 t ht.le

end Sub.S8275
