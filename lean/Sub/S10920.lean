import Mathlib
import Audit.A3636

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10920

open Audit.A3636 Finset

theorem absOneInc60 {x : ℝ} (h : sgEntry x) (nz : x ≠ 0) : |x| = 1 := by
  rcases h.resolve_left nz with a | a <;> simp [a]

theorem ends60 {V E : Type} [Fintype V] [Fintype E] {A : SgM V} {H : Matrix V E ℝ}
    (h : sgInc A H) (i j k : V) (e : E) (ne : i ≠ j) (x : H i e ≠ 0) (y : H j e ≠ 0)
    (z : H k e ≠ 0) : k = i ∨ k = j := by
  classical
  by_contra! bad
  have low : (∑ a ∈ ({k,i,j} : Finset V), |H a e|) ≤ ∑ a, |H a e| :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
  rw [h.2.2.1 e,sum_insert (by simp [bad.1,bad.2]),sum_insert (by simpa using ne),
    sum_singleton,absOneInc60 (h.2.1 i e) x,absOneInc60 (h.2.1 j e) y,
    absOneInc60 (h.2.1 k e) z] at low
  norm_num at low

-- Distinct edges of this simple graph cannot share both endpoints.
theorem onlyMeet60 {V E : Type} [Fintype V] [Fintype E] {A : SgM V} {H : Matrix V E ℝ}
    (h : sgInc A H) (i : V) (e f : E) (ne : e ≠ f) (x : H i e ≠ 0) (y : H i f ≠ 0)
    (j : V) (neq : j ≠ i) : H j e = 0 ∨ H j f = 0 := by
  classical
  by_contra! bad
  have low : (∑ a ∈ ({e,f} : Finset E), |H j a| * |H i a|) ≤ ∑ a, |H j a| * |H i a| :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [(h.2.2.2 j i neq).1,sum_insert (by simpa using ne),sum_singleton,
    absOneInc60 (h.2.1 i e) x,absOneInc60 (h.2.1 i f) y,
    absOneInc60 (h.2.1 j e) bad.1,absOneInc60 (h.2.1 j f) bad.2] at low
  rcases h.1.2.2 j i with a|a|a <;> norm_num [a] at low

theorem meetLine60 {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H)
    (i : V) (e f : E) (ne : e ≠ f) (x : H i e ≠ 0) (y : H i f ≠ 0) :
    sgLine H e f = -(H i e * H i f) := by
  classical
  rw [sgLine,Matrix.of_apply,ite_eq_right ne,sum_eq_single_of_mem i (mem_univ i)]
  intro j _ neq
  exact mul_eq_zero.mpr (onlyMeet60 h i e f ne x y j neq)

theorem usign60 {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H) :
    sgU (sgLine H) = sgUL H := by
  classical
  ext e f
  by_cases ne : e = f
  · subst f; simp [sgLine,sgU,sgUL]
  rw [sgU,sgUL,Matrix.of_apply,Matrix.of_apply,ite_eq_right ne]
  by_cases meet : ∃ i, H i e ≠ 0 ∧ H i f ≠ 0
  · obtain ⟨i,x,y⟩ := meet
    rw [meetLine60 h i e f ne x y,abs_neg,abs_mul,sum_eq_single_of_mem i (mem_univ i)]
    intro j _ neq
    rw [←abs_mul,mul_eq_zero.mpr (onlyMeet60 h i e f ne x y j neq),abs_zero]
  have zero (i : V) : H i e * H i f = 0 := by
    by_contra nz
    exact meet ⟨i,left_ne_zero_of_mul nz,right_ne_zero_of_mul nz⟩
  simp only [sgLine,Matrix.of_apply,ite_eq_right ne,←abs_mul,zero,sum_const_zero,neg_zero,abs_zero]

theorem triangle60 {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H) :
    ∀ (i : V) (e f g : E), e ≠ f → f ≠ g → g ≠ e →
      H i e ≠ 0 → H i f ≠ 0 → H i g ≠ 0 →
      sgLine H e f * sgLine H f g * sgLine H g e = -1 := by
  intro i e f g ef fg ge x y z
  rw [meetLine60 h i e f ef x y,meetLine60 h i f g fg y z,meetLine60 h i g e ge z x]
  calc
    _ = -((H i e * H i e) * (H i f * H i f) * (H i g * H i g)) := by ring
    _ = -1 := by
      rw [(sgAbs (h.2.1 i e)).1,(sgAbs (h.2.1 i f)).1,(sgAbs (h.2.1 i g)).1,
        absOneInc60 (h.2.1 i e) x,absOneInc60 (h.2.1 i f) y,absOneInc60 (h.2.1 i g) z]
      norm_num

open Audit.A3636 Finset

-- [REPAIR] PROOF_COMPLETION L474: use the matrix formula to verify the definition including both sign rules.
theorem prove_claim_60 : Audit.A3636.claim_60 := by
  intro V E _ _ _ A H h
  refine ⟨sgLineId A H h,usign60 h,?_,triangle60 h⟩
  intro n v cycle e endE incid
  obtain ⟨hn,endV,inj,edges⟩ := cycle
  have sep (j : ℕ) (hj : j < n) : v j ≠ v (j+1) := by
    intro eq
    exact edges j hj (by rw [eq,h.1.1])
  -- If two edge labels coincided, their two endpoint pairs would agree.
  -- The reversed order can only give a closed walk of length two.
  have distinct (i j : ℕ) (lt : i < j) (hj : j < n) : e i ≠ e j := by
    intro eq
    have hi := lt.trans hj
    have il : i+1 < n := by omega
    obtain ⟨x,y⟩ := incid i hi
    rw [eq] at x y
    have ends := fun k => ends60 h (v i) (v (i+1)) k (e j) (sep i hi) x y
    obtain l|l := ends _ (incid j hj).1
    · exact lt.ne (inj hi hj l.symm)
    have succ : j = i+1 := inj hj il l
    obtain r|r := ends _ (incid j hj).2
    · by_cases hnxt : j+1 < n
      · have := inj hnxt hi r
        omega
      rw [show j+1 = n by omega,endV] at r
      have := inj (show 0 < n by omega) hi r
      omega
    exact sep j hj (l.trans r.symm)
  have einj : Set.InjOn e (Set.Iio n) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with l|l|l
    · exact False.elim (distinct i j l hj eq)
    · exact l
    exact False.elim (distinct j i l hi eq.symm)
  let f := fun j => H (v j) (e j)
  let g := fun j => -H (v (j+1)) (e j)
  have loop : f n = f 0 := by simp only [f,endE,endV]
  have next (j : ℕ) (hj : j < n) : e j ≠ e (j+1) ∧ f (j+1) ≠ 0 := by
    by_cases t : j+1 < n
    · exact ⟨distinct j (j+1) (by omega) t,(incid _ t).1⟩
    rw [show j+1 = n by omega,endE,loop]
    exact ⟨(distinct 0 j (by omega) hj).symm,(incid 0 (by omega)).1⟩
  have meet (j : ℕ) (hj : j < n) : sgLine H (e j) (e (j+1)) = g j * f (j+1) := by
    obtain ⟨ne,nz⟩ := next j hj
    rw [meetLine60 h (v (j+1)) _ _ ne (incid j hj).2 nz]
    unfold g f
    rw [neg_mul]
  refine ⟨⟨hn,endE,einj,?_⟩,?_⟩
  · intro j hj
    rw [meet j hj]
    exact mul_ne_zero (neg_ne_zero.mpr (incid j hj).2) (next _ hj).2
  -- Reindex the product of initial incidence signs by one step around the cycle.
  have shift : (∏ j ∈ range n, f (j+1)) = ∏ j ∈ range n, f j := by
    apply mul_right_cancel₀ (show f 0 ≠ 0 from (incid 0 (by omega)).1)
    rw [← prod_range_succ',prod_range_succ,loop]
  calc
    sgProd (sgLine H) n e = ∏ j ∈ range n, g j * f (j+1) := by
      exact prod_congr rfl fun j hj => meet j (mem_range.mp hj)
    _ = ∏ j ∈ range n, g j * f j := by rw [prod_mul_distrib,shift,prod_mul_distrib]
    _ = sgProd A n v := by
      refine prod_congr rfl fun j hj => ?_
      have lt := mem_range.mp hj
      obtain ⟨x,y⟩ := incid j lt
      unfold f g
      rw [neg_mul,mul_comm,(h.2.2.2 _ _ (sep j lt)).2 _ x y,neg_neg]

open Audit.A3636 Finset
open scoped Classical

theorem rowMass19 {V E : Type} [Fintype V] [Fintype E] {A : SgM V}
    {H : Matrix V E ℝ} (h : sgInc A H) (i : V) :
    ∑ e, |H i e| = sgDeg A i := by
  have hit (j) : ∑ e, |H i e| * |H j e| =
      |A i j| + (if i=j then ∑ e, |H i e| else 0) := by
    by_cases ne : i=j
    · subst j
      rw [h.1.1 i,abs_zero,zero_add,ite_eq_left rfl]
      exact sum_congr rfl fun e _ => (sgAbs (h.2.1 i e)).2
    rw [ite_eq_right ne,add_zero]
    exact (h.2.2.2 i j ne).1
  have q : ∑ j, ∑ e, |H i e| * |H j e| =
      sgDeg A i + ∑ e, |H i e| := by
    simp only [hit,sum_add_distrib,sgDeg]
    rw [Fintype.sum_ite_eq]
  rw [sum_comm] at q
  simp_rw [←mul_sum,h.2.2.1,←sum_mul] at q
  linarith

theorem regularLine19 {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {A : SgM V} {H : Matrix V E ℝ} {k : ℝ} (h : sgInc A H) (reg : sgRegular A k)
    (unsg : sgU (sgLine H) = sgUL H) : sgRegular (sgLine H) (2*k-2) := by
  unfold sgRegular at reg
  intro e
  have hit (f : E) : ∑ i, |H i e| * |H i f| =
      |sgLine H e f| + (if e=f then 2 else 0) := by
    have u : |sgLine H e f| = (if e=f then 0 else ∑ i, |H i e| * |H i f|) :=
      congrArg (fun M : SgM E => M e f) unsg
    rw [u]
    by_cases eq : e=f
    · subst f
      simp only [ite_true,zero_add]
      rw [←h.2.2.1 e]
      exact sum_congr rfl fun i _ => (sgAbs (h.2.1 i e)).2
    simp [eq]
  have s : ∑ f, ∑ i, |H i e| * |H i f| = sgDeg (sgLine H) e + 2 := by
    simp only [hit,sum_add_distrib,sgDeg]
    rw [Fintype.sum_ite_eq]
  rw [sum_comm] at s
  simp_rw [←mul_sum,rowMass19 h,reg,←sum_mul,h.2.2.1] at s
  linarith

theorem regularSpec19 {V : Type} [Fintype V] [DecidableEq V] {A : SgM V}
    {k : ℝ} (her : A.IsHermitian) (reg : sgRegular A k) :
    sgSpec (sgL A) = (sgSpec A).map (fun x => k-x) ∧ sgEnergy A = sgLE A := by
  unfold sgRegular at reg
  have d : sgD A = k • (1:SgM V) := by
    ext i j
    simp [sgD,Matrix.diagonal_apply,Matrix.one_apply,reg i]
  have p : sgSpec (sgL A) = (sgSpec A).map (fun x => k-x) := by
    rw [sgL,d,sgRef A her]
  refine ⟨p,?_⟩
  by_cases hn : Nonempty V
  · have av : sgAvg A = k := by
      have nz : (Fintype.card V:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp only [sgAvg,reg,sum_const,card_univ,nsmul_eq_mul]
      exact (div_eq_iff nz).mpr (mul_comm _ _)
    rw [sgLE,p,Multiset.map_map,av,sgEnergy]
    simp [Function.comp_def]
  haveI := not_nonempty_iff.mp hn
  have empty : sgSpec A = 0 := by
    apply Multiset.card_eq_zero.mp
    simpa using sgCard her
  rw [sgEnergy,sgLE,p,empty]
  simp

open Audit.A3636

-- Every balanced component has a representative vertex. If k = 0, each
-- vertex represents its own singleton component, which is balanced.
theorem bBounds19 {V : Type} [Fintype V] [DecidableEq V] {A : SgM V} {k : ℕ}
    (r : sgRegular A k) :
    sgB A ≤ Fintype.card V ∧ (k = 0 → sgB A = Fintype.card V) := by
  classical
  let C := {s : Set V // sgComp A s ∧ sgBalanced (A.submatrix (Subtype.val : s → V) Subtype.val)}
  let root : C → V := fun s => Classical.choose s.property.1
  let reach (i : V) := {j | Relation.ReflTransGen (fun v w => A v w ≠ 0) i j}
  have cover (s : C) : s.val = reach (root s) := Classical.choose_spec s.property.1
  have inj : Function.Injective root := by
    intro s t eq
    exact Subtype.ext ((cover s).trans ((congrArg reach eq).trans (cover t).symm))
  have up : sgB A ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective root inj
  refine ⟨up, fun hk => le_antisymm up ?_⟩
  have zero (i j : V) : A i j = 0 := by
    have ub : |A i j| ≤ sgDeg A i :=
      Finset.single_le_sum (f := fun v => |A i v|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    rw [r i, hk, Nat.cast_zero] at ub
    exact abs_nonpos_iff.mp ub
  have bal (s : Set V) : sgBalanced (A.submatrix (Subtype.val : s → V) Subtype.val) := by
    intro n v h
    exact False.elim (h.2.2.2 0 (by have := h.1; omega) (zero _ _))
  let component : V → C := fun i => ⟨reach i, ⟨i, rfl⟩, bal _⟩
  have ci : Function.Injective component := by
    intro i j eq
    have e : reach i = reach j := congrArg Subtype.val eq
    have p : j ∈ reach i := by rw [e]; exact Relation.ReflTransGen.refl
    rcases Relation.ReflTransGen.cases_tail p with t|⟨u,_,h⟩
    · exact t.symm
    exact False.elim (h (zero u j))
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective component ci

theorem regularLData19 {V : Type} [Fintype V] [DecidableEq V] {A : SgM V} {k a b : ℕ}
    {f : Fin (Fintype.card V) → ℝ} (g : sgGraph A) (reg : sgRegular A k)
    (r : sgRData A k a b f) (bl : b ≤ Fintype.card V) (zero : k = 0 → b = Fintype.card V) :
    sgLData A b ((sgFirst b).val.map (fun i => (k:ℝ) - f i)) := by
  constructor
  · let n := Fintype.card V
    let T := Finset.univ.filter (fun i : Fin n => ¬ i.val < n - b)
    have split : (Finset.univ : Finset (Fin n)).val = (sgFirst b).val + T.val :=
      (Multiset.filter_add_not (fun i : Fin n => i.val < n - b) Finset.univ.val).symm
    have sz : T.val.card = b := by
      by_cases z : b = 0
      · subst b; simp [T]
      have h : n - b < n := by change b ≤ n at bl; omega
      have eq : T = Finset.Ici (⟨n-b,h⟩ : Fin n) := by
        ext i
        simp [T,Fin.le_def]
      rw [eq,← Finset.card_def,Fin.card_Ici]
      change n - (n - b) = b
      change b ≤ n at bl
      omega
    have d : sgD A = (k:ℝ) • (1 : SgM V) := by
      ext i j
      by_cases t : i = j <;> simp [sgD,t]
      exact reg j
    rw [sgL, d, sgRef A (sgHerm g), r.1, sgValues, Multiset.map_map, split, Multiset.map_add]
    have tail : T.val.map (fun i => (k:ℝ) - f i) = Multiset.replicate b 0 := by
      calc
        _ = T.val.map (fun _ => (0:ℝ)) := by
          refine Multiset.map_congr rfl fun i hi => ?_
          have mem : i ∈ T := hi
          have le := le_of_not_gt (Finset.mem_filter.mp mem).2
          exact sub_eq_zero.mpr ((r.2 i).2.2 le).symm
        _ = _ := by rw [Multiset.map_const',sz]
    exact congrArg (fun s => (sgFirst b).val.map (fun i => (k:ℝ) - f i) + s) tail
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hx
  have h : i.val < Fintype.card V - b := (Finset.mem_filter.mp (show i ∈ sgFirst b from hi)).2
  apply sub_pos.mpr
  by_cases l : i.val < a
  · have pos : 0 < k := by
      by_contra! u
      have := zero (by omega)
      omega
    rw [(r.2 i).1 l]
    exact neg_lt_self (by exact_mod_cast pos)
  exact ((r.2 i).2.1 (le_of_not_gt l) h).2


open Audit.A3636 Finset

theorem signedRegular19 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {A : SgM V} {k a b : ℕ} {H : Matrix V E ℝ} {f : Fin (Fintype.card V) → ℝ}
    (inc : sgInc A H) (reg : sgRegular A k) (r : sgRData A k a b f)
    (bl : b ≤ Fintype.card V) (zero : k=0 → b=Fintype.card V) : sgRegRes H k a b f := by
  have lap := regularLData19 inc.1 reg r bl zero
  obtain ⟨bound,sp,_,en⟩ := sgLineSpectrum inc lap
  have deg := regularLine19 inc reg (usign60 inc)
  obtain ⟨shift,energy⟩ := regularSpec19 (sgLinHerm H) deg
  have t (i : Fin (Fintype.card V)) : 2-((k:ℝ)-f i) = f i-k+2 := by ring
  simp only [Multiset.map_map,Function.comp_def,t] at sp
  refine ⟨bound,sp,?_,?_,?_,energy,?_⟩
  · have u (i : Fin (Fintype.card V)) : 2*(k:ℝ)-2-(f i-k+2) = 3*k-4-f i := by ring
    have v : 2*(k:ℝ)-2-2 = 2*k-4 := by ring
    rw [shift,sp,Multiset.map_add,Multiset.map_map,Multiset.map_replicate]
    simp only [Function.comp_def,u,v]
  · intro i hi
    dsimp only
    rw [(r.2 i).1 hi]
    constructor <;> ring
  · intro i hi
    obtain ⟨mem,ge⟩ := mem_filter.mp hi
    obtain ⟨l,h⟩ := (r.2 i).2.1 ge (mem_filter.mp mem).2
    dsimp only
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rw [←energy,en,Multiset.map_map]
    have eu (i : Fin (Fintype.card V)) : |(k:ℝ)-f i-2| = |f i-(k-2)| := by
      rw [←abs_neg]; congr 1;ring
    simp only [Function.comp_def,eu]
    rfl

-- [REPAIR] PROOF_COMPLETION L495-517: use the nonnegative multiplicity m+b-n
-- directly, without separating off m-n terms when m<n (L513). At degree zero
-- all vertices are isolated and the line graph is empty.
-- [REPAIR] L496: allow empty finite types. Empty spectra have zero energy; the k=0 case is included in L496.
theorem prove_claim_19 : Audit.A3636.claim_19 := by
  intro V E _ _ _ _ A H k h reg f r
  obtain ⟨bl,z⟩ := bBounds19 reg
  exact signedRegular19 h reg r bl z

-- A spanning forest has the same reachability relation, and thus
-- the same quotient of vertices into connected components.
theorem treeCount75 {V : Type} [Fintype V] (G : SimpleGraph V) :
    Nat.card G.edgeSet + Nat.card G.ConnectedComponent = Fintype.card V ↔ G.IsAcyclic := by
  rw [← Nat.card_eq_fintype_card]
  constructor
  · intro count
    obtain ⟨F,le,acy,reach⟩ := G.exists_isAcyclic_reachable_eq_le
    have edges := acy.ncard_edgeSet_add_card_connectedComponent
    have eq : F.ConnectedComponent = G.ConnectedComponent := by
      unfold SimpleGraph.ConnectedComponent
      rw [reach]
    rw [eq] at edges
    have sz : G.edgeSet.ncard = F.edgeSet.ncard :=
      Nat.add_right_cancel (count.trans edges.symm)
    have same : F = G := SimpleGraph.edgeSet_injective
      (Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono le) sz.le)
    exact same ▸ acy
  intro acy
  exact acy.ncard_edgeSet_add_card_connectedComponent

open Audit.A3636

theorem acyc75 {V : Type} [Fintype V] {A : SgM V} (g : sgGraph A) (G : SimpleGraph V)
    (adj : ∀ i j, G.Adj i j ↔ A i j ≠ 0) : G.IsAcyclic ↔ sgAcyclic A := by
  constructor
  · rintro h n v ⟨hn,close,inj,edges⟩
    -- Deleting just the closing edge leaves the other n-1 steps intact.
    have last : G.Adj (v 0) (v (n-1)) := by
      have e := edges (n-1) (by omega)
      rw [show n-1+1 = n by omega,close,g.2.1] at e
      exact (adj _ _).mpr e
    have bridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp h last
    let D := G.deleteEdges {s(v 0, v (n-1))}
    have reach (k : ℕ) (hk : k < n) : D.Reachable (v 0) (v k) := by
      induction k with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        apply (ih (by omega)).trans
        apply SimpleGraph.Adj.reachable
        refine SimpleGraph.deleteEdges_adj.mpr ⟨(adj _ _).mpr (edges k (by omega)),?_⟩
        rw [Set.mem_singleton_iff,Sym2.eq_iff]
        rintro (⟨x,y⟩|⟨x,_⟩)
        · have a := inj (show k < n by omega) (show 0 < n by omega) x
          have b := inj hk (show n-1 < n by omega) y
          omega
        have a := inj (show k < n by omega) (show n-1 < n by omega) x
        omega
    exact SimpleGraph.isBridge_iff.mp bridge (reach (n-1) (by omega))
  intro h u w cycle
  apply h w.length w.getVert
  refine ⟨cycle.three_le_length,by simp,?_,?_⟩
  · intro i hi j hj eq
    change i < w.length at hi
    change j < w.length at hj
    exact cycle.getVert_injOn' (show i ≤ w.length-1 by omega)
      (show j ≤ w.length-1 by omega) eq
  exact fun i hi => (adj _ _).mp (w.adj_getVert_succ hi)

open Audit.A3636 Finset
open scoped Classical

theorem compCount75 {V : Type} {A : SgM V} (G : SimpleGraph V)
    (adj : ∀ i j, G.Adj i j ↔ A i j ≠ 0) : sgC A = Nat.card G.ConnectedComponent := by
  have rel : G.Adj = (fun v w => A v w ≠ 0) :=
    funext fun i => funext fun j => propext (adj i j)
  have supp (i : V) : (G.connectedComponentMk i).supp =
      {j | Relation.ReflTransGen (fun v w => A v w ≠ 0) i j} := by
    ext j
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, eq_comm,
        SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_iff_reflTransGen, rel]
    rfl
  have comp (C : G.ConnectedComponent) : sgComp A C.supp := by
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h i => exact ⟨i,supp i⟩
  let F : G.ConnectedComponent → {s : Set V // sgComp A s} := fun C => ⟨C.supp,comp C⟩
  symm
  apply Nat.card_congr
  apply Equiv.ofBijective F
  constructor
  · intro C D e
    exact SimpleGraph.ConnectedComponent.supp_injective (congrArg Subtype.val e)
  intro s
  obtain ⟨i,eq⟩ := s.property
  exact ⟨G.connectedComponentMk i,Subtype.ext ((supp i).trans eq.symm)⟩

theorem edgeCount75 {V E : Type} [Fintype V] [Fintype E] {A : SgM V}
    {H : Matrix V E ℝ} (h : sgInc A H) (G : SimpleGraph V)
    (adj : ∀ i j, G.Adj i j ↔ A i j ≠ 0) : Fintype.card E = Nat.card G.edgeSet := by
  classical
  have deg (i : V) : sgDeg A i = (G.degree i:ℝ) := by
    rw [sgDeg, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, ← sum_boole]
    refine sum_congr rfl fun j _ => ?_
    by_cases e : G.Adj i j
    · rw [ite_eq_left e]
      rcases (h.1.2.2 i j).resolve_left ((adj i j).mp e) with u|u <;> norm_num [u]
    have z : A i j = 0 := by by_contra ne; exact e ((adj i j).mpr ne)
    rw [ite_eq_right e,z,abs_zero]
  have mass : ∑ i, (G.degree i:ℝ) = (Fintype.card E:ℝ) * 2 := by
    simp_rw [← deg,← rowMass19 h]
    rw [sum_comm]
    simp [h.2.2.1]
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card,
    Nat.cast_mul, Nat.cast_ofNat] at mass
  rw [Nat.card_eq_fintype_card]
  have cp : (Fintype.card E:ℝ) = Fintype.card G.edgeSet := by linarith
  exact_mod_cast cp

-- [REPAIR] SAFE_GENERALIZATION L847,L862: drop regularity and positive degree for this forest criterion, including isolated vertices.
theorem prove_claim_75 : Audit.A3636.claim_75 := by
  intro V E _ _ A H a h
  let G : SimpleGraph V := {
    Adj := fun i j => A i j ≠ 0
    symm := ⟨fun i j ne => by rw [a.1.2.1 j i];exact ne⟩
    loopless := ⟨fun i ne => ne (a.1.1 i)⟩ }
  have adj (i j) : G.Adj i j ↔ A i j ≠ 0 := Iff.rfl
  rw [edgeCount75 h G adj, compCount75 G adj, treeCount75 G, acyc75 a.1 G adj]


open Audit.A3636 Finset
open scoped Classical

-- A graph of size less than its order must have a component
-- with fewer edges than vertices, and this component is a tree.
theorem smallTree64 {V : Type} [Fintype V] {A : SgM V} (h : sgGraph A)
    (lt : sgSize A < Fintype.card V) : sgTreeComp A := by
  classical
  let G : SimpleGraph V := {
    Adj := fun i j => A i j ≠ 0
    symm := ⟨fun i j ne => by rw [h.2.1 j i];exact ne⟩
    loopless := ⟨fun i ne => ne (h.1 i)⟩ }
  have adj (i j) : G.Adj i j ↔ A i j ≠ 0 := Iff.rfl
  have deg (i : V) : sgDeg A i = (G.degree i:ℝ) := by
    rw [sgDeg, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, ← sum_boole]
    refine sum_congr rfl fun j _ => ?_
    by_cases e : G.Adj i j
    · rw [ite_eq_left e]
      rcases (h.2.2 i j).resolve_left ((adj i j).mp e) with u|u <;> norm_num [u]
    have z : A i j = 0 := by by_contra ne; exact e ((adj i j).mpr ne)
    rw [ite_eq_right e,z,abs_zero]
  have size : G.edgeSet.ncard < Nat.card V := by
    unfold sgSize at lt
    simp_rw [deg] at lt
    rw [← Nat.cast_sum,G.sum_degrees_eq_twice_card_edges,SimpleGraph.edgeFinset_card,
      Nat.cast_mul,Nat.cast_ofNat] at lt
    have u : (Fintype.card G.edgeSet:ℝ) < Fintype.card V := by linarith
    change Nat.card G.edgeSet < Nat.card V
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact_mod_cast u
  let _ := Fintype.ofFinite G.ConnectedComponent
  have small : ∃ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard < c.supp.ncard := by
    by_contra! ge
    apply size.not_ge
    rw [← G.sum_connectedComponent_ncard_edgeSet,← G.sum_connectedComponent_ncard_supp]
    exact sum_le_sum fun c _ => ge c
  obtain ⟨c,cl⟩ := small
  have tree : c.toSimpleGraph.IsTree := by
    have conn := c.connected_toSimpleGraph
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    exact ⟨conn,le_antisymm cl conn.card_vert_le_card_edgeSet_add_one⟩
  refine ⟨c.supp,?_,?_⟩
  · induction c using SimpleGraph.ConnectedComponent.ind with
    | h i =>
      refine ⟨i,?_⟩
      ext j
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff,eq_comm,
        SimpleGraph.ConnectedComponent.eq,SimpleGraph.reachable_iff_reflTransGen]
      rfl
  have sub : sgGraph (A.submatrix (Subtype.val : c.supp → V) Subtype.val) :=
    ⟨fun i => h.1 i.val,fun i j => h.2.1 i.val j.val,fun i j => h.2.2 i.val j.val⟩
  exact (acyc75 sub c.toSimpleGraph (fun i j => Iff.rfl)).mp tree.isAcyclic

open Audit.A3636 Finset

theorem prodG64 {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
    {P : ∀ i, SgM (X i)} (h : ∀ i, sgGraph (P i)) :
    sgGraph (sgCP P) ∧ ∀ u, sgDeg (sgCP P) u = ∑ i, sgDeg (P i) (u i) := by
  let part (u v : ∀ i, X i) (i : I) :=
    if ∀ j, j ≠ i → u j = v j then P i (u i) (v i) else 0
  have formula (u v : ∀ i, X i) : sgCP P u v = ∑ i, part u v i := rfl
  have diag (u : ∀ i, X i) (i : I) : part u u i = 0 := by
    simp [part,(h i).1]
  -- At most one coordinate can give a nonzero term.
  have val (u v : ∀ i, X i) :
      sgEntry (sgCP P u v) ∧ |sgCP P u v| = ∑ i, |part u v i| := by
    rw [formula]
    by_cases e : u = v
    · subst v; simp [diag,sgEntry]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    have other (j : I) (ne : j ≠ i) : part u v j = 0 := by
      unfold part
      exact ite_eq_right (fun f => hi (f i ne.symm))
    have a : (∑ j, part u v j) = part u v i :=
      sum_eq_single_of_mem i (mem_univ i) (fun j _ => other j)
    have b : (∑ j, |part u v j|) = |part u v i| :=
      sum_eq_single_of_mem i (mem_univ i) (fun j _ ne => by rw [other j ne,abs_zero])
    rw [a,b]
    refine ⟨?_,rfl⟩
    unfold part
    split
    · exact (h i).2.2 _ _
    exact Or.inl rfl
  refine ⟨⟨?_,?_,fun u v => (val u v).1⟩,?_⟩
  · intro u
    simp [formula,diag]
  · intro u v
    rw [formula,formula]
    refine sum_congr rfl fun i _ => ?_
    have same : (∀ j, j ≠ i → u j = v j) ↔ (∀ j, j ≠ i → v j = u j) :=
      ⟨fun f j ne => (f j ne).symm,fun f j ne => (f j ne).symm⟩
    simp only [part,same,(h i).2.1 (u i) (v i)]
  intro u
  rw [sgDeg]
  simp_rw [fun v => (val u v).2]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  -- Enumerate the i-coordinate slice by the replacement value.
  have slice (v : ∀ i, X i) : |part u v i| =
      ∑ t, if Function.update u i t = v then |P i (u i) t| else 0 := by
    by_cases same : ∀ j, j ≠ i → u j = v j
    · have eq (t : X i) : Function.update u i t = v ↔ t = v i := by
        constructor
        · intro l
          simpa using congrFun l i
        rintro rfl
        funext j
        by_cases z : j = i
        · subst j; simp
        rw [Function.update_of_ne z,same j z]
      unfold part
      rw [ite_eq_left same]
      simp [eq]
    have ne (t : X i) : Function.update u i t ≠ v := by
      intro l
      apply same
      intro j z
      have e := congrFun l j
      rwa [Function.update_of_ne z] at e
    simp [part,same,ne]
  simp_rw [slice]
  rw [sum_comm]
  simp [sgDeg]

open Audit.A3636 Finset
open scoped Classical

theorem factorLow64 {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, DecidableEq (X i)]
    {P : ∀ i, SgM (X i)} (h : ∀ i, sgGraph (P i)) (i : I)
    (lt : (∑ u : ∀ j, X j, sgDeg (P i) (u i)) < 2 * Fintype.card (∀ j, X j)) :
    sgTreeComp (P i) := by
  apply smallTree64 (h i)
  let Y := ∀ j : {j // j ≠ i}, X j.val
  have non : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast (Fintype.card_pos (α := Y))
  rw [← Equiv.sum_comp (Equiv.piSplitAt i X).symm, Fintype.sum_prod_type,
    Fintype.card_congr (Equiv.piSplitAt i X),Fintype.card_prod] at lt
  have at_i (p : X i × Y) : (Equiv.piSplitAt i X).symm p i = p.1 := by
    rw [Equiv.piSplitAt_symm_apply]
    simp
  simp only [at_i,sum_const,card_univ,nsmul_eq_mul,
    ←mul_sum,Nat.cast_mul] at lt
  apply lt_of_mul_lt_mul_left _ non.le
  unfold sgSize
  linarith only [lt]

-- [REPAIR] IMPLICIT_GUARD L521-524: at least one factor as in the paper; all orders positive since an empty factor gives m=n=0.
-- [REPAIR] PROOF_COMPLETION L521: the strict edge deficit implies a tree
-- component in every factor, and at most one factor without an isolated vertex.
theorem prove_claim_64 : Audit.A3636.claim_64 := by
  intro I _ _ _ X _ _ _ P h
  dsimp only
  intro lt
  obtain ⟨graph,deg⟩ := prodG64 h
  refine ⟨smallTree64 graph lt,?_⟩
  let f := fun i : I => ∑ u : ∀ j, X j, sgDeg (P i) (u i)
  have low : ∑ i, f i < 2 * Fintype.card (∀ j, X j) := by
    unfold sgSize at lt
    simp_rw [deg] at lt
    rw [sum_comm] at lt
    unfold f
    linarith only [lt]
  have nn (i) : 0 ≤ f i := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have tree (i) : sgTreeComp (P i) :=
    factorLow64 h i ((single_le_sum (fun j _ => nn j) (mem_univ i)).trans_lt low)
  have mass (i) (bad : ¬sgIsolated (P i)) : (Fintype.card (∀ j, X j) : ℝ) ≤ f i := by
    unfold f
    have a : ∑ _ : (∀ j, X j), (1:ℝ) ≤ ∑ u : ∀ j, X j, sgDeg (P i) (u i) := by
      apply sum_le_sum
      intro u _
      have ne : ¬(∀ y, P i (u i) y = 0) := fun eq => bad ⟨u i,eq⟩
      obtain ⟨y,hy⟩ := not_forall.mp ne
      have one : |P i (u i) y| = 1 := absOneInc60 ((h i).2.2 _ _) hy
      exact one.ge.trans (single_le_sum (f:=fun y => |P i (u i) y|) (fun j _ => abs_nonneg _) (mem_univ y))
    simpa using a
  by_cases has : ∃ i, ¬sgIsolated (P i)
  · obtain ⟨i,hi⟩ := has
    refine ⟨i,tree i,fun j ne => ?_⟩
    by_contra bad
    have sub : ∑ k ∈ ({i,j} : Finset I), f k ≤ ∑ k, f k :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => nn k)
    rw [sum_insert (by simp [ne.symm]),sum_singleton] at sub
    linarith only [mass i hi,mass j bad,sub,low]
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  exact ⟨i,tree i,fun j _ => Classical.byContradiction fun bad => has ⟨j,bad⟩⟩

end Sub.S10920
