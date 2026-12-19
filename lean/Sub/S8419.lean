import Mathlib
import Audit.A1640

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8419

open Audit.A1640 Finset
open scoped Classical

-- arXiv 2503.19621v3, Corollary 4.1. We characterize the lattice
-- points by splitting every integral vector into t basis vectors.
variable {N r a b : ℕ}

lemma extendPart (M : FinMatroid N) {I : Finset (Fin N)} (ind : M.indep I) :
    ∃ B ∈ basesFinset M, I ⊆ B := by
  let F := univ.filter (fun B => M.indep B ∧ I ⊆ B)
  have mem : I ∈ F := mem_filter.mpr ⟨mem_univ _,ind,Subset.rfl⟩
  obtain ⟨B,m,largest⟩ := exists_max_image F card ⟨I,mem⟩
  obtain ⟨_,ok,sub⟩ := mem_filter.mp m
  refine ⟨B,mem_filter.mpr ⟨mem_univ _,ok,?_⟩,sub⟩
  intro J good sup
  exact (eq_of_subset_of_card_le sup (largest J
    (mem_filter.mpr ⟨mem_univ _,good,sub.trans sup⟩))).symm

lemma rankLower (M : FinMatroid N) {I T : Finset (Fin N)} (sub : I ⊆ T) (ind : M.indep I) :
    I.card ≤ matroidRankFun M T := by
  obtain ⟨B,mem,incl⟩ := extendPart M ind
  exact (card_le_card (subset_inter sub incl)).trans
    (Finset.le_sup (f := fun B => (T ∩ B).card) mem)

lemma realizeRank (M : FinMatroid N) (T : Finset (Fin N)) :
    ∃ I ⊆ T, M.indep I ∧ I.card = matroidRankFun M T := by
  obtain ⟨B,hB,_⟩ := extendPart M M.empty_indep
  obtain ⟨C,hC,maxC⟩ := exists_max_image (basesFinset M) (fun B => (T ∩ B).card) ⟨B,hB⟩
  have good : M.indep (T ∩ C) := M.subset_indep inter_subset_right (mem_filter.mp hC).2.1
  exact ⟨T ∩ C,inter_subset_left,good,le_antisymm (rankLower M inter_subset_left good)
    (Finset.sup_le maxC)⟩

lemma uniformRank (k N : ℕ) (T : Finset (Fin N)) :
    matroidRankFun (uniformMatroid k N) T = min T.card k := by
  apply le_antisymm
  · obtain ⟨I,hI,h,e⟩ := realizeRank (uniformMatroid k N) T
    rw [← e]
    exact le_min (card_le_card hI) h
  · obtain ⟨I,hI,e⟩ := Finset.exists_subset_card_eq (min_le_left T.card k)
    rw [← e]
    exact rankLower _ hI (show I.card ≤ k from e.le.trans (min_le_right _ _))

def stripe (N a b : ℕ) : Finset (Fin N) :=
  univ.filter (fun i => a ≤ i.val % (a+b))

def blocks (N a b : ℕ) := schubertMatroid N (stripe N a b)

lemma allRank (N a b : ℕ) : matroidRank (blocks N a b) = (stripe N a b).card := by
  apply le_antisymm
  · obtain ⟨I,_,hI,e⟩ := realizeRank (blocks N a b) univ
    rw [matroidRank,← e]
    cases N with
    | zero => rw [Subsingleton.elim I (stripe 0 a b)]
    | succ N =>
      have h := hI (0 : Fin (N+1))
      simpa using h
  · exact rankLower _ (subset_univ _) (fun _ => le_rfl)

def combine (U : Finset (Fin r)) (V : Finset (Fin N)) : Finset (Fin (r+N)) :=
  (U.disjSum V).map finSumFinEquiv.toEmbedding

lemma combineLeft (U : Finset (Fin r)) (V : Finset (Fin N)) (i : Fin r) :
    i.castAdd N ∈ combine U V ↔ i ∈ U := by
  rw [combine,mem_map_equiv,← finSumFinEquiv_apply_left,Equiv.symm_apply_apply,inl_mem_disjSum]

lemma combineRight (U : Finset (Fin r)) (V : Finset (Fin N)) (i : Fin N) :
    i.natAdd r ∈ combine U V ↔ i ∈ V := by
  rw [combine,mem_map_equiv,← finSumFinEquiv_apply_right,Equiv.symm_apply_apply,inr_mem_disjSum]

lemma cardCombine (U : Finset (Fin r)) (V : Finset (Fin N)) :
    (combine U V).card = U.card + V.card := by rw [combine,card_map,card_disjSum]

lemma stripeStep (N a b : ℕ) : stripe (a+b+N) a b =
    combine (stripe (a+b) a b) (stripe N a b) := by
  ext i
  induction i using Fin.addCases with
  | left i => rw [combineLeft]; simp [stripe]
  | right i =>
    rw [combineRight]
    simp only [stripe,mem_filter,mem_univ,true_and,Fin.val_natAdd]
    rw [Nat.add_mod_left]

lemma stripeBlock (a b : ℕ) : (stripe (a+b) a b).card = b := by
  calc
    _ = ∑ i : Fin (a+b), if a ≤ i.val then (1:ℕ) else 0 := by
      rw [stripe,Finset.sum_boole,Nat.cast_id]
      congr 1
      ext i
      rw [mem_filter,mem_filter,Nat.mod_eq_of_lt i.isLt]
    _ = b := by
      rw [Fin.sum_univ_eq_sum_range (fun i => if a ≤ i then (1:ℕ) else 0),sum_boole]
      have e : (range (a+b)).filter (fun i => a ≤ i) = Ico a (a+b) := by
        ext i; simp [and_comm]
      rw [e,Nat.card_Ico]
      simp

lemma stripeSize (n a b : ℕ) : (stripe (n*(a+b)) a b).card = n*b := by
  induction n with
  | zero => simp [stripe]
  | succ n ih =>
    rw [Nat.succ_mul,add_comm (n*(a+b)),stripeStep,cardCombine,stripeBlock,ih,Nat.succ_mul,add_comm]

lemma frontRows (U : Finset (Fin r)) (V : Finset (Fin N)) (i : Fin r) :
    ((combine U V).filter (fun x => i.castAdd N ≤ x)).card =
      (U.filter (fun x => i ≤ x)).card + V.card := by
  rw [← cardCombine]
  congr 1
  ext x
  induction x using Fin.addCases with
  | left x => simp only [mem_filter,combineLeft,Fin.le_def,Fin.val_castAdd]
  | right x =>
    rw [mem_filter,combineRight,combineRight,and_iff_left_iff_imp]
    intro _
    simp only [Fin.le_def,Fin.val_castAdd,Fin.val_natAdd]
    omega

lemma backRows (U : Finset (Fin r)) (V : Finset (Fin N)) (i : Fin N) :
    ((combine U V).filter (fun x => i.natAdd r ≤ x)).card =
      (V.filter (fun x => i ≤ x)).card := by
  have e : (combine U V).filter (fun x => i.natAdd r ≤ x) =
      combine (∅ : Finset (Fin r)) (V.filter (fun x => i ≤ x)) := by
    ext x
    induction x using Fin.addCases with
    | left x =>
      simp only [mem_filter,combineLeft,notMem_empty,iff_false,Fin.le_def,
        Fin.val_castAdd,Fin.val_natAdd]
      omega
    | right x => simp only [mem_filter,combineRight,Fin.natAdd_le_natAdd_iff]
  rw [e,cardCombine,card_empty,zero_add]

-- Corollary 4.1: suffix capacities and integral dilates.
variable {t : ℕ}
abbrev Digit (t : ℕ) := Fin (t+1)
abbrev Word10 (t N : ℕ) := Fin N → Digit t

def suffix10 (N i : ℕ) : Finset (Fin N) := univ.filter (fun j => i ≤ j.val)
def count10 (A : Finset (Fin N)) (i : ℕ) := ((suffix10 N i).filter (fun j => j ∈ A)).card
def mass10 (w : Word10 t N) (i : ℕ) := ∑ j ∈ suffix10 N i, (w j).val
def cap10 (N a b : ℕ) := count10 (stripe N a b)
def covered10 (c : ℕ → ℕ) (w : Word10 t N) : Prop :=
  ∀ i, mass10 w i ≤ t*c i

def exact10 (c : ℕ → ℕ) (w : Word10 t N) : Prop :=
  covered10 c w ∧ mass10 w 0 = t*c 0

lemma suffixStart (N : ℕ) : suffix10 N 0 = univ := by simp [suffix10]
lemma suffixNil {i : ℕ} (h : N ≤ i) : suffix10 N i = ∅ := by
  ext x
  simp [suffix10,show ¬i ≤ x.val by omega]

lemma countStart (A : Finset (Fin N)) : count10 A 0 = A.card := by
  rw [count10,suffixStart]
  congr 1
  ext j; simp

lemma suffixStep (i : Fin N) :
    suffix10 N i.val = insert i (suffix10 N (i.val+1)) := by
  ext j
  simp only [suffix10,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
  omega

lemma countStep (A : Finset (Fin N)) (i : Fin N) :
    count10 A i.val = (if i ∈ A then 1 else 0) + count10 A (i.val+1) := by
  unfold count10
  rw [suffixStep]
  have h : i ∉ (suffix10 N (i.val+1)).filter (fun j => j ∈ A) := by simp [suffix10]
  by_cases e : i ∈ A
  · rw [filter_insert,ite_eq_left e,ite_eq_left e,card_insert_of_notMem h,add_comm]
  · rw [filter_insert,ite_eq_right e,ite_eq_right e,zero_add]

lemma massStep (w : Word10 t N) (i : Fin N) :
    mass10 w i.val = (w i).val + mass10 w (i.val+1) := by
  unfold mass10
  rw [suffixStep,sum_insert (by simp [suffix10])]

lemma massZero (w : Word10 t N) : mass10 w 0 = ∑ j, (w j).val := by
  rw [mass10,suffixStart]

lemma countTail (A : Finset (Fin N)) (i : Fin N) :
    count10 A i.val = (A.filter (fun j => i ≤ j)).card := by
  unfold count10
  congr 1
  ext j
  simp only [suffix10,mem_filter,mem_univ,true_and,Fin.le_def]
  tauto

lemma massLe (w : Word10 t N) (i : ℕ) : mass10 w i ≤ mass10 w 0 := by
  rw [massZero]
  exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

-- Round each suffix sum at the t offsets 0,...,t-1. Successive
-- rounded sums differ by zero or one, hence describe a subset.
def round10 (w : Word10 t N) (z i : ℕ) := (mass10 w i + z) / t
def layer10 (w : Word10 t N) (z : ℕ) :=
  univ.filter fun j : Fin N => round10 w z (j.val+1) < round10 w z j.val

lemma layerCounts (ht : 0 < t) (w : Word10 t N) {z : ℕ} (hz : z < t) (i : ℕ) :
    count10 (layer10 w z) i = round10 w z i := by
  by_cases big : N ≤ i
  · simp [count10,round10,mass10,suffixNil big,Nat.div_eq_of_lt hz]
  have main (k : ℕ) : ∀ j : ℕ, j+k=N → count10 (layer10 w z) j = round10 w z j := by
    induction k with
    | zero =>
      intro j e
      have h : N ≤ j := by omega
      simp [count10,round10,mass10,suffixNil h,Nat.div_eq_of_lt hz]
    | succ k ih =>
      intro j e
      let x : Fin N := ⟨j,by omega⟩
      have h1 := massStep w x
      change mass10 w j = _ + mass10 w (j+1) at h1
      have hv : (w x).val ≤ t := Nat.le_of_lt_succ (w x).isLt
      have l : round10 w z (j+1) ≤ round10 w z j :=
        Nat.div_le_div_right (by omega)
      have u : round10 w z j ≤ round10 w z (j+1)+1 := by
        unfold round10
        rw [← Nat.add_div_right _ ht]
        exact Nat.div_le_div_right (by omega)
      change count10 (layer10 w z) x.val = _
      rw [countStep,ih _ (by dsimp [x];omega)]
      have hm : x ∈ layer10 w z ↔ round10 w z (j+1) < round10 w z j := by
        simp [layer10,x]
      change (if x ∈ layer10 w z then 1 else 0) + round10 w z (j+1) = _
      split
      · rename_i p
        have := hm.mp p
        omega
      · rename_i p
        have := mt hm.mpr p
        omega
  exact main (N-i) i (by omega)

lemma roundsSum (ht : 0 < t) (n : ℕ) :
    (∑ z ∈ range t, (n+z)/t) = n := by
  induction n with
  | zero =>
    apply sum_eq_zero
    intro z hz
    rw [zero_add,Nat.div_eq_of_lt (mem_range.mp hz)]
  | succ n ih =>
    have e := Finset.sum_range_succ' (fun z => (n+z)/t) t
    rw [sum_range_succ,ih,Nat.add_div_right _ ht,Nat.add_zero] at e
    have re (z : ℕ) : n+(z+1) = n+1+z := by omega
    have eq : (∑ z ∈ range t, (n+(z+1))/t) = ∑ z ∈ range t, (n+1+z)/t := by
      exact sum_congr rfl fun z _ => congrArg (fun i => i/t) (re z)
    rw [eq] at e
    apply Nat.add_right_cancel (m := n/t)
    exact e.symm.trans (by omega)

lemma recoverLayer (ht : 0 < t) (w : Word10 t N) (i : Fin N) :
    (∑ z ∈ range t, if i ∈ layer10 w z then (1:ℕ) else 0) = (w i).val := by
  have e : (∑ z ∈ range t, ((if i ∈ layer10 w z then (1:ℕ) else 0) +
      round10 w z (i.val+1))) = ∑ z ∈ range t, round10 w z i.val := by
    apply sum_congr rfl
    intro z hz
    rw [← layerCounts ht w (mem_range.mp hz),← layerCounts ht w (mem_range.mp hz),countStep]
  rw [sum_add_distrib] at e
  unfold round10 at e
  rw [roundsSum ht,roundsSum ht,massStep w i] at e
  exact Nat.add_right_cancel e

def ranked10 (M : FinMatroid N) (c : ℕ → ℕ) : Prop :=
  ∀ B, isBasis M B ↔ (∀ i, count10 B i ≤ c i) ∧ B.card = c 0

lemma basisCard (M : FinMatroid N) (B : Finset (Fin N)) :
    isBasis M B ↔ M.indep B ∧ B.card = matroidRank M := by
  constructor
  · rintro ⟨ind,maximal⟩
    refine ⟨ind,le_antisymm (rankLower _ (subset_univ _) ind) ?_⟩
    obtain ⟨I,_,hi,e⟩ := realizeRank M univ
    by_contra! smaller
    obtain ⟨j,hj,add⟩ := M.exchange ind hi (by rwa [e])
    have hm := maximal _ add (subset_insert _ _)
    exact (mem_sdiff.mp hj).2 (hm ▸ mem_insert_self j B)
  · rintro ⟨ind,e⟩
    exact ⟨ind,fun I hi h => (eq_of_subset_of_card_le h
      ((rankLower _ (subset_univ _) hi).trans e.ge)).symm⟩

lemma rankBlocks (N a b : ℕ) : ranked10 (blocks N a b) (cap10 N a b) := by
  intro B
  rw [basisCard,allRank,cap10,countStart]
  apply and_congr_left'
  constructor
  · intro h i
    by_cases hi : i < N
    · let j : Fin N := ⟨i,hi⟩
      change count10 B j.val ≤ count10 _ j.val
      rw [countTail,countTail]
      exact h j
    · simp [count10,suffixNil (Nat.le_of_not_gt hi)]
  · intro h i
    have e := h i.val
    rw [countTail,countTail] at e
    exact e

lemma rankUniform {k : ℕ} (hk : k ≤ N) : ranked10 (uniformMatroid k N) (fun _ => k) := by
  intro B
  rw [basisCard,matroidRank,uniformRank,card_univ,Fintype.card_fin,min_eq_right hk]
  apply and_congr_left'
  constructor
  · intro hb i
    have he : (suffix10 N i).filter (fun j => j ∈ B) ⊆ B :=
      fun _ hj => (mem_filter.mp hj).2
    exact (card_le_card he).trans hb
  · intro h
    have := h 0
    rw [countStart] at this
    exact this

lemma layerBasis {M : FinMatroid N} {c : ℕ → ℕ} (spec : ranked10 M c)
    (ht : 0 < t) {w : Word10 t N} (hw : exact10 c w) {z : ℕ} (hz : z ∈ range t) :
    isBasis M (layer10 w z) := by
  have l := mem_range.mp hz
  rw [spec,← countStart]
  constructor
  · intro i
    rw [layerCounts ht w l,round10]
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul ht,Nat.succ_mul,Nat.mul_comm (c i)]
    exact Nat.add_lt_add_of_le_of_lt (hw.1 i) l
  · rw [layerCounts ht w l,round10,hw.2,add_comm,Nat.add_mul_div_left _ _ ht,
      Nat.div_eq_of_lt l,zero_add]

def feasible10 (c : ℕ → ℕ) (x : Fin N → ℝ) : Prop :=
  (∀ i, x i ∈ Set.Icc (0:ℝ) 1) ∧ (∑ i, x i = c 0) ∧
    ∀ i, (∑ j ∈ suffix10 N i, x j) ≤ c i

lemma realBounds {M : FinMatroid N} {c : ℕ → ℕ} (spec : ranked10 M c)
    {x : Fin N → ℝ} (hx : x ∈ matroidPolytope M) : feasible10 c x := by
  change x ∈ {y | feasible10 c y}
  apply convexHull_min (s := {x : Fin N → ℝ | ∃ B, isBasis M B ∧ x = basisVec B}) _ _ hx
  · rintro _ ⟨B,hB,rfl⟩
    obtain ⟨hc,he⟩ := (spec B).mp hB
    refine ⟨?_,?_,?_⟩
    · intro i
      unfold basisVec
      split <;> simp
    · have e : (univ.filter (fun i => i ∈ B)) = B := by ext; simp
      simp only [basisVec,sum_boole,e,he]
    · intro i
      simp only [basisVec,sum_boole]
      exact Nat.cast_le.mpr (hc i)
  · intro u hu v hv p q hp hq he
    obtain ⟨ub,us,ut⟩ := hu
    obtain ⟨vb,vs,vt⟩ := hv
    simp only [Set.mem_ofPred_eq,feasible10,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      sum_add_distrib,← mul_sum,us,vs]
    refine ⟨fun i => ?_,?_,fun i => ?_⟩
    · exact ⟨add_nonneg (mul_nonneg hp (ub i).1) (mul_nonneg hq (vb i).1),
        by linarith [mul_le_mul_of_nonneg_left (ub i).2 hp,mul_le_mul_of_nonneg_left (vb i).2 hq]⟩
    · rw [← add_mul,he,one_mul]
    · exact (add_le_add (mul_le_mul_of_nonneg_left (ut i) hp)
        (mul_le_mul_of_nonneg_left (vt i) hq)).trans (by rw [← add_mul,he,one_mul])

def asInteger (w : Word10 t N) : Fin N → ℤ := fun i => (w i).val

lemma integerInj (t N : ℕ) : Function.Injective (asInteger (t := t) (N := N)) := by
  intro u v h
  funext i
  apply Fin.ext
  exact Int.ofNat_inj.mp (congrFun h i)

lemma avgLayers {M : FinMatroid N} {c : ℕ → ℕ} (spec : ranked10 M c)
    (ht : 0 < t) {w : Word10 t N} (hw : exact10 c w) :
    ∃ x ∈ matroidPolytope M, ∀ i, ((asInteger w i):ℝ) = (t:ℝ)*x i := by
  have pos : 0 < (t:ℝ) := by positivity
  let v (z : ℕ) := basisVec (layer10 w z)
  have e (z : ℕ) (hz : z ∈ range t) : v z ∈ matroidPolytope M :=
    subset_convexHull ℝ _ ⟨_,layerBasis spec ht hw hz,rfl⟩
  have one : (∑ _ ∈ range t, (1:ℝ)/t) = 1 := by
    rw [sum_const,card_range,nsmul_eq_mul]
    field_simp
  refine ⟨_,(convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) one e,?_⟩
  intro i
  rw [Finset.sum_apply,Finset.mul_sum]
  have per (z : ℕ) : (t:ℝ) * (((1:ℝ)/t) • v z) i =
      ((if i ∈ layer10 w z then 1 else 0 : ℕ) : ℝ) := by
    rw [Pi.smul_apply,smul_eq_mul,← mul_assoc,mul_one_div_cancel pos.ne']
    simp [v,basisVec]
  simp_rw [per]
  rw [← Nat.cast_sum,recoverLayer ht]
  simp [asInteger]

lemma cutWord {M : FinMatroid N} {c : ℕ → ℕ} (spec : ranked10 M c)
    {z : Fin N → ℤ} {x : Fin N → ℝ} (hx : x ∈ matroidPolytope M)
    (eq : ∀ i, (z i : ℝ) = (t:ℝ)*x i) :
    ∃ w : Word10 t N, exact10 c w ∧ asInteger w = z := by
  obtain ⟨hbox,hs,hc⟩ := realBounds spec hx
  have box (i : Fin N) : 0 ≤ z i ∧ z i ≤ t := by
    have h₁ : (0:ℝ) ≤ z i := (eq i).symm ▸ mul_nonneg (Nat.cast_nonneg t) (hbox i).1
    have h₂ : (z i:ℝ) ≤ t := (eq i).le.trans
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (hbox i).2)
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  let w : Word10 t N := fun i => ⟨(z i).toNat,by have := box i;omega⟩
  have e : asInteger w = z := by
    funext i
    exact Int.toNat_of_nonneg (box i).1
  have val (i : Fin N) : ((w i).val:ℝ) = t*x i := by
    rw [← eq i,← e]
    simp [asInteger]
  have total (i : ℕ) : (mass10 w i:ℝ) = t*∑ j ∈ suffix10 N i, x j := by
    simp [mass10,val,mul_sum]
  refine ⟨w,⟨?_,?_⟩,e⟩
  · intro i
    have h := (total i).le.trans (mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg _))
    exact_mod_cast h
  · have h := total 0
    rw [suffixStart,hs] at h
    exact_mod_cast h

lemma gridCount {M : FinMatroid N} {c : ℕ → ℕ} (spec : ranked10 M c)
    (ht : 0 < t) :
    ehrhartCount (matroidPolytope M) t =
    (univ.filter (fun w : Word10 t N => exact10 c w)).card := by
  let F := univ.filter (fun w : Word10 t N => exact10 c w)
  have eq : {z : Fin N → ℤ | ∃ x ∈ matroidPolytope M, ∀ i, (z i:ℝ) = (t:ℝ)*x i} =
      (↑(F.image asInteger) : Set (Fin N → ℤ)) := by
    ext z
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨w,hw,e⟩ := cutWord spec hx h
      exact mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩,e⟩
    · intro hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact avgLayers spec ht (mem_filter.mp hw).2
  rw [ehrhartCount,eq,Set.ncard_coe_finset,card_image_of_injective _ (integerInj _ _)]

def paste10 (u : Word10 t r) (v : Word10 t N) : Word10 t (r+N) :=
  Fin.addCases u v

def words10 (t r N : ℕ) : Word10 t r × Word10 t N ≃ Word10 t (r+N) where
  toFun p := paste10 p.1 p.2
  invFun w := (fun i => w (i.castAdd N),fun i => w (i.natAdd r))
  left_inv p := by simp [paste10]
  right_inv w := by
    funext i
    induction i using Fin.addCases <;> simp [paste10]

lemma massFront (u : Word10 t r) (v : Word10 t N) {i : ℕ} (h : i ≤ r) :
    mass10 (paste10 u v) i = mass10 u i + mass10 v 0 := by
  unfold mass10
  rw [suffixStart,suffix10,suffix10,sum_filter,sum_filter,Fin.sum_univ_add]
  simp only [paste10,Fin.addCases_left,Fin.addCases_right,Fin.val_castAdd,Fin.val_natAdd]
  congr 1
  exact sum_congr rfl fun j _ => by rw [ite_eq_left (show i ≤ r+j.val by omega)]

lemma massBack (u : Word10 t r) (v : Word10 t N) (i : ℕ) :
    mass10 (paste10 u v) (r+i) = mass10 v i := by
  unfold mass10
  rw [suffix10,suffix10,sum_filter,sum_filter,Fin.sum_univ_add]
  simp only [paste10,Fin.addCases_left,Fin.addCases_right,Fin.val_castAdd,Fin.val_natAdd,
    Nat.add_le_add_iff_left]
  have e (j : Fin r) : ¬ r+i ≤ j.val := by omega
  simp [e]

lemma countsFront (U : Finset (Fin r)) (V : Finset (Fin N)) {i : ℕ} (hi : i < r) :
    count10 (combine U V) i = count10 U i + V.card := by
  let x : Fin r := ⟨i,hi⟩
  change count10 (combine U V) (x.castAdd N).val = count10 U x.val + _
  rw [countTail,countTail,frontRows]

lemma countsBack (U : Finset (Fin r)) (V : Finset (Fin N)) (i : ℕ) :
    count10 (combine U V) (r+i) = count10 V i := by
  by_cases h : i < N
  · let x : Fin N := ⟨i,h⟩
    change count10 (combine U V) (x.natAdd r).val = count10 V x.val
    rw [countTail,countTail,backRows]
  · simp [count10,suffixNil (show N ≤ i by omega),suffixNil (show r+N ≤ r+i by omega)]

lemma capacityZero (N a b : ℕ) : cap10 N a b 0 = (stripe N a b).card := countStart _

lemma capFront (N a b : ℕ) {i : ℕ} (hi : i < a+b) :
    cap10 (a+b+N) a b i = cap10 (a+b) a b i + (stripe N a b).card := by
  unfold cap10
  rw [stripeStep,countsFront _ _ hi]

lemma coveredStep (u : Word10 t (a+b)) (v : Word10 t N) :
    covered10 (cap10 (a+b+N) a b) (paste10 u v) ↔
      covered10 (cap10 N a b) v ∧
      mass10 u 0 + mass10 v 0 ≤ t*(b+(stripe N a b).card) := by
  have back (i : ℕ) : cap10 (a+b+N) a b (a+b+i) = cap10 N a b i := by
    unfold cap10
    rw [stripeStep,countsBack]
  constructor
  · intro h
    constructor
    · intro i
      have e := h (a+b+i)
      rwa [massBack,back] at e
    · have e := h 0
      rwa [capacityZero,stripeStep,cardCombine,stripeBlock,massFront _ _ (Nat.zero_le _)] at e
  · rintro ⟨hv,total⟩ i
    by_cases hi : i < a+b
    · rw [capFront N a b hi,massFront _ _ hi.le]
      by_cases l : i < a
      · have e : cap10 (a+b) a b i = b := by
          have p : (suffix10 (a+b) i).filter (fun j => j ∈ stripe (a+b) a b) =
              stripe (a+b) a b := by
            ext j
            rw [mem_filter,and_iff_right_iff_imp]
            intro hj
            have h := (mem_filter.mp hj).2
            rw [Nat.mod_eq_of_lt j.isLt] at h
            exact mem_filter.mpr ⟨mem_univ _,l.le.trans h⟩
          rw [cap10,count10,p,stripeBlock]
        rw [e]
        exact (Nat.add_le_add_right (massLe _ _) _).trans total
      · have e : cap10 (a+b) a b i = (suffix10 (a+b) i).card := by
          unfold cap10 count10
          rw [filter_true_of_mem]
          intro j hj
          have ij := (mem_filter.mp hj).2
          exact mem_filter.mpr ⟨mem_univ _,by rw [Nat.mod_eq_of_lt j.isLt];omega⟩
        rw [mul_add,e]
        apply Nat.add_le_add _ (by simpa only [capacityZero] using hv 0)
        unfold mass10
        calc
          _ ≤ ∑ _ ∈ suffix10 (a+b) i, t := sum_le_sum fun j _ => Nat.le_of_lt_succ (u j).isLt
          _ = _ := by simp [mul_comm]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
      rw [massBack,back]
      exact hv j

-- Telescoping the operator identity gives a recurrence with one
-- boundary correction. The two boundary operators agree at (0,0).
noncomputable def rowSum {R : Type} [Ring R] (P : R) (U : ℕ → R) (n : ℕ) :=
  ∑ i ∈ range (n+1), P^(n-i) * U i

lemma rowStep {R : Type} [Ring R] (P : R) (U : ℕ → R) (n : ℕ) :
    rowSum P U (n+1) = P * rowSum P U n + U (n+1) := by
  unfold rowSum
  rw [sum_range_succ,Nat.sub_self,pow_zero,one_mul,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [show n+1-i = n-i+1 by have := mem_range.mp hi;omega,pow_succ',mul_assoc]

lemma telescope13 {R : Type} [Ring R] (P : R) (U W : ℕ → R) (hu : U 0 = 1) (hw : W 0 = 1)
    (h : ∀ i, U i * P + P * W i = P * U i + W (i+1)) (n : ℕ) :
    rowSum P U n * P =
      rowSum P U (n+1) - P^(n+1) + W (n+1) - U (n+1) := by
  induction n with
  | zero =>
    have e := h 0
    simp only [hu,hw,one_mul,mul_one,zero_add] at e
    have h1 : W 1 = P := (add_left_cancel e).symm
    rw [rowStep,h1]
    simp [rowSum,hu]
  | succ n ih =>
    have step : U (n+1)*P = P*U (n+1) + W (n+1+1) - P*W (n+1) :=
      eq_sub_of_add_eq (h (n+1))
    rw [rowStep P U n,add_mul,mul_assoc,ih,step,rowStep P U (n+1),pow_succ' P (n+1),
      mul_sub,mul_add,mul_sub]
    abel

lemma rowAt {X R : Type} [CommRing R] (z : X) (P : Module.End R (X → R))
    (U W : ℕ → Module.End R (X → R)) (hu : U 0 = 1) (hw : W 0 = 1)
    (h : ∀ i, U i * P + P * W i = P * U i + W (i+1))
    (same : ∀ i f, W i f z = U i f z) (n : ℕ) (g : X → R) :
    rowSum P U n g z = (n+1) • (P^n) g z := by
  induction n generalizing g with
  | zero => simp [rowSum,hu]
  | succ n ih =>
    have tel := telescope13 P U W hu hw h n
    have e := congrArg (fun T : Module.End R (X → R) => T g z) tel
    simp only [LinearMap.sub_apply,LinearMap.add_apply,Pi.sub_apply,Pi.add_apply,
      same,add_sub_cancel_right] at e
    change rowSum P U n (P g) z = _ at e
    rw [ih] at e
    rw [pow_succ]
    rw [pow_succ] at e
    rw [succ_nsmul]
    exact sub_eq_iff_eq_add.mp e.symm

abbrev Op10 := Module.End ℚ (ℕ → ℚ)

-- A walk survives if its available capacity never becomes negative.
-- Evaluating at zero at both ends keeps exactly the full-rank walks.
noncomputable def valid10 (i : ℤ) : Op10 where
  toFun g z := if 0 ≤ (z:ℤ) + i then g ((z:ℤ) + i).toNat else 0
  map_add' g h := by funext z; simp only [Pi.add_apply];split <;> simp
  map_smul' c g := by funext z; simp only [Pi.smul_apply];split <;> simp

noncomputable def free10 (i : ℤ) : Op10 := if 0 ≤ i then valid10 i else 0

lemma validZero : valid10 0 = 1 := by
  apply LinearMap.ext
  intro g
  funext j
  simp [valid10]

lemma validPair (i j : ℤ) (h : 0 ≤ i ∨ j ≤ 0) : valid10 i * valid10 j = valid10 (i+j) := by
  apply LinearMap.ext
  intro g
  funext z
  rw [mul_apply_eq_comp]
  by_cases hi : 0 ≤ (z:ℤ) + i
  · have e : ((((z:ℤ)+i).toNat:ℕ):ℤ) + j = z + (i+j) := by omega
    simp only [valid10,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_left hi,e]
  · have e : ¬0 ≤ (z:ℤ) + (i+j) := by omega
    simp only [valid10,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_right hi,ite_eq_right e]

lemma validIdentity (i j : ℤ) :
    free10 i * valid10 j + valid10 j * valid10 i =
    valid10 j * free10 i + valid10 (i+j) := by
  by_cases h : 0 ≤ i
  · rw [free10,ite_eq_left h,validPair i j (Or.inl h),add_comm]
  · rw [free10,ite_eq_right h,zero_mul,mul_zero,zero_add,zero_add,
      validPair j i (Or.inr (lt_of_not_ge h).le),add_comm]

def score10 (b n : ℕ) (w : Word10 t N) : ℤ := (↑(t*(n*b)):ℤ) - mass10 w 0

noncomputable def batch10 (a b t n : ℕ) (f : ℤ → Op10) : Op10 :=
  ∑ w : Word10 t (n*(a+b)), f (score10 b n w)

noncomputable def steps10 (a b t : ℕ) : Op10 :=
  ∑ u : Word10 t (a+b), valid10 (score10 b 1 u)

noncomputable def U10 (a b t n : ℕ) := batch10 a b t n free10
noncomputable def W10 (a b t n : ℕ) := batch10 a b t n valid10

lemma scoreStep (n : ℕ) (u : Word10 t (a+b)) (v : Word10 t (n*(a+b))) :
    score10 b (n+1) (paste10 u v) = score10 b n v + score10 b 1 u := by
  unfold score10
  rw [massFront _ _ (Nat.zero_le _),Nat.succ_mul,mul_add,one_mul]
  push_cast
  ring

lemma nextW (a b t n : ℕ) :
    W10 a b t (n+1) = ∑ u : Word10 t (a+b), ∑ v : Word10 t (n*(a+b)),
      valid10 (score10 b n v + score10 b 1 u) := by
  unfold W10 batch10
  rw [Nat.succ_mul n (a+b),add_comm (n*(a+b)),
    ← Equiv.sum_comp (words10 t (a+b) (n*(a+b))),Fintype.sum_prod_type]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => congrArg valid10 (scoreStep n u v)

lemma opStep10 (a b t n : ℕ) :
    U10 a b t n * steps10 a b t + steps10 a b t * W10 a b t n =
    steps10 a b t * U10 a b t n + W10 a b t (n+1) := by
  rw [nextW]
  unfold steps10 U10 W10 batch10
  rw [mul_sum,sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [sum_mul,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact Finset.sum_congr rfl (fun v _ => validIdentity _ _)

lemma batchStart (a b t : ℕ) (f : ℤ → Op10) : batch10 a b t 0 f = f 0 := by
  let I := Fin (0*(a+b))
  have : IsEmpty I := by unfold I; rw [zero_mul];infer_instance
  let w : Word10 t (0*(a+b)) := fun _ => 0
  unfold batch10
  rw [sum_eq_single_of_mem w (mem_univ _)]
  · simp [score10,massZero,w]
  · intro s _ hs
    exact (hs (Subsingleton.elim s w)).elim

lemma sameAtZero (a b t n : ℕ) (g : ℕ → ℚ) : W10 a b t n g 0 = U10 a b t n g 0 := by
  simp only [W10,U10,batch10,LinearMap.sum_apply,Finset.sum_apply]
  apply sum_congr rfl
  intro u _
  unfold free10
  split
  · rfl
  · rename_i h
    simp [valid10,h]

-- The partition weights satisfy the same recurrence, obtained by
-- marking a part and removing one copy of it.
lemma sumParts {n : ℕ} (p : Nat.Partition n) :
    ∑ i ∈ Icc 1 n, p.parts.count i * i = n := by
  have sub : p.parts.toFinset ⊆ Icc 1 n := by
    intro i hi
    have h := Multiset.mem_toFinset.mp hi
    exact mem_Icc.mpr ⟨p.parts_pos h,Nat.Partition.le_of_mem_parts h⟩
  calc
    _ = ∑ i ∈ p.parts.toFinset, p.parts.count i * i := by
      symm
      apply sum_subset sub
      intro i _ hi
      rw [Multiset.count_eq_zero_of_notMem (fun h => hi (Multiset.mem_toFinset.mpr h)),zero_mul]
    _ = p.parts.sum := by rw [Finset.sum_multiset_count];simp
    _ = n := p.parts_sum

lemma centralPos {n : ℕ} (p : Nat.Partition n) : 0 < zLambda p := by
  apply Finset.prod_pos
  intro i hi
  exact Nat.mul_pos (pow_pos (mem_Icc.mp hi).1 _) (Nat.factorial_pos _)

lemma centralInsert {n i : ℕ} (hi : i ∈ Icc 1 n)
    {p : Nat.Partition n} {q : Nat.Partition (n-i)} (he : p.parts = i ::ₘ q.parts) :
    zLambda p = zLambda q * (p.parts.count i * i) := by
  let f (s : Multiset ℕ) (j : ℕ) := j^(s.count j)*Nat.factorial (s.count j)
  have eq : zLambda q = ∏ j ∈ Icc 1 n, f q.parts j := by
    apply Finset.prod_subset
    · intro j hj
      simp only [mem_Icc] at hj ⊢
      omega
    · intro j hj hn
      have h : j ∉ q.parts := fun hmem => hn (mem_Icc.mpr
        ⟨q.parts_pos hmem,Nat.Partition.le_of_mem_parts hmem⟩)
      simp [Multiset.count_eq_zero_of_notMem h]
  have rest : (∏ j ∈ (Icc 1 n).erase i, f p.parts j) =
      ∏ j ∈ (Icc 1 n).erase i, f q.parts j := by
    apply prod_congr rfl
    intro j hj
    unfold f
    rw [he, Multiset.count_cons_of_ne (mem_erase.mp hj).1]
  change (∏ j ∈ Icc 1 n, f p.parts j) = _
  rw [eq,← prod_erase_mul _ (f p.parts) hi,← prod_erase_mul _ (f q.parts) hi,rest]
  rw [mul_assoc]
  congr 1
  unfold f
  rw [he,Multiset.count_cons_self,pow_succ,Nat.factorial_succ]
  ring

variable {R13 : Type} [CommRing R13]

noncomputable def partitionTerm (c : ℚ →+* R13) (U : ℕ → R13) {n : ℕ} (p : Nat.Partition n) :=
  c ((1:ℚ) / (zLambda p:ℚ)) * (p.parts.map U).prod

noncomputable def partitionSum (c : ℚ →+* R13) (U : ℕ → R13) (n : ℕ) :=
  ∑ p : Nat.Partition n, partitionTerm c U p

lemma markedTerm (c : ℚ →+* R13) (U : ℕ → R13) {n i : ℕ} (hi : i ∈ Icc 1 n)
    {p : Nat.Partition n} {q : Nat.Partition (n-i)} (he : p.parts = i ::ₘ q.parts) :
    ((p.parts.count i * i : ℕ) : R13) * partitionTerm c U p = U i * partitionTerm c U q := by
  have hn : 0 < p.parts.count i * i := Nat.mul_pos (by rw [he]; simp) (mem_Icc.mp hi).1
  have hp : (zLambda q:ℚ) ≠ 0 := by exact_mod_cast (centralPos q).ne'
  have hc : ((p.parts.count i * i:ℕ):ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : ((p.parts.count i*i:ℕ):ℚ) * (1/(zLambda p:ℚ)) = 1/(zLambda q:ℚ) := by
    rw [centralInsert hi he,Nat.cast_mul (zLambda q)]
    field_simp
  have ee := congrArg c e
  rw [map_mul, map_natCast] at ee
  unfold partitionTerm
  rw [← mul_assoc,ee,he,Multiset.map_cons,Multiset.prod_cons]
  ring

lemma partRecurrence (c : ℚ →+* R13) (U : ℕ → R13) (n : ℕ) :
    (n:R13) * partitionSum c U n =
      ∑ i ∈ Icc 1 n, U i * partitionSum c U (n-i) := by
  have mark (p : Nat.Partition n) :
      (n:R13) * partitionTerm c U p =
      ∑ i ∈ Icc 1 n, ((p.parts.count i * i : ℕ) : R13) * partitionTerm c U p := by
    rw [← sum_mul,← Nat.cast_sum,sumParts]
  unfold partitionSum
  rw [mul_sum]
  simp_rw [mark]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  let W (p : Nat.Partition n) := ((p.parts.count i * i : ℕ) : R13) * partitionTerm c U p
  let e := Nat.Partition.partitionWithPartEquiv (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  calc
    _ = ∑ p ∈ univ.filter (fun p : Nat.Partition n => i ∈ p.parts), W p := by
      symm
      apply Finset.sum_subset (filter_subset _ _)
      intro p _ hn
      have hp : i ∉ p.parts := fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩)
      simp [W,Multiset.count_eq_zero_of_notMem hp]
    _ = ∑ p : {p : Nat.Partition n // i ∈ p.parts}, W p.val :=
      Finset.sum_subtype _ (fun p => by simp) W
    _ = _ := by
      rw [mul_sum]
      exact Fintype.sum_equiv e _ _ fun p => markedTerm c U hi
        (by rw [show (e p).parts = _ from Nat.Partition.partitionWithPartEquiv_apply_parts
          (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 p,Multiset.cons_erase p.property])

def spare10 (a b : ℕ) (w : Word10 t N) := t*(stripe N a b).card - mass10 w 0
noncomputable def reward10 (a b : ℕ) (g : ℕ → ℚ) (w : Word10 t N) :=
  if covered10 (cap10 N a b) w then g (spare10 a b w) else 0

lemma rewardStep (a b : ℕ) (u : Word10 t (a+b)) (v : Word10 t N) (g : ℕ → ℚ) :
    reward10 a b g (paste10 u v) = reward10 a b (valid10 (score10 b 1 u) g) v := by
  simp only [reward10,coveredStep]
  by_cases h : covered10 (cap10 N a b) v
  · simp only [h,true_and,ite_true]
    have hm := h 0
    rw [capacityZero] at hm
    rw [spare10,stripeStep,cardCombine,stripeBlock,massFront _ _ (Nat.zero_le _)]
    change _ = if 0 ≤ (spare10 a b v:ℤ)+score10 b 1 u then
      g ((spare10 a b v:ℤ)+score10 b 1 u).toNat else 0
    by_cases le : mass10 u 0 + mass10 v 0 ≤ t*(b+(stripe N a b).card)
    · have pos : 0 ≤ (spare10 a b v:ℤ)+score10 b 1 u := by
        unfold score10 spare10
        rw [one_mul]
        rw [mul_add] at le
        omega
      rw [ite_eq_left le,ite_eq_left pos]
      congr 1
      unfold spare10 score10
      rw [one_mul,mul_add]
      omega
    · have neg : ¬0 ≤ (spare10 a b v:ℤ)+score10 b 1 u := by
        unfold score10 spare10
        rw [one_mul]
        rw [mul_add] at le
        omega
      rw [ite_eq_right le,ite_eq_right neg]
  · simp [h]

lemma walkValue (a b t n : ℕ) (g : ℕ → ℚ) :
    ((steps10 a b t)^n) g 0 =
      ∑ w : Word10 t (n*(a+b)), reward10 a b g w := by
  induction n generalizing g with
  | zero =>
    let I := Fin (0*(a+b))
    have : IsEmpty I := by unfold I;rw [zero_mul];infer_instance
    let w : Word10 t (0*(a+b)) := fun _ => 0
    rw [sum_eq_single_of_mem w (mem_univ _)]
    · have h : covered10 (cap10 (0*(a+b)) a b) w := by
        intro i
        simp [mass10,w]
      have z : stripe (0*(a+b)) a b = ∅ := Subsingleton.elim _ _
      rw [reward10,ite_eq_left h,spare10,z]
      simp
    · intro s _ hs
      exact (hs (Subsingleton.elim s w)).elim
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp,ih,Nat.succ_mul n (a+b),add_comm (n*(a+b)),
      ← Equiv.sum_comp (words10 t (a+b) (n*(a+b))),Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro v _
    change _ = ∑ u, reward10 a b g (paste10 u v)
    simp_rw [rewardStep]
    by_cases ok : covered10 (cap10 (n*(a+b)) a b) v
    · simp only [reward10,ok,ite_true,steps10,LinearMap.sum_apply,Finset.sum_apply]
    · simp [reward10,ok]

def zero10 (j : ℕ) : ℚ := if j = 0 then 1 else 0

noncomputable def catCount (a b t n : ℕ) : ℚ :=
  ehrhartCount (matroidPolytope (catalanMatroid n a b)) t

noncomputable def uniCount (a b t n : ℕ) : ℚ :=
  ehrhartCount (matroidPolytope (uniformMatroid (n*b) (n*(a+b)))) t

lemma catEvaluation (ht : 0 < t) (a b n : ℕ) :
    ((steps10 a b t)^n) zero10 0 = catCount a b t n := by
  rw [walkValue,catCount]
  change _ = (ehrhartCount (matroidPolytope (blocks (n*(a+b)) a b)) t : ℚ)
  rw [gridCount (rankBlocks _ _ _) ht,← sum_boole]
  apply sum_congr rfl
  intro w _
  by_cases h : covered10 (cap10 (n*(a+b)) a b) w
  · have hm := h 0
    rw [capacityZero] at hm
    have e : spare10 a b w = 0 ↔ exact10 (cap10 (n*(a+b)) a b) w := by
      unfold exact10 spare10
      rw [capacityZero,and_iff_right h]
      omega
    rw [reward10,ite_eq_left h,zero10]
    simp only [e]
  · simp [reward10,exact10,h]

lemma uniEvaluation (ht : 0 < t) (a b n : ℕ) :
    U10 a b t n zero10 = uniCount a b t n • zero10 := by
  have hk : n*b ≤ n*(a+b) := Nat.mul_le_mul_left n (Nat.le_add_left _ _)
  funext j
  rw [U10,batch10,uniCount,gridCount (rankUniform hk) ht,← sum_boole,Pi.smul_apply,
    smul_eq_mul,sum_mul]
  simp only [LinearMap.sum_apply,Finset.sum_apply]
  apply sum_congr rfl
  intro w _
  have ok : exact10 (fun _ => n*b) w ↔ mass10 w 0 = t*(n*b) :=
    ⟨fun h => h.2,fun e => ⟨fun k => (massLe w k).trans e.le,e⟩⟩
  by_cases eq : mass10 w 0 = t*(n*b)
  · have e : score10 b n w = 0 := by unfold score10;omega
    rw [ite_eq_left (ok.mpr eq),one_mul,e,free10,ite_eq_left le_rfl,validZero]
    rfl
  · rw [ite_eq_right (mt ok.mp eq),zero_mul,free10]
    split
    · rename_i h
      have p : 0 < score10 b n w := by unfold score10 at *;omega
      change (if 0 ≤ (j:ℤ)+score10 b n w then zero10 ((j:ℤ)+score10 b n w).toNat else 0) = 0
      rw [ite_eq_left (by omega),zero10,ite_eq_right (by omega)]
    · rfl

lemma countEquation (ht : 0 < t) (a b n : ℕ) :
    (n:ℚ)*catCount a b t n =
      ∑ i ∈ Icc 1 n, uniCount a b t i * catCount a b t (n-i) := by
  have hU : U10 a b t 0 = 1 := by
    rw [U10,batchStart,free10,ite_eq_left le_rfl,validZero]
  have hW : W10 a b t 0 = 1 := (batchStart _ _ _ valid10).trans validZero
  have e := (rowAt 0 (steps10 a b t) (U10 a b t) (W10 a b t)
    hU hW (opStep10 a b t) (sameAtZero a b t) n zero10).symm
  rw [catEvaluation ht,succ_nsmul,nsmul_eq_mul,rowSum] at e
  simp only [LinearMap.sum_apply,Finset.sum_apply,mul_apply_eq_comp,uniEvaluation ht,
    map_smul,Pi.smul_apply,smul_eq_mul,catEvaluation ht] at e
  have hz : uniCount a b t 0 = 1 := by
    have z := congrArg (fun T : Op10 => T zero10 0) hU
    simp only [uniEvaluation ht,Pi.smul_apply,smul_eq_mul] at z
    simpa [zero10] using z
  have part : range (n+1) = insert 0 (Icc 1 n) := by
    ext i
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [part,sum_insert (by simp),hz,one_mul,Nat.sub_zero] at e
  exact add_left_cancel ((add_comm _ _).trans e)

lemma countResult (ht : 0 < t) (a b n : ℕ) :
    catCount a b t n = partitionSum (RingHom.id ℚ) (uniCount a b t) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      rw [← catEvaluation ht]
      simp [partitionSum,partitionTerm,zLambda,zero10]
    have hn : (n:ℚ) ≠ 0 := by exact_mod_cast h
    apply mul_left_cancel₀ hn
    rw [countEquation ht,partRecurrence]
    apply sum_congr rfl
    intro i hi
    rw [ih (n-i) (by have := mem_Icc.mp hi;omega)]

theorem prove_claim_10 : Audit.A1640.claim_10 := by
  intro n a b t _ _ _ ht
  exact countResult ht a b n

end Sub.S8419
