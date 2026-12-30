import Audit.A3591
import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11330

open Audit.A3591 Finset


variable {V W : Type} {n m r s : ℕ}

def potential (A : SgM V) : Prop :=
  ∃ f : V → ℝ, (∀ i, f i ≠ 0) ∧ ∀ i j, A i j ≠ 0 → f i * A i j = f j

lemma balanced {A : SgM V} (h : potential A) : sgBalanced A := by
  obtain ⟨f,hf,he⟩ := h
  intro k v hv
  have walk (l : ℕ) (hl : l ≤ k) : f (v 0) * sgProd A l v = f (v l) := by
    induction l with
    | zero => simp [sgProd]
    | succ l ih =>
      unfold sgProd
      rw [prod_range_succ, ← mul_assoc]
      exact (congrArg (· * A (v l) (v (l+1))) (ih (by omega))).trans
        (he _ _ (hv.2.2.2 l hl))
  apply mul_left_cancel₀ (hf (v 0))
  rw [walk k le_rfl, hv.2.1, mul_one]

lemma prod_balanced [DecidableEq V] [DecidableEq W] {A : SgM V} {B : SgM W}
    (ha : potential A) (hb : potential B) : sgBalanced (sgCartesian A B) := by
  obtain ⟨f,hf,h⟩ := ha
  obtain ⟨g,hg,l⟩ := hb
  apply balanced
  refine ⟨fun x => f x.1 * g x.2, fun x => mul_ne_zero (hf _) (hg _), ?_⟩
  rintro ⟨i,j⟩ ⟨k,t⟩
  by_cases e : i = k
  · subst k
    simp only [sgCartesian, Matrix.of_apply, ite_true]
    intro nz
    rw [mul_assoc,l _ _ nz]
  · by_cases d : j = t
    · subst t
      simp only [sgCartesian, Matrix.of_apply, ite_eq_right e, ite_true]
      intro nz
      rw [mul_right_comm,h _ _ nz]
    · simp [sgCartesian,e,d]

lemma restrict_balanced {A : SgM V} {B : SgM W} (f : V → W) (hf : Function.Injective f)
    (ha : ∀ i j, B (f i) (f j) = A i j) (hb : sgBalanced B) : sgBalanced A := by
  intro k v hv
  have h : sgCycle B k (f ∘ v) :=
    ⟨hv.1,congrArg f hv.2.1, fun _ hi _ hj e => hv.2.2.1 hi hj (hf e), by
      intro i hi
      exact
        (show B (f (v i)) (f (v (i+1))) ≠ 0 by rw [ha]; exact hv.2.2.2 _ hi)⟩
  simpa only [sgProd,Function.comp_apply,ha] using hb _ _ h

lemma first [DecidableEq V] [DecidableEq W] {A : SgM V} {B : SgM W}
    (ha : sgGraph A) (hb : sgGraph B) (t : W) (h : sgBalanced (sgCartesian A B)) :
    sgBalanced A := by
  refine restrict_balanced (fun i => (i,t)) (by intro i j e; exact congrArg Prod.fst e) ?_ h
  intro i j
  by_cases e : i = j
  · subst j; simp [sgCartesian,ha.1,hb.1]
  · simp [sgCartesian,e]

lemma second [DecidableEq V] [DecidableEq W] {A : SgM V} {B : SgM W}
    (t : V) (h : sgBalanced (sgCartesian A B)) : sgBalanced B := by
  refine restrict_balanced (fun i => (t,i)) (by intro i j e; exact congrArg Prod.snd e) ?_ h
  intro i j; simp [sgCartesian]

def idx (hn : 0 < n) (i : ℕ) : Fin n := ⟨i % n, Nat.mod_lt _ hn⟩

lemma idx_val (hn : 0 < n) (i : Fin n) : idx hn i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

lemma idx_end (hn : 0 < n) : idx hn n = idx hn 0 := by
  ext; simp [idx]

lemma consecutive (hn : 0 < n) (i j : Fin n) :
    j = idx hn (i.val+1) ↔ i.val + 1 = j.val ∨ i.val+1 = n ∧ j.val = 0 := by
  rw [Fin.ext_iff]
  by_cases h : i.val+1 = n
  · simp [idx,h]; omega
  · simp [idx,Nat.mod_eq_of_lt (by omega : i.val + 1 < n),h,eq_comm]

lemma step_symm {A : SgM V} (ha : sgGraph A) (f : V → ℝ) {i j : V}
    (nz : A j i ≠ 0) (e : f i * A i j = f j) : f j * A j i = f i := by
  rw [← e,ha.2.1 i j,mul_assoc]
  rcases ha.2.2 j i with h|h|h
  · contradiction
  · simp [h]
  · simp [h]

lemma chain {A : SgM (Fin n)} (hn : 0 < n) (ha : sgGraph A)
    (hnz : ∀ i j : Fin n, i.val+1 = j.val → A i j ≠ 0)
    (edges : ∀ i j : Fin n, A i j ≠ 0 →
      i.val+1 = j.val ∨ j.val+1 = i.val ∨
      ((i.val+1=n ∧ j.val=0) ∨ (j.val+1=n ∧ i.val=0)) ∧ sgProd A n (idx hn) = 1) :
    potential A := by
  let f := fun i : Fin n => sgProd A i.val (idx hn)
  have forward (i j : Fin n) (e : i.val+1 = j.val) : f i * A i j = f j := by
    unfold f sgProd
    conv => rhs; rw [← e,prod_range_succ]
    rw [idx_val,e,idx_val]
  have closing (i j : Fin n) (e : i.val+1=n ∧ j.val=0)
      (hc : sgProd A n (idx hn) = 1) : f i * A i j = f j := by
    have hz : idx hn n = j := (idx_end hn).trans (by rw [← e.2,idx_val])
    unfold f sgProd
    unfold sgProd at hc
    rw [show range n = range (i.val+1) by rw [e.1],prod_range_succ,idx_val,e.1,hz] at hc
    simpa only [e.2,range_zero,prod_empty] using hc
  refine ⟨f, ?_, ?_⟩
  · intro i
    apply prod_ne_zero_iff.mpr
    intro k hk
    have h := mem_range.mp hk
    apply hnz
    simp only [idx,Nat.mod_eq_of_lt (show k < n by omega),
      Nat.mod_eq_of_lt (show k+1 < n by omega)]
  · intro i j h
    rcases edges i j h with e|e|⟨e|e,hc⟩
    · exact forward i j e
    · exact step_symm ha f h (forward j i e)
    · exact closing i j e hc
    · exact step_symm ha f h (closing j i e hc)

lemma path {A : SgM (Fin n)} (h : sgPath A r) : potential A := by
  obtain ⟨hn,_,ha,_,he⟩ := h
  refine chain hn ha ?_ ?_
  · intro i j e hh
    have t := he i j
    simp [hh,sgNext,e,show j.val+1 ≠ i.val by omega] at t
  · intro i j h
    by_cases p : i.val+1 = j.val
    · exact .inl p
    by_cases q : j.val+1 = i.val
    · exact .inr (.inl q)
    have t := he i j
    simp [sgNext,p,q,h] at t

lemma ring_edges {A : SgM (Fin n)} (h : sgRing A r) (hn : 0 < n) (i j : Fin n) :
    A i j ≠ 0 ↔ j = idx hn (i.val+1) ∨ i = idx hn (j.val+1) := by
  rw [consecutive,consecutive,← abs_ne_zero, h.2.2.2.2]
  unfold sgNext
  split_ifs <;> norm_num <;> omega

lemma ring_data {A : SgM (Fin n)} (h : sgRing A r) (hn : 0 < n) :
    sgCycle A n (idx hn) ∧ (sgProd A n (idx hn) = 1 ↔ Even r) := by
  have hc : sgCycle A n (idx hn) := by
    refine ⟨h.1,idx_end hn,?_,?_⟩
    · intro i hi j hj e
      have eq := congrArg Fin.val e
      change i < n at hi
      change j < n at hj
      simpa only [idx,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using eq
    · intro i hi
      apply (ring_edges h hn _ _).mpr
      exact .inl (by simp [idx,Nat.mod_eq_of_lt hi])
  let b : Fin n → Fin n → ℝ := fun i j =>
    if j = idx hn (i.val+1) ∧ A i j = -1 then 1 else 0
  have both (i j : Fin n) :
      (if A i j = -1 then (1:ℝ) else 0) = b i j + b j i := by
    have hg := h.1
    dsimp [b]
    rw [h.2.2.1.2.1 j i]
    by_cases e : A i j = -1
    · have hor := (ring_edges h hn i j).mp (by rw [e]; norm_num)
      have dis : ¬(j = idx hn (i.val+1) ∧ i = idx hn (j.val+1)) := by
        rw [consecutive,consecutive]; omega
      rcases hor with k|k
      · rw [ite_eq_left e, ite_eq_left ⟨k,e⟩, ite_eq_right (fun q => dis ⟨k,q.1⟩),add_zero]
      · rw [ite_eq_left e, ite_eq_right (fun q => dis ⟨q.1,k⟩), ite_eq_left ⟨k,e⟩,zero_add]
    · simp [e]
  let Q := fun i : ℕ => A (idx hn i) (idx hn (i+1)) = -1
  have row (i : Fin n) : (∑ j, b i j) = if Q i.val then (1:ℝ) else 0 := by
    simp [b,Q,ite_and,idx_val]
  have count : ((range n).filter Q).card = r := by
    have rev : (∑ i, ∑ j, b j i) = ∑ i, ∑ j, b i j := sum_comm
    have k := h.2.2.2.1
    simp only [sgNegEdges,both,sum_add_distrib,rev,row] at k
    rw [Fin.sum_univ_eq_sum_range (fun i => if Q i then (1:ℝ) else 0),← sum_filter] at k
    simp only [sum_const,nsmul_eq_mul,mul_one] at k
    exact_mod_cast (show (((range n).filter Q).card : ℝ) = r by linarith)
  refine ⟨hc,?_⟩
  rw [← sgEven,← count,sgProd,← prod_const,prod_filter]
  apply Iff.of_eq
  apply congrArg (· = (1:ℝ))
  refine prod_congr rfl fun i hi => ?_
  rcases h.2.2.1.2.2 (idx hn i) (idx hn (i+1)) with e|e|e
  · exact (hc.2.2.2 _ (mem_range.mp hi) e).elim
  · norm_num [e]
  · simp [e]

lemma ring_potential {A : SgM (Fin n)} (h : sgRing A r) (p : Even r) : potential A := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) h.1
  refine chain hn h.2.2.1 ?_ ?_
  · intro i j e
    exact (ring_edges h hn i j).mpr (.inl ((consecutive hn i j).mpr (.inl e)))
  · intro i j e
    have k := (ring_edges h hn i j).mp e
    rw [consecutive,consecutive] at k
    have hc := (ring_data h hn).2.mpr p
    tauto

lemma ring_parity {A : SgM (Fin n)} (h : sgRing A r) (b : sgBalanced A) : Even r := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) h.1
  exact (ring_data h hn).2.mp (b _ _ (ring_data h hn).1)


theorem prove_claim_70 : Audit.A3591.claim_70 := by
  -- The paper works with simple graphs (L73). A cycle has at least three vertices, and a path can be a singleton.
  intro m n r s A B a b
  refine ⟨fun h => ring_parity a ?_,fun e => prod_balanced (ring_potential a e) (path b)⟩
  exact first a.2.2.1 b.2.2.1 ⟨0,b.1⟩ h

theorem prove_claim_71 : Audit.A3591.claim_71 := by
  -- Both cycles have at least three vertices as the paper assumes simple graphs (L73).
  intro m n r s A B a b
  constructor
  · intro h
    exact ⟨ring_parity a (first a.2.2.1 b.2.2.1 ⟨0,by have := b.1; omega⟩ h),
      ring_parity b (second ⟨0,by have := a.1; omega⟩ h)⟩
  · exact fun e => prod_balanced (ring_potential a e.1) (ring_potential b e.2)

theorem prove_claim_68 : Audit.A3591.claim_68 := by
  -- [REPAIR] For the non-product example m,n must both be at least 2. With a singleton factor the grid is a path, so every signing is balanced. The product assertion covers all positive sizes.
  constructor
  · exact fun _ _ _ _ _ _ a b => prod_balanced (path a) (path b)
  intro m n hm hn
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  let c : Fin n := ⟨0,by omega⟩
  let d : Fin n := ⟨1,by omega⟩
  let adj : Fin m × Fin n → Fin m × Fin n → Prop := fun i j =>
    (i.2 = j.2 ∧ (i.1.val+1 = j.1.val ∨ j.1.val+1 = i.1.val)) ∨
    (i.1 = j.1 ∧ (i.2.val+1 = j.2.val ∨ j.2.val+1 = i.2.val))
  classical
  let G : SgM (Fin m × Fin n) := Matrix.of fun i j =>
    if adj i j then (if i.2 = c ∧ j.2 = c then (-1:ℝ) else 1) else 0
  refine ⟨G, ⟨?_,?_,?_⟩, ?_, ?_⟩
  · intro i; simp [G,adj]
  · intro i j
    have eq : adj i j = adj j i := by
      apply propext; unfold adj; simp only [eq_comm (a:=j.2) (b:=i.2),eq_comm (a:=j.1) (b:=i.1)]; tauto
    simp only [G,Matrix.of_apply,eq,and_comm]
  · intro i j
    simp only [G,Matrix.of_apply,sgEntry,sgSign]
    split_ifs <;> simp
  · intro h
    let v : ℕ → Fin m × Fin n
      | 1 => (b,c)
      | 2 => (b,d)
      | 3 => (a,d)
      | _ => (a,c)
    have hc : sgCycle G 4 v := by
      refine ⟨by decide,rfl,?_,?_⟩
      · intro i hi j hj eq
        change i < 4 at hi
        change j < 4 at hj
        interval_cases i <;> interval_cases j <;> norm_num [v,a,b,c,d,Fin.ext_iff] at eq <;> rfl
      · intro i hi
        interval_cases i <;> norm_num [v,G,adj,a,b,c,d,Fin.ext_iff]
    have z := h 4 v hc
    norm_num [sgProd,prod_range_succ,v,G,adj,a,b,c,d,Fin.ext_iff] at z
  · intro i j
    simp only [G,Matrix.of_apply,adj,sgNext,Fin.ext_iff]
    split_ifs <;> first | omega | norm_num

end Sub.S11330
