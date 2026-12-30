import Mathlib
import Audit.A2694

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11070

open Audit.A2694 Finset
open scoped Classical

theorem knKeep {F : Formula} {U : Clause} {l : Lit} (hl : l ∈ U) :
    l ∈ nextUP F U := mem_union.mpr (.inl hl)

theorem knStep {F : Formula} {U D : Clause} {l : Lit} (hd : D ∈ F) (hl : l ∈ D)
    (h : ∀ j ∈ D, j ≠ l → j ∈ U) : negLit l ∈ nextUP F U := by
  refine mem_union.mpr (.inr (mem_biUnion.mpr ⟨D, hd, mem_image.mpr ⟨l, ?_, rfl⟩⟩))
  exact mem_filter.mpr ⟨hl, fun j hj => h j (mem_erase.mp hj).2 (mem_erase.mp hj).1⟩

theorem knOne {F : Formula} {U : Clause} {l : Lit} (hd : ({l} : Clause) ∈ F) :
    negLit l ∈ nextUP F U :=
  knStep hd (mem_singleton_self _) fun _ hj h => (h (mem_singleton.mp hj)).elim

theorem knThree {F : Formula} {U : Clause} {a b c : Lit}
    (hd : ({a,b,c} : Clause) ∈ F) (ha : a ∈ U) (hb : b ∈ U) :
    negLit c ∈ nextUP F U := by
  refine knStep hd (by simp) ?_
  intro j hj h
  simp only [mem_insert, mem_singleton] at hj
  rcases hj with rfl | rfl | h'
  · exact ha
  · exact hb
  · exact (h h').elim

theorem knFirst {F : Formula} {U : Clause} {a b c : Lit}
    (hd : ({negLit a,b,c} : Clause) ∈ F) (hb : b ∈ U) (hc : c ∈ U) :
    a ∈ nextUP F U := by
  have h := knStep (l := negLit a) (U := U) hd (mem_insert_self _ _) (by
    intro j hj h
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with h' | rfl | rfl
    · exact (h h').elim
    · exact hb
    · exact hc)
  have he : negLit (negLit a) = a := by simp [negLit]
  rwa [he] at h

theorem knAfter {F : Formula} {U : Clause} {a b : Lit}
    (hd : ({a,b} : Clause) ∈ F) (hne : a ≠ b)
    (ha : a ∈ nextUP F (nextUP F (nextUP F U)))
    (hb : b ∈ nextUP F (nextUP F (nextUP F U))) : conflictUP F U := by
  have hcnt : 2 ≤ countOccurs F := by
    have h2 : ({a,b} : Clause).card = 2 := by simp [hne]
    exact h2 ▸ (Finset.single_le_sum (f := fun D : Clause => D.card)
      (fun _ _ => Nat.zero_le _) hd)
  have hkeep (m : ℕ) (D : Clause) : D ⊆ (nextUP F)^[m] D := by
    induction m with
    | zero => exact Subset.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun _ h => knKeep (ih h)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 3 ≤ countOccurs F + 1 by omega)
  refine Or.inl ⟨{a,b}, hd, ?_⟩
  unfold afterUP
  rw [hm, Nat.add_comm, Function.iterate_add_apply]
  refine Finset.Subset.trans ?_ (hkeep m _)
  exact insert_subset ha (singleton_subset_iff.mpr hb)

def knDif (u v : ℕ) := (List.range 7).filter (fun i => u.testBit i != v.testBit i)

def knRows (s u v t : ℕ) (d : List ℕ) : List Clause :=
  let z := d.zipIdx t
  ((z.map (fun p => (p.2,true))).toFinset) ::
    (z.flatMap fun p => (List.range s).flatMap fun k =>
      let x := litX s u p.1 k
      let y := litX s v p.1 k
      let a : Lit := (p.2,false)
      [{a,x,negLit y},{a,negLit x,y}])

theorem knPut (s u v : ℕ) (st : ℕ × List Clause) (D : Clause)
    (h : D ∈ knRows s u v (st.1+1) (knDif u v) ∨ D ∈ st.2) :
    D ∈ (pairCNF s st (u,v)).2 := by
  unfold pairCNF
  dsimp only
  split
  · rw [List.mem_append, List.mem_append]
    exact h.imp_left Or.inr
  · exact List.mem_append.mpr h

theorem knFold (s : ℕ) (ps : List (ℕ × ℕ)) (st : ℕ × List Clause) (D : Clause)
    (h : D ∈ st.2) : D ∈ (ps.foldl (pairCNF s) st).2 := by
  induction ps generalizing st with
  | nil => exact h
  | cons p ps ih =>
    obtain ⟨u,v⟩ := p
    exact ih _ (knPut s u v st D (.inr h))

theorem knFoldPair (s u v : ℕ) (ps : List (ℕ × ℕ)) (st : ℕ × List Clause)
    (h : (u,v) ∈ ps) :
    ∃ t, ∀ D ∈ knRows s u v t (knDif u v), D ∈ (ps.foldl (pairCNF s) st).2.toFinset := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp h
  rw [List.foldl_append, List.foldl_cons]
  refine ⟨(l.foldl (pairCNF s) st).1+1, fun D hD => List.mem_toFinset.mpr ?_⟩
  exact knFold _ _ _ _ (knPut _ _ _ _ _ (.inl hD))

theorem knPair (s u v : ℕ) (hu : u < v) (hv : v < 128) :
    ∃ t, ∀ D ∈ knRows s u v t (knDif u v), D ∈ phi7sb s := by
  unfold phi7sb
  apply knFoldPair
  exact List.mem_flatMap.mpr ⟨u,List.mem_range.mpr (hu.trans hv),
    List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_range.mpr hv, decide_eq_true hu⟩, rfl⟩⟩

theorem knInit {s a : ℕ} (ha : a = 4 ∨ a = 5 ∨ a = 6) :
    ({litX s 3 a 1} : Clause) ∈ phi7sb s := by
  unfold phi7sb
  refine List.mem_toFinset.mpr (knFold _ _ _ _ (List.mem_append.mpr (.inl ?_)))
  rcases ha with rfl | rfl | rfl <;> simp [init19]

theorem knRowsPos {s u v t : ℕ} {d : List ℕ}
    (h : ∀ D ∈ knRows s u v t d, D ∈ phi7sb s) :
    ((d.zipIdx t).map (fun p => (p.2,true))).toFinset ∈ phi7sb s :=
  h _ List.mem_cons_self

theorem knRowsBoth {s u v t j z : ℕ} {d : List ℕ} (hs : 1 < s)
    (h : ∀ D ∈ knRows s u v t d, D ∈ phi7sb s) (hj : (j,z) ∈ d.zipIdx t) :
    ({negLit (z,true), litX s u j 1, negLit (litX s v j 1)} : Clause) ∈ phi7sb s ∧
    ({negLit (z,true), negLit (litX s u j 1), litX s v j 1} : Clause) ∈ phi7sb s := by
  constructor
  · refine h _ (List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨(j,z), hj, ?_⟩)))
    exact List.mem_flatMap.mpr ⟨1, List.mem_range.mpr hs, List.mem_cons_self⟩
  · refine h _ (List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨(j,z), hj, ?_⟩)))
    exact List.mem_flatMap.mpr ⟨1, List.mem_range.mpr hs,
      List.mem_cons.mpr (.inr List.mem_cons_self)⟩

theorem knForced {s u a : ℕ} (hs : 1 < s) (hu : 3 < u) (hu' : u < 128)
    (ha : a = 4 ∨ a = 5 ∨ a = 6) (hd : knDif 3 u = [a]) (U : Clause) :
    negLit (litX s u a 1) ∈ nextUP (phi7sb s) (nextUP (phi7sb s) U) := by
  obtain ⟨t, ht⟩ := knPair s 3 u hu hu'
  rw [hd] at ht
  have hp : ({(t,true)} : Clause) ∈ phi7sb s := by
    simpa only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using knRowsPos ht
  have hrow := (knRowsBoth (j := a) (z := t) hs ht (by simp)).2
  exact knThree hrow (knOne hp) (knOne (knInit ha))

theorem knRat {s u v a b : ℕ} (hs : 1 < s) (hu : 3 < u) (huv : u < v) (hv : v < 128)
    (ha : a = 4 ∨ a = 5 ∨ a = 6) (hb : b = 4 ∨ b = 5 ∨ b = 6)
    (hdu : knDif 3 u = [a]) (hdv : knDif 3 v = [b]) (hd : knDif u v = [a,b]) :
    ratAt (phi7sb s) {litX s u b 1, litX s v a 1} := by
  obtain ⟨t, ht⟩ := knPair s u v huv hv
  rw [hd] at ht
  have hp : ({(t,true), (t+1,true)} : Clause) ∈ phi7sb s := by
    simpa only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using knRowsPos ht
  have hra := (knRowsBoth (j := a) (z := t) hs ht (by simp)).2
  have hrb := (knRowsBoth (j := b) (z := t+1) hs ht (by simp)).1
  refine ⟨litX s u b 1, mem_insert_self _ _, ?_⟩
  intro D _ _
  let U := ({litX s u b 1, litX s v a 1} : Clause) ∪ D.erase (negLit (litX s u b 1))
  have h1 : litX s u b 1 ∈ U := mem_union.mpr (.inl (mem_insert_self _ _))
  have h2 : litX s v a 1 ∈ U :=
    mem_union.mpr (.inl (mem_insert_of_mem (mem_singleton_self _)))
  apply knAfter hp (by simp)
  · exact knFirst hra (knForced hs hu (huv.trans hv) ha hdu U) (knKeep (knKeep h2))
  · exact knFirst hrb (knKeep (knKeep h1)) (knForced hs (hu.trans huv) hv hb hdv U)

-- [REPAIR] L546 and L570 index z by unequal coordinates. Only different high bits can support a difference of exactly s, so the encoding uses differing bits, with z requiring equal low labels.
-- [REPAIR] L750-754 use the printed coordinates 5,6,7. Subtract one for indexing in phi7sb. A three-round unit propagation conflict suffices for every resolvent at the chosen pivot.
theorem prove_claim_43 : claim_43 := by
  intro s hs
  have hs' : 1 < s := by omega
  refine ⟨?_, ?_, ?_⟩
  · apply knRat hs' <;> decide
  · apply knRat hs' <;> decide
  · rw [Finset.pair_comm]
    apply knRat hs' <;> decide

noncomputable def colFwd {s : ℕ} (i : Fin s) : ℝ := i.val / (s : ℝ)

noncomputable def codeFwd {d s : ℕ} (x : VecR d) (u : KNode d s) : KWord d :=
  fun i => ⟨((⌊x i - colFwd (u i).2⌋ - (u i).1.val) % 2).toNat, by omega⟩

def repFwd {d s : ℕ} (a : VecR d) (u : KNode d s) : Prop :=
  ∀ i, ∃ z : ℤ, z % 2 = (u i).1.val ∧ a i = colFwd (u i).2 + z

theorem bijectFwd {d s : ℕ} {K : Finset (KNode d s)}
    (hk : isK K) (hc : K.card = 2^d) (x : VecR d) :
    Function.Bijective (fun u : K => codeFwd x u.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [KWord, hc]⟩
  intro u v h
  apply Subtype.ext
  by_contra hne
  obtain ⟨i, hi, hcol⟩ := (hk u.val u.property v.val v.property hne).1
  have he := congrArg Fin.val (congrFun h i)
  simp only [codeFwd, hcol] at he
  omega

theorem tilesFwd {d s : ℕ} {K : Finset (KNode d s)}
    (hk : isK K) (hc : K.card = 2^d) :
    tiles {a | ∃ u : K, repFwd a u.val} := by
  intro x
  obtain ⟨u, hu⟩ := (bijectFwd hk hc x).surjective (0 : KWord d)
  let z : VecZ d := fun i => ⌊x i - colFwd (u.val i).2⌋
  let a : VecR d := fun i => colFwd (u.val i).2 + z i
  refine ⟨a, ⟨⟨u, ?_⟩, ?_⟩, ?_⟩
  · intro i
    refine ⟨z i, ?_, rfl⟩
    have he := congrArg Fin.val (congrFun hu i)
    change ((z i - (u.val i).1.val) % 2).toNat = 0 at he
    omega
  · intro i
    change colFwd (u.val i).2 + (z i : ℝ) ≤ x i ∧ x i < colFwd (u.val i).2 + z i + 1
    have h := Int.floor_eq_iff.mp (show ⌊x i - colFwd (u.val i).2⌋ = z i from rfl)
    constructor <;> linarith
  · rintro b ⟨⟨v, hv⟩, hxb⟩
    have he (i : Fin d) :
        ⌊x i - colFwd (v.val i).2⌋ % 2 = (v.val i).1.val ∧
        b i = colFwd (v.val i).2 + ⌊x i - colFwd (v.val i).2⌋ := by
      obtain ⟨w, hw, hb⟩ := hv i
      have hf : ⌊x i - colFwd (v.val i).2⌋ = w := by
        rw [Int.floor_eq_iff]
        constructor <;> linarith [hxb i]
      rw [hf]
      exact ⟨hw, hb⟩
    have hvu : v = u := by
      apply (bijectFwd hk hc x).injective
      rw [hu]
      funext i
      apply Fin.ext
      change ((⌊x i - colFwd (v.val i).2⌋ - (v.val i).1.val) % 2).toNat = 0
      have hi := (he i).1
      omega
    subst v
    exact funext fun i => (he i).2

theorem floorFwd {s : ℕ} (hs : 1 ≤ s) (u : Fin s) (z : ℤ) : ⌊colFwd u + z⌋ = z := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s from hs)
  have hc : colFwd u < 1 := (div_lt_one hs').mpr (by exact_mod_cast u.isLt)
  have hn : 0 ≤ colFwd u := by unfold colFwd; positivity
  rw [Int.floor_eq_iff]
  constructor <;> linarith

theorem freeFwd {d s : ℕ} {K : Finset (KNode d s)} (hs : 1 ≤ s) (hk : isK K) :
    freeT {a | ∃ u : K, repFwd a u.val} := by
  rintro a ⟨u, hu⟩ b ⟨v, hv⟩ ⟨i, hi, ho⟩
  have he (j : Fin d) (hj : j ≠ i) : u.val j = v.val j := by
    obtain ⟨z, hz, hza⟩ := hu j
    obtain ⟨w, hw, hwb⟩ := hv j
    have h := ho j hj
    rw [hza, hwb] at h
    have hzw : z = w := by
      rw [← floorFwd hs (u.val j).2 z, h, floorFwd]
      exact hs
    subst w
    refine Prod.ext (Fin.ext (by omega)) (Fin.ext ?_)
    have hc := add_right_cancel h
    have hs' : (s : ℝ) ≠ 0 := by positivity
    have hc' := (div_left_inj₀ hs').mp hc
    exact_mod_cast hc'
  by_cases huv : u.val = v.val
  · obtain ⟨z, hz, hza⟩ := hu i
    obtain ⟨w, hw, hwb⟩ := hv i
    rw [huv] at hz hza
    rw [hza, hwb, add_sub_add_left_eq_sub] at hi
    have hi' : |z - w| = 1 := by exact_mod_cast hi
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hi' with hh | hh <;> omega
  · obtain ⟨j, l, hjl, hj, hl⟩ := (hk u.val u.property v.val v.property huv).2
    by_cases hji : j = i
    · exact hl (he l (hji ▸ Ne.symm hjl))
    · exact hj (he j hji)

theorem packForward {d s : ℕ} (_hd : 1 ≤ d) (hs : 1 ≤ s) (h : kFull d s) :
    ∃ T : Set (VecR d), perFree T ∧ sDiscrete s T := by
  obtain ⟨K, hk, hc⟩ := h
  refine ⟨{a | ∃ u : K, repFwd a u.val}, ⟨tilesFwd hk hc, ?_, freeFwd hs hk⟩, ?_⟩
  · rintro a ⟨u, hu⟩ w
    refine ⟨u, ?_⟩
    intro i
    obtain ⟨z, hz, ha⟩ := hu i
    refine ⟨z + 2 * w i, by omega, ?_⟩
    unfold evenShift
    rw [ha]
    push_cast
    ring
  · intro j
    refine ⟨univ.image (colFwd (s := s)), card_image_le.trans (by simp), ?_⟩
    rintro a ⟨u, hu⟩
    obtain ⟨z, _, ha⟩ := hu j
    exact ⟨colFwd (u.val j).2, mem_image_of_mem _ (mem_univ _), z, ha⟩

def koNode (x : ℕ) : KNode 8 2 := fun j =>
  (if x.testBit (2*j.val+1) then 1 else 0, if x.testBit (2*j.val) then 1 else 0)

theorem koAMask {k : ℕ} (hk : Nat.testBit 21845 k = true) :
    ∃ i : Fin 8, k = 2 * i.val := by
  have hkr : k < 16 := by
    by_contra! h
    have hl : (21845 : ℕ) < 2 ^ k :=
      lt_of_lt_of_le (by decide : 21845 < (2 : ℕ) ^ 16)
        (Nat.pow_le_pow_right (by decide) h)
    rw [Nat.testBit_eq_false_of_lt hl] at hk
    contradiction
  have hs : ∀ j : Fin 16, Nat.testBit 21845 j.val = true →
      ∃ i : Fin 8, j.val = 2 * i.val := by decide
  exact hs ⟨k, hkr⟩ hk

theorem koPair {x y : ℕ} (h : hasComplement (x ^^^ y) = true) :
    ∃ i, (koNode x i).1 ≠ (koNode y i).1 ∧ (koNode x i).2 = (koNode y i).2 := by
  unfold hasComplement at h
  obtain ⟨k, hk, _⟩ := Nat.exists_most_significant_bit (bne_iff_ne.mp h)
  rw [Nat.testBit_and, Bool.and_eq_true] at hk
  obtain ⟨hk, hmask⟩ := hk
  obtain ⟨i, rfl⟩ := koAMask hmask
  refine ⟨i, ?_⟩
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor,
    hmask, Bool.and_eq_true] at hk
  simp only [koNode]
  constructor
  · have hh := hk.1
    rw [Nat.add_comm 1] at hh
    cases h₁ : x.testBit (2*i.val+1) <;> cases h₂ : y.testBit (2*i.val+1) <;>
      simp [h₁, h₂] at hh ⊢
  · have hl := hk.2
    cases h₁ : x.testBit (2*i.val) <;> cases h₂ : y.testBit (2*i.val) <;>
      simp [h₁, h₂] at hl ⊢

theorem koBTwo {u : ℕ} (h : (u &&& (u-1) != 0) = true) :
    ∃ i j, i ≠ j ∧ u.testBit i = true ∧ u.testBit j = true := by
  rw [bne_iff_ne] at h
  have hi : ∃ i, u.testBit i = true := by
    by_contra! hn
    have hz : u = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp [hn i]
    exact h (by simp [hz])
  obtain ⟨i, hi⟩ := hi
  by_contra! hn
  have hp : u = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_two_pow]
    by_cases he : i = j
    · subst j; simp [hi]
    · simp [he, hn i j he hi]
  apply h
  rw [hp, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]

theorem koBNode {x y k : ℕ} (h : (spreadDiff (x ^^^ y)).testBit k = true) :
    ∃ i : Fin 8, k = 2*i.val ∧ koNode x i ≠ koNode y i := by
  rw [spreadDiff, Nat.testBit_and, Bool.and_eq_true] at h
  obtain ⟨ho, hm⟩ := h
  obtain ⟨i, rfl⟩ := koAMask hm
  refine ⟨i, rfl, ?_⟩
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.add_comm 1,
    Nat.testBit_xor, Nat.testBit_xor] at ho
  cases h₁ : x.testBit (2*i.val) <;> cases h₂ : y.testBit (2*i.val) <;>
    cases h₃ : x.testBit (2*i.val+1) <;> cases h₄ : y.testBit (2*i.val+1) <;>
    simp [koNode, h₁, h₂, h₃, h₄] at ho ⊢

theorem koDiff {x y : ℕ} (h : (spreadDiff (x ^^^ y) &&& (spreadDiff (x ^^^ y)-1) != 0) = true) :
    ∃ i j, i ≠ j ∧ koNode x i ≠ koNode y i ∧ koNode x j ≠ koNode y j := by
  obtain ⟨k, t, hkt, hk, ht⟩ := koBTwo h
  obtain ⟨i, rfl, hi⟩ := koBNode hk
  obtain ⟨j, rfl, hj⟩ := koBNode ht
  exact ⟨i, j, fun he => hkt (by rw [he]), hi, hj⟩

theorem koFEdge {x y : ℕ} (h : linkedDice x y = true) : kEdge (koNode x) (koNode y) := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨koPair ha, koDiff hb⟩

theorem koFList (L : List ℕ) (hp : L.Pairwise (fun x y => linkedDice x y = true)) :
    isK (L.map koNode).toFinset ∧ (L.map koNode).toFinset.card = L.length := by
  have : Std.Symm (fun x y : ℕ => linkedDice x y = true) := by
    constructor
    intro x y h
    unfold linkedDice at h ⊢
    rwa [Nat.xor_comm]
  constructor
  · intro x hx y hy hne
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact koFEdge (hp.forall ha hb (fun h => hne (congrArg koNode h)))
  · have hn : (L.map koNode).Nodup := by
      apply List.pairwise_map.mpr
      refine hp.imp (fun {x y} h he => ?_)
      obtain ⟨i, hi, _⟩ := (koFEdge h).1
      exact hi (congrArg Prod.fst (congrFun he i))
    rw [List.toFinset_card_of_nodup hn, List.length_map]

theorem koFull : kFull 8 2 := by
  have h := koFList diceList prove_claim_57.2.2
  exact ⟨_, h.1, h.2.trans prove_claim_57.1⟩

theorem koMore {s : ℕ} (hs : 1 ≤ s) (h : kFull 8 s) : kFull 8 (s+1) := by
  obtain ⟨K, hk, hcard⟩ := h
  obtain ⟨L, hl, hle⟩ := prove_claim_21 8 s (by decide) hs K hk
  have hmax := (prove_claim_25 8 (s+1) (by decide) (by omega)).2.2.2.2 L hl
  exact ⟨L, hl, le_antisymm hmax (hcard ▸ hle)⟩

-- [REPAIR] L996-1018 checks satisfiability using the 256 displayed vertices. We verify the witness and use the proved encoding equivalence for all four alphabets. No SAT solver or extra symmetry constraint is assumed.
-- [REPAIR] L198-201 and L996 pass from a clique to a tiling. We supply the periodic construction explicitly, using two high bits that differ at some coordinate with equal low labels, and a second differing coordinate.
theorem prove_claim_55 : claim_55 := by
  have h2 := koFull
  have h3 : kFull 8 3 := koMore (by decide) h2
  have h4 : kFull 8 4 := koMore (by decide) h3
  have h5 : kFull 8 5 := koMore (by decide) h4
  have h6 : kFull 8 6 := koMore (by decide) h5
  have enc (s : ℕ) (hs : 1 ≤ s) := (prove_claim_38 8 s (by decide) hs).mp
  refine ⟨enc 2 (by decide) h2, enc 3 (by decide) h3, enc 4 (by decide) h4,
    enc 6 (by decide) h6, ?_⟩
  obtain ⟨T,⟨ht,_,hf⟩,_⟩ := packForward (by decide) (by decide) h2
  exact fun hk => hk ⟨T,ht,hf⟩

end Sub.S11070
