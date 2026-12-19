import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7453

open Finset SimpleGraph

def paVal (k : Fin 3) : ℤ :=
  if k = 0 then 0 else if k = 1 then 1 else -1

@[simp] lemma paVal_zero : paVal 0 = 0 := by simp [paVal]
@[simp] lemma paVal_one : paVal 1 = 1 := by simp [paVal]
@[simp] lemma paVal_two : paVal 2 = -1 := by simp [paVal]

lemma paVal_sq_of_ne_zero {k : Fin 3} (h : k ≠ 0) : (paVal k) ^ 2 = 1 := by
  fin_cases k <;> simp_all [paVal]

lemma paVal_eq_zero {k : Fin 3} (h : k = 0) : paVal k = 0 := by
  simp [h, paVal]

abbrev paVertex (n : ℕ) :=
  {v : Fin n → Fin 3 // (Finset.univ.filter (fun i => v i ≠ 0)).card = 3}

lemma paVertex_sq_sum {n : ℕ} (u : paVertex n) :
    (∑ i : Fin n, (paVal (u.val i)) ^ 2) = 3 := by
  classical
  have hcard : (Finset.univ.filter (fun i => u.val i ≠ 0)).card = 3 := u.property
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun i => u.val i ≠ 0) (f := fun i => (paVal (u.val i)) ^ 2)
  have h1 : (∑ i ∈ Finset.univ.filter (fun i => u.val i ≠ 0),
      (paVal (u.val i)) ^ 2) = 3 := by
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i => u.val i ≠ 0), (1 : ℤ) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            exact paVal_sq_of_ne_zero (Finset.mem_filter.1 hi).2
      _ = 3 := by
            rw [Finset.sum_const, hcard]
            norm_num
  have h2 : (∑ i ∈ Finset.univ.filter (fun i => ¬ u.val i ≠ 0),
      (paVal (u.val i)) ^ 2) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    have hzero : u.val i = 0 := by
      have h := (Finset.mem_filter.1 hi).2
      simpa using h
    simp [hzero, paVal]
  rw [← hsplit]
  rw [h1, h2]
  norm_num

/-- The four even sign patterns on three coordinates, encoded by `Fin 3` (0=0, 1=1, 2=-1). -/
def paPattern (p : Fin 4) (k : Fin 3) : Fin 3 :=
  if p = 0 then
    if k = 0 then 1 else if k = 1 then 1 else 1
  else if p = 1 then
    if k = 0 then 1 else if k = 1 then 2 else 2
  else if p = 2 then
    if k = 0 then 2 else if k = 1 then 1 else 2
  else
    if k = 0 then 2 else if k = 1 then 2 else 1

noncomputable def paCoord (n : ℕ) (b : Fin (n / 4)) (j : Fin 4) : Fin n :=
  ⟨4 * b.val + j.val, by
    have hb : b.val < n / 4 := b.isLt
    have hmod : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
    have hj : j.val < 4 := j.isLt
    omega⟩

noncomputable def paBlockVec (n : ℕ) (b : Fin (n / 4)) (o p : Fin 4) : Fin n → Fin 3 :=
  ∑ k : Fin 3, Pi.single (paCoord n b (o.succAbove k)) (paPattern p k)

/-- The position of `j` among the three coordinates different from `o`. -/
def paLocalIndex (o : Fin 4) (j : Fin 4) : Fin 3 :=
  if h : j < o then ⟨j.val, by omega⟩ else ⟨j.val - 1, by
    have hj : j.val < 4 := j.isLt
    have ho : o.val < 4 := o.isLt
    have hnot : ¬ j.val < o.val := fun hh => h (Fin.lt_def.mpr hh)
    omega⟩

/-- The local vector on a block with omitted coordinate `o` and sign pattern `p`. -/
def paLocal (o p : Fin 4) (j : Fin 4) : Fin 3 :=
  if j = o then 0 else paPattern p (paLocalIndex o j)

lemma paSuccAbove_localIndex {o j : Fin 4} (hj : j ≠ o) :
    o.succAbove (paLocalIndex o j) = j := by
  revert o j
  decide

lemma paCoord_injective (n : ℕ) (b : Fin (n / 4)) :
    Function.Injective (paCoord n b) := by
  intro j1 j2 h
  apply Fin.ext
  have hval : 4 * b.val + j1.val = 4 * b.val + j2.val := by
    simpa [paCoord] using congrArg Fin.val h
  omega

lemma paBlockVec_apply (n : ℕ) (b : Fin (n / 4)) (o p : Fin 4) (i : Fin n) :
    paBlockVec n b o p i =
      ∑ k : Fin 3, (if i = paCoord n b (o.succAbove k) then paPattern p k else 0) := by
  classical
  simp [paBlockVec, Pi.single_apply]

lemma paBlockVec_ne_zero_iff (n : ℕ) (b : Fin (n / 4)) (o p : Fin 4) (i : Fin n) :
    paBlockVec n b o p i ≠ 0 ↔ ∃ k : Fin 3, paCoord n b (o.succAbove k) = i := by
  classical
  have hsuccInj : Function.Injective o.succAbove := Fin.succAbove_right_injective
  rw [paBlockVec_apply]
  constructor
  · intro h
    by_contra hnot
    push_neg at hnot
    apply h
    refine Finset.sum_eq_zero ?_
    intro k _
    have hne : i ≠ paCoord n b (o.succAbove k) := fun hki => hnot k hki.symm
    simp [hne]
  · rintro ⟨k0, hk0⟩
    let f : Fin 3 → Fin 3 := fun k =>
      if i = paCoord n b (o.succAbove k) then paPattern p k else 0
    have hsum_eq : (∑ k : Fin 3, f k) = f k0 := by
      refine Finset.sum_eq_single k0 ?_ ?_
      · intro k _ hk
        have hne : i ≠ paCoord n b (o.succAbove k) := by
          intro hki
          have hcoord : paCoord n b (o.succAbove k) =
              paCoord n b (o.succAbove k0) := hki.symm.trans hk0.symm
          have hsucc : o.succAbove k = o.succAbove k0 :=
            paCoord_injective n b hcoord
          exact hk (hsuccInj hsucc)
        simp [f, hne]
      · intro hk
        exact absurd (Finset.mem_univ k0) hk
    intro hzero
    change (∑ k : Fin 3, f k) = 0 at hzero
    rw [hsum_eq] at hzero
    fin_cases p <;> fin_cases k0 <;> simp [f, paPattern] at hzero
    all_goals exact hzero hk0.symm

lemma paBlockVec_at_block (n : ℕ) (b : Fin (n / 4)) (o p : Fin 4) (j : Fin 4) :
    paBlockVec n b o p (paCoord n b j) = paLocal o p j := by
  classical
  by_cases hj : j = o
  · subst hj
    rw [paLocal, if_pos rfl]
    change paBlockVec n b j p (paCoord n b j) = 0
    by_contra hne
    have hne' : paBlockVec n b j p (paCoord n b j) ≠ 0 := hne
    rw [paBlockVec_ne_zero_iff] at hne'
    obtain ⟨k, hk⟩ := hne'
    have hsucc : j.succAbove k = j := paCoord_injective n b hk
    exact Fin.succAbove_ne j k hsucc
  · have hlocal : paLocal o p j = paPattern p (paLocalIndex o j) := by
      simp [paLocal, hj]
    rw [hlocal, paBlockVec_apply]
    let k0 : Fin 3 := paLocalIndex o j
    have hsucc : o.succAbove k0 = j := paSuccAbove_localIndex hj
    let f : Fin 3 → Fin 3 := fun k =>
      if paCoord n b j = paCoord n b (o.succAbove k) then paPattern p k else 0
    change (∑ k : Fin 3, f k) = paPattern p k0
    have hsum : (∑ k : Fin 3, f k) = f k0 := by
      refine Finset.sum_eq_single k0 ?_ ?_
      · intro k _ hk
        have hne : ¬ (paCoord n b j = paCoord n b (o.succAbove k)) := by
          intro h
          have hjk : j = o.succAbove k := paCoord_injective n b h
          have hsucc' : o.succAbove k = o.succAbove k0 := hjk.symm.trans hsucc.symm
          have hks : k = k0 :=
            (show Function.Injective o.succAbove from Fin.succAbove_right_injective) hsucc'
          exact hk hks
        simp [f, hne]
      · intro hk
        exact absurd (Finset.mem_univ k0) hk
    rw [hsum]
    simp [f, k0, hsucc]

noncomputable def paBlockSet (n : ℕ) (b : Fin (n / 4)) : Finset (Fin n) :=
  Finset.univ.image (fun j : Fin 4 => paCoord n b j)

lemma mem_paBlockSet {n : ℕ} {b : Fin (n / 4)} {i : Fin n} :
    i ∈ paBlockSet n b ↔ ∃ j : Fin 4, paCoord n b j = i := by
  simp [paBlockSet]

lemma paBlockVec_eq_zero_of_not_mem (n : ℕ) (b : Fin (n / 4)) (o p : Fin 4)
    (i : Fin n) (hi : i ∉ paBlockSet n b) : paBlockVec n b o p i = 0 := by
  classical
  by_contra h
  have h' : paBlockVec n b o p i ≠ 0 := h
  rw [paBlockVec_ne_zero_iff] at h'
  obtain ⟨k, hk⟩ := h'
  exact hi ((mem_paBlockSet).2 ⟨o.succAbove k, hk⟩)

lemma paBlockSet_disjoint {n : ℕ} {b1 b2 : Fin (n / 4)} (h : b1 ≠ b2) :
    Disjoint (paBlockSet n b1) (paBlockSet n b2) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rw [mem_paBlockSet] at hi1 hi2
  obtain ⟨j1, rfl⟩ := hi1
  obtain ⟨j2, h2⟩ := hi2
  have hval : 4 * b2.val + j2.val = 4 * b1.val + j1.val := by
    have := congrArg Fin.val h2
    simpa [paCoord] using this
  have hj1 : j1.val < 4 := j1.isLt
  have hj2 : j2.val < 4 := j2.isLt
  have hb : b1.val = b2.val := by omega
  exact h (Fin.ext hb)

lemma paBlockVec_dot_same (n : ℕ) (b : Fin (n / 4)) (o1 p1 o2 p2 : Fin 4) :
    (∑ i : Fin n, paVal (paBlockVec n b o1 p1 i) * paVal (paBlockVec n b o2 p2 i))
      = ∑ j : Fin 4, paVal (paLocal o1 p1 j) * paVal (paLocal o2 p2 j) := by
  classical
  let f : Fin n → ℤ := fun i =>
    paVal (paBlockVec n b o1 p1 i) * paVal (paBlockVec n b o2 p2 i)
  have h1 : (∑ i : Fin n, f i) = ∑ i ∈ paBlockSet n b, f i := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro i hi
      simp
    · intro i _ hi
      have hzero : paBlockVec n b o1 p1 i = 0 :=
        paBlockVec_eq_zero_of_not_mem n b o1 p1 i hi
      simp [f, hzero]
  have hsum := Finset.sum_image (s := Finset.univ)
    (f := f) (g := fun j : Fin 4 => paCoord n b j)
    (fun x _ y _ h => paCoord_injective n b h)
  change (∑ i : Fin n, f i) = _
  rw [h1]
  change (∑ i ∈ paBlockSet n b, f i) = _
  rw [paBlockSet, hsum]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [f, paBlockVec_at_block]

lemma paBlockVec_dot_of_ne_block {n : ℕ} {b1 b2 : Fin (n / 4)} (hb : b1 ≠ b2)
    (o1 p1 o2 p2 : Fin 4) :
    (∑ i : Fin n, paVal (paBlockVec n b1 o1 p1 i) * paVal (paBlockVec n b2 o2 p2 i)) = 0 := by
  classical
  refine Finset.sum_eq_zero ?_
  intro i _
  by_cases hi : i ∈ paBlockSet n b1
  · have hzero2 : paBlockVec n b2 o2 p2 i = 0 := by
      by_contra hne
      have hne' : paBlockVec n b2 o2 p2 i ≠ 0 := hne
      rw [paBlockVec_ne_zero_iff] at hne'
      obtain ⟨k, hk⟩ := hne'
      have hmem2 : i ∈ paBlockSet n b2 := (mem_paBlockSet).2 ⟨o2.succAbove k, hk⟩
      exact Finset.disjoint_left.1 (paBlockSet_disjoint hb) hi hmem2
    simp [hzero2]
  · have hzero1 : paBlockVec n b1 o1 p1 i = 0 :=
      paBlockVec_eq_zero_of_not_mem n b1 o1 p1 i hi
    simp [hzero1]

lemma paLocal_dot_ne_one (o1 o2 p1 p2 : Fin 4)
    (h : (o1, p1) ≠ (o2, p2)) :
    (∑ j : Fin 4, paVal (paLocal o1 p1 j) * paVal (paLocal o2 p2 j)) ≠ 1 := by
  revert o1 o2 p1 p2
  decide

lemma paLocal_injective : Function.Injective
    (fun q : Fin 4 × Fin 4 => paLocal q.1 q.2) := by
  decide

lemma paBlockVec_support_card (n : ℕ) (b : Fin (n / 4)) (o p : Fin 4) :
    (Finset.univ.filter (fun i => paBlockVec n b o p i ≠ 0)).card = 3 := by
  classical
  let f : Fin 3 → Fin n := fun k => paCoord n b (o.succAbove k)
  have hinj : Function.Injective f :=
    (paCoord_injective n b).comp (show Function.Injective o.succAbove from
      Fin.succAbove_right_injective)
  have hset : Finset.univ.filter (fun i => paBlockVec n b o p i ≠ 0) =
      Finset.univ.image f := by
    ext i
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · intro h
      have hne := h.2
      rw [paBlockVec_ne_zero_iff] at hne
      obtain ⟨k, hk⟩ := hne
      exact ⟨k, Finset.mem_univ _, hk⟩
    · rintro ⟨k, _, rfl⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [paBlockVec_ne_zero_iff]
      exact ⟨k, rfl⟩
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

noncomputable def paBlockVertex (n : ℕ) (b : Fin (n / 4)) (o p : Fin 4) : paVertex n :=
  ⟨paBlockVec n b o p, paBlockVec_support_card n b o p⟩

lemma paBlockVec_dot_self (n : ℕ) (b : Fin (n / 4)) (o p : Fin 4) :
    (∑ i : Fin n, paVal (paBlockVec n b o p i) * paVal (paBlockVec n b o p i)) = 3 := by
  have h := paVertex_sq_sum (paBlockVertex n b o p)
  simpa [paBlockVertex, sq] using h

lemma paBlockVertex_injective (n : ℕ) :
    Function.Injective
      (fun t : Fin (n / 4) × (Fin 4 × Fin 4) =>
        paBlockVertex n t.1 t.2.1 t.2.2) := by
  intro t1 t2 h
  rcases t1 with ⟨b1, ⟨o1, p1⟩⟩
  rcases t2 with ⟨b2, ⟨o2, p2⟩⟩
  have hfun : paBlockVec n b1 o1 p1 = paBlockVec n b2 o2 p2 := by
    exact congrArg Subtype.val h
  by_cases hb : b1 = b2
  · subst hb
    have hlocal : paLocal o1 p1 = paLocal o2 p2 := by
      funext j
      have h1 := congrFun hfun (paCoord n b1 j)
      simpa [paBlockVec_at_block] using h1
    have hpair : (o1, p1) = (o2, p2) := paLocal_injective hlocal
    exact Prod.ext rfl hpair
  · have hcross := paBlockVec_dot_of_ne_block hb o1 p1 o2 p2
    rw [hfun] at hcross
    have hself := paBlockVec_dot_self n b2 o2 p2
    omega

lemma paPattern_ne_zero (p : Fin 4) (k : Fin 3) : paPattern p k ≠ 0 := by
  fin_cases p <;> fin_cases k <;> simp [paPattern]

noncomputable def paVecFrom {n : ℕ} (f : Fin 3 → Fin n) (p : Fin 4) : Fin n → Fin 3 :=
  ∑ k : Fin 3, Pi.single (f k) (paPattern p k)

lemma paVecFrom_apply {n : ℕ} (f : Fin 3 → Fin n) (p : Fin 4) (i : Fin n) :
    paVecFrom f p i = ∑ k : Fin 3, (if i = f k then paPattern p k else 0) := by
  classical
  simp [paVecFrom, Pi.single_apply]

lemma paVecFrom_at {n : ℕ} {f : Fin 3 → Fin n} (hf : Function.Injective f) (p : Fin 4)
    (k : Fin 3) : paVecFrom f p (f k) = paPattern p k := by
  classical
  rw [paVecFrom_apply]
  let g : Fin 3 → Fin 3 := fun k' => if f k = f k' then paPattern p k' else 0
  change (∑ k' : Fin 3, g k') = paPattern p k
  have hsum : (∑ k' : Fin 3, g k') = g k := by
    refine Finset.sum_eq_single k ?_ ?_
    · intro k' _ hk'
      have hne : f k ≠ f k' := by
        intro h
        exact hk' (hf h).symm
      simp [g, hne]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hsum]
  simp [g]

lemma paVecFrom_ne_zero_iff {n : ℕ} {f : Fin 3 → Fin n} (hf : Function.Injective f)
    (p : Fin 4) (i : Fin n) :
    paVecFrom f p i ≠ 0 ↔ ∃ k : Fin 3, f k = i := by
  classical
  rw [paVecFrom_apply]
  constructor
  · intro h
    by_contra hnot
    push_neg at hnot
    apply h
    refine Finset.sum_eq_zero ?_
    intro k _
    have hne : i ≠ f k := fun hki => hnot k hki.symm
    simp [hne]
  · rintro ⟨k0, hk0⟩
    let g : Fin 3 → Fin 3 := fun k => if i = f k then paPattern p k else 0
    change (∑ k : Fin 3, g k) ≠ 0
    have hsum : (∑ k : Fin 3, g k) = g k0 := by
      refine Finset.sum_eq_single k0 ?_ ?_
      · intro k _ hk
        have hne : i ≠ f k := by
          intro hki
          have hfk : f k = f k0 := hki.symm.trans hk0.symm
          exact hk (hf hfk)
        simp [g, hne]
      · intro hk
        exact absurd (Finset.mem_univ k0) hk
    rw [hsum]
    simp [g, hk0]
    exact paPattern_ne_zero p k0

lemma paVecFrom_support_card {n : ℕ} {f : Fin 3 → Fin n} (hf : Function.Injective f)
    (p : Fin 4) :
    (Finset.univ.filter (fun i : Fin n => paVecFrom f p i ≠ 0)).card = 3 := by
  classical
  have hset : Finset.univ.filter (fun i : Fin n => paVecFrom f p i ≠ 0) =
      Finset.univ.image f := by
    ext i
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · intro h
      have hne := h.2
      rw [paVecFrom_ne_zero_iff hf] at hne
      obtain ⟨k, hk⟩ := hne
      exact ⟨k, Finset.mem_univ _, hk⟩
    · rintro ⟨k, _, rfl⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [paVecFrom_ne_zero_iff hf]
      exact ⟨k, rfl⟩
  rw [hset, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

lemma paVecFrom_dot_same {n : ℕ} {f : Fin 3 → Fin n} (hf : Function.Injective f)
    (p1 p2 : Fin 4) :
    (∑ i : Fin n, paVal (paVecFrom f p1 i) * paVal (paVecFrom f p2 i)) =
      ∑ k : Fin 3, paVal (paPattern p1 k) * paVal (paPattern p2 k) := by
  classical
  let h : Fin n → ℤ := fun i => paVal (paVecFrom f p1 i) * paVal (paVecFrom f p2 i)
  have hzero : ∀ i, i ∉ Finset.univ.image f → h i = 0 := by
    intro i hi
    have h1 : paVecFrom f p1 i = 0 := by
      by_contra hne
      have hne' : paVecFrom f p1 i ≠ 0 := hne
      rw [paVecFrom_ne_zero_iff hf] at hne'
      obtain ⟨k, hk⟩ := hne'
      exact hi (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩)
    simp [h, h1]
  have hrestrict : (∑ i : Fin n, h i) = ∑ i ∈ Finset.univ.image f, h i := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro i hi; simp
    · intro i _ hi; exact hzero i hi
  have hsum := Finset.sum_image (s := Finset.univ)
    (f := h) (g := f) (fun x _ y _ hxy => hf hxy)
  rw [hrestrict, hsum]
  refine Finset.sum_congr rfl ?_
  intro k _
  simp only [h, paVecFrom_at hf]

lemma paVecFrom_dot_of_disjoint {n : ℕ} {f g : Fin 3 → Fin n}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hdisj : ∀ k l, f k ≠ g l) (p1 p2 : Fin 4) :
    (∑ i : Fin n, paVal (paVecFrom f p1 i) * paVal (paVecFrom g p2 i)) = 0 := by
  classical
  refine Finset.sum_eq_zero ?_
  intro i _
  by_cases hi : ∃ k : Fin 3, f k = i
  · have hzero2 : paVecFrom g p2 i = 0 := by
      by_contra hne
      have hne' : paVecFrom g p2 i ≠ 0 := hne
      rw [paVecFrom_ne_zero_iff hg] at hne'
      obtain ⟨l, hl⟩ := hne'
      obtain ⟨k, hk⟩ := hi
      exact hdisj k l (hk.trans hl.symm)
    simp [hzero2]
  · have hzero1 : paVecFrom f p1 i = 0 := by
      by_contra hne
      have hne' : paVecFrom f p1 i ≠ 0 := hne
      rw [paVecFrom_ne_zero_iff hf] at hne'
      obtain ⟨k, hk⟩ := hne'
      exact hi ⟨k, hk⟩
    simp [hzero1]

lemma paPattern_dot_ne_one (p1 p2 : Fin 4) (h : p1 ≠ p2) :
    (∑ k : Fin 3, paVal (paPattern p1 k) * paVal (paPattern p2 k)) ≠ 1 := by
  revert p1 p2
  decide

lemma paPattern_injective : Function.Injective
    (fun p : Fin 4 => (fun k : Fin 3 => paPattern p k)) := by
  decide

noncomputable def paRemCoord (n : ℕ) (h3 : n % 4 = 3) (k : Fin 3) : Fin n :=
  ⟨4 * (n / 4) + k.val, by
    have hmod : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
    have hk : k.val < 3 := k.isLt
    omega⟩

lemma paRemCoord_injective (n : ℕ) (h3 : n % 4 = 3) :
    Function.Injective (paRemCoord n h3) := by
  intro k1 k2 h
  apply Fin.ext
  have hval : 4 * (n / 4) + k1.val = 4 * (n / 4) + k2.val := by
    have := congrArg Fin.val h
    simpa [paRemCoord] using this
  omega

noncomputable def paRemVec (n : ℕ) (h3 : n % 4 = 3) (p : Fin 4) : Fin n → Fin 3 :=
  paVecFrom (paRemCoord n h3) p

noncomputable def paRemVertex (n : ℕ) (h3 : n % 4 = 3) (p : Fin 4) : paVertex n :=
  ⟨paRemVec n h3 p, paVecFrom_support_card (paRemCoord_injective n h3) p⟩

lemma paRemVertex_injective (n : ℕ) (h3 : n % 4 = 3) :
    Function.Injective (fun p : Fin 4 => paRemVertex n h3 p) := by
  intro p1 p2 h
  have hfun : paRemVec n h3 p1 = paRemVec n h3 p2 := congrArg Subtype.val h
  have hpatt : (fun k : Fin 3 => paPattern p1 k) = (fun k : Fin 3 => paPattern p2 k) := by
    funext k
    have h1 := congrFun hfun (paRemCoord n h3 k)
    simpa [paRemVec, paVecFrom_at (paRemCoord_injective n h3)] using h1
  exact paPattern_injective hpatt

noncomputable def paFullSet (n : ℕ) : Finset (paVertex n) :=
  (Finset.univ : Finset (Fin (n / 4) × (Fin 4 × Fin 4))).image
    (fun t => paBlockVertex n t.1 t.2.1 t.2.2)

noncomputable def paRemSet (n : ℕ) (h3 : n % 4 = 3) : Finset (paVertex n) :=
  (Finset.univ : Finset (Fin 4)).image (fun p => paRemVertex n h3 p)

noncomputable def paQuadSet (n : ℕ) : Finset (paVertex n) :=
  paFullSet n ∪ if h3 : n % 4 = 3 then paRemSet n h3 else ∅

lemma paFullSet_card (n : ℕ) : (paFullSet n).card = 16 * (n / 4) := by
  classical
  rw [paFullSet, Finset.card_image_of_injective _ (paBlockVertex_injective n)]
  simp [Fintype.card_prod, Fintype.card_fin]
  ring

lemma paRemSet_card (n : ℕ) (h3 : n % 4 = 3) : (paRemSet n h3).card = 4 := by
  classical
  rw [paRemSet, Finset.card_image_of_injective _ (paRemVertex_injective n h3)]
  simp

lemma paCoord_remCoord_ne (n : ℕ) (h3 : n % 4 = 3) (b : Fin (n / 4)) (o : Fin 4)
    (k l : Fin 3) : paCoord n b (o.succAbove k) ≠ paRemCoord n h3 l := by
  intro h
  have hbk : b.val < n / 4 := b.isLt
  have hok : (o.succAbove k).val < 4 := (o.succAbove k).isLt
  have hmod : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  have hval := congrArg Fin.val h
  simp [paCoord, paRemCoord] at hval
  omega

lemma paBlockVec_remVec_dot_zero (n : ℕ) (h3 : n % 4 = 3) (b : Fin (n / 4))
    (o p1 p2 : Fin 4) :
    (∑ i : Fin n, paVal (paBlockVec n b o p1 i) * paVal (paRemVec n h3 p2 i)) = 0 := by
  classical
  have hinj : Function.Injective (fun k : Fin 3 => paCoord n b (o.succAbove k)) :=
    (paCoord_injective n b).comp (show Function.Injective o.succAbove from
      Fin.succAbove_right_injective)
  have h := paVecFrom_dot_of_disjoint (f := fun k : Fin 3 => paCoord n b (o.succAbove k))
    (g := paRemCoord n h3) hinj (paRemCoord_injective n h3)
    (fun k l => paCoord_remCoord_ne n h3 b o k l) p1 p2
  simpa [paBlockVec, paRemVec, paVecFrom] using h

lemma paRemVec_dot_same (n : ℕ) (h3 : n % 4 = 3) (p1 p2 : Fin 4) :
    (∑ i : Fin n, paVal (paRemVec n h3 p1 i) * paVal (paRemVec n h3 p2 i)) =
      ∑ k : Fin 3, paVal (paPattern p1 k) * paVal (paPattern p2 k) := by
  simpa [paRemVec] using paVecFrom_dot_same (paRemCoord_injective n h3) p1 p2

lemma paFullSet_disjoint_paRemSet (n : ℕ) (h3 : n % 4 = 3) :
    Disjoint (paFullSet n) (paRemSet n h3) := by
  classical
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rw [paFullSet, Finset.mem_image] at hu1
  rw [paRemSet, Finset.mem_image] at hu2
  obtain ⟨t, _, rfl⟩ := hu1
  obtain ⟨p, _, hp⟩ := hu2
  have hfun : paRemVec n h3 p = paBlockVec n t.1 t.2.1 t.2.2 := by
    exact congrArg Subtype.val hp
  have hzero := paBlockVec_remVec_dot_zero n h3 t.1 t.2.1 t.2.2 p
  rw [hfun] at hzero
  have hself := paBlockVec_dot_self n t.1 t.2.1 t.2.2
  omega

lemma paQuadSet_card (n : ℕ) :
    (paQuadSet n).card = 16 * (n / 4) + (if n % 4 = 3 then 4 else 0) := by
  classical
  by_cases h3 : n % 4 = 3
  · have hdisj := paFullSet_disjoint_paRemSet n h3
    simp [paQuadSet, h3, Finset.card_union_of_disjoint hdisj, paFullSet_card,
      paRemSet_card]
  · simp [paQuadSet, h3, paFullSet_card]

lemma paQuadSet_card_ge (n : ℕ) : 4 * n - 8 ≤ (paQuadSet n).card := by
  have hcard := paQuadSet_card n
  have hmod : n = 4 * (n / 4) + n % 4 := by
    have := Nat.div_add_mod n 4
    omega
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · simp [hcard, h0]; omega
  · simp [hcard, h1]; omega
  · simp [hcard, h2]; omega
  · simp [hcard, h3]; omega

lemma paFullSet_dot_ne_one (n : ℕ) :
    ∀ u ∈ paFullSet n, ∀ v ∈ paFullSet n, u ≠ v →
      (∑ i : Fin n, paVal (u.val i) * paVal (v.val i)) ≠ 1 := by
  classical
  intro u hu v hv huv
  rw [paFullSet, Finset.mem_image] at hu hv
  obtain ⟨tu, _, rfl⟩ := hu
  obtain ⟨tv, _, rfl⟩ := hv
  rcases tu with ⟨b1, ⟨o1, p1⟩⟩
  rcases tv with ⟨b2, ⟨o2, p2⟩⟩
  change (∑ i : Fin n, paVal (paBlockVec n b1 o1 p1 i) *
    paVal (paBlockVec n b2 o2 p2 i)) ≠ 1
  by_cases hb : b1 = b2
  · subst hb
    have hpair : (o1, p1) ≠ (o2, p2) := by
      intro hpair
      apply huv
      rw [hpair]
    have hdot := paBlockVec_dot_same n b1 o1 p1 o2 p2
    rw [hdot]
    exact paLocal_dot_ne_one o1 o2 p1 p2 hpair
  · have hdot := paBlockVec_dot_of_ne_block hb o1 p1 o2 p2
    rw [hdot]
    norm_num

lemma paRemSet_dot_ne_one (n : ℕ) (h3 : n % 4 = 3) :
    ∀ u ∈ paRemSet n h3, ∀ v ∈ paRemSet n h3, u ≠ v →
      (∑ i : Fin n, paVal (u.val i) * paVal (v.val i)) ≠ 1 := by
  classical
  intro u hu v hv huv
  rw [paRemSet, Finset.mem_image] at hu hv
  obtain ⟨p1, _, rfl⟩ := hu
  obtain ⟨p2, _, rfl⟩ := hv
  change (∑ i : Fin n, paVal (paRemVec n h3 p1 i) *
    paVal (paRemVec n h3 p2 i)) ≠ 1
  have hp : p1 ≠ p2 := by
    intro hp
    apply huv
    rw [hp]
  have hdot := paRemVec_dot_same n h3 p1 p2
  rw [hdot]
  exact paPattern_dot_ne_one p1 p2 hp

lemma paFullSet_remSet_dot_ne_one (n : ℕ) (h3 : n % 4 = 3) :
    ∀ u ∈ paFullSet n, ∀ v ∈ paRemSet n h3,
      (∑ i : Fin n, paVal (u.val i) * paVal (v.val i)) ≠ 1 := by
  classical
  intro u hu v hv
  rw [paFullSet, Finset.mem_image] at hu
  rw [paRemSet, Finset.mem_image] at hv
  obtain ⟨t, _, rfl⟩ := hu
  obtain ⟨p, _, rfl⟩ := hv
  change (∑ i : Fin n, paVal (paBlockVec n t.1 t.2.1 t.2.2 i) *
    paVal (paRemVec n h3 p i)) ≠ 1
  have hdot := paBlockVec_remVec_dot_zero n h3 t.1 t.2.1 t.2.2 p
  rw [hdot]
  norm_num

lemma paQuadSet_dot_ne_one (n : ℕ) :
    ∀ u ∈ paQuadSet n, ∀ v ∈ paQuadSet n, u ≠ v →
      (∑ i : Fin n, paVal (u.val i) * paVal (v.val i)) ≠ 1 := by
  classical
  intro u hu v hv huv
  by_cases h3 : n % 4 = 3
  · have hquad : paQuadSet n = paFullSet n ∪ paRemSet n h3 := by
      simp [paQuadSet, h3]
    rw [hquad] at hu hv
    rw [Finset.mem_union] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact paFullSet_dot_ne_one n u hu v hv huv
    · exact paFullSet_remSet_dot_ne_one n h3 u hu v hv
    · intro h
      exact paFullSet_remSet_dot_ne_one n h3 v hv u hu (by simpa [mul_comm] using h)
    · exact paRemSet_dot_ne_one n h3 u hu v hv huv
  · have hquad : paQuadSet n = paFullSet n := by
      simp [paQuadSet, h3]
    rw [hquad] at hu hv
    exact paFullSet_dot_ne_one n u hu v hv huv

def paSignVal (b : Fin 2) : Fin 3 := if b = 0 then 1 else 2

@[simp] lemma paSignVal_zero : paSignVal 0 = 1 := by simp [paSignVal]
@[simp] lemma paSignVal_one : paSignVal 1 = 2 := by simp [paSignVal]

lemma paFin3_sign (k : Fin 3) :
    k = paSignVal (if k = 1 then 0 else 1) ∨ k = 0 := by
  fin_cases k <;> simp [paSignVal]

def paIntersects {n : ℕ} (u : paVertex n) (p : Fin n × Fin 2) : Prop :=
  u.val p.1 = paSignVal p.2

instance paIntersectsDecidable {n : ℕ} (u : paVertex n) (p : Fin n × Fin 2) :
    Decidable (paIntersects u p) := by
  unfold paIntersects
  infer_instance

noncomputable def paSpDeg (n : ℕ) (A : Finset (paVertex n)) (p : Fin n × Fin 2) : ℕ :=
  (A.filter (fun u => paIntersects u p)).card

noncomputable def paMaxDeg (n : ℕ) (A : Finset (paVertex n)) : ℕ :=
  (Finset.univ : Finset (Fin n × Fin 2)).sup (fun p => paSpDeg n A p)

noncomputable def paSpCount (n : ℕ) (A : Finset (paVertex n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin 2)).filter (fun p => 0 < paSpDeg n A p)).card

lemma paVertex_intersects_card {n : ℕ} (u : paVertex n) :
    ((Finset.univ : Finset (Fin n × Fin 2)).filter (fun p => paIntersects u p)).card = 3 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i => u.val i ≠ 0)
  let g : Fin n → Fin n × Fin 2 := fun i => (i, if u.val i = 1 then 0 else 1)
  have hset : (Finset.univ : Finset (Fin n × Fin 2)).filter (fun p => paIntersects u p) =
      S.image g := by
    ext p
    obtain ⟨i, b⟩ := p
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · intro hp
      have hinter : u.val i = paSignVal b := hp.2
      have hne : u.val i ≠ 0 := by
        rw [hinter]
        fin_cases b <;> simp [paSignVal]
      refine ⟨i, ?_, ?_⟩
      · simp [S, hne]
      · congr 1
        fin_cases b <;> simp_all [g, paSignVal]
    · rintro ⟨i, hiS, hgi⟩
      have hne : u.val i ≠ 0 := (Finset.mem_filter.1 hiS).2
      rw [← hgi]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hk := paFin3_sign (u.val i)
      rcases hk with hk | hk
      · simpa [g, paIntersects] using hk
      · exact absurd hk hne
  rw [hset, Finset.card_image_of_injective _ ?_]
  · exact u.property
  · intro x y h
    exact congrArg Prod.fst h

lemma paSign_degree_sum (n : ℕ) (A : Finset (paVertex n)) :
    (∑ p : Fin n × Fin 2, paSpDeg n A p) = 3 * A.card := by
  classical
  have h1 (p : Fin n × Fin 2) : paSpDeg n A p =
      ∑ u ∈ A, (if paIntersects u p then (1 : ℕ) else 0) := by
    rw [paSpDeg, Finset.card_eq_sum_ones, Finset.sum_filter]
  calc
    (∑ p : Fin n × Fin 2, paSpDeg n A p)
        = ∑ p : Fin n × Fin 2, ∑ u ∈ A,
            (if paIntersects u p then (1 : ℕ) else 0) := by simp only [h1]
    _ = ∑ u ∈ A, ∑ p : Fin n × Fin 2,
            (if paIntersects u p then (1 : ℕ) else 0) := by rw [Finset.sum_comm]
    _ = ∑ u ∈ A, 3 := by
          refine Finset.sum_congr rfl ?_
          intro u _
          have hboole : (∑ p : Fin n × Fin 2,
              (if paIntersects u p then (1 : ℕ) else 0)) =
              ((Finset.univ : Finset (Fin n × Fin 2)).filter
                (fun p => paIntersects u p)).card := by
            rw [Finset.sum_boole]
            simp
          rw [hboole, paVertex_intersects_card u]
    _ = 3 * A.card := by
          rw [Finset.sum_const]
          simp
          omega

lemma paSpCount_le (n : ℕ) (A : Finset (paVertex n)) (S : Finset (Fin n × Fin 2)) :
    paSpCount n (A.filter (fun u => ∀ p ∈ S, ¬ paIntersects u p)) ≤ 2 * n - S.card := by
  classical
  let A' := A.filter (fun u => ∀ p ∈ S, ¬ paIntersects u p)
  have hsub : ((Finset.univ : Finset (Fin n × Fin 2)).filter
      (fun p => 0 < paSpDeg n A' p)) ⊆ Finset.univ \ S := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨-, hpos⟩ := hp
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hpS
    have hzero : paSpDeg n A' p = 0 := by
      rw [paSpDeg]
      have hempty : A'.filter (fun u => paIntersects u p) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 ?_
        intro u hu
        exact (Finset.mem_filter.1 hu).2 p hpS
      rw [hempty]
      simp
    omega
  have hle : (((Finset.univ : Finset (Fin n × Fin 2)).filter
      (fun p => 0 < paSpDeg n A' p))).card ≤ (Finset.univ \ S).card :=
    Finset.card_le_card hsub
  have hcard_univ : (Finset.univ : Finset (Fin n × Fin 2)).card = 2 * n := by
    simp [Fintype.card_prod]
    omega
  have hcard : (Finset.univ \ S).card = 2 * n - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, hcard_univ]
  change paSpCount n A' ≤ 2 * n - S.card
  rw [paSpCount]
  exact hle.trans (le_of_eq hcard)

noncomputable def paGraph (n : ℕ) : SimpleGraph (paVertex n) where
  Adj u v := ∑ i : Fin n, paVal (u.val i) * paVal (v.val i) = 1
  symm.symm u v h := by
    have h' : ∑ i : Fin n, paVal (v.val i) * paVal (u.val i) =
        ∑ i : Fin n, paVal (u.val i) * paVal (v.val i) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact mul_comm _ _
    exact h'.trans h
  loopless.irrefl u := by
    intro h
    have hprod : (∑ i : Fin n, paVal (u.val i) * paVal (u.val i)) = 3 := by
      rw [← paVertex_sq_sum u]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    rw [hprod] at h
    norm_num at h

lemma paQuadSet_independent (n : ℕ) :
    ∀ u ∈ paQuadSet n, ∀ v ∈ paQuadSet n, u ≠ v → ¬ (paGraph n).Adj u v := by
  intro u hu v hv huv hAdj
  exact paQuadSet_dot_ne_one n u hu v hv huv hAdj

lemma paMaxIndependent_card_ge (n : ℕ) (A : Finset (paVertex n))
    (hAmax : ∀ B : Finset (paVertex n),
      (∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ (paGraph n).Adj u v) → B.card ≤ A.card) :
    4 * n - 8 ≤ A.card := by
  have h := hAmax (paQuadSet n) (paQuadSet_independent n)
  exact le_trans (paQuadSet_card_ge n) h

/-- Lemma 1 of the paper. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Finset (paVertex n)) (S : Finset (Fin n × Fin 2)),
    (∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ (paGraph n).Adj u v) →
    (∀ B : Finset (paVertex n),
      (∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ (paGraph n).Adj u v) → B.card ≤ A.card) →
    (A.filter (fun u => ∃ p ∈ S, paIntersects u p)).card ≤ 2 * S.card →
    (paMaxDeg n (A.filter (fun u => ∀ p ∈ S, ¬ paIntersects u p)) ≥ 5 ∨
      paSpCount n (A.filter (fun u => ∀ p ∈ S, ¬ paIntersects u p)) < 14)

theorem prove_claim_1 : claim_1 := by
  intro n A S _hAind hAmax hExcl
  classical
  let A' := A.filter (fun u => ∀ p ∈ S, ¬ paIntersects u p)
  change paMaxDeg n A' ≥ 5 ∨ paSpCount n A' < 14
  have hA_ge : 4 * n - 8 ≤ A.card := paMaxIndependent_card_ge n A hAmax
  have hEcard : (A.filter (fun u => ∃ p ∈ S, paIntersects u p)).card ≤ 2 * S.card := hExcl
  have hA'eq : A' = A.filter (fun u => ¬ ∃ p ∈ S, paIntersects u p) := by
    ext u
    simp [A', not_exists]
  have hsplit : (A.filter (fun u => ∃ p ∈ S, paIntersects u p)).card + A'.card = A.card := by
    rw [hA'eq]
    exact Finset.card_filter_add_card_filter_not (s := A)
      (p := fun u => ∃ p ∈ S, paIntersects u p)
  have hA'card : A.card - 2 * S.card ≤ A'.card := by
    omega
  have hk_le : S.card ≤ 2 * n := by
    have := Finset.card_le_univ S
    simp [Fintype.card_prod] at this
    omega
  by_cases hcase : 2 * n - S.card < 14
  · right
    have hle : paSpCount n A' ≤ 2 * n - S.card := by
      simpa [A'] using paSpCount_le n A S
    exact lt_of_le_of_lt hle hcase
  · left
    by_contra hmax
    push_neg at hmax
    have hdeg_le4 : ∀ p : Fin n × Fin 2, paSpDeg n A' p ≤ 4 := by
      intro p
      have hle : paSpDeg n A' p ≤ paMaxDeg n A' := by
        rw [paMaxDeg]
        exact Finset.le_sup (Finset.mem_univ p)
      omega
    have hsum_eq := paSign_degree_sum n A'
    have hsum_le : (∑ p : Fin n × Fin 2, paSpDeg n A' p) ≤ 4 * (2 * n - S.card) := by
      have hterm : ∀ p : Fin n × Fin 2, paSpDeg n A' p ≤
          4 * (if 0 < paSpDeg n A' p then (1 : ℕ) else 0) := by
        intro p
        by_cases hp : 0 < paSpDeg n A' p
        · simp [hp, hdeg_le4 p]
        · have hzero : paSpDeg n A' p = 0 := by omega
          simp [hp, hzero]
      calc
        (∑ p : Fin n × Fin 2, paSpDeg n A' p)
            ≤ ∑ p : Fin n × Fin 2,
                (4 * (if 0 < paSpDeg n A' p then (1 : ℕ) else 0)) := by
              exact Finset.sum_le_sum (fun p _ => hterm p)
        _ = 4 * paSpCount n A' := by
              rw [paSpCount]
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_boole]
              simp
        _ ≤ 4 * (2 * n - S.card) := by
              exact Nat.mul_le_mul_left 4 (by simpa [A'] using paSpCount_le n A S)
    have hgt : 4 * (2 * n - S.card) < 3 * A'.card := by
      have hk : S.card ≤ 2 * n - 14 := by omega
      omega
    rw [hsum_eq] at hsum_le
    omega

end Audit.A7453
