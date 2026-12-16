import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5277

open Finset

structure DataA where
  m : ℕ
  n : ℕ
  hm : 0 < m
  hn : 0 < n
  a : Fin m → Fin n → ℝ
  b : Fin m → ℝ
  ha : ∀ i j, a i j ∈ Set.Icc (0 : ℝ) 1
  hb : ∀ i, 0 < b i

abbrev Row (P : DataA) := Fin P.m
abbrev Col (P : DataA) := Fin P.n
abbrev Vec (P : DataA) := Col P → ℝ

def DataA.box (P : DataA) (x : Vec P) : Prop :=
  ∀ j, 0 ≤ x j ∧ x j ≤ 1

noncomputable def DataA.total (P : DataA) (x : Vec P) (i : Row P) : ℝ :=
  ∑ j, min (P.a i j) (x j)

def DataA.sol (P : DataA) (x : Vec P) : Prop := P.box x ∧ ∀ i, P.total x i = P.b i

def DataA.minSol (P : DataA) (x : Vec P) : Prop :=
  P.sol x ∧ ∀ y : Vec P, P.sol y → y ≤ x → y = x

def DataA.maxSol (P : DataA) (x : Vec P) : Prop :=
  P.sol x ∧ ∀ y : Vec P, P.sol y → x ≤ y → y = x

noncomputable def DataA.rest (P : DataA) (i : Row P) (j : Col P) (x : Vec P) : ℝ :=
  ∑ k ∈ univ.erase j, min (P.a i k) (x k)

noncomputable def DataA.residual (P : DataA) (i : Row P) (j : Col P) : ℝ :=
  P.b i - ∑ k ∈ univ.erase j, P.a i k

noncomputable def DataA.lowerSet (P : DataA) (j : Col P) : Finset ℝ :=
  insert 0 (univ.image (fun i => P.residual i j))

noncomputable def DataA.lower (P : DataA) : Vec P :=
  fun j => (P.lowerSet j).max' (insert_nonempty _ _)

noncomputable def DataA.column (P : DataA) (j : Col P) : Finset ℝ :=
  univ.image (fun i => P.a i j)

theorem DataA.colNonempty (P : DataA) (j : Col P) : (P.column j).Nonempty :=
  ⟨P.a ⟨0, P.hm⟩ j, mem_image_of_mem _ (mem_univ _)⟩

noncomputable def DataA.upper (P : DataA) : Vec P :=
  fun j => (P.column j).max' (P.colNonempty j)

theorem DataA.total_mono (P : DataA) {x y : Vec P} (h : x ≤ y) (i : Row P) :
    P.total x i ≤ P.total y i :=
  sum_le_sum (fun j _ => min_le_min le_rfl (h j))

theorem DataA.split (P : DataA) (x : Vec P) (i : Row P) (j : Col P) :
    min (P.a i j) (x j) + P.rest i j x = P.total x i :=
  add_sum_erase univ (fun k => min (P.a i k) (x k)) (mem_univ j)

theorem DataA.sol.positive {P : DataA} {x : Vec P} (h : P.sol x) : 0 < x := by
  refine lt_of_le_of_ne (fun j => (h.1 j).1) ?_
  intro e
  let i : Row P := ⟨0, P.hm⟩
  have q := h.2 i
  rw [← e] at q
  have hz : P.total 0 i = 0 := by
    apply sum_eq_zero
    intro j _
    exact min_eq_right (P.ha i j).1
  exact (P.hb i).ne (hz.symm.trans q)

theorem DataA.sol.residual_le {P : DataA} {x : Vec P} (h : P.sol x)
    (i : Row P) (j : Col P) :
    P.residual i j ≤ P.b i - P.rest i j x ∧
    P.b i - P.rest i j x ≤ x j ∧ P.b i - P.rest i j x ≤ P.a i j := by
  have e := (P.split x i j).trans (h.2 i)
  have eq : P.b i - P.rest i j x = min (P.a i j) (x j) := by linarith
  refine ⟨sub_le_sub_left (sum_le_sum (fun _ _ => min_le_left _ _)) _, ?_⟩
  rw [eq]
  exact ⟨min_le_right _ _, min_le_left _ _⟩

def claim_1 : Prop := ∀ (P : DataA) (x : Vec P), P.sol x →
    0 < x ∧ (∀ i j, x j ≥ P.b i - P.rest i j x ∧ P.b i - P.rest i j x ≥ P.residual i j) ∧
    (∀ i j, P.a i j ≥ P.b i - P.rest i j x ∧ P.b i - P.rest i j x ≥ P.residual i j)

theorem prove_claim_1 : claim_1 := by
  intro P x h
  exact ⟨h.positive, fun i j => ⟨(h.residual_le i j).2.1, (h.residual_le i j).1⟩,
    fun i j => ⟨(h.residual_le i j).2.2, (h.residual_le i j).1⟩⟩

def claim_2 : Prop := ∀ (P : DataA) (y x z : Vec P), P.sol y → P.sol z →
    y ≤ x → x ≤ z → P.sol x

theorem prove_claim_2 : claim_2 := by
  intro P y x z hy hz hyx hxz
  exact ⟨fun j => ⟨(hy.1 j).1.trans (hyx j), (hxz j).trans (hz.1 j).2⟩,
    fun i => le_antisymm ((P.total_mono hxz i).trans_eq (hz.2 i))
      ((hy.2 i).symm.le.trans (P.total_mono hyx i))⟩

theorem DataA.a_le_upper (P : DataA) (i : Row P) (j : Col P) : P.a i j ≤ P.upper j :=
  le_max' (P.column j) _ (mem_image_of_mem _ (mem_univ i))

theorem DataA.upper_attained (P : DataA) (j : Col P) : ∃ i, P.a i j = P.upper j := by
  obtain ⟨i, _, e⟩ := mem_image.mp (max'_mem (P.column j) (P.colNonempty j))
  exact ⟨i, e⟩

theorem DataA.upper_box (P : DataA) : P.box P.upper := by
  intro j
  obtain ⟨i, e⟩ := P.upper_attained j
  rw [← e]
  exact P.ha i j

theorem DataA.upper_iff (P : DataA) (j : Col P) (x : ℝ) :
    x ≤ P.upper j ↔ ∃ i, x ≤ P.a i j := by
  constructor
  · intro h
    obtain ⟨i, e⟩ := P.upper_attained j
    exact ⟨i, h.trans_eq e.symm⟩
  rintro ⟨i, hi⟩
  exact hi.trans (P.a_le_upper _ _)

theorem DataA.upper_strict (P : DataA) (j : Col P) (x : ℝ) :
    x < P.upper j ↔ ∃ i, x < P.a i j := by
  constructor
  · intro h
    obtain ⟨i, e⟩ := P.upper_attained j
    exact ⟨i, h.trans_eq e.symm⟩
  rintro ⟨i, hi⟩
  exact hi.trans_le (P.a_le_upper _ _)

theorem DataA.sol.term_eq {P : DataA} {x y : Vec P} (hx : P.sol x) (hy : P.sol y)
    (hle : x ≤ y) (i : Row P) (j : Col P) :
    min (P.a i j) (x j) = min (P.a i j) (y j) := by
  have h : ∀ k ∈ (univ : Finset (Col P)), min (P.a i k) (x k) ≤ min (P.a i k) (y k) :=
    fun k _ => min_le_min le_rfl (hle k)
  exact (sum_eq_sum_iff_of_le h).mp ((hx.2 i).trans (hy.2 i).symm) j (mem_univ j)

noncomputable def DataA.down (P : DataA) (x : Vec P) : Vec P :=
  fun j => min (P.upper j) (x j)

noncomputable def DataA.up (P : DataA) (x : Vec P) : Vec P :=
  fun j => if P.upper j ≤ x j then 1 else x j

theorem DataA.sol.down_sol {P : DataA} {x : Vec P} (h : P.sol x) : P.sol (P.down x) := by
  refine ⟨fun j => ⟨le_min (P.upper_box j).1 (h.1 j).1,
    (min_le_right _ _).trans (h.1 j).2⟩, ?_⟩
  intro i
  refine Eq.trans ?_ (h.2 i)
  apply sum_congr rfl
  intro j _
  rw [DataA.down, ← min_assoc, min_eq_left (P.a_le_upper i j)]

theorem DataA.sol.up_sol {P : DataA} {x : Vec P} (h : P.sol x) : P.sol (P.up x) := by
  constructor
  · intro j
    rw [DataA.up]
    split
    · exact ⟨zero_le_one, le_rfl⟩
    exact h.1 j
  intro i
  refine Eq.trans ?_ (h.2 i)
  apply sum_congr rfl
  intro j _
  rw [DataA.up]
  split
  · rename_i he
    rw [min_eq_left (P.ha i j).2, min_eq_left ((P.a_le_upper i j).trans he)]
  rfl

theorem DataA.down_le (P : DataA) (x : Vec P) : P.down x ≤ x := fun _ => min_le_right _ _

theorem DataA.sol.le_up {P : DataA} {x : Vec P} (h : P.sol x) : x ≤ P.up x := by
  intro j
  rw [DataA.up]
  split
  · exact (h.1 j).2
  exact le_rfl

theorem DataA.sol.min_iff {P : DataA} {x : Vec P} (h : P.sol x) :
    P.minSol x ↔ x ≤ P.upper := by
  constructor
  · intro k
    have e := k.2 _ h.down_sol (P.down_le x)
    intro j
    exact (congrFun e j).symm.le.trans (min_le_left _ _)
  intro k
  refine ⟨h, ?_⟩
  intro y hy he
  funext j
  obtain ⟨i, ei⟩ := P.upper_attained j
  have eq := hy.term_eq h he i j
  rwa [ei, min_eq_right ((he j).trans (k j)), min_eq_right (k j)] at eq

def claim_3 : Prop := ∀ (P : DataA) (x : Vec P), P.sol x →
    (P.minSol x ↔ ∀ j, ∃ i, x j ≤ P.a i j)

theorem prove_claim_3 : claim_3 := by
  intro P x h
  rw [h.min_iff, Pi.le_def]
  exact forall_congr' (fun j => P.upper_iff j (x j))

theorem DataA.lower_nonneg (P : DataA) (j : Col P) : 0 ≤ P.lower j :=
  le_max' (P.lowerSet j) _ (mem_insert_self _ _)

theorem DataA.sol.lower_le {P : DataA} {x : Vec P} (h : P.sol x) : P.lower ≤ x := by
  intro j
  apply max'_le
  intro y hy
  rcases mem_insert.mp hy with e | e
  · rw [e]
    exact (h.1 j).1
  obtain ⟨i, _, rfl⟩ := mem_image.mp e
  exact (h.residual_le i j).1.trans (h.residual_le i j).2.1

theorem DataA.sol.valid {P : DataA} {x : Vec P} (h : P.sol x) :
    P.lower ≤ P.upper := by
  intro j
  exact (h.down_sol.lower_le j).trans (min_le_left _ _)

def claim_4 : Prop := ∀ (P : DataA) (x : Vec P), P.sol x → P.lower ≤ x

theorem prove_claim_4 : claim_4 := fun _ _ h => h.lower_le

noncomputable def DataA.above (P : DataA) (j : Col P) : Finset ℝ :=
  (P.column j).filter (fun z => P.lower j < z)

noncomputable def DataA.Q (P : DataA) (j : Col P) : Finset ℝ :=
  insert (P.lower j) (P.above j)

noncomputable def DataA.t (P : DataA) (j : Col P) : ℕ := (P.above j).card

noncomputable def DataA.q (P : DataA) (j : Col P) (k : ℕ) : ℝ :=
  if h : k < (P.Q j).card then (P.Q j).orderEmbOfFin rfl ⟨k, h⟩ else P.lower j

theorem DataA.Q_card (P : DataA) (j : Col P) : (P.Q j).card = P.t j + 1 := by
  apply card_insert_of_notMem
  simp [above]

theorem DataA.q_mem (P : DataA) (j : Col P) (k : ℕ) : P.q j k ∈ P.Q j := by
  rw [q]
  split
  · exact orderEmbOfFin_mem _ _ _
  exact mem_insert_self _ _

theorem DataA.Q_index (P : DataA) (j : Col P) {u : ℝ} (hu : u ∈ P.Q j) :
    ∃ k : ℕ, k ≤ P.t j ∧ P.q j k = u := by
  have h : u ∈ Set.range ((P.Q j).orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]
    exact hu
  obtain ⟨k, hk⟩ := h
  refine ⟨k.val, ?_, ?_⟩
  · have v := k.isLt
    have z := P.Q_card j
    omega
  rw [q, dite_eq_left k.isLt]
  exact hk

theorem DataA.q_lt (P : DataA) (j : Col P) {k l : ℕ} (h : k < l) (hl : l ≤ P.t j) :
    P.q j k < P.q j l := by
  have a : l < (P.Q j).card := by rw [P.Q_card]; omega
  rw [q, q, dite_eq_left (h.trans a), dite_eq_left a]
  exact (P.Q j).orderEmbOfFin rfl |>.strictMono (show (⟨k, h.trans a⟩ :
    Fin (P.Q j).card) < ⟨l, a⟩ from h)

theorem DataA.q_mono (P : DataA) (j : Col P) {k l : ℕ} (h : k ≤ l) (hl : l ≤ P.t j) :
    P.q j k ≤ P.q j l := by
  rcases h.eq_or_lt with e | e
  · rw [e]
  exact (P.q_lt j e hl).le

theorem DataA.Q_cases (P : DataA) (j : Col P) {u : ℝ} :
    u ∈ P.Q j ↔ u = P.lower j ∨ (∃ i, P.a i j = u) ∧ P.lower j < u := by
  simp [Q, above, column]

theorem DataA.q_lower (P : DataA) (j : Col P) (k : ℕ) : P.lower j ≤ P.q j k := by
  rcases (P.Q_cases j).mp (P.q_mem j k) with e | e
  · exact e.ge
  exact e.2.le

theorem DataA.q_zero (P : DataA) (j : Col P) : P.q j 0 = P.lower j := by
  obtain ⟨k, hk, e⟩ := P.Q_index j (show P.lower j ∈ P.Q j from mem_insert_self _ _)
  exact le_antisymm ((P.q_mono j (Nat.zero_le _) hk).trans_eq e) (P.q_lower j _)

theorem DataA.q_col (P : DataA) (j : Col P) {k : ℕ} (hk : 0 < k) (h : k ≤ P.t j) :
    ∃ i, P.a i j = P.q j k := by
  rcases (P.Q_cases j).mp (P.q_mem j k) with e | e
  · exact False.elim ((P.q_lt j hk h).ne ((P.q_zero j).trans e.symm))
  exact e.1

theorem DataA.q_upper (P : DataA) (v : P.lower ≤ P.upper) (j : Col P) (k : ℕ) :
    P.q j k ≤ P.upper j := by
  rcases (P.Q_cases j).mp (P.q_mem j k) with e | ⟨⟨i, e⟩, _⟩
  · exact e.le.trans (v j)
  exact e.ge.trans (P.a_le_upper i j)

theorem DataA.q_last (P : DataA) (v : P.lower ≤ P.upper) (j : Col P) :
    P.q j (P.t j) = P.upper j := by
  have hu : P.upper j ∈ P.Q j := by
    rw [P.Q_cases]
    rcases (v j).eq_or_lt with e | e
    · exact Or.inl e.symm
    exact Or.inr ⟨P.upper_attained _, e⟩
  obtain ⟨k, hk, e⟩ := P.Q_index j hu
  exact le_antisymm (P.q_upper v _ _) (e.ge.trans (P.q_mono j hk le_rfl))

theorem DataA.adjacent (P : DataA) (j : Col P) {k : ℕ} (hk : 0 < k) (ht : k ≤ P.t j)
    (i : Row P) : P.q j k ≤ P.a i j ∨ P.a i j ≤ P.q j (k - 1) := by
  rcases le_or_gt (P.a i j) (P.lower j) with h | h
  · exact Or.inr (h.trans (P.q_lower _ _))
  have ha := (P.Q_cases j).mpr (Or.inr ⟨⟨i, rfl⟩, h⟩)
  obtain ⟨l, hl, hq⟩ := P.Q_index j ha
  rcases le_or_gt k l with e | e
  · exact Or.inl ((P.q_mono j e hl).trans_eq hq)
  exact Or.inr (hq.ge.trans (P.q_mono j (by omega) (by omega)))

def DataA.Kj (P : DataA) (j : Col P) (k : ℕ) : Prop :=
  if P.lower j = P.upper j then k = 0 else 0 < k ∧ k ≤ P.t j

def DataA.K (P : DataA) (k : Col P → ℕ) : Prop := ∀ j, P.Kj j (k j)

theorem DataA.last_valid (P : DataA) (v : P.lower ≤ P.upper) (j : Col P) :
    P.Kj j (P.t j) := by
  unfold Kj
  split
  · rename_i h
    by_contra ht
    have q := P.q_lt j (Nat.pos_of_ne_zero ht) le_rfl
    rw [P.q_zero, P.q_last v] at q
    exact q.ne h
  rename_i h
  refine ⟨Nat.pos_of_ne_zero ?_, le_rfl⟩
  intro e
  have q := P.q_last v j
  rw [e, P.q_zero] at q
  exact h q

theorem DataA.k_upper (P : DataA) (j : Col P) {k : ℕ} (h : P.Kj j k) :
    P.q j k ≤ P.upper j := by
  unfold Kj at h
  split at h
  · rename_i he
    rw [h, P.q_zero, he]
  obtain ⟨i, hi⟩ := P.q_col _ h.1 h.2
  exact hi.ge.trans (P.a_le_upper i j)

theorem DataA.open_cell (P : DataA) {x : ℝ} (j : Col P)
    (v : P.lower ≤ P.upper) (lo : P.lower j ≤ x) (hi : x < P.upper j) :
    ∃ k : ℕ, 0 < k ∧ k ≤ P.t j ∧ P.q j (k - 1) ≤ x ∧ x < P.q j k := by
  have ex : ∃ k : ℕ, k ≤ P.t j ∧ x < P.q j k :=
    ⟨P.t j, le_rfl, hi.trans_eq (P.q_last v j).symm⟩
  let k := Nat.find ex
  have e : k ≤ P.t j ∧ x < P.q j k := Nat.find_spec ex
  have hk : 0 < k := Nat.pos_of_ne_zero (by
    intro he
    have hv := e.2
    rw [he, q_zero] at hv
    exact lo.not_gt hv)
  refine ⟨k, hk, e.1, ?_, e.2⟩
  apply le_of_not_gt
  intro gt
  exact Nat.find_min ex (show k - 1 < k by omega) ⟨(Nat.sub_le _ _).trans e.1, gt⟩

def claim_5 : Prop := ∀ (P : DataA) (x : Vec P), P.sol x →
    (P.minSol x ↔ ∃ k : Col P → ℕ, P.K k ∧ ∀ j, x j ≤ P.q j (k j))

theorem prove_claim_5 : claim_5 := by
  intro P x h
  rw [h.min_iff]
  constructor
  · intro e
    exact ⟨P.t, P.last_valid h.valid, fun j => (e j).trans_eq (P.q_last h.valid j).symm⟩
  rintro ⟨k, hk, v⟩ j
  exact (v j).trans (P.k_upper j (hk j))

noncomputable def DataA.delta (P : DataA) (i : Row P) (j : Col P) (k : ℕ) : ℝ :=
  if P.q j k ≤ P.a i j then 1 else 0

noncomputable def DataA.linear (P : DataA) (i : Row P) (j : Col P) (k : ℕ) (v : ℝ) : ℝ :=
  P.delta i j k * v + (1 - P.delta i j k) * P.a i j

theorem DataA.linear_eq (P : DataA) (i : Row P) (j : Col P) {k : ℕ} {v : ℝ}
    (hk : 0 < k) (ht : k ≤ P.t j) (l : P.q j (k - 1) ≤ v) (h : v ≤ P.q j k) :
    P.linear i j k v = min (P.a i j) v := by
  unfold linear delta
  split
  · rename_i e
    rw [min_eq_right (h.trans e)]
    ring
  rename_i e
  rw [min_eq_left (((P.adjacent j hk ht i).resolve_left e).trans l)]
  ring

def DataA.band6 (P : DataA) (j : Col P) (k : ℕ) (v : ℝ) : Prop :=
  if P.lower j = P.upper j then v = P.q j 0 else P.q j (k - 1) ≤ v ∧ v ≤ P.q j k

noncomputable def DataA.term6 (P : DataA) (i : Row P) (j : Col P) (k : ℕ) (v : ℝ) : ℝ :=
  if P.lower j = P.upper j then min (P.a i j) (P.q j 0) else P.linear i j k v

def DataA.eq6 (P : DataA) (k : Col P → ℕ) (x : Vec P) : Prop :=
  (∀ j, P.band6 j (k j) (x j)) ∧ ∀ i, ∑ j, P.term6 i j (k j) (x j) = P.b i

theorem DataA.band6_exists (P : DataA) (j : Col P) (v : P.lower ≤ P.upper) {x : ℝ}
    (l : P.lower j ≤ x) (u : x ≤ P.upper j) : ∃ k, P.Kj j k ∧ P.band6 j k x := by
  by_cases e : P.lower j = P.upper j
  · refine ⟨0, ?_⟩
    rw [Kj, band6, ite_eq_left e, ite_eq_left e, P.q_zero]
    exact ⟨rfl, le_antisymm (u.trans_eq e.symm) l⟩
  rcases u.eq_or_lt with he | he
  · have hk := P.last_valid v j
    refine ⟨P.t j, hk, ?_⟩
    rw [band6, ite_eq_right e, he, P.q_last v]
    exact ⟨P.q_upper v _ _, le_rfl⟩
  obtain ⟨k, h1, h2, h3, h4⟩ := P.open_cell j v l he
  exact ⟨k, by rw [Kj, ite_eq_right e]; exact ⟨h1, h2⟩,
    by rw [band6, ite_eq_right e]; exact ⟨h3, h4.le⟩⟩

theorem DataA.band6_bounds (P : DataA) (j : Col P) {k : ℕ} {x : ℝ} (h : P.Kj j k)
    (hx : P.band6 j k x) : P.lower j ≤ x ∧ x ≤ P.upper j := by
  unfold band6 at hx
  split at hx
  · rename_i e
    rw [hx, P.q_zero, e]
    exact ⟨le_rfl, le_rfl⟩
  exact ⟨(P.q_lower j _).trans hx.1, hx.2.trans (P.k_upper _ h)⟩

theorem DataA.term6_eq (P : DataA) (i : Row P) (j : Col P) {k : ℕ} {x : ℝ}
    (h : P.Kj j k) (hx : P.band6 j k x) : P.term6 i j k x = min (P.a i j) x := by
  unfold band6 at hx
  unfold Kj at h
  unfold term6
  split
  · rename_i e
    rw [ite_eq_left e] at hx
    rw [hx]
  rename_i e
  rw [ite_eq_right e] at h hx
  exact P.linear_eq _ _ h.1 h.2 hx.1 hx.2

theorem DataA.eq6_iff {P : DataA} {k : Col P → ℕ} (hk : P.K k) (x : Vec P) :
    P.eq6 k x ↔ P.sol x ∧ ∀ j, P.band6 j (k j) (x j) := by
  have hs (h : ∀ j, P.band6 j (k j) (x j)) (i : Row P) :
      ∑ j, P.term6 i j (k j) (x j) = P.total x i :=
    sum_congr rfl (fun j _ => P.term6_eq _ _ (hk j) (h j))
  constructor
  · rintro ⟨h, e⟩
    refine ⟨⟨?_, fun i => (hs h i).symm.trans (e i)⟩, h⟩
    intro j
    obtain ⟨l, u⟩ := P.band6_bounds j (hk j) (h j)
    exact ⟨(P.lower_nonneg j).trans l, u.trans (P.upper_box j).2⟩
  rintro ⟨h, e⟩
  exact ⟨e, fun i => (hs e i).trans (h.2 i)⟩

def claim_6 : Prop := ∀ (P : DataA) (x : Vec P),
    P.minSol x ↔ ∃ k : Col P → ℕ, P.K k ∧ P.eq6 k x

theorem prove_claim_6 : claim_6 := by
  intro P x
  constructor
  · intro h
    have v := h.1.min_iff.mp h
    have hx (j : Col P) := P.band6_exists j h.1.valid (h.1.lower_le j) (v j)
    let k := fun j => Classical.choose (hx j)
    have hk : P.K k := fun j => (Classical.choose_spec (hx j)).1
    exact ⟨k, hk, (DataA.eq6_iff hk x).mpr
      ⟨h.1, fun j => (Classical.choose_spec (hx j)).2⟩⟩
  rintro ⟨k, hk, e⟩
  obtain ⟨h, hc⟩ := (DataA.eq6_iff hk x).mp e
  exact h.min_iff.mpr (fun j => (P.band6_bounds j (hk j) (hc j)).2)

def claim_7 : Prop := ∀ (P : DataA) (k : Col P → ℕ), P.K k →
    ∀ x : Vec P, P.eq6 k x → P.minSol x

theorem prove_claim_7 : claim_7 := fun P k hk x e => (prove_claim_6 P x).mpr ⟨k, hk, e⟩

theorem DataA.sol.max_iff {P : DataA} {x : Vec P} (h : P.sol x) :
    P.maxSol x ↔ ∀ j, x j ≠ 1 → x j < P.upper j := by
  constructor
  · intro k j hj
    by_contra! e
    have q := congrFun (k.2 _ h.up_sol h.le_up) j
    rw [DataA.up, ite_eq_left e] at q
    exact hj q.symm
  intro k
  refine ⟨h, ?_⟩
  intro y hy he
  funext j
  rcases (he j).eq_or_lt with e | e
  · exact e.symm
  have v := k j (e.trans_le (hy.1 j).2).ne
  obtain ⟨i, hi⟩ := P.upper_attained j
  have eq := h.term_eq hy he i j
  rw [hi, min_eq_right v.le] at eq
  exact False.elim ((lt_min v e).ne eq)

def claim_8 : Prop := ∀ (P : DataA) (x : Vec P), P.sol x →
    (P.maxSol x ↔ ∀ j, x j ≠ 1 → ∃ i, x j < P.a i j)

theorem prove_claim_8 : claim_8 := by
  intro P x h
  rw [h.max_iff]
  exact forall_congr' fun j => imp_congr_right fun _ => P.upper_strict _ _

abbrev ChoiceM := Option ℕ

def DataA.Mj (P : DataA) (j : Col P) : ChoiceM → Prop
  | none => True
  | some k => P.Kj j k ∧ k ≠ 0

def DataA.M (P : DataA) (m : Col P → ChoiceM) : Prop := ∀ j, P.Mj j (m j)

def DataA.band9 (P : DataA) (j : Col P) (m : ChoiceM) (v : ℝ) : Prop :=
  match m with
  | none => v = 1
  | some k => P.q j (k - 1) ≤ v ∧ v < P.q j k

noncomputable def DataA.term9 (P : DataA) (i : Row P) (j : Col P) (m : ChoiceM) (v : ℝ) : ℝ :=
  match m with
  | none => P.a i j
  | some k => P.linear i j k v

def DataA.eq9 (P : DataA) (m : Col P → ChoiceM) (x : Vec P) : Prop :=
  (∀ j, P.band9 j (m j) (x j)) ∧ ∀ i, ∑ j, P.term9 i j (m j) (x j) = P.b i

theorem DataA.mj_some (P : DataA) (j : Col P) {k : ℕ} (h : P.Mj j (some k)) :
    0 < k ∧ k ≤ P.t j := by
  rw [Mj, Kj] at h
  split at h
  · exact (h.2 h.1).elim
  exact h.1

theorem DataA.band9_exists (P : DataA) (j : Col P) (v : P.lower ≤ P.upper) {x : ℝ}
    (l : P.lower j ≤ x) (u : x ≠ 1 → x < P.upper j) :
    ∃ m, P.Mj j m ∧ P.band9 j m x := by
  by_cases hx : x = 1
  · exact ⟨none, trivial, hx⟩
  have hu := u hx
  obtain ⟨k, h1, h2, h3, h4⟩ := P.open_cell j v l hu
  refine ⟨some k, ?_, h3, h4⟩
  rw [Mj, Kj, ite_eq_right (l.trans_lt hu).ne]
  exact ⟨⟨h1, h2⟩, h1.ne'⟩

theorem DataA.band9_bounds (P : DataA) (j : Col P) {m : ChoiceM} {x : ℝ}
    (h : P.Mj j m) (hx : P.band9 j m x) :
    (0 ≤ x ∧ x ≤ 1) ∧ (x ≠ 1 → x < P.upper j) ∧ (m = none ↔ x = 1) := by
  cases m with
  | none =>
    change x = 1 at hx
    simp [hx]
  | some k =>
    rw [Mj] at h
    rw [band9] at hx
    have v := hx.2.trans_le (P.k_upper j h.1)
    have u := v.trans_le (P.upper_box j).2
    exact ⟨⟨(P.lower_nonneg j).trans ((P.q_lower j _).trans hx.1), u.le⟩,
      fun _ => v, iff_of_false (by simp) u.ne⟩

theorem DataA.term9_eq (P : DataA) (i : Row P) (j : Col P) {m : ChoiceM} {x : ℝ}
    (h : P.Mj j m) (hx : P.band9 j m x) : P.term9 i j m x = min (P.a i j) x := by
  cases m with
  | none =>
    change x = 1 at hx
    rw [term9, hx, min_eq_left (P.ha i j).2]
  | some k =>
    obtain ⟨hk, ht⟩ := P.mj_some j h
    rw [band9] at hx
    exact P.linear_eq _ _ hk ht hx.1 hx.2.le

theorem DataA.eq9_iff {P : DataA} {m : Col P → ChoiceM} (hm : P.M m) (x : Vec P) :
    P.eq9 m x ↔ P.sol x ∧ ∀ j, P.band9 j (m j) (x j) := by
  have hs (h : ∀ j, P.band9 j (m j) (x j)) (i : Row P) :
      ∑ j, P.term9 i j (m j) (x j) = P.total x i :=
    sum_congr rfl (fun j _ => P.term9_eq _ _ (hm j) (h j))
  constructor
  · rintro ⟨h, e⟩
    exact ⟨⟨fun j => (P.band9_bounds j (hm j) (h j)).1, fun i =>
      (hs h i).symm.trans (e i)⟩, h⟩
  rintro ⟨h, e⟩
  exact ⟨e, fun i => (hs e i).trans (h.2 i)⟩

def claim_9 : Prop := ∀ (P : DataA) (x : Vec P),
    P.maxSol x ↔ ∃ m : Col P → ChoiceM, P.M m ∧ P.eq9 m x

theorem prove_claim_9 : claim_9 := by
  intro P x
  constructor
  · intro h
    have v := h.1.max_iff.mp h
    have hx (j : Col P) := P.band9_exists j h.1.valid (h.1.lower_le j) (v j)
    let m := fun j => Classical.choose (hx j)
    have hm : P.M m := fun j => (Classical.choose_spec (hx j)).1
    exact ⟨m, hm, (DataA.eq9_iff hm x).mpr
      ⟨h.1, fun j => (Classical.choose_spec (hx j)).2⟩⟩
  rintro ⟨m, hm, e⟩
  obtain ⟨h, hc⟩ := (DataA.eq9_iff hm x).mp e
  exact h.max_iff.mpr (fun j => (P.band9_bounds j (hm j) (hc j)).2.1)

def claim_10 : Prop := ∀ (P : DataA) (m : Col P → ChoiceM), P.M m →
    ∀ x : Vec P, P.eq9 m x → P.maxSol x

theorem prove_claim_10 : claim_10 := fun P m hm x e => (prove_claim_9 P x).mpr ⟨m, hm, e⟩

theorem DataA.sol.down_min {P : DataA} {x : Vec P} (h : P.sol x) : P.minSol (P.down x) :=
  h.down_sol.min_iff.mpr (fun _ => min_le_left _ _)

theorem DataA.sol.up_max {P : DataA} {x : Vec P} (h : P.sol x) : P.maxSol (P.up x) := by
  apply h.up_sol.max_iff.mpr
  intro j
  rw [DataA.up]
  split
  · exact fun e => (e rfl).elim
  rename_i he
  exact fun _ => lt_of_not_ge he

def claim_11 : Prop := ∀ (P : DataA) (x : Vec P), P.sol x →
    ∃ l u : Vec P, P.minSol l ∧ P.maxSol u ∧ l ≤ x ∧ x ≤ u

theorem prove_claim_11 : claim_11 := fun P x h =>
  ⟨P.down x, P.up x, h.down_min, h.up_max, P.down_le x, h.le_up⟩

def claim_12 : Prop := ∀ P : DataA, (∃ x, P.sol x) →
    {x | P.sol x} = ⋃ l ∈ {l | P.minSol l}, ⋃ u ∈ {u | P.maxSol u}, Set.Icc l u

theorem prove_claim_12 : claim_12 := by
  intro P _
  apply Set.ext
  intro x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Icc]
  constructor
  · intro h
    exact ⟨P.down x, h.down_min, P.up x, h.up_max, P.down_le x, h.le_up⟩
  rintro ⟨l, hl, u, hu, h1, h2⟩
  exact prove_claim_2 P l x u hl.1 hu.1 h1 h2

def claim_13 : Prop := ∀ (P : DataA) (x : Vec P), P.sol x → (P.minSol x ↔ x ≤ P.upper)

theorem prove_claim_13 : claim_13 := fun _ _ h => h.min_iff

def claim_14 : Prop := ∀ (P : DataA) (x : Vec P), P.minSol x → P.lower ≤ x ∧ x ≤ P.upper

theorem prove_claim_14 : claim_14 := fun _ _ h => ⟨h.1.lower_le, h.1.min_iff.mp h⟩

def claim_15 : Prop := ∀ P : DataA, P.sol P.lower →
    P.minSol P.lower ∧ ∀ x, P.minSol x → x = P.lower

theorem prove_claim_15 : claim_15 := fun _ h =>
  ⟨h.min_iff.mpr h.valid, fun _ v => (v.2 _ h v.1.lower_le).symm⟩

def claim_16 : Prop := ∀ P : DataA, (∃ x, P.sol x) → ∀ j, P.t j = 0 → P.lower j = P.upper j

theorem prove_claim_16 : claim_16 := by
  rintro P ⟨x, hx⟩ j hj
  have e := P.q_last hx.valid j
  rwa [hj, P.q_zero] at e

def claim_17 : Prop := ∀ P : DataA, P.sol 1 →
    P.maxSol 1 ∧ ∀ x, P.maxSol x → x = 1

theorem prove_claim_17 : claim_17 := by
  intro P h
  exact ⟨⟨h, fun _ k v => le_antisymm (fun j => (k.1 j).2) v⟩,
    fun _ k => (k.2 _ h (fun j => (k.1.1 j).2)).symm⟩

noncomputable def DataA.algorithm1 (P : DataA) : Set (Vec P) := by
  classical
  exact if P.sol P.lower then {P.lower}
    else ⋃ k ∈ {k | P.K k}, {x | P.eq6 k x}

noncomputable def DataA.algorithm2 (P : DataA) : Set (Vec P) := by
  classical
  exact if P.sol 1 then {1}
    else ⋃ m ∈ {m | P.M m}, {x | P.eq9 m x}

def claim_18 : Prop := ∀ P : DataA, P.algorithm1 = {x | P.minSol x} ∧
    {x | P.minSol x} = ⋃ k ∈ {k | P.K k}, {x | P.eq6 k x}

theorem prove_claim_18 : claim_18 := by
  intro P
  have e : {x | P.minSol x} = ⋃ k ∈ {k | P.K k}, {x | P.eq6 k x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact prove_claim_6 P x
  refine ⟨?_, e⟩
  rw [DataA.algorithm1]
  split
  · rename_i h
    ext x
    exact ⟨fun hx => (show x = P.lower from hx).symm ▸ (prove_claim_15 _ h).1,
      fun hx => (prove_claim_15 _ h).2 x hx⟩
  exact e.symm

def claim_19 : Prop := ∀ P : DataA, P.algorithm2 = {x | P.maxSol x} ∧
    {x | P.maxSol x} = ⋃ m ∈ {m | P.M m}, {x | P.eq9 m x}

theorem prove_claim_19 : claim_19 := by
  intro P
  have e : {x | P.maxSol x} = ⋃ m ∈ {m | P.M m}, {x | P.eq9 m x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact prove_claim_9 P x
  refine ⟨?_, e⟩
  rw [DataA.algorithm2]
  split
  · rename_i h
    ext x
    exact ⟨fun hx => (show x = 1 from hx).symm ▸ (prove_claim_17 _ h).1,
      fun hx => (prove_claim_17 _ h).2 x hx⟩
  exact e.symm

noncomputable abbrev flatOne : DataA :=
  ⟨1, 1, by decide, by decide, fun _ _ => 1 / 2, fun _ => 1 / 2,
    by intro i j; norm_num, by intro i; norm_num⟩

theorem flatOne_sol : flatOne.sol 1 := by
  refine ⟨fun j => ⟨zero_le_one, le_rfl⟩, ?_⟩
  intro i
  change (∑ _ : Fin 1, min ((1 : ℝ) / 2) 1) = 1 / 2
  norm_num

theorem half_min : flatOne.minSol (fun _ => 1 / 2) := by
  have h : flatOne.sol (fun _ => 1 / 2) := by
    refine ⟨fun j => ⟨by norm_num, by norm_num⟩, ?_⟩
    intro i
    change (∑ _ : Fin 1, min ((1 : ℝ) / 2) (1 / 2)) = 1 / 2
    norm_num
  exact (prove_claim_3 _ _ h).mpr (fun j => ⟨⟨0, flatOne.hm⟩, le_rfl⟩)

def claim_20 : Prop := ∀ P : DataA, P.sol 1 → {x | P.minSol x} = ({1} : Set (Vec P))

theorem refute_claim_20 : ¬ claim_20 := by
  intro q
  have e : (fun _ => 1 / 2) ∈ {x | flatOne.minSol x} := half_min
  rw [q flatOne flatOne_sol, Set.mem_singleton_iff] at e
  have v := congrFun e ⟨0, flatOne.hn⟩
  norm_num at v

noncomputable abbrev diagonal : DataA :=
  ⟨2, 2, by decide, by decide, fun i j => if i = j then 1 else 0, fun _ => 1 / 2,
    by intro i j; split <;> norm_num, by intro i; norm_num⟩

noncomputable def halves : Vec diagonal := fun _ => 1 / 2

theorem diag_sol : diagonal.sol halves := by
  refine ⟨fun j => ⟨by norm_num [halves], by norm_num [halves]⟩, ?_⟩
  intro i
  change Fin 2 at i
  change (∑ j : Fin 2, min (if i = j then (1 : ℝ) else 0) (1 / 2)) = 1 / 2
  fin_cases i <;> norm_num [Fin.sum_univ_succ]

theorem diag_max : diagonal.maxSol halves := by
  apply (prove_claim_8 _ _ diag_sol).mpr
  intro j _
  exact ⟨j, by change (1 : ℝ) / 2 < if j = j then 1 else 0; norm_num⟩

def claim_21 : Prop := ∀ (P : DataA) (x : Vec P), P.sol x →
    (∀ i, ∃ j, x j ≠ 1 ∧ P.a i j ≤ x j ∧ x j < 1) → ¬ P.maxSol x

theorem refute_claim_21 : ¬ claim_21 := by
  intro q
  apply q diagonal halves diag_sol _ diag_max
  intro i
  change Fin 2 at i
  fin_cases i
  · exact ⟨1, by norm_num [halves, diagonal]⟩
  exact ⟨0, by norm_num [halves, diagonal]⟩

def claim_22 : Prop := ∀ (P : DataA) (x : Vec P), P.maxSol x →
    ∃ i, ∀ j, x j ≠ 1 → x j < P.a i j

theorem refute_claim_22 : ¬ claim_22 := by
  intro q
  obtain ⟨i, h⟩ := q diagonal halves diag_max
  change Fin 2 at i
  fin_cases i
  · have e := h 1 (by norm_num [halves])
    norm_num [diagonal, halves] at e
  have e := h 0 (by norm_num [halves])
  norm_num [diagonal, halves] at e

def claim_23 : Prop := ∀ (P : DataA) (m : Col P → ChoiceM) (x : Vec P),
    P.M m → P.eq9 m x → {j | m j = none} = {j | x j = 1}

theorem prove_claim_23 : claim_23 := by
  intro P m x hm e
  exact Set.ext (fun j => (P.band9_bounds _ (hm j) (e.1 j)).2.2)

def claim_24 : Prop := ∀ (P : DataA) (x : Vec P), P.sol x →
    ((¬ P.minSol x) → (∃ j, P.upper j < x j) ∧ P.minSol (P.down x) ∧ P.down x < x) ∧
    ((¬ P.maxSol x) → (∃ j, x j ≠ 1 ∧ P.upper j ≤ x j) ∧ P.maxSol (P.up x) ∧ x < P.up x)

theorem prove_claim_24 : claim_24 := by
  intro P x h
  constructor
  · intro k
    have hl : ¬ ∀ j, x j ≤ P.upper j := fun p => k (h.min_iff.mpr p)
    obtain ⟨j, hj⟩ := not_forall.mp hl
    exact ⟨⟨j, lt_of_not_ge hj⟩, h.down_min, lt_of_le_of_ne (P.down_le x)
      (fun e => k (e ▸ h.down_min))⟩
  intro k
  have hl := mt h.max_iff.mpr k
  obtain ⟨j, hj⟩ := not_forall.mp hl
  obtain ⟨e, he⟩ := not_imp.mp hj
  exact ⟨⟨j, e, le_of_not_gt he⟩, h.up_max, lt_of_le_of_ne h.le_up
    (fun eq => k (eq.symm ▸ h.up_max))⟩

def DataA.feasible (P : DataA) (x : Vec P) : Prop :=
  P.box x ∧ ∀ i, P.b i ≤ P.total x i

def claim_25 : Prop := ∀ (P : DataA) (x : Vec P), P.minSol x →
    P.feasible x ∧ ∀ y, P.feasible y → y ≤ x → y = x

theorem prove_claim_25 : claim_25 := by
  intro P x h
  refine ⟨⟨h.1.1, fun i => (h.1.2 i).ge⟩, ?_⟩
  intro y hy e
  exact h.2 y ⟨hy.1, fun i => le_antisymm ((P.total_mono e i).trans_eq (h.1.2 i)) (hy.2 i)⟩ e

def claim_26 : Prop := ∀ (P : DataA) (j : Col P) (k : ℕ), 0 < k → k ≤ P.t j →
    ∀ i, (P.q j k ≤ P.a i j ∧ P.delta i j k = 1) ∨
      (P.a i j ≤ P.q j (k - 1) ∧ P.delta i j k = 0)

theorem prove_claim_26 : claim_26 := by
  intro P j k h ht i
  rw [DataA.delta]
  split
  · rename_i e
    exact Or.inl ⟨e, rfl⟩
  rename_i e
  exact Or.inr ⟨(P.adjacent j h ht i).resolve_left e, rfl⟩

noncomputable abbrev paperA : DataA :=
  ⟨2, 3, by decide, by decide,
    ![![(4 : ℝ) / 10, 6 / 10, 5 / 10], ![7 / 10, 5 / 10, 8 / 10]],
    ![(14 : ℝ) / 10, 15 / 10],
    by intro i j; fin_cases i <;> fin_cases j <;> norm_num,
    by intro i; fin_cases i <;> norm_num⟩

abbrev Triple := Fin 3 → ℝ

noncomputable def loEx : Triple := ![(3 : ℝ) / 10, 5 / 10, 4 / 10]
noncomputable def hiEx : Triple := ![(7 : ℝ) / 10, 6 / 10, 8 / 10]

theorem col3 {p : Col paperA → Prop} : (∀ j, p j) ↔ p 0 ∧ p 1 ∧ p 2 := by
  change (∀ j : Fin 3, p j) ↔ _
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  rfl

theorem row2 {p : Row paperA → Prop} : (∀ i, p i) ↔ p 0 ∧ p 1 := by
  change (∀ i : Fin 2, p i) ↔ _
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  rfl

theorem rowExists {p : Row paperA → Prop} : (∃ i, p i) ↔ p 0 ∨ p 1 := Fin.exists_fin_two

theorem DataA.upper_eq (P : DataA) (j : Col P) (u : ℝ) :
    P.upper j = u ↔ (∃ i, P.a i j = u) ∧ (∀ i, P.a i j ≤ u) := by
  rw [upper, max'_eq_iff]
  simp [column]

theorem DataA.lower_eq (P : DataA) (j : Col P) (u : ℝ) :
    P.lower j = u ↔ (u = 0 ∨ ∃ i, P.residual i j = u) ∧
      0 ≤ u ∧ ∀ i, P.residual i j ≤ u := by
  unfold lower lowerSet
  rw [max'_eq_iff]
  simp

theorem DataA.residual_eq (P : DataA) (i : Row P) (j : Col P) :
    P.residual i j = P.b i - (∑ k, P.a i k) + P.a i j := by
  unfold residual
  linarith only [add_sum_erase univ (P.a i) (mem_univ j)]

theorem sum_col (f : Col paperA → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

theorem upper_example : paperA.upper = hiEx := by
  funext j
  rw [DataA.upper_eq, row2, rowExists]
  change Fin 3 at j
  fin_cases j <;> norm_num [hiEx, paperA]

theorem sum_row (i : Row paperA) : ∑ k, paperA.a i k =
    paperA.a i 0 + paperA.a i 1 + paperA.a i 2 := sum_col (paperA.a i)

theorem lower_example : paperA.lower = loEx := by
  funext j
  rw [DataA.lower_eq, row2, rowExists]
  simp only [DataA.residual_eq]
  rw [sum_row 0, sum_row 1]
  change Fin 3 at j
  fin_cases j <;> norm_num [loEx, paperA]

theorem star_empty (j : Col paperA) : paperA.lower j ≠ paperA.upper j := by
  rw [lower_example, upper_example]
  change Fin 3 at j
  fin_cases j <;> norm_num [loEx, hiEx]

theorem sample_valid : paperA.lower ≤ paperA.upper := by
  intro j
  rw [lower_example, upper_example]
  change Fin 3 at j
  fin_cases j <;> norm_num [loEx, hiEx]

theorem setQ0 : paperA.Q 0 = {(3 : ℝ) / 10, 4 / 10, 7 / 10} := by
  ext z
  rw [DataA.Q_cases, rowExists, lower_example]
  norm_num [paperA, loEx]
  constructor
  · rintro (h | ⟨h | h, k⟩) <;> subst z <;> norm_num
  · intro e
    rcases e with h | h
    · subst z; norm_num
    rcases h with h | h <;> subst z <;> norm_num

theorem setQ1 : paperA.Q 1 = {(5 : ℝ) / 10, 6 / 10} := by
  ext z
  rw [DataA.Q_cases, rowExists, lower_example]
  norm_num [paperA, loEx]
  constructor
  · rintro (h | ⟨h | h, k⟩) <;> subst z <;> norm_num
  · intro e
    rcases e with h | h
    · subst z; norm_num
    subst z; norm_num

theorem setQ2 : paperA.Q 2 = {(4 : ℝ) / 10, 5 / 10, 8 / 10} := by
  ext z
  rw [DataA.Q_cases, rowExists, lower_example]
  norm_num [paperA, loEx]
  constructor
  · rintro (h | ⟨h | h, k⟩) <;> subst z <;> norm_num
  · intro e
    rcases e with h | h
    · subst z; norm_num
    rcases h with h | h <;> subst z <;> norm_num

theorem countQ0 : paperA.t 0 = 2 := by
  have h := paperA.Q_card 0
  rw [setQ0] at h
  norm_num [Finset.card_insert_of_notMem] at h
  omega

theorem countQ1 : paperA.t 1 = 1 := by
  have h := paperA.Q_card 1
  rw [setQ1] at h
  norm_num [Finset.card_insert_of_notMem] at h
  omega

theorem countQ2 : paperA.t 2 = 2 := by
  have h := paperA.Q_card 2
  rw [setQ2] at h
  norm_num [Finset.card_insert_of_notMem] at h
  omega

theorem q02 : paperA.q 0 2 = 7 / 10 := by
  have h := paperA.q_last sample_valid 0
  rw [countQ0, upper_example] at h
  exact h

theorem q11 : paperA.q 1 1 = 6 / 10 := by
  have h := paperA.q_last sample_valid 1
  rw [countQ1, upper_example] at h
  exact h

theorem q22 : paperA.q 2 2 = 8 / 10 := by
  have h := paperA.q_last sample_valid 2
  rw [countQ2, upper_example] at h
  exact h

theorem q01 : paperA.q 0 1 = 4 / 10 := by
  have h := paperA.q_col 0 (by decide : 0 < 1) (by rw [countQ0]; decide)
  have e := paperA.q_lt 0 (by decide : 1 < 2) (by rw [countQ0])
  rw [rowExists] at h
  rw [q02] at e
  rcases h with h | h
  · exact h.symm
  exact False.elim (e.ne h.symm)

theorem q21 : paperA.q 2 1 = 5 / 10 := by
  have h := paperA.q_col 2 (by decide : 0 < 1) (by rw [countQ2]; decide)
  have e := paperA.q_lt 2 (by decide : 1 < 2) (by rw [countQ2])
  rw [rowExists] at h
  rw [q22] at e
  rcases h with h | h
  · exact h.symm
  exact False.elim (e.ne h.symm)

theorem sample_rows (x : Triple) : paperA.sol x ↔
    (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
    min (4 / 10) (x 0) + min (6 / 10) (x 1) + min (5 / 10) (x 2) = 14 / 10 ∧
    min (7 / 10) (x 0) + min (5 / 10) (x 1) + min (8 / 10) (x 2) = 15 / 10 := by
  rw [DataA.sol, row2, DataA.total, DataA.total, sum_col, sum_col]
  rfl

def claim_27 : Prop := paperA.lower = loEx ∧ paperA.upper = hiEx ∧
    (¬ paperA.sol loEx) ∧ (¬ paperA.sol 1) ∧
    {j | paperA.lower j = paperA.upper j} = (∅ : Set (Col paperA))

theorem prove_claim_27 : claim_27 := by
  refine ⟨lower_example, upper_example, ?_, ?_, ?_⟩
  · intro h
    have e := ((sample_rows _).mp h).2.1
    norm_num [loEx, min_def] at e
  · intro h
    have e := ((sample_rows _).mp h).2.1
    norm_num [min_def] at e
  exact Set.eq_empty_of_forall_notMem (fun j => star_empty j)

abbrev Mode6 := Fin 3 → ℕ
abbrev Mode9 := Fin 3 → ChoiceM

def claim_28 : Prop := ∀ k : Mode6, paperA.K k ↔
    (k 0 = 1 ∨ k 0 = 2) ∧ k 1 = 1 ∧ (k 2 = 1 ∨ k 2 = 2)

theorem prove_claim_28 : claim_28 := by
  intro k
  rw [DataA.K, col3]
  simp only [DataA.Kj, star_empty, countQ0, countQ1, countQ2, ite_false]
  omega

theorem modeOne (j : Col paperA) (h : paperA.t j = 1) (m : ChoiceM) :
    paperA.Mj j m ↔ m = some 1 ∨ m = none := by
  cases m with
  | none => simp [DataA.Mj]
  | some k =>
    rw [DataA.Mj, DataA.Kj, ite_eq_right (star_empty j), h]
    simp only [Option.some.injEq, reduceCtorEq, or_false]
    omega

theorem modeTwo (j : Col paperA) (h : paperA.t j = 2) (m : ChoiceM) :
    paperA.Mj j m ↔ m = some 1 ∨ m = some 2 ∨ m = none := by
  cases m with
  | none => simp [DataA.Mj]
  | some k =>
    rw [DataA.Mj, DataA.Kj, ite_eq_right (star_empty j), h]
    simp only [Option.some.injEq, reduceCtorEq, or_false]
    omega

def claim_29 : Prop := ∀ m : Mode9, paperA.M m ↔
    (m 0 = some 1 ∨ m 0 = some 2 ∨ m 0 = none) ∧ (m 1 = some 1 ∨ m 1 = none) ∧
    (m 2 = some 1 ∨ m 2 = some 2 ∨ m 2 = none)

theorem prove_claim_29 : claim_29 := by
  intro m
  rw [DataA.M, col3, modeTwo _ countQ0, modeOne _ countQ1, modeTwo _ countQ2]

def lineA (x : Triple) : Prop :=
  3 / 10 ≤ x 0 ∧ x 0 ≤ 4 / 10 ∧ x 1 = 9 / 10 - x 0 ∧ x 2 = 1 - x 0

def lineB (x : Triple) : Prop :=
  4 / 10 ≤ x 2 ∧ x 2 ≤ 5 / 10 ∧ x 0 = 1 - x 2 ∧ x 1 = 1 - x 2

def lineC (x : Triple) : Prop :=
  4 / 10 ≤ x 0 ∧ x 0 ≤ 5 / 10 ∧ x 1 = 5 / 10 ∧ x 2 = 1 - x 0

def openA (x : Triple) : Prop :=
  3 / 10 < x 0 ∧ x 0 < 4 / 10 ∧ x 1 = 9 / 10 - x 0 ∧ x 2 = 1 - x 0

def openB (x : Triple) : Prop :=
  4 / 10 < x 2 ∧ x 2 < 5 / 10 ∧ x 0 = 1 - x 2 ∧ x 1 = 1 - x 2

def topA (x : Triple) : Prop := x 0 = 3 / 10 ∧ x 1 = 1 ∧ x 2 = 7 / 10

def topB (x : Triple) : Prop := x 0 = 6 / 10 ∧ x 1 = 1 ∧ x 2 = 4 / 10

def claim_30 : Prop := ∀ x : Triple, paperA.eq6 ![1, 1, 1] x ↔ False

theorem prove_claim_30 : claim_30 := by
  intro x
  rw [DataA.eq6, col3, row2, sum_col, sum_col]
  simp only [DataA.band6, DataA.term6, star_empty, DataA.linear, DataA.delta]
  norm_num [DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]
  intros
  linarith

def claim_31 : Prop := ∀ x : Triple, paperA.eq6 ![1, 1, 2] x ↔ lineA x

theorem prove_claim_31 : claim_31 := by
  intro x
  unfold lineA
  rw [DataA.eq6, col3, row2, sum_col, sum_col]
  simp only [DataA.band6, DataA.term6, star_empty, DataA.linear, DataA.delta]
  norm_num [DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]
  constructor <;> intro h <;> repeat' apply And.intro
  all_goals linarith

def claim_32 : Prop := ∀ x : Triple, paperA.eq6 ![2, 1, 1] x ↔ lineB x

theorem prove_claim_32 : claim_32 := by
  intro x
  unfold lineB
  rw [DataA.eq6, col3, row2, sum_col, sum_col]
  simp only [DataA.band6, DataA.term6, star_empty, DataA.linear, DataA.delta]
  norm_num [DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]
  constructor <;> intro h <;> repeat' apply And.intro
  all_goals linarith

def claim_33 : Prop := ∀ x : Triple, paperA.eq6 ![2, 1, 2] x ↔ lineC x

theorem prove_claim_33 : claim_33 := by
  intro x
  unfold lineC
  rw [DataA.eq6, col3, row2, sum_col, sum_col]
  simp only [DataA.band6, DataA.term6, star_empty, DataA.linear, DataA.delta]
  norm_num [DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]
  constructor <;> intro h <;> repeat' apply And.intro
  all_goals linarith

def claim_34 : Prop := ∀ x : Triple, paperA.eq9 ![some 1, some 1, some 1] x ↔ False

theorem prove_claim_34 : claim_34 := by
  intro x
  rw [DataA.eq9, col3, row2, sum_col, sum_col]
  norm_num [DataA.band9, DataA.term9, DataA.linear, DataA.delta, DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]
  intros
  linarith

def claim_35 : Prop := ∀ x : Triple, paperA.eq9 ![some 1, some 1, some 2] x ↔ openA x

theorem prove_claim_35 : claim_35 := by
  intro x
  unfold openA
  rw [DataA.eq9, col3, row2, sum_col, sum_col]
  norm_num [DataA.band9, DataA.term9, DataA.linear, DataA.delta, DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]
  constructor <;> intro h <;> repeat' apply And.intro
  all_goals linarith

def claim_36 : Prop := ∀ x : Triple, paperA.eq9 ![some 1, some 1, none] x ↔ False

theorem prove_claim_36 : claim_36 := by
  intro x
  rw [DataA.eq9, col3, row2, sum_col, sum_col]
  norm_num [DataA.band9, DataA.term9, DataA.linear, DataA.delta, DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]
  intros
  linarith

def claim_37 : Prop := ∀ x : Triple, paperA.eq9 ![some 1, none, some 1] x ↔ False

theorem prove_claim_37 : claim_37 := by
  intro x
  rw [DataA.eq9, col3, row2, sum_col, sum_col]
  norm_num [DataA.band9, DataA.term9, DataA.linear, DataA.delta, DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]
  intros
  linarith

def claim_38 : Prop := ∀ x : Triple, paperA.eq9 ![some 1, none, some 2] x ↔ topA x

theorem prove_claim_38 : claim_38 := by
  intro x
  unfold topA
  rw [DataA.eq9, col3, row2, sum_col, sum_col]
  norm_num [DataA.band9, DataA.term9, DataA.linear, DataA.delta, DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]
  constructor <;> intro h <;> repeat' apply And.intro
  all_goals linarith

def claim_39 : Prop := ∀ x : Triple, paperA.eq9 ![some 1, none, none] x ↔ False

theorem prove_claim_39 : claim_39 := by
  intro x
  rw [DataA.eq9, col3, row2, sum_col, sum_col]
  norm_num [DataA.band9, DataA.term9, DataA.linear, DataA.delta, DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]
  intros
  linarith

def claim_40 : Prop := ∀ x : Triple, paperA.eq9 ![some 2, some 1, some 1] x ↔ openB x

theorem prove_claim_40 : claim_40 := by
  intro x
  unfold openB
  rw [DataA.eq9, col3, row2, sum_col, sum_col]
  norm_num [DataA.band9, DataA.term9, DataA.linear, DataA.delta, DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]
  constructor <;> intro h <;> repeat' apply And.intro
  all_goals linarith

def claim_41 : Prop := ∀ x : Triple, paperA.eq9 ![some 2, some 1, some 2] x ↔ lineC x

theorem prove_claim_41 : claim_41 := by
  intro x
  unfold lineC
  rw [DataA.eq9, col3, row2, sum_col, sum_col]
  norm_num [DataA.band9, DataA.term9, DataA.linear, DataA.delta, DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]
  constructor <;> intro h <;> repeat' apply And.intro
  all_goals linarith

def claim_42 : Prop := ∀ x : Triple, paperA.eq9 ![some 2, some 1, none] x ↔ False

theorem prove_claim_42 : claim_42 := by
  intro x
  rw [DataA.eq9, col3, row2, sum_col, sum_col]
  norm_num [DataA.band9, DataA.term9, DataA.linear, DataA.delta, DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]
  intros
  linarith

def claim_43 : Prop := ∀ x : Triple, paperA.eq9 ![some 2, none, some 1] x ↔ topB x

theorem prove_claim_43 : claim_43 := by
  intro x
  unfold topB
  rw [DataA.eq9, col3, row2, sum_col, sum_col]
  norm_num [DataA.band9, DataA.term9, DataA.linear, DataA.delta, DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]
  constructor <;> intro h <;> repeat' apply And.intro
  all_goals linarith

def claim_44 : Prop := ∀ x : Triple, paperA.eq9 ![some 2, none, some 2] x ↔ False

theorem prove_claim_44 : claim_44 := by
  intro x
  rw [DataA.eq9, col3, row2, sum_col, sum_col]
  norm_num [DataA.band9, DataA.term9, DataA.linear, DataA.delta, DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]

def claim_45 : Prop := ∀ x : Triple, paperA.eq9 ![some 2, none, none] x ↔ False

theorem prove_claim_45 : claim_45 := by
  intro x
  rw [DataA.eq9, col3, row2, sum_col, sum_col]
  norm_num [DataA.band9, DataA.term9, DataA.linear, DataA.delta, DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]

def claim_46 : Prop := ∀ x : Triple, paperA.eq9 ![none, some 1, some 1] x ↔ False

theorem prove_claim_46 : claim_46 := by
  intro x
  rw [DataA.eq9, col3, row2, sum_col, sum_col]
  norm_num [DataA.band9, DataA.term9, DataA.linear, DataA.delta, DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]
  intros
  linarith

def claim_47 : Prop := ∀ x : Triple, paperA.eq9 ![none, some 1, some 2] x ↔ False

theorem prove_claim_47 : claim_47 := by
  intro x
  rw [DataA.eq9, col3, row2, sum_col, sum_col]
  norm_num [DataA.band9, DataA.term9, DataA.linear, DataA.delta, DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]
  intros
  linarith

def claim_48 : Prop := ∀ x : Triple, paperA.eq9 ![none, some 1, none] x ↔ False

theorem prove_claim_48 : claim_48 := by
  intro x
  rw [DataA.eq9, col3, row2, sum_col, sum_col]
  norm_num [DataA.band9, DataA.term9, DataA.linear, DataA.delta, DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]

def claim_49 : Prop := ∀ x : Triple, paperA.eq9 ![none, none, some 1] x ↔ False

theorem prove_claim_49 : claim_49 := by
  intro x
  rw [DataA.eq9, col3, row2, sum_col, sum_col]
  norm_num [DataA.band9, DataA.term9, DataA.linear, DataA.delta, DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]
  intros
  linarith

def claim_50 : Prop := ∀ x : Triple, paperA.eq9 ![none, none, some 2] x ↔ False

theorem prove_claim_50 : claim_50 := by
  intro x
  rw [DataA.eq9, col3, row2, sum_col, sum_col]
  norm_num [DataA.band9, DataA.term9, DataA.linear, DataA.delta, DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]

def claim_51 : Prop := ∀ x : Triple, paperA.eq9 ![none, none, none] x ↔ False

theorem prove_claim_51 : claim_51 := by
  intro x
  rw [DataA.eq9, col3, row2, sum_col, sum_col]
  norm_num [DataA.band9, DataA.term9, DataA.linear, DataA.delta, DataA.q_zero, q01, q11, q21, q02, q22, lower_example, loEx, paperA]

theorem mode_ext {α : Type} (m : Fin 3 → α) {a b c : α} (e : m 0 = a) (f : m 1 = b)
    (g : m 2 = c) : m = ![a,b,c] := by
  funext j
  fin_cases j
  · exact e
  · exact f
  exact g

def claim_52 : Prop := ∀ x : Triple, paperA.minSol x ↔
    lineA x ∨ lineB x ∨ lineC x

theorem prove_claim_52 : claim_52 := by
  intro x
  rw [prove_claim_6 paperA x]
  constructor
  · rintro ⟨m, hm, h⟩
    rcases (prove_claim_28 m).mp hm with ⟨e | e, f, g | g⟩
    all_goals rw [mode_ext m e f g] at h
    · exact ((prove_claim_30 x).mp h).elim
    · exact Or.inl ((prove_claim_31 x).mp h)
    · exact Or.inr (Or.inl ((prove_claim_32 x).mp h))
    · exact Or.inr (Or.inr ((prove_claim_33 x).mp h))
  rintro (h | h | h)
  · exact ⟨![1, 1, 2], (prove_claim_28 _).mpr (by simp), (prove_claim_31 x).mpr h⟩
  · exact ⟨![2, 1, 1], (prove_claim_28 _).mpr (by simp), (prove_claim_32 x).mpr h⟩
  · exact ⟨![2, 1, 2], (prove_claim_28 _).mpr (by simp), (prove_claim_33 x).mpr h⟩

def claim_53 : Prop := ∀ x : Triple, paperA.maxSol x ↔
    openA x ∨ topA x ∨ openB x ∨ lineC x ∨ topB x

theorem prove_claim_53 : claim_53 := by
  intro x
  rw [prove_claim_9 paperA x]
  constructor
  · rintro ⟨m, hm, h⟩
    rcases (prove_claim_29 m).mp hm with ⟨e | e | e, f | f, g | g | g⟩
    all_goals rw [mode_ext m e f g] at h
    · exact ((prove_claim_34 x).mp h).elim
    · exact Or.inl ((prove_claim_35 x).mp h)
    · exact ((prove_claim_36 x).mp h).elim
    · exact ((prove_claim_37 x).mp h).elim
    · exact Or.inr (Or.inl ((prove_claim_38 x).mp h))
    · exact ((prove_claim_39 x).mp h).elim
    · exact Or.inr (Or.inr (Or.inl ((prove_claim_40 x).mp h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((prove_claim_41 x).mp h))))
    · exact ((prove_claim_42 x).mp h).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr ((prove_claim_43 x).mp h))))
    · exact ((prove_claim_44 x).mp h).elim
    · exact ((prove_claim_45 x).mp h).elim
    · exact ((prove_claim_46 x).mp h).elim
    · exact ((prove_claim_47 x).mp h).elim
    · exact ((prove_claim_48 x).mp h).elim
    · exact ((prove_claim_49 x).mp h).elim
    · exact ((prove_claim_50 x).mp h).elim
    · exact ((prove_claim_51 x).mp h).elim
  rintro (h | h | h | h | h)
  · exact ⟨![some 1, some 1, some 2], (prove_claim_29 _).mpr (by simp), (prove_claim_35 x).mpr h⟩
  · exact ⟨![some 1, none, some 2], (prove_claim_29 _).mpr (by simp), (prove_claim_38 x).mpr h⟩
  · exact ⟨![some 2, some 1, some 1], (prove_claim_29 _).mpr (by simp), (prove_claim_40 x).mpr h⟩
  · exact ⟨![some 2, some 1, some 2], (prove_claim_29 _).mpr (by simp), (prove_claim_41 x).mpr h⟩
  · exact ⟨![some 2, none, some 1], (prove_claim_29 _).mpr (by simp), (prove_claim_43 x).mpr h⟩

def vertA (x : Triple) : Prop :=
  x 0 = 3 / 10 ∧ 6 / 10 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 2 = 7 / 10

def vertB (x : Triple) : Prop :=
  x 0 = 6 / 10 ∧ 6 / 10 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 2 = 4 / 10

theorem min_outer {y : Triple} (h : paperA.minSol y) :
    y 0 < 7 / 10 ∧ y 2 < 8 / 10 := by
  have v := (prove_claim_52 _).mp h
  unfold lineA lineB lineC at v
  rcases v with v | v | v <;> constructor <;> linarith

theorem vertA_solution {x : Triple} (h : vertA x) : paperA.sol x := by
  let y : Triple := ![3 / 10, 6 / 10, 7 / 10]
  let z : Triple := ![3 / 10, 1, 7 / 10]
  have l : paperA.minSol y := (prove_claim_52 y).mpr (Or.inl (by norm_num [lineA, y]))
  have u : paperA.maxSol z := (prove_claim_53 z).mpr (Or.inr (Or.inl (by norm_num [topA, z])))
  apply prove_claim_2 _ _ _ _ l.1 u.1
  · intro j
    change Fin 3 at j
    fin_cases j
    · exact h.1.ge
    · exact h.2.1
    exact h.2.2.2.ge
  intro j
  change Fin 3 at j
  fin_cases j
  · exact h.1.le
  · exact h.2.2.1
  exact h.2.2.2.le

theorem vertB_solution {x : Triple} (h : vertB x) : paperA.sol x := by
  let y : Triple := ![6 / 10, 6 / 10, 4 / 10]
  let z : Triple := ![6 / 10, 1, 4 / 10]
  have l : paperA.minSol y :=
    (prove_claim_52 y).mpr (Or.inr (Or.inl (by norm_num [lineB, y])))
  have u : paperA.maxSol z := (prove_claim_53 z).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (by norm_num [topB, z])))))
  apply prove_claim_2 _ _ _ _ l.1 u.1
  · intro j
    change Fin 3 at j
    fin_cases j
    · exact h.1.ge
    · exact h.2.1
    exact h.2.2.2.ge
  intro j
  change Fin 3 at j
  fin_cases j
  · exact h.1.le
  · exact h.2.2.1
  exact h.2.2.2.le

def claim_54 : Prop := ∀ x : Triple, paperA.sol x ↔
    openA x ∨ openB x ∨ lineC x ∨ vertB x ∨ vertA x

theorem prove_claim_54 : claim_54 := by
  intro x
  constructor
  · intro h
    have hm := h.down_min
    obtain ⟨l0, l2⟩ := min_outer hm
    have hx : ∀ j, x j ≤ 1 := fun j => (h.1 j).2
    have e0 : (paperA.down x) 0 = x 0 := by
      rw [DataA.down, upper_example] at l0 ⊢
      change min (7 / 10) (x 0) < 7 / 10 at l0
      exact min_eq_right (le_of_not_gt (by
        intro e
        change 7 / 10 < x 0 at e
        rw [min_eq_left e.le] at l0
        exact (lt_irrefl _ l0)))
    have e2 : (paperA.down x) 2 = x 2 := by
      rw [DataA.down, upper_example] at l2 ⊢
      change min (8 / 10) (x 2) < 8 / 10 at l2
      exact min_eq_right (le_of_not_gt (by
        intro e
        change 8 / 10 < x 2 at e
        rw [min_eq_left e.le] at l2
        exact lt_irrefl _ l2))
    rw [e0] at l0
    rw [e2] at l2
    rcases lt_or_ge (x 1) (6 / 10) with l1 | l1
    · have hmax : paperA.maxSol x := by
        apply h.max_iff.mpr
        intro j _
        rw [upper_example]
        change Fin 3 at j
        fin_cases j
        · exact l0
        · exact l1
        exact l2
      rcases (prove_claim_53 _).mp hmax with v | v | v | v | v
      · exact Or.inl v
      · exact False.elim (by linarith [v.2.1])
      · exact Or.inr (Or.inl v)
      · exact Or.inr (Or.inr (Or.inl v))
      exact False.elim (by linarith [v.2.1])
    have e1 : paperA.down x 1 = 6 / 10 := by
      rw [DataA.down, upper_example]
      exact min_eq_left l1
    have v := (prove_claim_52 _).mp hm
    unfold lineA lineB lineC at v
    rw [e0, e1, e2] at v
    rcases v with v | v | v
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, l1, hx _, by linarith⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, l1, hx _, by linarith⟩)))
    exfalso
    linarith
  rintro (v | v | v | v | v)
  · exact ((prove_claim_53 _).mpr (Or.inl v)).1
  · exact ((prove_claim_53 _).mpr (Or.inr (Or.inr (Or.inl v)))).1
  · exact ((prove_claim_52 _).mpr (Or.inr (Or.inr v))).1
  · exact vertB_solution v
  exact vertA_solution v

def claim_55 : Prop := ∀ P : DataA, {k | P.K k}.Finite ∧ {m | P.M m}.Finite

theorem prove_claim_55 : claim_55 := by
  intro P
  have boundK (j : Col P) : {k | P.Kj j k}.Finite := by
    apply (Set.finite_Iic (P.t j)).subset
    intro k hk
    change P.Kj j k at hk
    unfold DataA.Kj at hk
    split at hk
    · rw [hk]
      exact Nat.zero_le _
    exact hk.2
  have boundM (j : Col P) : {m | P.Mj j m}.Finite := by
    apply (((boundK j).image some).insert none).subset
    intro m h
    cases m with
    | none => exact Or.inl rfl
    | some k =>
      change P.Kj j k ∧ k ≠ 0 at h
      exact Or.inr ⟨k, h.1, rfl⟩
  exact ⟨Set.Finite.pi' boundK, Set.Finite.pi' boundM⟩

def claim_56 : Prop := ∀ P : DataA, (∃ x, P.sol x) → ∀ j,
    (P.Q j).card = P.t j + 1 ∧ P.q j 0 = P.lower j ∧ P.q j (P.t j) = P.upper j ∧
    (∀ k l : ℕ, k < l → l ≤ P.t j → P.q j k < P.q j l) ∧
    (∀ k : ℕ, 0 < k → k ≤ P.t j → ∃ i, P.a i j = P.q j k) ∧
    (∀ u, u ∈ P.Q j ↔ ∃ k, k ≤ P.t j ∧ P.q j k = u)

theorem prove_claim_56 : claim_56 := by
  rintro P ⟨x, hx⟩ j
  refine ⟨P.Q_card j, P.q_zero j, P.q_last hx.valid j, fun _ _ => P.q_lt j,
    fun _ => P.q_col j, ?_⟩
  intro u
  refine ⟨P.Q_index j, ?_⟩
  rintro ⟨k, _, rfl⟩
  exact P.q_mem j k

end Audit.A5277
