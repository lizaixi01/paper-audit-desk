import Mathlib
import Audit.A7281

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10956

open Audit.A7281 Matrix Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

def SConfigY {V : Type} (G P : SimpleGraph V) (A A' B C : Set V) : Prop :=
  IsPartition4 A A' B C ∧
  (∀ x ∈ A', ∀ y ∈ A', ¬ G.Adj x y) ∧
  (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) ∧
  (∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y) ∧
  (∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) ∧
  (∀ x ∈ A, ∀ y ∈ C, ¬ G.Adj x y) ∧
  (∀ x ∈ A', ∀ y ∈ C, ¬ G.Adj x y) ∧
  (∀ x ∈ A', ∀ y ∈ B, G.Adj x y) ∧
  (∀ x ∈ B ∪ C, ∀ y ∈ B ∪ C, (G.Adj x y ↔ P.Adj x y))

def acrossX (W : Matrix V V ℝ) (B K : Set V) : Prop :=
  ∀ i j, W i j ≠ 0 → (i ∈ B ∧ j ∈ K) ∨ (i ∈ K ∧ j ∈ B)

noncomputable def flagX (B : Set V) : V → ℝ := fun i => if i ∈ B then 1 else 0

noncomputable def coreX (B K : Set V) (W : Matrix V V ℝ) (a q t : ℝ) :=
  diagonal (fun i => if i ∈ B then a else if i ∈ K then q else 0) + t • W

def outerX (E : Matrix V V ℝ) (B C : Set V) : Prop :=
  (∀ i ∈ C, ∀ j, E i j = 0) ∧ (∀ i ∈ C, ∀ j, E j i = 0) ∧
  (∀ i ∈ B, ∀ k ∈ B, ∀ j, E i j = E k j)

def extraX (G : SimpleGraph V) (B : Set V) (b : Bool) := if b then addClique G B else G

omit [Fintype V] [DecidableEq V] in
theorem extraAdjX (G : SimpleGraph V) (B : Set V) (b : Bool) (i j : V) :
    (extraX G B b).Adj i j ↔ G.Adj i j ∨ (b = true ∧ i ≠ j ∧ i ∈ B ∧ j ∈ B) := by
  cases b <;> simp [extraX, addClique, SimpleGraph.sup_adj, cliqueOn]

omit [DecidableEq V] in
theorem degreeCardX (G : SimpleGraph V) (i : V) :
    G.degree i = (G.neighborSet i).ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]

theorem degX {G P : SimpleGraph V} {A A' B C : Set V} {k : ℕ}
    (cfg : SConfigY G P A A' B C) (bip : BipartiteBetween P B C)
    (reg : RegularOn P B k) (b : Bool) :
    (∀ i ∈ B, (extraX G B b).degree i = k + A'.ncard + (if b then B.ncard - 1 else 0)) ∧
    (∀ i ∈ C, (extraX G B b).degree i = P.degree i) := by
  obtain ⟨⟨_, _, _, ab, ac, bc, cover⟩, _, _, _, noAB, noAC, noA'C, full, same⟩ := cfg
  have da := Set.disjoint_iff_inter_eq_empty.mpr ab
  have dc := Set.disjoint_iff_inter_eq_empty.mpr ac
  have db := Set.disjoint_iff_inter_eq_empty.mpr bc
  constructor
  · intro i hi
    have pc : P.neighborSet i ⊆ C := by
      intro j hj
      rcases bip i j hj with h | h
      · exact h.2
      · exact (Set.disjoint_left.mp db hi h.1).elim
    have old : G.neighborSet i = P.neighborSet i ∪ A' := by
      apply Set.ext
      intro j
      simp only [Set.mem_union, SimpleGraph.mem_neighborSet]
      constructor
      · intro adj
        rcases cover j with (((a | a) | z) | z)
        · exact (noAB j a i hi adj.symm).elim
        · exact Or.inr a
        · exact Or.inl ((same i (Or.inl hi) j (Or.inl z)).mp adj)
        · exact Or.inl ((same i (Or.inl hi) j (Or.inr z)).mp adj)
      · rintro (adj | a)
        · exact (same i (Or.inl hi) j (Or.inr (pc adj))).mpr adj
        · exact (full j a i hi).symm
    have dis : Disjoint (P.neighborSet i) A' := dc.symm.mono_left pc
    have fresh : Disjoint (G.neighborSet i) (B \ {i}) := by
      rw [old, Set.disjoint_union_left]
      exact ⟨db.symm.mono pc Set.sdiff_subset, da.mono_right Set.sdiff_subset⟩
    have total : (G.neighborSet i).ncard = k + A'.ncard := by
      rw [old, Set.ncard_union_eq dis, ← degreeCardX, reg i hi]
    cases b
    · rw [degreeCardX]; simpa only [extraX, Bool.false_eq_true, ite_false, add_zero] using total
    · have union : (extraX G B true).neighborSet i = G.neighborSet i ∪ (B \ {i}) := by
        apply Set.ext
        intro j
        simp only [SimpleGraph.mem_neighborSet, extraAdjX, Set.mem_union, Set.mem_sdiff,
          Set.mem_singleton_iff, hi, true_and]
        tauto
      simp only [degreeCardX, union, Set.ncard_union_eq fresh, total,
        Set.ncard_sdiff_singleton_of_mem hi, ite_true]
  · intro i hi
    have notB := Set.disjoint_left.mp db.symm hi
    rw [degreeCardX, degreeCardX]
    congr 1
    apply Set.ext
    intro j
    simp only [SimpleGraph.mem_neighborSet, extraAdjX, notB, false_and, and_false, or_false]
    constructor
    · intro adj
      rcases cover j with (((a | a) | z) | z)
      · exact (noAC j a i hi adj.symm).elim
      · exact (noA'C j a i hi adj.symm).elim
      · exact (same i (Or.inr hi) j (Or.inl z)).mp adj
      · exact (same i (Or.inr hi) j (Or.inr z)).mp adj
    · intro adj
      rcases bip i j adj with h | h
      · exact (notB h.1).elim
      · exact (same i (Or.inr hi) j (Or.inl h.2)).mpr adj

omit [DecidableEq V] in
theorem outsideX {G₁ G₂ P₁ P₂ : SimpleGraph V} {A A' B C : Set V}
    (h₁ : SConfigY G₁ P₁ A A' B C) (h₂ : SConfigY G₂ P₂ A A' B C)
    (ext : ∀ i ∈ A ∪ A', ∀ j ∈ A ∪ A', G₁.Adj i j ↔ G₂.Adj i j)
    (b : Bool) (i : V) (hi : i ∉ B) (hc : i ∉ C) :
    (∀ j, (extraX G₁ B b).Adj i j ↔ (extraX G₂ B b).Adj i j) ∧
      (extraX G₁ B b).degree i = (extraX G₂ B b).degree i := by
  obtain ⟨⟨_, _, _, _, _, _, cover⟩, _, _, _, ab₁, ac₁, dc₁, db₁, _⟩ := h₁
  obtain ⟨_, _, _, _, ab₂, ac₂, dc₂, db₂, _⟩ := h₂
  have inside : i ∈ A ∪ A' := by
    rcases cover i with ((a | z) | z)
    · exact a
    · contradiction
    · contradiction
  have row (j : V) : (extraX G₁ B b).Adj i j ↔ (extraX G₂ B b).Adj i j := by
    simp only [extraAdjX, hi, false_and, and_false, or_false]
    rcases cover j with ((a | z) | z)
    · exact ext i inside j a
    · rcases inside with h | h
      · simp [ab₁ i h j z, ab₂ i h j z]
      · simp [db₁ i h j z, db₂ i h j z]
    · rcases inside with h | h
      · simp [ac₁ i h j z, ac₂ i h j z]
      · simp [dc₁ i h j z, dc₂ i h j z]
  exact ⟨row, by rw [degreeCardX, degreeCardX]; exact congrArg Set.ncard (Set.ext row)⟩

-- Restrict the shifted matrix to the span of the indicator of B and its image under W.
theorem planeExtX {B K C : Set V} {W : Matrix V V ℝ}
    (dis : Disjoint B C) (sub : K ⊆ C) (w : acrossX W B K) {μ : ℝ}
    (b : W.mulVec (W.mulVec (flagX B)) = μ • flagX B)
    (a q t x : ℝ) :
    let u := (x - q) • flagX B + t • W.mulVec (flagX B)
    ((scalar V x - coreX B K W a q t).mulVec u =
      ((x-a)*(x-q)-t^2*μ) • flagX B) ∧
      (diagonal (flagX Cᶜ)).mulVec u = (x - q) • flagX B := by
  let g := W.mulVec (flagX B)
  let D := diagonal (fun i => if i ∈ B then a else if i ∈ K then q else (0:ℝ))
  have g0 (i : V) (hi : i ∉ K) : g i = 0 := by
    unfold g
    rw [mulVec_apply, dotProduct]
    refine sum_eq_zero fun j _ => ?_
    by_cases hij : W i j = 0
    · simp [hij]
    · obtain ⟨_, hj⟩ := (w i j hij).resolve_right (fun h => hi h.1)
      simp [flagX, Set.disjoint_right.mp dis (sub hj)]
  have Db : D.mulVec (flagX B) = a • flagX B := by
    funext i
    by_cases hi : i ∈ B <;> simp [D, mulVec_diagonal, flagX, hi]
  have Dg : D.mulVec g = q • g := by
    funext i
    by_cases hi : i ∈ K
    · simp [D, mulVec_diagonal, hi, Set.disjoint_right.mp dis (sub hi)]
    · simp [D, mulVec_diagonal, g0 i hi]
  constructor
  · change (scalar V x - (D + t • W)).mulVec ((x-q) • flagX B + t • g) = _
    have bg : W.mulVec g = μ • flagX B := b
    rw [scalar_apply, ← smul_one_eq_diagonal, sub_mulVec, smul_mulVec, one_mulVec, add_mulVec,
      smul_mulVec, mulVec_add, mulVec_smul, mulVec_smul, Db, Dg, mulVec_add, mulVec_smul,
      mulVec_smul, bg]
    change x • ((x - q) • flagX B + t • g) -
      ((x-q) • a • flagX B + t • q • g + t • ((x-q) • g + t • μ • flagX B)) = _
    module
  · change (diagonal (flagX Cᶜ)).mulVec ((x-q) • flagX B + t • g) = _
    funext i
    by_cases hi : i ∈ C
    · simp [mulVec_diagonal, flagX, hi, Set.disjoint_right.mp dis hi]
    · simp [mulVec_diagonal, flagX, hi, g0 i (fun h => hi (sub h))]

-- Solve M Z = E columnwise. Removing the C rows of Z erases its dependence on W.
theorem patchExtX {B K C : Set V} {W E : Matrix V V ℝ}
    (dis : Disjoint B C) (sub : K ⊆ C) (w : acrossX W B K) {μ : ℝ}
    (b : W.mulVec (W.mulVec (flagX B)) = μ • flagX B)
    (extE : outerX E B C) (r : V → ℝ) (hr : ∀ i ∈ B, ∀ j, E i j = r j)
    (a q t x : ℝ) (hx : x ≠ 0) (hz : (x-a)*(x-q)-t^2*μ ≠ 0) :
    let M := scalar V x - coreX B K W a q t
    let L := E - vecMulVec (flagX B) r
    let R := diagonal (flagX Cᶜ)
    ∃ Z : Matrix V V ℝ, M * Z = E ∧
      R * Z = R * (x⁻¹ • L) +
        ((x-a)*(x-q)-t^2*μ)⁻¹ • vecMulVec ((x-q) • flagX B) r := by
  intro M L R
  let D := diagonal (fun i => if i ∈ B then a else if i ∈ K then q else (0:ℝ))
  have LB (i : V) (hi : i ∈ B) (j : V) : L i j = 0 := by
    simp [L, vecMulVec_apply, hr i hi j, flagX, hi]
  have LK (i : V) (hi : i ∈ K) (j : V) : L i j = 0 := by
    simp [L, vecMulVec_apply, extE.1 i (sub hi) j, flagX, Set.disjoint_right.mp dis (sub hi)]
  have DL : D * L = 0 := by
    ext i j
    unfold D
    rw [diagonal_mul]
    by_cases h : i ∈ B
    · simp [LB i h]
    by_cases hk : i ∈ K
    · simp [LK i hk]
    simp [h, hk]
  have WL : W * L = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases h : W i k = 0
    · simp [h]
    rcases w i k h with hk | hk
    · simp [LK k hk.2]
    · simp [LB k hk.2]
  have ML : M * L = x • L := by
    change (scalar V x - (D + t • W)) * L = _
    rw [scalar_apply, ← smul_one_eq_diagonal, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.add_mul, Matrix.smul_mul, DL, WL, smul_zero, zero_add, sub_zero]
  let u := (x-q) • flagX B + t • W.mulVec (flagX B)
  let z := (x-a)*(x-q)-t^2*μ
  have hm : M.mulVec u = z • flagX B := (planeExtX dis sub w b a q t x).1
  have hu : R.mulVec u = (x-q) • flagX B := (planeExtX dis sub w b a q t x).2
  refine ⟨x⁻¹ • L + z⁻¹ • vecMulVec u r, ?_, ?_⟩
  · rw [Matrix.mul_add, Matrix.mul_smul, ML, inv_smul_smul₀ hx, Matrix.mul_smul, mul_vecMulVec,
      hm, smul_vecMulVec, inv_smul_smul₀ hz]
    exact sub_add_cancel E _
  · rw [Matrix.mul_add, Matrix.mul_smul R z⁻¹, mul_vecMulVec, hu]

theorem extendX {B K₁ K₂ C : Set V} {W₁ W₂ E : Matrix V V ℝ} {a q t μ : ℝ}
    (dis : Disjoint B C) (sub₁ : K₁ ⊆ C) (sub₂ : K₂ ⊆ C)
    (w₁ : acrossX W₁ B K₁) (w₂ : acrossX W₂ B K₂)
    (b₁ : W₁.mulVec (W₁.mulVec (flagX B)) = μ • flagX B)
    (b₂ : W₂.mulVec (W₂.mulVec (flagX B)) = μ • flagX B)
    (extE : outerX E B C)
    (same : (coreX B K₁ W₁ a q t).charpoly = (coreX B K₂ W₂ a q t).charpoly) :
    (coreX B K₁ W₁ a q t + E).charpoly = (coreX B K₂ W₂ a q t + E).charpoly := by
  have row : ∃ r : V → ℝ, ∀ i ∈ B, ∀ j, E i j = r j := by
    by_cases h : B.Nonempty
    · obtain ⟨k, hk⟩ := h
      exact ⟨fun j => E k j, fun i hi => extE.2.2 i hi k hk⟩
    · exact ⟨0, fun i hi => False.elim (h ⟨i, hi⟩)⟩
  obtain ⟨r, hr⟩ := row
  let R := diagonal (flagX Cᶜ)
  have ER : E * R = E := by
    ext i j
    unfold R
    rw [mul_diagonal]
    by_cases hj : j ∈ C
    · simp [extE.2.1 j hj i]
    · simp [flagX, hj]
  -- Since E R = E, use the determinant identity for Z R and R Z.
  have detR (M Z : Matrix V V ℝ) (h : M * Z = E) :
      (M - E).det = M.det * (1 - R * Z).det := by
    rw [det_one_sub_mul_comm, ← det_mul, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, h, ER]
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite (max 0 (max (a+1) (q + |t^2*μ|)))).mono ?_
  intro x hx
  obtain ⟨hx₀, hx'⟩ := max_lt_iff.mp (show max 0 (max (a+1) (q + |t^2*μ|)) < x from hx)
  obtain ⟨ha, hq⟩ := max_lt_iff.mp hx'
  have hz : (x-a)*(x-q)-t^2*μ ≠ 0 := by
    have hpos : 0 < x-q := by linarith [abs_nonneg (t^2*μ)]
    have hm : 1 * (x-q) < (x-a)*(x-q) :=
      mul_lt_mul_of_pos_right (by linarith) hpos
    exact ne_of_gt (by linarith [le_abs_self (t^2*μ)])
  obtain ⟨Z₁, h₁, hr₁⟩ := patchExtX dis sub₁ w₁ b₁ extE r hr a q t x hx₀.ne' hz
  obtain ⟨Z₂, h₂, hr₂⟩ := patchExtX dis sub₂ w₂ b₂ extE r hr a q t x hx₀.ne' hz
  have he : R * Z₁ = R * Z₂ := hr₁.trans hr₂.symm
  have hs := congrArg (Polynomial.eval x) same
  rw [eval_charpoly, eval_charpoly] at hs
  simp only [Set.mem_ofPred_eq, eval_charpoly, ← sub_sub, detR _ _ h₁, detR _ _ h₂, he, hs]

noncomputable def rootX (B K : Set V) (a q x : ℝ) (i : V) : ℝ :=
  if i ∈ B then Real.sqrt (x-a) else if i ∈ K then Real.sqrt (x-q) else Real.sqrt x

omit [DecidableEq V] in
theorem rootProdX {B K : Set V} (dis : Disjoint B K) (a q x : ℝ) (hx : 0 < x) :
    (∏ i, rootX B K a q x i) =
      (∏ i, if i ∈ B then Real.sqrt (x-a) else Real.sqrt x) *
        (Real.sqrt (x-q) / Real.sqrt x)^K.ncard := by
  have h (i : V) : rootX B K a q x i =
      (if i ∈ B then Real.sqrt (x-a) else Real.sqrt x) *
      (if i ∈ K then Real.sqrt (x-q) / Real.sqrt x else 1) := by
    by_cases hi : i ∈ K
    · have hn : i ∉ B := fun hb => Set.disjoint_left.mp dis hb hi
      simp [rootX, hi, hn, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hx).ne']
    · simp [rootX, hi]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const]
  have eq : univ.filter (fun i => i ∈ K) = K.toFinset := by ext; simp
  rw [eq, Set.ncard_eq_toFinset_card']

theorem ratioX (W : Matrix V V ℝ) (z : ℝ) (hz : z ≠ 0) :
    (1 - z • W).det = z ^ Fintype.card V * W.charpoly.eval z⁻¹ := by
  rw [Matrix.eval_charpoly, ← Matrix.det_smul, smul_sub]
  have h : z • Matrix.scalar V z⁻¹ = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, Matrix.one_apply, hij, hz]
  rw [h]

theorem evalCoreX {B K : Set V} {W : Matrix V V ℝ}
    (dis : Disjoint B K) (w : acrossX W B K) (a q t x : ℝ)
    (hx : 0 < x) (ha : a < x) (hq : q < x) :
    (coreX B K W a q t).charpoly.eval x =
      (∏ i, rootX B K a q x i)^2 *
      (1 - (t / (Real.sqrt (x-a) * Real.sqrt (x-q))) • W).det := by
  let r := rootX B K a q x
  let z := t / (Real.sqrt (x-a) * Real.sqrt (x-q))
  have pa := (Real.sqrt_pos.mpr (sub_pos.mpr ha)).ne'
  have pq := (Real.sqrt_pos.mpr (sub_pos.mpr hq)).ne'
  have diag (i : V) : r i ^ 2 = x - (if i ∈ B then a else if i ∈ K then q else 0) := by
    unfold r rootX
    split
    · exact Real.sq_sqrt (sub_nonneg.mpr ha.le)
    split
    · exact Real.sq_sqrt (sub_nonneg.mpr hq.le)
    · rw [sub_zero, Real.sq_sqrt hx.le]
  have off (i j : V) : r i * (z * W i j) * r j = t * W i j := by
    by_cases hw : W i j = 0
    · simp [hw]
    rcases w i j hw with ⟨hi,hj⟩|⟨hi,hj⟩
    · have hn : j ∉ B := fun hb => Set.disjoint_left.mp dis hb hj
      simp only [r, rootX, hi, hj, hn, ite_true, ite_false, z]
      field_simp
    · have hn : i ∉ B := fun hb => Set.disjoint_left.mp dis hb hi
      simp only [r, rootX, hi, hj, hn, ite_true, ite_false, z]
      field_simp
  have eq : Matrix.scalar V x - coreX B K W a q t =
      diagonal r * (1 - z • W) * diagonal r := by
    ext i j
    simp only [Matrix.scalar_apply, coreX, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
      mul_sub, sub_mul, off, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases he : i = j
    · subst j
      simp only [ite_true, mul_one, ← sq, diag]
      ring
    · simp [he]
  rw [Matrix.eval_charpoly, eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  unfold r z
  ring

theorem scaleX {B K₁ K₂ : Set V} {W₁ W₂ : Matrix V V ℝ}
    (dis₁ : Disjoint B K₁) (dis₂ : Disjoint B K₂) (card : K₁.ncard = K₂.ncard)
    (w₁ : acrossX W₁ B K₁) (w₂ : acrossX W₂ B K₂)
    (same : W₁.charpoly = W₂.charpoly) (a q t : ℝ) :
    (coreX B K₁ W₁ a q t).charpoly = (coreX B K₂ W₂ a q t).charpoly := by
  have ratio (z : ℝ) : (1 - z • W₁).det = (1 - z • W₂).det := by
    by_cases hz : z = 0
    · simp [hz]
    rw [ratioX W₁ z hz, ratioX W₂ z hz, same]
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.Ioi_infinite (max 0 (max a q))).mono ?_)
  intro x hx
  obtain ⟨p, h⟩ := max_lt_iff.mp (Set.mem_Ioi.mp hx)
  obtain ⟨u, v⟩ := max_lt_iff.mp h
  change (coreX B K₁ W₁ a q t).charpoly.eval x = (coreX B K₂ W₂ a q t).charpoly.eval x
  rw [evalCoreX dis₁ w₁ a q t x p u v, evalCoreX dis₂ w₂ a q t x p u v, ratio,
    rootProdX dis₁ a q x p, rootProdX dis₂ a q x p, card]

noncomputable def wtX (P : SimpleGraph V) (g : ℕ → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => if P.Adj i j then g (P.degree i) * g (P.degree j) else 0

noncomputable def formX (P : SimpleGraph V) (f g : ℕ → ℝ) (z : ℝ) : Matrix V V ℝ :=
  diagonal (fun i => f (P.degree i)) + z • wtX P g

noncomputable def shellX (G : SimpleGraph V) (B C : Set V) (b : Bool)
    (m : ℕ) (f g : ℕ → ℝ) (z : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j =>
    if i ∈ C ∨ j ∈ C then 0
    else if i ∈ B ∧ j ∈ B then (if b then z * (g m * g m) else 0)
    else formX (extraX G B b) f g z i j

omit [DecidableEq V] in
theorem wtSymX (P : SimpleGraph V) (g : ℕ → ℝ) (i j : V) :
    wtX P g i j = wtX P g j i := by
  simp only [wtX, of_apply, P.adj_comm (v := i), mul_comm]

theorem formSymX (P : SimpleGraph V) (f g : ℕ → ℝ) (z : ℝ) (i j : V) :
    formX P f g z i j = formX P f g z j i := by
  simp only [formX, Matrix.add_apply, Matrix.smul_apply, wtSymX P g i j]
  by_cases e : i = j
  · subst j; rfl
  · simp [e, Ne.symm e]

theorem shellSymX (G : SimpleGraph V) (B C : Set V) (b : Bool)
    (m : ℕ) (f g : ℕ → ℝ) (z : ℝ) (i j : V) :
    shellX G B C b m f g z i j = shellX G B C b m f g z j i := by
  simp only [shellX, of_apply, or_comm (a := i ∈ C), and_comm (a := i ∈ B),
    formSymX (extraX G B b) f g z i j]

omit [Fintype V] [DecidableEq V] in
theorem linkBX {G P : SimpleGraph V} {A A' B C : Set V}
    (cfg : SConfigY G P A A' B C) (b : Bool) {i j : V} (hi : i ∈ B)
    (hj : j ∉ B) (hc : j ∉ C) : (extraX G B b).Adj i j ↔ j ∈ A' := by
  obtain ⟨⟨_, _, _, _, _, _, cov⟩,_,_,_,ab,_,_,ap,_⟩ := cfg
  have e : G.Adj i j ↔ j ∈ A' := by
    refine ⟨fun ed => ?_,fun jp => (ap _ jp _ hi).symm⟩
    rcases cov j with ((ja|jp)|jb)|jc
    · exact False.elim (ab _ ja _ hi ed.symm)
    · exact jp
    · exact False.elim (hj jb)
    · exact False.elim (hc jc)
  cases b <;> simp [extraX,addClique,cliqueOn,e,hj]

theorem frameX {G P : SimpleGraph V} {A A' B C : Set V} {k : ℕ}
    (cfg : SConfigY G P A A' B C) (bip : BipartiteBetween P B C)
    (reg : RegularOn P B k) (b : Bool) (f g : ℕ → ℝ) (z : ℝ) :
    outerX (shellX G B C b (k + A'.ncard + (if b then B.ncard-1 else 0)) f g z) B C := by
  refine ⟨fun i hi j => by simp [shellX,hi],fun i hi j => by simp [shellX,hi],?_⟩
  intro i hi l hl j
  have bc : Disjoint B C := Set.disjoint_iff_inter_eq_empty.mpr cfg.1.2.2.2.2.2.1
  have ci := Set.disjoint_left.mp bc hi
  have cl := Set.disjoint_left.mp bc hl
  by_cases jc : j ∈ C
  · simp [shellX,jc]
  by_cases jb : j ∈ B
  · simp [shellX,hi,hl,ci,cl,jb]
  have ij : i ≠ j := by rintro rfl; contradiction
  have lj : l ≠ j := by rintro rfl; contradiction
  have deg := (degX cfg bip reg b).1
  simp [shellX,hi,hl,ci,cl,jb,jc,formX,diagonal_apply,ij,lj,wtX,
    linkBX cfg b hi jb jc,linkBX cfg b hl jb jc,deg _ hi,deg _ hl]

theorem sameShellX {G₁ G₂ P₁ P₂ : SimpleGraph V} {A A' B C : Set V} {k : ℕ}
    (h₁ : SConfigY G₁ P₁ A A' B C) (h₂ : SConfigY G₂ P₂ A A' B C)
    (bip₁ : BipartiteBetween P₁ B C) (bip₂ : BipartiteBetween P₂ B C)
    (reg₁ : RegularOn P₁ B k) (reg₂ : RegularOn P₂ B k)
    (ext : ∀ i ∈ A ∪ A', ∀ j ∈ A ∪ A', G₁.Adj i j ↔ G₂.Adj i j)
    (b : Bool) (m : ℕ) (f g : ℕ → ℝ) (z : ℝ) :
    shellX G₁ B C b m f g z = shellX G₂ B C b m f g z := by
  have off := outsideX h₁ h₂ ext b
  have eq (i) (hi : i ∉ C) : (extraX G₁ B b).degree i = (extraX G₂ B b).degree i := by
    by_cases ib : i ∈ B
    · rw [(degX h₁ bip₁ reg₁ b).1 i ib, (degX h₂ bip₂ reg₂ b).1 i ib]
    exact (off i ib hi).2
  ext i j
  by_cases hc : i ∈ C ∨ j ∈ C
  · simp [shellX,hc]
  by_cases hb : i ∈ B ∧ j ∈ B
  · simp [shellX,hb.1,hb.2]
  obtain ⟨ci,cj⟩ := not_or.mp hc
  have edge : (extraX G₁ B b).Adj i j ↔ (extraX G₂ B b).Adj i j := by
    by_cases ib : i ∈ B
    · exact ⟨fun h => ((off j (fun bj => hb ⟨ib,bj⟩) cj).1 i |>.mp h.symm).symm,
        fun h => ((off j (fun bj => hb ⟨ib,bj⟩) cj).1 i |>.mpr h.symm).symm⟩
    exact (off i ib ci).1 j
  simp only [shellX,of_apply,hc,hb,ite_false,formX,Matrix.add_apply,Matrix.smul_apply,
    diagonal_apply,wtX,eq _ ci,eq _ cj,edge]

omit [DecidableEq V] in
theorem acrossWtX {P : SimpleGraph V} {B C K : Set V} (bp : BipartiteBetween P B C)
    (live : ∀ i ∈ C, 0 < P.degree i → i ∈ K) (g : ℕ → ℝ) : acrossX (wtX P g) B K := by
  intro i j h
  by_cases ed : P.Adj i j
  · rcases bp _ _ ed with ⟨u,v⟩|⟨u,v⟩
    · exact Or.inl ⟨u,live j v ed.symm.degree_pos_left⟩
    · exact Or.inr ⟨live i u ed.degree_pos_left,v⟩
  · exact False.elim (h (by simp [wtX,ed]))

theorem piecesX {G P : SimpleGraph V} {A A' B C K : Set V} {k : ℕ}
    (cfg : SConfigY G P A A' B C) (bip : BipartiteBetween P B C)
    (reg : RegularOn P B k) (b : Bool) (f g : ℕ → ℝ) (z t q : ℝ)
    (sub : K ⊆ C) (diag : ∀ i ∈ C, f (P.degree i) = if i ∈ K then q else 0)
    (coef : 0 < k → t * g k = z * g (k + A'.ncard + (if b then B.ncard-1 else 0))) :
    let m := k + A'.ncard + (if b then B.ncard-1 else 0)
    formX (extraX G B b) f g z =
      coreX B K (wtX P g) (f m - if b then z * (g m * g m) else 0) q t +
      shellX G B C b m f g z := by
  intro m
  let J := extraX G B b
  have bc : Disjoint B C := Set.disjoint_iff_inter_eq_empty.mpr cfg.1.2.2.2.2.2.1
  have db : ∀ i ∈ B, J.degree i = m := (degX cfg bip reg b).1
  have dc : ∀ i ∈ C, J.degree i = P.degree i := (degX cfg bip reg b).2
  obtain ⟨⟨_,_,_,_,_,_,cover⟩,_,bb,_,_,ac,pc,_,agree⟩ := cfg
  have link (i) (hi : i ∈ C) (j) : J.Adj i j ↔ P.Adj i j := by
    have ib := Set.disjoint_right.mp bc hi
    simp only [J,extraAdjX,ib,and_false,false_and,or_false]
    by_cases hj : j ∈ B ∪ C
    · exact agree _ (Or.inr hi) _ hj
    have p : ¬ P.Adj i j := by
      intro e
      rcases bip _ _ e with en|en
      · exact ib en.1
      · exact hj (Or.inl en.2)
    have h : ¬ G.Adj i j := by
      intro e
      rcases cover j with ((a|u)|b')|c'
      · exact ac _ a _ hi e.symm
      · exact pc _ u _ hi e.symm
      · exact hj (Or.inl b')
      · exact hj (Or.inr c')
    simp [h,p]
  have adj (i) (hi : i ∈ C) (j) : z * wtX J g i j = t * wtX P g i j := by
    by_cases he : P.Adj i j
    · have jb : j ∈ B := (bip i j he).resolve_left (fun h => Set.disjoint_right.mp bc hi h.1) |>.2
      have p : 0 < k := (he.symm.degree_pos_left.trans_eq (reg j jb))
      have w : t * g k = z * g m := coef p
      simp only [wtX,of_apply,link i hi,he,ite_true,dc i hi,db j jb,reg j jb]
      linear_combination -(g (P.degree i)) * w
    · simp [wtX,link i hi,he]
  ext i j
  change formX J f g z i j = _
  by_cases ci : i ∈ C
  · have ib := Set.disjoint_right.mp bc ci
    simp only [Matrix.add_apply,shellX,of_apply,ci,true_or,ite_true,add_zero,coreX,
      formX,Matrix.smul_apply,smul_eq_mul,adj i ci,diagonal_apply,dc i ci,diag i ci,
      ib,ite_false]
  by_cases cj : j ∈ C
  · have ne : i ≠ j := by rintro rfl; contradiction
    simp only [Matrix.add_apply,shellX,of_apply,cj,or_true,ite_true,add_zero,coreX,
      formX,Matrix.smul_apply,smul_eq_mul,diagonal_apply,ne,ite_false,
      wtSymX J g i j,wtSymX P g i j,adj j cj]
  have wz : wtX P g i j = 0 := by
    have h : ¬ P.Adj i j := by
      intro h
      exact (bip i j h).elim (fun v => cj v.2) (fun v => ci v.1)
    simp [wtX,h]
  by_cases ib : i ∈ B ∧ j ∈ B
  · have ed : J.Adj i j ↔ b = true ∧ i ≠ j := by
      simp [J,extraAdjX,bb i ib.1 j ib.2,ib]
    by_cases ne : i = j
    · subst j
      simp [shellX,coreX,formX,ci,ib.1,db i ib.1,wtX]
    · have wt : wtX J g i j = if b then g m * g m else 0 := by
        simp [wtX,ed,ne,db i ib.1,db j ib.2]
      simp [shellX,coreX,formX,ci,cj,ib.1,ib.2,wz,diagonal_apply,ne,wt]
  · have d0 : (diagonal (fun l => if l ∈ B then f m - (if b then z * (g m * g m) else 0)
        else if l ∈ K then q else 0)) i j = 0 := by
      by_cases ne : i = j
      · subst j
        simp [show i ∉ B from fun u => ib ⟨u,u⟩, show i ∉ K from fun u => ci (sub u)]
      · exact diagonal_apply_ne _ ne
    simp only [Matrix.add_apply, shellX, of_apply, ci, cj, false_or, ite_false,
      ib, coreX, Matrix.smul_apply,wz,smul_zero,d0,zero_add,J]

theorem flagSqX {P : SimpleGraph V} {B C : Set V} {k : ℕ}
    (dis : Disjoint B C) (bip : BipartiteBetween P B C)
    (reg : RegularOn P B k) (g : ℕ → ℝ) (L : ℝ)
    (const : ∀ i ∈ C, 0 < P.degree i → (P.degree i : ℝ) * (g (P.degree i))^2 = L) :
    (wtX P g).mulVec ((wtX P g).mulVec (flagX B)) = ((k:ℝ) * (g k)^2 * L) • flagX B := by
  have row (x : V → ℝ) (i : V) (z : ℝ)
      (h : ∀ j, P.Adj i j → g (P.degree i) * g (P.degree j) * x j = z) :
      (wtX P g).mulVec x i = P.degree i * z := by
    calc
      _ = ∑ j, if P.Adj i j then z else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases e : P.Adj i j
        · simp [wtX, e, h j e]
        · simp [wtX, e]
      _ = P.degree i * z := by
        rw [← Finset.sum_filter, ← P.neighborFinset_eq_filter, sum_const,
          P.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have onB (i : V) (hi : i ∈ B) : (wtX P g).mulVec (flagX B) i = 0 := by
    rw [row _ i 0, mul_zero]
    intro j e
    rcases bip i j e with h | h
    · simp [flagX, Set.disjoint_left.mp dis.symm h.2]
    · exact (Set.disjoint_left.mp dis hi h.1).elim
  have onC (i : V) (hi : i ∈ C) :
      (wtX P g).mulVec (flagX B) i = P.degree i * (g (P.degree i) * g k) := by
    apply row
    intro j e
    rcases bip i j e with h | h
    · exact (Set.disjoint_left.mp dis h.1 hi).elim
    · simp [flagX, h.2, reg j h.2]
  funext i
  by_cases hi : i ∈ B
  · rw [row _ i ((g k)^2 * L)]
    · simp [Pi.smul_apply, flagX, hi, reg i hi, mul_assoc]
    intro j e
    have hj : j ∈ C := (bip i j e).elim And.right
      (fun h => (Set.disjoint_left.mp dis hi h.1).elim)
    have pos : 0 < P.degree j := by
      rw [← P.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨i, (P.mem_neighborFinset j i).mpr e.symm⟩
    rw [onC j hj, reg i hi, ← const j hj pos]
    ring
  · rw [row _ i 0]
    · simp [flagX, hi]
    intro j e
    have hj : j ∈ B := (bip i j e).elim (fun h => (hi h.1).elim) And.right
    rw [onB j hj, mul_zero]

noncomputable def invX (k : ℕ) : ℝ := (Real.sqrt (k:ℝ))⁻¹

def actX (k : ℕ) : ℝ := if k = 0 then 0 else 1

def liveX (P : SimpleGraph V) (C : Set V) : Set V := {i ∈ C | 0 < P.degree i}

theorem normX (G : SimpleGraph V) : normLap G = formX G actX invX (-1) := by
  have deg (i : V) : invSqrtDeg G i = invX (G.degree i) := by
    by_cases h : G.degree i = 0 <;> simp [invSqrtDeg, invX, h]
  have diag (k : ℕ) : invX k * (k:ℝ) * invX k = actX k := by
    by_cases h : k = 0
    · simp [h, actX]
    have p : 0 < (k:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h)
    simp only [actX, h, ite_false, invX]
    field_simp
    exact (Real.sq_sqrt p.le).symm
  ext i j
  simp only [normLap, formX, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.sub_apply, SimpleGraph.adjMatrix_apply, deg,
    Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, wtX, Matrix.of_apply]
  by_cases hij : i = j
  · subst j
    simp [diag]
  · by_cases he : G.Adj i j <;> simp [hij, he]

theorem swapX {G₁ G₂ P₁ P₂ : SimpleGraph V} {A A' B C K₁ K₂ : Set V} {k : ℕ}
    (h₁ : SConfigY G₁ P₁ A A' B C) (h₂ : SConfigY G₂ P₂ A A' B C)
    (ext : ∀ i ∈ A ∪ A', ∀ j ∈ A ∪ A', G₁.Adj i j ↔ G₂.Adj i j)
    (bp : BipartiteBetween P₁ B C) (bq : BipartiteBetween P₂ B C)
    (rp : RegularOn P₁ B k) (rq : RegularOn P₂ B k)
    (b : Bool) (f g : ℕ → ℝ) (z t q L : ℝ)
    (sub : K₁ ⊆ C) (sub' : K₂ ⊆ C) (card : K₁.ncard = K₂.ncard)
    (live : ∀ i ∈ C, 0 < P₁.degree i → i ∈ K₁)
    (live' : ∀ i ∈ C, 0 < P₂.degree i → i ∈ K₂)
    (diag : ∀ i ∈ C, f (P₁.degree i) = if i ∈ K₁ then q else 0)
    (diag' : ∀ i ∈ C, f (P₂.degree i) = if i ∈ K₂ then q else 0)
    (const : ∀ i ∈ C, 0 < P₁.degree i → (P₁.degree i : ℝ) * (g (P₁.degree i))^2 = L)
    (const' : ∀ i ∈ C, 0 < P₂.degree i → (P₂.degree i : ℝ) * (g (P₂.degree i))^2 = L)
    (coef : 0 < k → t * g k = z * g (k + A'.ncard + (if b then B.ncard-1 else 0)))
    (same : (wtX P₁ g).charpoly = (wtX P₂ g).charpoly) :
    (formX (extraX G₁ B b) f g z).charpoly = (formX (extraX G₂ B b) f g z).charpoly := by
  have bc : Disjoint B C := Set.disjoint_iff_inter_eq_empty.mpr h₁.1.2.2.2.2.2.1
  have wp := acrossWtX bp live g
  have wq := acrossWtX bq live' g
  rw [piecesX h₁ bp rp b f g z t q sub diag coef, piecesX h₂ bq rq b f g z t q sub' diag' coef,
    ← sameShellX h₁ h₂ bp bq rp rq ext b _ f g z]
  exact extendX bc sub sub' wp wq (flagSqX bc bp rp g L const) (flagSqX bc bq rq g L const')
    (frameX h₁ bp rp b f g z)
    (scaleX (bc.mono_right sub) (bc.mono_right sub') card wp wq same _ _ _)

theorem adjEqX (G : SimpleGraph V) : adjMat G = wtX G (fun _ => 1) := by
  ext i j
  simp [adjMat,wtX,SimpleGraph.adjMatrix_apply]

theorem adX (G : SimpleGraph V) (t : ℝ) :
    adjMat G + t • degMat G = formX G (fun d => t * d) (fun _ => 1) 1 := by
  rw [adjEqX]
  ext i j
  simp [formX, degMat, SimpleGraph.degMatrix, diagonal_apply, mul_ite, add_comm]

theorem invSqX (d : ℕ) (h : 0 < d) : (d : ℝ) * (invX d)^2 = 1 := by
  have hd : (0:ℝ) < d := by exact_mod_cast h
  rw [invX,inv_pow,Real.sq_sqrt hd.le, mul_inv_cancel₀ hd.ne']

open Audit.A7281 Finset
open scoped Classical
abbrev YV (m b c : ℕ) := Fin m ⊕ ((Fin m × Fin b) ⊕ (Fin m × Fin c))
abbrev YD (b c : ℕ) := Fin b → Fin c → Bool

variable {m b c : ℕ}

abbrev anchorY (i : Fin m) : YV m b c := Sum.inl i
abbrev rowY (p : Fin m × Fin b) : YV m b c := Sum.inr (Sum.inl p)
abbrev colY (p : Fin m × Fin c) : YV m b c := Sum.inr (Sum.inr p)

def sideY (L : Bool → YD b c) (s : Fin m → Bool) : YV m b c → YV m b c → Prop
  | .inl i, .inr (.inl (j,_)) => i ≤ j
  | .inr (.inl (i,r)), .inr (.inr (j,k)) => i = j ∧ L (s i) r k = true
  | _, _ => False

def famY (L : Bool → YD b c) (s : Fin m → Bool) : SimpleGraph (YV m b c) where
  Adj x y := sideY L s x y ∨ sideY L s y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by rintro (_|(_|_)) <;> simp [sideY]⟩

def partY (M : YD b c) (a : Fin m) : SimpleGraph (YV m b c) where
  Adj x y := ∃ i j, M i j = true ∧ ((x = rowY (a,i) ∧ y = colY (a,j)) ∨
    (y = rowY (a,i) ∧ x = colY (a,j)))
  symm := ⟨by rintro x y ⟨i,j,h,w⟩; exact ⟨i,j,h,w.symm⟩⟩
  loopless := ⟨by rintro x ⟨i,j,_,h|h⟩ <;> exact Sum.inr_ne_inl (Sum.inr.inj (h.2.symm.trans h.1))⟩

def rowsY (a : Fin m) : Set (YV m b c) := Set.range fun i : Fin b => rowY (a,i)
def colsY (a : Fin m) : Set (YV m b c) := Set.range fun j : Fin c => colY (a,j)
def beforeY (a : Fin m) : Set (YV m b c) := {v | ∃ i ≤ a, v = anchorY i}
def restY (a : Fin m) : Set (YV m b c) := (beforeY a ∪ rowsY a ∪ colsY a)ᶜ

def twinY (M : YD b c) (k : ℕ) : Prop :=
  ∃ i : Fin b, k ≤ (univ.filter fun j => ∀ l, M i l = M j l).card

def rsY (M : YD b c) (i : Fin b) := (univ.filter fun j => M i j = true).card
def csY (M : YD b c) (j : Fin c) := (univ.filter fun i => M i j = true).card

theorem bipY (M : YD b c) (a : Fin m) :
    BipartiteBetween (partY M a) (rowsY a) (colsY a) := by
  rintro x y ⟨i,j,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact Or.inl ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
  · exact Or.inr ⟨⟨j,rfl⟩,⟨i,rfl⟩⟩

theorem indepY (L : Bool → YD b c) (s : Fin m → Bool) (a : Fin m) :
    ∀ x ∈ beforeY a, ∀ y ∈ beforeY a, ¬ (famY L s).Adj x y := by
  rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩
  simp [famY, anchorY, sideY]

theorem cfgY (L : Bool → YD b c) (s : Fin m → Bool) (a : Fin m) :
    SwapConfig (famY L s) (partY (L (s a)) a) (restY a) (beforeY a) (rowsY a) (colsY a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsPartition4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext v
      simp only [restY, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, Set.notMem_empty]
      tauto
    · ext v
      simp only [restY, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, Set.notMem_empty]
      tauto
    · ext v
      simp only [restY, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, Set.notMem_empty]
      tauto
    · apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨⟨i,_,rfl⟩,⟨j,h⟩⟩
      cases h
    · apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨⟨i,_,rfl⟩,⟨j,h⟩⟩
      cases h
    · apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨⟨i,rfl⟩,⟨j,h⟩⟩
      cases h
    · intro v
      simp only [restY, Set.mem_compl_iff, Set.mem_union]
      tauto
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    simp [famY, sideY, rowY]
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    simp [famY, sideY, colY]
  · rintro x hx _ ⟨i,rfl⟩ h
    apply hx
    rcases x with t | (⟨t,j⟩|⟨t,j⟩) <;> simp [famY, sideY, rowY] at h
    · exact Or.inl (Or.inl ⟨t,h,rfl⟩)
    · exact Or.inr ⟨j,by rw [h.1]⟩
  · rintro x hx _ ⟨i,rfl⟩ h
    apply hx
    rcases x with t | (⟨t,j⟩|⟨t,j⟩) <;> simp [famY, sideY, colY] at h
    exact Or.inl (Or.inr ⟨j,by rw [h.1]⟩)
  · rintro _ ⟨i,_,rfl⟩ _ ⟨j,rfl⟩
    simp [famY, sideY, anchorY, colY]
  · rintro _ ⟨i,le,rfl⟩ _ ⟨j,rfl⟩
    exact Or.inl le
  · rintro _ (⟨i,rfl⟩|⟨i,rfl⟩) _ (⟨j,rfl⟩|⟨j,rfl⟩) <;>
      simp [famY, sideY, partY, rowY, colY]

theorem outsideY (L : Bool → YD b c) (s u : Fin m → Bool) (a : Fin m)
    (h : ∀ i, i ≠ a → s i = u i) :
    ∀ i ∈ restY a ∪ beforeY a, ∀ j ∈ restY a ∪ beforeY a,
      (famY L s).Adj i j ↔ (famY L u).Adj i j := by
  have side (x : YV m b c) (hx : x ∈ restY a ∪ beforeY a) (y : YV m b c) :
      sideY L s x y ↔ sideY L u x y := by
    rcases x with t | (⟨t,i⟩|⟨t,i⟩)
    · rcases y with w | (⟨w,j⟩|⟨w,j⟩) <;> rfl
    · have ne : t ≠ a := by
        rintro rfl
        rcases hx with out | ⟨j,_,eq⟩
        · exact out (Or.inl (Or.inr ⟨i,rfl⟩))
        · cases eq
      rcases y with w | (⟨w,j⟩|⟨w,j⟩) <;> simp [sideY, h t ne]
    · rfl
  intro i hi j hj
  exact or_congr (side i hi j) (side j hj i)

theorem rowDegY (M : YD b c) (a : Fin m) (i : Fin b) :
    (partY M a).degree (rowY (a,i)) = rsY M i := by
  let f : Fin c → YV m b c := fun j => colY (a,j)
  have inj : Function.Injective f := by
    intro j k e
    simpa [f,colY] using e
  have he : (partY M a).neighborFinset (rowY (a,i)) =
      (univ.filter fun j => M i j = true).image f := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    rcases v with w | (⟨w,k⟩|⟨w,k⟩) <;> simp [partY, f, rowY, colY]
    exact fun _ => eq_comm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he, card_image_of_injective _ inj]
  rfl

theorem colDegY (M : YD b c) (a : Fin m) (j : Fin c) :
    (partY M a).degree (colY (a,j)) = csY M j := by
  let f : Fin b → YV m b c := fun i => rowY (a,i)
  have inj : Function.Injective f := by
    intro i k e
    simpa [f,rowY] using e
  have he : (partY M a).neighborFinset (colY (a,j)) =
      (univ.filter fun i => M i j = true).image f := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    rcases v with w | (⟨w,k⟩|⟨w,k⟩) <;> simp [partY, f, rowY, colY]
    exact fun _ => eq_comm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he, card_image_of_injective _ inj]
  rfl

theorem rigidAncY (L : Bool → YD b c) (s : Fin m → Bool) (i : Fin m) :
    (famY L s).degree (anchorY i) = (m-i.val)*b := by
  let S := (Ici i) ×ˢ (univ : Finset (Fin b))
  have eq : (famY L s).neighborFinset (anchorY i) = S.image (rowY (c := c)) := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    rcases x with j | (⟨j,r⟩ | ⟨j,l⟩) <;> simp [S, famY, sideY, anchorY, rowY]
  have inj : Function.Injective (rowY (m := m) (b := b) (c := c)) :=
    fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, eq, card_image_of_injective _ inj]
  simp [S, Fin.card_Ici]

theorem rigidRowY (L : Bool → YD b c) (s : Fin m → Bool) (a : Fin m) (r : Fin b) :
    (famY L s).degree (rowY (a,r)) ≤ m + rsY (L (s a)) r := by
  let S := univ.filter fun j => L (s a) r j = true
  have sub : (famY L s).neighborFinset (rowY (a,r)) ⊆
      univ.image anchorY ∪ S.image (fun j => colY (a,j)) := by
    intro x h
    rw [SimpleGraph.mem_neighborFinset] at h
    rcases x with i | (⟨j,u⟩ | ⟨j,l⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
    · simp [famY, sideY, rowY] at h
    · simp [famY, sideY, rowY] at h
      obtain ⟨rfl, hp⟩ := h
      exact mem_union_right _ (mem_image.mpr ⟨l, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add (card_image_le.trans (by simp)) card_image_le

theorem rigidColY (L : Bool → YD b c) (s : Fin m → Bool) (a : Fin m) (l : Fin c) :
    (famY L s).degree (colY (a,l)) ≤ csY (L (s a)) l := by
  let S := univ.filter fun r => L (s a) r l = true
  have sub : (famY L s).neighborFinset (colY (a,l)) ⊆ S.image (fun r => rowY (a,r)) := by
    intro x h
    rw [SimpleGraph.mem_neighborFinset] at h
    rcases x with i | (⟨j,u⟩ | ⟨j,k⟩) <;> simp [famY, sideY, colY] at h
    obtain ⟨rfl, hp⟩ := h
    exact mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (card_le_card sub).trans card_image_le

theorem rigidFixY {L : Bool → YD b c} {s u : Fin m → Bool}
    (hm : 2 ≤ m) (hb : 4 ≤ b) (cr : ∀ a j, csY (L a) j < b)
    (rr : ∀ a i, rsY (L a) i < b) (e : (famY L s) ≃g (famY L u)) :
    ∀ i : Fin m, e (anchorY i) = anchorY i := by
  let z : Fin m := ⟨0, by omega⟩
  have pb : 0 < b := by omega
  have big (i : Fin m) : b ≤ (m-i.val)*b := by
    simpa using Nat.mul_le_mul_right b (show 1 ≤ m-i.val by omega)
  have uniq (i j : Fin m) (h : (m-j.val)*b = (m-i.val)*b) : j = i := by
    have := Nat.eq_of_mul_eq_mul_right pb h
    omega
  have hz : e (anchorY z) = anchorY z := by
    have hd := e.degree_eq (anchorY z)
    rw [rigidAncY] at hd
    rcases ht : e (anchorY z) with j | (⟨a,r⟩ | ⟨a,l⟩) <;> rw [ht] at hd
    · rw [rigidAncY L u j] at hd
      rw [uniq z j hd]
    · have low := rigidRowY L u a r
      rw [hd] at low
      simp [z] at low
      have small := rr (u a) r
      nlinarith
    · have low := rigidColY L u a l
      rw [hd] at low
      exact False.elim ((cr (u a) l).not_ge ((big z).trans low))
  intro i
  have hd := e.degree_eq (anchorY i)
  rw [rigidAncY] at hd
  have ha := e.map_adj_iff (v := anchorY z) (w := anchorY i)
  rw [hz] at ha
  rcases ht : e (anchorY i) with j | (⟨a,r⟩ | ⟨a,l⟩) <;> rw [ht] at hd ha
  · rw [rigidAncY L u j] at hd
    rw [uniq i j hd]
  · have le : z ≤ a := Nat.zero_le _
    simp [famY, sideY, anchorY, le] at ha
  · have low := rigidColY L u a l
    rw [hd] at low
    exact False.elim ((cr (u a) l).not_ge ((big i).trans low))

theorem rigidTwinY {L : Bool → YD b c} {s u : Fin m → Bool}
    (e : (famY L s) ≃g (famY L u)) (fixed : ∀ i : Fin m, e (anchorY i) = anchorY i)
    (a : Fin m) (k : ℕ) (twin : twinY (L (s a)) k) : twinY (L (u a)) k := by
  have rows (r : Fin b) : ∃ l : Fin b, e (rowY (a,r)) = rowY (a,l) := by
    have ha : ∀ i, (famY L u).Adj (anchorY i) (e (rowY (a,r))) ↔ i ≤ a := by
      intro i
      rw [← fixed, e.map_adj_iff]
      simp [famY, sideY, anchorY, rowY]
    have self := (ha a).mpr le_rfl
    rcases ht : e (rowY (a,r)) with j | (⟨j,l⟩ | ⟨j,l⟩) <;> rw [ht] at self ha
    · simp [famY, anchorY, sideY] at self
    · have hja := (ha j).mp (by simp [famY, anchorY, sideY])
      have haj : a ≤ j := by simpa [famY, anchorY, sideY] using self
      exact ⟨l, by rw [le_antisymm hja haj]⟩
    · simp [famY, anchorY, sideY] at self
  choose g hg using rows
  have inj : Function.Injective g := by
    intro i j hij
    have eq := e.injective ((hg i).trans ((congrArg (fun l => rowY (a,l)) hij).trans (hg j).symm))
    simpa [rowY] using eq
  obtain ⟨i, hi⟩ := twin
  refine ⟨g i, hi.trans (card_le_card_of_injOn g ?_ inj.injOn)⟩
  intro j hj
  obtain ⟨_, ht⟩ := mem_filter.mp hj
  have eq (v : YV m b c) :
      (famY L s).Adj (rowY (a,i)) v ↔ (famY L s).Adj (rowY (a,j)) v := by
    rcases v with r | (⟨h,r⟩ | ⟨h,l⟩) <;> simp [famY, rowY, sideY, ht]
  refine mem_filter.mpr ⟨mem_univ _, fun l => ?_⟩
  obtain ⟨x, hx⟩ := e.surjective (colY (a,l))
  have iff : (famY L u).Adj (rowY (a,g i)) (colY (a,l)) ↔
             (famY L u).Adj (rowY (a,g j)) (colY (a,l)) := by
    rw [← hg, ← hg, ← hx, e.map_adj_iff, e.map_adj_iff, eq]
  simpa [famY, rowY, colY, sideY] using iff

theorem rigidY {L : Bool → YD b c} {s u : Fin m → Bool} (hm : 2 ≤ m) (hb : 4 ≤ b)
    (cr : ∀ a j, csY (L a) j < b) (rr : ∀ a i, rsY (L a) i < b) (k : ℕ)
    (code : ∀ a, twinY (L a) k ↔ a = true) (e : (famY L s) ≃g (famY L u)) : s = u := by
  funext a
  have h : s a = true ↔ u a = true := by
    rw [← code, ← code]
    exact ⟨rigidTwinY e (rigidFixY hm hb cr rr e) a k,
      rigidTwinY e.symm (rigidFixY hm hb cr rr e.symm) a k⟩
  simpa using h

open Matrix

theorem starY (M M' : YD b c) (a : Fin m) (r : ∀ i, rsY M i = 1)
    (r' : ∀ i, rsY M' i = 1) (p : ∀ j, 0 < csY M j) (p' : ∀ j, 0 < csY M' j) :
    (wtX (partY M a) invX).charpoly = (wtX (partY M' a) invX).charpoly := by
  let T : Matrix (Fin c ⊕ Fin c) (Fin c ⊕ Fin c) ℝ :=
    fromBlocks (0 : Matrix (Fin c) (Fin c) ℝ) 1 1 0
  let X : Polynomial ℝ := Polynomial.X
  have h (D : YD b c) (hr : ∀ i, rsY D i = 1) (hp : ∀ j, 0 < csY D j) :
      X ^ Fintype.card (Fin c ⊕ Fin c) * (wtX (partY D a) invX).charpoly =
        X ^ Fintype.card (YV m b c) * T.charpoly := by
    let U : Matrix (YV m b c) (Fin c) ℝ := Matrix.of fun x j =>
      if ∃ i, x = rowY (a,i) ∧ D i j = true then invX (csY D j) else 0
    let C : Matrix (YV m b c) (Fin c) ℝ := Matrix.of fun x j =>
      if x = colY (a,j) then 1 else 0
    have cc : Cᵀ * C = 1 := by
      ext j k
      rw [Matrix.mul_apply]
      simp [C, mul_ite, Matrix.one_apply, eq_comm]
    have uc : Uᵀ * C = 0 := by
      ext j k
      rw [Matrix.mul_apply]
      simp [C, U, rowY, colY, mul_ite]
    have cu : Cᵀ * U = 0 := by
      simpa [transpose_mul] using congrArg Matrix.transpose uc
    have uu : Uᵀ * U = 1 := by
      ext j k
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [YV, Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.transpose_apply,
        U, Matrix.of_apply, rowY, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
        Sum.inr_ne_inl, Prod.mk.injEq, false_and, exists_false, ite_false,
        zero_mul, sum_const_zero, add_zero, zero_add]
      rw [sum_eq_single a]
      · simp only [true_and, exists_eq_left']
        by_cases hj : j = k
        · subst k
          rw [ite_eq_left rfl]
          have hlin : (∑ i, (if D i j = true then invX (csY D j) else 0) *
              (if D i j = true then invX (csY D j) else 0)) =
              (csY D j : ℝ) * (invX (csY D j) ^ 2) := by
            calc
              _ = ∑ i, if D i j = true then invX (csY D j) ^ 2 else 0 := by
                refine sum_congr rfl fun i _ => ?_
                cases hbit : D i j <;> simp [sq]
              _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
          rw [hlin]
          have pos : 0 < (csY D j : ℝ) := by exact_mod_cast hp j
          simp [invX, inv_pow, Real.sq_sqrt pos.le, pos.ne']
        · rw [ite_eq_right hj]
          refine sum_eq_zero fun i _ => ?_
          by_cases hv : D i j = true
          · have hw : D i k ≠ true := by
              intro hk
              obtain ⟨u, hu⟩ := card_eq_one.mp (hr i)
              have ej : j ∈ univ.filter (fun l => D i l = true) := mem_filter.mpr ⟨mem_univ _, hv⟩
              have ek : k ∈ univ.filter (fun l => D i l = true) := mem_filter.mpr ⟨mem_univ _, hk⟩
              rw [hu, mem_singleton] at ej ek
              exact hj (ej.trans ek.symm)
            simp [hw]
          · simp [hv]
      · intro x _ hxa
        simp [hxa]
      · simp
    have hsplit : fromCols U C * fromRows Cᵀ Uᵀ = wtX (partY D a) invX := by
      rw [fromCols_mul_fromRows]
      have hn (x y : YV m b c) (h : ¬ (partY D a).Adj x y) : (U * Cᵀ) x y = 0 := by
        rw [Matrix.mul_apply]
        refine sum_eq_zero fun j _ => ?_
        by_cases hy : y = colY (a,j)
        · have hx : ¬ ∃ i, x = rowY (a,i) ∧ D i j = true := by
            rintro ⟨i, hi, hD⟩
            exact h ⟨i, j, hD, Or.inl ⟨hi,hy⟩⟩
          rw [show U x j = 0 by simp only [U, Matrix.of_apply, ite_eq_right hx], zero_mul]
        · simp only [Matrix.transpose_apply, C, Matrix.of_apply, ite_eq_right hy, mul_zero]
      have hs (i : Fin b) (j : Fin c) (hD : D i j = true) :
          (U * Cᵀ) (rowY (a,i)) (colY (a,j)) = invX (csY D j) ∧
          (U * Cᵀ) (colY (a,j)) (rowY (a,i)) = 0 := by
        simp [Matrix.mul_apply, U, C, rowY, colY, mul_ite, hD]
      have ht : C * Uᵀ = (U * Cᵀ)ᵀ := by simp [transpose_mul]
      ext x y
      rw [ht, Matrix.add_apply, Matrix.transpose_apply]
      unfold wtX
      rw [Matrix.of_apply]
      split_ifs with hxy
      · obtain ⟨i, j, hD, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hxy
        · simp [rowDegY, colDegY, hr, (hs i j hD).1, (hs i j hD).2, invX]
        · simp [rowDegY, colDegY, hr, (hs i j hD).1, (hs i j hD).2, invX]
      · rw [hn x y hxy, hn y x (fun h => hxy h.symm), zero_add]
    have htop : fromRows Cᵀ Uᵀ * fromCols U C = T := by
      rw [fromRows_mul_fromCols, cu, cc, uu, uc]
    rw [← hsplit, ← htop]
    exact Matrix.charpoly_mul_comm' _ _
  exact mul_left_cancel₀ (pow_ne_zero _ (Polynomial.X_ne_zero : X ≠ 0))
    ((h M r p).trans (h M' r' p').symm)

theorem isoCharY {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {P : SimpleGraph V} {Q : SimpleGraph W} (e : P ≃g Q) (f g : ℕ → ℝ) (z : ℝ) :
    (formX P f g z).charpoly = (formX Q f g z).charpoly := by
  have eq : Matrix.reindex e.toEquiv e.toEquiv (formX P f g z) = formX Q f g z := by
    ext i j
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨u,rfl⟩ := e.surjective j
    rw [Matrix.reindex_apply,Matrix.submatrix_apply]
    change formX P f g z (e.toEquiv.symm (e.toEquiv a)) (e.toEquiv.symm (e.toEquiv u)) =
      formX Q f g z (e a) (e u)
    simp only [Equiv.symm_apply_apply,formX,Matrix.add_apply,Matrix.smul_apply,
      Matrix.diagonal_apply,wtX,Matrix.of_apply,e.degree_eq,e.map_adj_iff,e.injective.eq_iff]
  rw [← eq,Matrix.charpoly_reindex]

def flipY (a : Fin m) : YV m 6 6 → YV m 6 6
  | .inl i => .inl i
  | .inr (.inl (i,j)) => if i = a then colY (i,j) else rowY (i,j)
  | .inr (.inr (i,j)) => if i = a then rowY (i,j) else colY (i,j)

theorem transposeY (M : YD 6 6) (a : Fin m) :
    (wtX (partY M a) (fun _ => 1)).charpoly =
      (wtX (partY (fun i j => M j i) a) (fun _ => 1)).charpoly := by
  have inv : Function.Involutive (flipY a) := by
    rintro (i|⟨i,j⟩|⟨i,j⟩)
    · rfl
    · by_cases h : i = a <;> simp [flipY,rowY,colY,h]
    · by_cases h : i = a <;> simp [flipY,rowY,colY,h]
  let e : YV m 6 6 ≃ YV m 6 6 := ⟨flipY a,flipY a,inv,inv⟩
  have er (j : Fin 6) : e (rowY (a,j)) = colY (a,j) := by
    change flipY a (rowY (a,j)) = colY (a,j)
    simp [flipY]
  have ec (j : Fin 6) : e (colY (a,j)) = rowY (a,j) := by
    change flipY a (colY (a,j)) = rowY (a,j)
    simp [flipY]
  let is : (partY M a) ≃g (partY (fun i j => M j i) a) :=
    ⟨e,by
      intro i j
      constructor
      · rintro ⟨l,r,h,⟨u,v⟩|⟨u,v⟩⟩
        · exact ⟨r,l,h,Or.inr ⟨e.injective (v.trans (er r).symm),e.injective (u.trans (ec l).symm)⟩⟩
        · exact ⟨r,l,h,Or.inl ⟨e.injective (v.trans (er r).symm),e.injective (u.trans (ec l).symm)⟩⟩
      · rintro ⟨l,r,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
        · exact ⟨r,l,h,Or.inr ⟨ec r,er l⟩⟩
        · exact ⟨r,l,h,Or.inl ⟨ec r,er l⟩⟩⟩
  simpa [formX] using isoCharY is (fun _ => 0) (fun _ => 1) 1

def tabY : YD 6 6 :=
  ![![true,true,true,false,false,false], ![true,true,true,false,false,false],
    ![true,false,false,true,true,false], ![false,true,false,true,false,true],
    ![false,false,true,false,true,true], ![false,false,false,true,true,true]]

def bigY (v : Bool) : YD 6 6 := if v then tabY else fun i j => tabY j i
def smallY (v : Bool) : YD 4 2 :=
  fun i j => decide ((i.val < (if v then 1 else 2)) ↔ j.val = 0)

theorem data1Y : (∀ v i, rsY (smallY v) i = 1) ∧ (∀ v j, 0 < csY (smallY v) j) ∧
    (∀ v j, csY (smallY v) j < 4) ∧ (∀ v, twinY (smallY v) 3 ↔ v = true) := by
  unfold twinY
  decide

theorem data2Y : (∀ v i, rsY (bigY v) i = 3) ∧ (∀ v j, csY (bigY v) j = 3) ∧
    (∀ v, twinY (bigY v) 2 ↔ v = true) := by
  unfold twinY
  decide

theorem sweepY {T : Type} (F : (Fin m → Bool) → T)
    (step : ∀ (s u : Fin m → Bool) (a : Fin m), (∀ i, i ≠ a → s i = u i) → F s = F u)
    (s u : Fin m → Bool) : F s = F u := by
  let mix := fun I : Finset (Fin m) => fun i => if i ∈ I then u i else s i
  have all (I : Finset (Fin m)) : F s = F (mix I) := by
    induction I using Finset.induction_on with
    | empty => simp [mix]
    | @insert a I _ ih =>
      refine ih.trans (step _ _ a ?_)
      intro i hi
      simp [mix,hi]
  simpa [mix] using all univ

theorem familiesY {L : Bool → YD b c} (hm : 2 ≤ m) (hb : 4 ≤ b)
    (cr : ∀ a j, csY (L a) j < b) (rr : ∀ a i, rsY (L a) i < b) (k : ℕ)
    (code : ∀ a, twinY (L a) k ↔ a = true)
    {l : ℕ} (hl : l = (b+c+1)*m) :
    ∃ G : Fin (2^m) → SimpleGraph (Fin l),
      (∀ i j, i ≠ j → ¬Nonempty (G i ≃g G j)) ∧
      (∀ i, ∃ s : Fin m → Bool, Nonempty (famY L s ≃g G i)) := by
  let e : Fin (2^m) ≃ (Fin m → Bool) := Fintype.equivOfCardEq (by simp)
  let h : YV m b c ≃ Fin l := Fintype.equivOfCardEq (by simp [YV,hl]; ring)
  let G (i) := (famY L (e i)).map h
  have rel (i) : famY L (e i) ≃g G i := SimpleGraph.Iso.map h _
  refine ⟨G, ?_, fun i => ⟨e i, ⟨rel i⟩⟩⟩
  rintro i j ne ⟨t⟩
  apply ne
  exact e.injective (rigidY hm hb cr rr k code (((rel i).trans t).trans (rel j).symm))

theorem fullY (L : Bool → YD b c) (s : Fin m → Bool) (a : Fin m) :
    SConfigY (famY L s) (partY (L (s a)) a) (restY a) (beforeY a) (rowsY a) (colsY a) :=
  ⟨(cfgY L s a).1, indepY L s a, (cfgY L s a).2⟩

theorem compareY {L : Bool → YD b c} {k : ℕ} (reg : ∀ v i, rsY (L v) i = k)
    (f g : ℕ → ℝ) (z q val : ℝ)
    (di : ∀ v j, f (csY (L v) j) = q)
    (cn : ∀ v j, 0 < csY (L v) j → (csY (L v) j : ℝ) * (g (csY (L v) j))^2 = val)
    (nz : g k ≠ 0)
    (same : ∀ (a : Fin m) (v w), (wtX (partY (L v) a) g).charpoly =
        (wtX (partY (L w) a) g).charpoly)
    (s u : Fin m → Bool) :
    (formX (famY L s) f g z).charpoly = (formX (famY L u) f g z).charpoly := by
  refine sweepY (fun v => (formX (famY L v) f g z).charpoly) ?_ s u
  intro v w a h
  let B := rowsY (b := b) (c := c) a
  let C := colsY (b := b) (c := c) a
  have r (e : Bool) : RegularOn (partY (L e) a) B k := by
    rintro _ ⟨i,rfl⟩
    rw [rowDegY, reg]
  have de (e : Bool) (i) (hi : i ∈ C) :
      f ((partY (L e) a).degree i) = if i ∈ C then q else 0 := by
    rw [if_pos hi]
    obtain ⟨j,rfl⟩ := hi
    rw [colDegY,di]
  have ce (e : Bool) (i) (hi : i ∈ C) (hp : 0 < (partY (L e) a).degree i) :
      ((partY (L e) a).degree i:ℝ) * (g ((partY (L e) a).degree i))^2 = val := by
    obtain ⟨j,rfl⟩ := hi
    rw [colDegY] at hp ⊢
    exact cn e j hp
  let t := z * g (k + (beforeY (b:=b) (c:=c) a).ncard) / g k
  refine swapX (K₁:=C) (K₂:=C) (fullY L v a) (fullY L w a) (outsideY L v w a h)
    (bipY _ _) (bipY _ _) (r _) (r _) false f g z t q val
    (Set.Subset.refl _) (Set.Subset.refl _) rfl (fun _ hi _ => hi) (fun _ hi _ => hi)
    (de _) (de _) (ce _) (ce _) ?_ (same a _ _)
  intro _
  simp [t, div_mul_cancel₀ _ nz]

-- [REPAIR] PROOF_COMPLETION: We use nested neighborhoods to identify each attachment site instead of a separate asymmetric graph. The output still has exactly 7 floor(n/7) vertices and 2^floor(n/7) pairwise nonisomorphic members for every n ≥ 14. Padding local graphs by the same isolated vertices contributes only zero eigenvalues.
theorem prove_claim_5 : claim_5 := by
  refine ⟨14,fun n hn => ?_⟩
  obtain ⟨r,p,hc,code⟩ := data1Y
  obtain ⟨G,ne,form⟩ := familiesY (m:=n/7) (l:=7*(n/7)) (L:=smallY) (by omega) (by decide)
    hc (fun v i => by rw [r]; decide) 3 code rfl
  refine ⟨G,ne,fun i j => ?_⟩
  obtain ⟨s,⟨e⟩⟩ := form i
  obtain ⟨u,⟨d⟩⟩ := form j
  unfold Cospectral
  rw [normX,normX,← isoCharY e,← isoCharY d]
  exact compareY r actX invX (-1) 1 1
    (fun v l => by simp [actX,(p v l).ne']) (fun _ _ hp => invSqX _ hp)
    (by simp [invX]) (fun a v w => starY _ _ a (r v) (r w) (p v) (p w)) s u

-- [REPAIR] PROOF_COMPLETION: L432 uses the same family for arbitrary t. The 13-vertex units use a 3-regular bipartite incidence matrix and its transpose. The anchors distinguish the sites and a duplicated row distinguishes the choices, independently of t.
theorem prove_claim_6 : claim_6 := by
  refine ⟨26,fun n hn => ?_⟩
  obtain ⟨r,p,code⟩ := data2Y
  obtain ⟨G,ne,form⟩ := familiesY (m:=n/13) (l:=13*(n/13)) (L:=bigY) (by omega) (by decide)
    (fun v j => by rw [p]; decide) (fun v i => by rw [r]; decide) 2 code rfl
  refine ⟨G,ne,fun t i j => ?_⟩
  obtain ⟨s,⟨e⟩⟩ := form i
  obtain ⟨u,⟨d⟩⟩ := form j
  unfold CospectralAtD
  rw [adX,adX,← isoCharY e,← isoCharY d]
  refine compareY r (fun d => t*d) (fun _ => 1) 1 (t*3) 3
    (fun v j => by simp [p]) (fun v j _ => by simp [p]) one_ne_zero ?_ s u
  intro a v w
  cases v <;> cases w
  · rfl
  · exact (transposeY tabY a).symm
  · exact transposeY tabY a
  · rfl

end Sub.S10956
