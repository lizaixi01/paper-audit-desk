import Mathlib
import Audit.A8573

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10953

open Audit.A8573 Matrix Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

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
    (cfg : SwapConfig G P A A' B C) (bip : BipartiteBetween P B C)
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
    (h₁ : SwapConfig G₁ P₁ A A' B C) (h₂ : SwapConfig G₂ P₂ A A' B C)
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

theorem unscaleX {B K₁ K₂ : Set V} {W₁ W₂ : Matrix V V ℝ}
    (dis₁ : Disjoint B K₁) (dis₂ : Disjoint B K₂) (card : K₁.ncard = K₂.ncard)
    (w₁ : acrossX W₁ B K₁) (w₂ : acrossX W₂ B K₂)
    (same : (coreX B K₁ W₁ 1 1 (-1)).charpoly = (coreX B K₂ W₂ 1 1 (-1)).charpoly) :
    W₁.charpoly = W₂.charpoly := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Iio_infinite (0:ℝ)).mono ?_)
  intro y hy
  have py := Set.mem_Iio.mp hy
  let x := 1-y
  have px : 0 < x := by unfold x; linarith
  have h : 1 < x := by unfold x; linarith
  have eq := congrArg (Polynomial.eval x) same
  rw [evalCoreX dis₁ w₁ 1 1 (-1) x px h h, evalCoreX dis₂ w₂ 1 1 (-1) x px h h,
    rootProdX dis₂ 1 1 x px, ← card, ← rootProdX dis₁ 1 1 x px] at eq
  have pr : 0 < ∏ i, rootX B K₁ 1 1 x i := by
    refine Finset.prod_pos (fun i _ => ?_)
    unfold rootX
    split_ifs <;> apply Real.sqrt_pos.mpr <;> linarith
  have det := mul_left_cancel₀ (pow_ne_zero 2 pr.ne') eq
  have z : (-1 : ℝ) / (Real.sqrt (x-1) * Real.sqrt (x-1)) = y⁻¹ := by
    rw [Real.mul_self_sqrt (sub_nonneg.mpr h.le)]
    unfold x
    field_simp
    ring
  rw [z, ratioX W₁ _ (inv_ne_zero py.ne), ratioX W₂ _ (inv_ne_zero py.ne), inv_inv] at det
  exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero py.ne)) det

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
    (cfg : SwapConfig G P A A' B C) (b : Bool) {i j : V} (hi : i ∈ B)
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
    (cfg : SwapConfig G P A A' B C) (bip : BipartiteBetween P B C)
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
    (h₁ : SwapConfig G₁ P₁ A A' B C) (h₂ : SwapConfig G₂ P₂ A A' B C)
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
    (cfg : SwapConfig G P A A' B C) (bip : BipartiteBetween P B C)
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

omit [DecidableEq V] in
theorem liveAcrossX {P : SimpleGraph V} {B C : Set V} (bp : BipartiteBetween P B C) :
    acrossX (wtX P invX) (liveX P B) (liveX P C) := by
  intro i j h
  have adj : P.Adj i j := by
    by_contra hn
    simp [wtX, hn] at h
  rcases bp i j adj with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact Or.inl ⟨⟨hi, adj.degree_pos_left⟩, ⟨hj, adj.symm.degree_pos_left⟩⟩
  · exact Or.inr ⟨⟨hi, adj.degree_pos_left⟩, ⟨hj, adj.symm.degree_pos_left⟩⟩

theorem liveCoreX {P : SimpleGraph V} {B C : Set V} (bp : BipartiteBetween P B C) :
    normLap P = coreX (liveX P B) (liveX P C) (wtX P invX) 1 1 (-1) := by
  have h (i : V) : actX (P.degree i) =
      if i ∈ liveX P B then 1 else if i ∈ liveX P C then 1 else 0 := by
    by_cases hz : P.degree i = 0
    · simp [actX, liveX, hz]
    have hp := Nat.pos_of_ne_zero hz
    obtain ⟨j, hj⟩ := (P.degree_pos_iff_exists_adj i).mp hp
    rcases bp i j hj with ⟨hb, _⟩ | ⟨hc, _⟩
    · simp [actX, liveX, hz, hb, hp]
    · simp [actX, liveX, hz, hc, hp]
  rw [normX, formX, coreX]
  simp_rw [h]

theorem liveTraceX {P : SimpleGraph V} {B C : Set V}
    (bp : BipartiteBetween P B C) (dis : Disjoint B C) :
    (normLap P).trace = ((liveX P B).ncard : ℝ) + (liveX P C).ncard := by
  let A := liveX P B
  let D := liveX P C
  have hd : Disjoint A D := dis.mono (fun _ h => h.1) (fun _ h => h.1)
  have diag (i : V) : normLap P i i = if i ∈ A ∪ D then 1 else 0 := by
    rw [liveCoreX bp]
    change coreX A D (wtX P invX) 1 1 (-1) i i = _
    by_cases ha : i ∈ A <;> simp [coreX, wtX, ha]
  have he : univ.filter (fun i => i ∈ A ∪ D) = (A ∪ D).toFinset := by ext; simp
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, diag, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one, he, ← Set.ncard_eq_toFinset_card', Set.ncard_union_eq hd, Nat.cast_add]
  rfl

theorem normSameX {P Q : SimpleGraph V} {B C : Set V} {k : ℕ} (dis : Disjoint B C)
    (bp : BipartiteBetween P B C) (bq : BipartiteBetween Q B C)
    (rp : RegularOn P B k) (rq : RegularOn Q B k) (same : Cospectral P Q) :
    (liveX P C).ncard = (liveX Q C).ncard ∧ (wtX P invX).charpoly = (wtX Q invX).charpoly := by
  have eqB : liveX P B = liveX Q B := by
    ext i
    by_cases hi : i ∈ B
    · simp [liveX, hi, rp i hi, rq i hi]
    · simp [liveX, hi]
  unfold Cospectral at same
  have tr : (normLap P).trace = (normLap Q).trace := by
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff, Matrix.trace_eq_neg_charpoly_nextCoeff, same]
  rw [liveTraceX bp dis, liveTraceX bq dis, eqB] at tr
  have card : (liveX P C).ncard = (liveX Q C).ncard := by exact_mod_cast add_left_cancel tr
  have wp := liveAcrossX bp
  rw [eqB] at wp
  rw [liveCoreX bp, liveCoreX bq, eqB] at same
  refine ⟨card, unscaleX ?_ ?_ card wp (liveAcrossX bq) same⟩
  · exact dis.mono (fun _ h => h.1) (fun _ h => h.1)
  · exact dis.mono (fun _ h => h.1) (fun _ h => h.1)


theorem swapX {G₁ G₂ P₁ P₂ : SimpleGraph V} {A A' B C K₁ K₂ : Set V} {k : ℕ}
    (h₁ : SwapConfig G₁ P₁ A A' B C) (h₂ : SwapConfig G₂ P₂ A A' B C)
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

-- [REPAIR] P₁ and P₂ are padded with identical isolated vertices outside B ∪ C. This multiplies both characteristic polynomials by the same power of X. SwapConfig requires adjacency agreement outside the swapped part and independence of A' as required by the induced complete bipartite graph.
-- [REPAIR] PROOF_COMPLETION: For L265–271 the determinant factorization works even without the extra equality of dimensions at zero. We prove both asserted conclusions with the original hypotheses.
theorem prove_claim_2 : claim_2 := by
  intro V _ _ P Q G H A A' B C k l h₁ h₂ ext bp bq rp rq sp sq same _
  unfold AdjCospectral at same
  rw [adjEqX,adjEqX] at same
  have prop (b : Bool) (t : ℝ) : CospectralAtD t (extraX G B b) (extraX H B b) := by
    unfold CospectralAtD
    rw [adX, adX]
    exact swapX h₁ h₂ ext bp bq rp rq b (fun d => t*d) (fun _ => 1) 1 1 (t*l) l
      (K₁ := C) (K₂ := C) (Set.Subset.refl C) (Set.Subset.refl C) rfl
      (fun _ hi _ => hi) (fun _ hi _ => hi)
      (fun i hi => by simp [hi,sp i hi]) (fun i hi => by simp [hi,sq i hi])
      (fun i hi _ => by simp [sp i hi]) (fun i hi _ => by simp [sq i hi])
      (fun _ => rfl) same
  exact ⟨prop false,prop true⟩

theorem invSqX (d : ℕ) (h : 0 < d) : (d : ℝ) * (invX d)^2 = 1 := by
  have hd : (0:ℝ) < d := by exact_mod_cast h
  rw [invX,inv_pow,Real.sq_sqrt hd.le, mul_inv_cancel₀ hd.ne']

-- [REPAIR] The normalized Laplacian assigns zero to isolated vertices, including padding, exactly as in L60. The intersection dimension counts the kernel on B-supported columns via rank-nullity, and its meaning in the frozen implication is unchanged.
-- [REPAIR] PROOF_COMPLETION: The same determinant method proves L115–121 including the clique conclusion without needing to use its additional dimension hypothesis. Active vertices on C are counted by the trace, so isolated vertices need not be ruled out.
theorem prove_claim_1 : claim_1 := by
  intro V _ _ P Q G H A A' B C k h₁ h₂ ext bp bq rp rq same
  have bc : Disjoint B C := Set.disjoint_iff_inter_eq_empty.mpr h₁.1.2.2.2.2.2.1
  obtain ⟨card,cp⟩ := normSameX bc bp bq rp rq same
  have diag (J : SimpleGraph V) (i) (hi : i ∈ C) :
      actX (J.degree i) = if i ∈ liveX J C then 1 else 0 := by
    by_cases h : J.degree i = 0
    · simp [actX,liveX,hi,h]
    · simp [actX,liveX,hi,h,Nat.pos_of_ne_zero h]
  have prop (b : Bool) : Cospectral (extraX G B b) (extraX H B b) := by
    unfold Cospectral
    rw [normX,normX]
    let m := k + A'.ncard + (if b then B.ncard-1 else 0)
    refine swapX (K₁ := liveX P C) (K₂ := liveX Q C) h₁ h₂ ext bp bq rp rq b actX invX (-1) (-invX m / invX k) 1 1
      (fun _ h => h.1) (fun _ h => h.1) card
      (fun _ hi h => ⟨hi,h⟩) (fun _ hi h => ⟨hi,h⟩)
      (diag P) (diag Q) (fun _ _ h => invSqX _ h) (fun _ _ h => invSqX _ h) ?_ cp
    intro hk
    have ne : invX k ≠ 0 := by unfold invX; positivity
    rw [div_mul_cancel₀ _ ne,neg_one_mul]
  exact ⟨prop false,fun _ => prop true⟩

end Sub.S10953
