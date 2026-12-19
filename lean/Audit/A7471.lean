import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7471

-- Partial resubmission for arXiv:1205.5073v1 (A6806):
--   claim_1 : Theorem 1 (faithful finite-horizon E_{q,T} formulation) [proved]
--   skipped : Proposition 1 (untypeable dimensional misprint omitting C)

noncomputable def vecSupp {p : ℕ} (v : Fin p → ℝ) : Finset (Fin p) :=
  @Finset.filter (Fin p) (fun i => v i ≠ 0) (Classical.decPred _) Finset.univ

def InErrorSet {p T : ℕ} (q : ℕ) (e : Fin T → Fin p → ℝ) : Prop :=
  ∃ K : Finset (Fin p), K.card ≤ q ∧ ∀ t : Fin T, vecSupp (e t) ⊆ K

def CorrectsErrors {n p T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (q : ℕ) (D : (Fin T → Fin p → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ (x₀ : Fin n → ℝ) (e : Fin T → Fin p → ℝ), InErrorSet q e →
    D (fun t => C.mulVec ((A ^ (t : ℕ)).mulVec x₀) + e t) = x₀

def AreCorrectable {n p T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (q : ℕ) : Prop :=
  ∃ D : (Fin T → Fin p → ℝ) → (Fin n → ℝ), CorrectsErrors A C q D

def runCtrlStateFin {n m p T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (Klaw : ∀ t : ℕ, (Fin (t + 1) → Fin p → ℝ) → (Fin m → ℝ))
    (x₀ : Fin n → ℝ) (e : Fin T → Fin p → ℝ) :
    ∀ k : ℕ, k ≤ T → Fin n → ℝ
  | 0, _ => x₀
  | k + 1, hk =>
    let xk := runCtrlStateFin A B C Klaw x₀ e k (Nat.le_of_succ_le hk)
    let yHist : Fin (k + 1) → Fin p → ℝ := fun s =>
      C.mulVec (runCtrlStateFin A B C Klaw x₀ e s.val (Nat.le_of_lt (Nat.lt_of_lt_of_le s.isLt hk))) +
      e ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩
    A.mulVec xk + B.mulVec (Klaw k yHist)

-- Theorem 1 (Separation of estimation and control, faithful to printed e ∈ E_{q,T})
def claim_1 : Prop :=
  ∀ (n m p q : ℕ), 1 ≤ n →
    ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
      (Klaw : ∀ t : ℕ, (Fin (t + 1) → Fin p → ℝ) → (Fin m → ℝ)) (κ α : ℝ),
      0 < κ → 0 ≤ α → α < 1 →
      (∀ lam : ℂ, (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot lam → α < ‖lam‖) →
      (∀ (T : ℕ), 1 ≤ T → ∀ (x₀ : Fin n → ℝ) (e : Fin T → Fin p → ℝ),
        InErrorSet q e →
        ∀ t : Fin (T + 1),
          ‖runCtrlStateFin A B C Klaw x₀ e t.val (Nat.le_of_lt_succ t.isLt)‖ ≤
            κ * α ^ (t : ℕ) * ‖x₀‖) →
      AreCorrectable (T := n) A C q

private def runCtrlState {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (Klaw : ∀ t : ℕ, (Fin (t + 1) → Fin p → ℝ) → (Fin m → ℝ))
    (x₀ : Fin n → ℝ) (e : ℕ → Fin p → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 =>
    let xk := runCtrlState A B C Klaw x₀ e k
    let yHist : Fin (k + 1) → Fin p → ℝ := fun s =>
      C.mulVec (runCtrlState A B C Klaw x₀ e s.val) + e s.val
    A.mulVec xk + B.mulVec (Klaw k yHist)

private lemma runCtrlStateFin_eq_runCtrlState {n m p T : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Klaw : ∀ t : ℕ, (Fin (t + 1) → Fin p → ℝ) → (Fin m → ℝ))
    (x₀ : Fin n → ℝ) (e : ℕ → Fin p → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ T),
      runCtrlStateFin A B C Klaw x₀ (fun s : Fin T => e s.val) k hk =
      runCtrlState A B C Klaw x₀ e k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    cases k with
    | zero => simp [runCtrlStateFin, runCtrlState]
    | succ k =>
      simp only [runCtrlStateFin, runCtrlState]
      rw [ih k (Nat.lt_succ_self k) (Nat.le_of_succ_le hk)]
      have hy : (fun s : Fin (k + 1) =>
          C.mulVec (runCtrlStateFin A B C Klaw x₀ (fun s : Fin T => e s.val) s.val
            (Nat.le_of_lt (Nat.lt_of_lt_of_le s.isLt hk))) + e s.val) =
          (fun s : Fin (k + 1) =>
          C.mulVec (runCtrlState A B C Klaw x₀ e s.val) + e s.val) := by
        funext s
        rw [ih s.val s.isLt (Nat.le_of_lt (Nat.lt_of_lt_of_le s.isLt hk))]
      rw [hy]


private lemma mem_vecSupp {p : ℕ} {v : Fin p → ℝ} {i : Fin p} :
    i ∈ vecSupp v ↔ v i ≠ 0 := by
  simp [vecSupp]

private lemma vecSupp_zero {p : ℕ} : vecSupp (0 : Fin p → ℝ) = ∅ := by
  ext i; simp [vecSupp]

private lemma vecSupp_sub_subset {p : ℕ} (u v : Fin p → ℝ) :
    vecSupp (u - v) ⊆ vecSupp u ∪ vecSupp v := by
  intro i hi
  rw [mem_vecSupp, Pi.sub_apply] at hi
  rw [Finset.mem_union, mem_vecSupp, mem_vecSupp]
  by_contra h
  push Not at h
  exact hi (by rw [h.1, h.2, sub_self])



private lemma not_areCorrectable_iff {n p T q : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    ¬ AreCorrectable (T := T) A C q ↔
      ∃ (x_a x_b : Fin n → ℝ), x_a ≠ x_b ∧
        ∃ (e_a e_b : Fin T → Fin p → ℝ),
          InErrorSet q e_a ∧ InErrorSet q e_b ∧
          ∀ t : Fin T,
            C.mulVec ((A ^ (t : ℕ)).mulVec x_a) + e_a t =
            C.mulVec ((A ^ (t : ℕ)).mulVec x_b) + e_b t := by
  constructor
  · intro hnot
    by_contra hno
    push Not at hno
    apply hnot
    let obs : (Fin n → ℝ) × (Fin T → Fin p → ℝ) → (Fin T → Fin p → ℝ) :=
      fun xe t => C.mulVec ((A ^ (t : ℕ)).mulVec xe.1) + xe.2 t
    classical
    refine ⟨fun y =>
      if h : ∃ xe : (Fin n → ℝ) × (Fin T → Fin p → ℝ), InErrorSet q xe.2 ∧ obs xe = y
      then (Classical.choose h).1 else 0, ?_⟩
    intro x₀ e he
    have hex : ∃ xe : (Fin n → ℝ) × (Fin T → Fin p → ℝ), InErrorSet q xe.2 ∧
        obs xe = fun t : Fin T => C.mulVec ((A ^ (t : ℕ)).mulVec x₀) + e t :=
      ⟨(x₀, e), he, rfl⟩
    dsimp only
    rw [dif_pos hex]
    have hspec := Classical.choose_spec hex
    by_contra hne
    rcases hno (Classical.choose hex).1 x₀ hne (Classical.choose hex).2 e hspec.1 he with ⟨t, ht⟩
    exact ht (congrFun hspec.2 t)
  · rintro ⟨x_a, x_b, hne, e_a, e_b, ha, hb, heq⟩ ⟨D, hD⟩
    have h1 := hD x_a e_a ha
    have h2 := hD x_b e_b hb
    have hfun : (fun t : Fin T => C.mulVec ((A ^ (t : ℕ)).mulVec x_a) + e_a t) =
        (fun t : Fin T => C.mulVec ((A ^ (t : ℕ)).mulVec x_b) + e_b t) := funext heq
    rw [hfun, h2] at h1
    exact hne h1.symm

-- Helper: split any Finset S with S.card ≤ 2 * q into two disjoint pieces of card ≤ q
private lemma split_finset_two_le {α : Type*} [DecidableEq α] {S : Finset α} {q : ℕ}
    (hS : S.card ≤ 2 * q) :
    ∃ L₁ L₂ : Finset α, Disjoint L₁ L₂ ∧ L₁ ∪ L₂ = S ∧ L₁.card ≤ q ∧ L₂.card ≤ q := by
  by_cases hle : S.card ≤ q
  · exact ⟨S, ∅, Finset.disjoint_empty_right S, Finset.union_empty S, hle, Nat.zero_le q⟩
  · have hq : q ≤ S.card := Nat.le_of_not_ge hle
    rcases Finset.exists_subset_card_eq hq with ⟨L₁, hL₁S, hL₁c⟩
    refine ⟨L₁, S \ L₁, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hL₁S, le_of_eq hL₁c, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hL₁S, hL₁c]
    omega


private lemma areCorrectable_iff_support {n p T q : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    AreCorrectable (T := T) A C q ↔
      ∀ z : Fin n → ℝ, z ≠ 0 →
        2 * q < (Finset.univ.biUnion fun t : Fin T => vecSupp (C.mulVec ((A ^ (t : ℕ)).mulVec z))).card := by
  have h1 := not_areCorrectable_iff (T := T) (q := q) A C
  constructor
  · intro hcorr z hz
    by_contra hle
    have hle' : (Finset.univ.biUnion fun t : Fin T =>
        vecSupp (C.mulVec ((A ^ (t : ℕ)).mulVec z))).card ≤ 2 * q := Nat.le_of_not_lt hle
    rcases split_finset_two_le hle' with ⟨La, Lb, hdisj, hunion, hLa, hLb⟩
    classical
    let ea : Fin T → Fin p → ℝ := fun t i =>
      if i ∈ La then C.mulVec ((A ^ (t : ℕ)).mulVec z) i else 0
    let eb : Fin T → Fin p → ℝ := fun t i =>
      if i ∈ Lb then -(C.mulVec ((A ^ (t : ℕ)).mulVec z) i) else 0
    have hea : InErrorSet q ea := ⟨La, hLa, fun t i hi => by
      rw [mem_vecSupp] at hi; dsimp only [ea] at hi; by_contra hnot; simp [hnot] at hi⟩
    have heb : InErrorSet q eb := ⟨Lb, hLb, fun t i hi => by
      rw [mem_vecSupp] at hi; dsimp only [eb] at hi; by_contra hnot; simp [hnot] at hi⟩
    have heq : ∀ t : Fin T,
        C.mulVec ((A ^ (t : ℕ)).mulVec z) + eb t =
        C.mulVec ((A ^ (t : ℕ)).mulVec 0) + ea t := fun t => by
      ext i
      simp only [Matrix.mulVec_zero, zero_add, Pi.add_apply, ea, eb]
      by_cases hval : C.mulVec ((A ^ (t : ℕ)).mulVec z) i = 0
      · simp [hval]
      · have hmem : i ∈ La ∪ Lb := by
          rw [hunion, Finset.mem_biUnion]
          exact ⟨t, Finset.mem_univ t, mem_vecSupp.mpr hval⟩
        rcases Finset.mem_union.mp hmem with hA | hB
        · have hB' : i ∉ Lb := Finset.disjoint_left.mp hdisj hA
          simp [hA, hB']
        · have hA' : i ∉ La := Finset.disjoint_right.mp hdisj hB
          simp [hA', hB]
    exact (h1.mpr ⟨z, 0, hz, eb, ea, heb, hea, heq⟩) hcorr
  · intro hsupp
    by_contra hnot
    rcases h1.mp hnot with ⟨xa, xb, hne, ea, eb, ⟨La, hLa, hsuppA⟩, ⟨Lb, hLb, hsuppB⟩, heq⟩
    have hz : xa - xb ≠ 0 := sub_ne_zero.mpr hne
    have hsub : (Finset.univ.biUnion fun t : Fin T =>
        vecSupp (C.mulVec ((A ^ (t : ℕ)).mulVec (xa - xb)))) ⊆ La ∪ Lb := by
      intro i hi
      rw [Finset.mem_biUnion] at hi
      rcases hi with ⟨t, _, hti⟩
      have hmv : C.mulVec ((A ^ (t : ℕ)).mulVec (xa - xb)) = eb t - ea t := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
        have ht := heq t
        ext j; have := congrFun ht j; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; linarith
      rw [hmv] at hti
      rcases Finset.mem_union.mp (vecSupp_sub_subset _ _ hti) with hB | hA
      · exact Finset.mem_union_right _ (hsuppB t hB)
      · exact Finset.mem_union_left _ (hsuppA t hA)
    have hcard : (Finset.univ.biUnion fun t : Fin T =>
        vecSupp (C.mulVec ((A ^ (t : ℕ)).mulVec (xa - xb)))).card ≤ 2 * q :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le La Lb).trans (by omega))
    exact Nat.not_lt.mpr hcard (hsupp (xa - xb) hz)

private lemma tendsto_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun t => ∑ i ∈ s, f i t) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert a u ha ih =>
    have h1 : (fun t => ∑ i ∈ insert a u, f i t) = fun t => f a t + ∑ i ∈ u, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma matrix_pow_mem_span_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ t : ℕ, ∃ c : Fin n → ℝ, A ^ t = ∑ k : Fin n, c k • A ^ (k : ℕ) := by
  have hAn : ∃ c : Fin n → ℝ, A ^ n = ∑ k : Fin n, c k • A ^ (k : ℕ) := by
    have hch := Matrix.aeval_self_charpoly A
    have hdeg : A.charpoly.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hmon : A.charpoly.Monic := Matrix.charpoly_monic A
    have hcoeff_n : A.charpoly.coeff n = 1 := by
      have h1 : A.charpoly.coeff A.charpoly.natDegree = 1 := hmon.leadingCoeff
      rwa [hdeg] at h1
    have hexp : Polynomial.aeval A A.charpoly =
        A ^ n + ∑ k : Fin n, A.charpoly.coeff (k : ℕ) • A ^ (k : ℕ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, hdeg, Finset.sum_range_succ,
          hcoeff_n, map_one, one_mul, add_comm]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Algebra.smul_def]
    rw [hexp] at hch
    refine ⟨fun k => -A.charpoly.coeff (k : ℕ), ?_⟩
    have : A ^ n = -(∑ k : Fin n, A.charpoly.coeff (k : ℕ) • A ^ (k : ℕ)) :=
      eq_neg_of_add_eq_zero_left hch
    rw [this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => by rw [neg_smul]
  intro t; induction t with
  | zero =>
    by_cases hn : n = 0
    · subst hn; exact ⟨Fin.elim0, Subsingleton.elim _ _⟩
    · refine ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1, ?_⟩
      rw [Finset.sum_eq_single ⟨0, Nat.pos_of_ne_zero hn⟩]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ _) h
  | succ t ih =>
    rcases ih with ⟨c, hc⟩
    rcases hAn with ⟨cn, hcn⟩
    rw [pow_succ', hc, Finset.mul_sum]
    have hstep : ∀ k : Fin n, A * (c k • A ^ (k : ℕ)) = c k • A ^ ((k : ℕ) + 1) := fun k => by
      rw [Matrix.mul_smul, ← pow_succ']
    simp_rw [hstep]
    by_cases hn : n = 0
    · subst hn; exact ⟨Fin.elim0, Subsingleton.elim _ _⟩
    · let last : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos⟩
      refine ⟨fun j =>
        (if h : 0 < j.val then c ⟨j.val - 1, by omega⟩ else 0) + c last * cn j, ?_⟩
      have hsplit : ∑ k : Fin n, c k • A ^ ((k : ℕ) + 1) =
          (∑ k ∈ Finset.univ.erase last, c k • A ^ ((k : ℕ) + 1)) + c last • A ^ n := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), add_comm]
        have hn0 : 1 ≤ n := Nat.pos_of_ne_zero hn
        have hexp_n : (last : ℕ) + 1 = n := Nat.sub_add_cancel hn0
        rw [hexp_n]
      rw [hsplit, hcn, Finset.smul_sum]
      have h1 : ∑ j : Fin n, ((if h : 0 < j.val then c ⟨j.val - 1, by omega⟩ else 0) + c last * cn j) • A ^ (j : ℕ) =
          (∑ j : Fin n, (if h : 0 < j.val then c ⟨j.val - 1, by omega⟩ else 0) • A ^ (j : ℕ)) +
          (∑ j : Fin n, c last • cn j • A ^ (j : ℕ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [add_smul, mul_smul]
      rw [h1]; congr 1
      -- Match the shifted sum over univ.erase last with positive j
      let zeroFin : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroFin)]
      simp only [zeroFin, lt_self_iff_false, dite_false, zero_smul, zero_add]
      refine Finset.sum_bij (fun k hk => ⟨k.val + 1, by
          have : k.val ≠ n - 1 := fun heq => (Finset.ne_of_mem_erase hk) (Fin.ext heq)
          omega⟩)
        (fun k hk => Finset.mem_erase.mpr ⟨by intro h; exact Nat.succ_ne_zero k.val (congrArg Fin.val h), Finset.mem_univ _⟩)
        (fun k₁ _ k₂ _ heq => Fin.ext (Nat.succ.inj (congrArg Fin.val heq)))
        (fun j hj => by
          have hj0 : 0 < j.val := Nat.pos_of_ne_zero fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
          refine ⟨⟨j.val - 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, Fin.ext (by simp; omega)⟩
          intro heq; have := congrArg Fin.val heq; simp [last] at this; omega)
        (fun k hk => by
          have hpos : 0 < k.val + 1 := Nat.succ_pos _
          simp only [dif_pos hpos, Nat.add_sub_cancel])

private lemma cayley_hamilton_supp_subset {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (z : Fin n → ℝ) (t : ℕ) :
    vecSupp (C.mulVec ((A ^ t).mulVec z)) ⊆
      Finset.univ.biUnion fun k : Fin n => vecSupp (C.mulVec ((A ^ (k : ℕ)).mulVec z)) := by
  rcases matrix_pow_mem_span_lt A t with ⟨c, hc⟩
  intro i hi
  rw [mem_vecSupp] at hi
  rw [Finset.mem_biUnion]
  by_contra hno
  push Not at hno
  apply hi
  have hmv : C.mulVec ((A ^ t).mulVec z) i =
      ∑ k : Fin n, c k * C.mulVec ((A ^ (k : ℕ)).mulVec z) i := by
    rw [hc]
    have hsum : ∀ (S : Finset (Fin n)),
        C.mulVec ((∑ k ∈ S, c k • A ^ (k : ℕ)).mulVec z) i =
          ∑ k ∈ S, c k * C.mulVec ((A ^ (k : ℕ)).mulVec z) i := by
      intro S; induction S using Finset.induction with
      | empty => simp [Matrix.zero_mulVec, Matrix.mulVec_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, Matrix.mulVec_add,
            Pi.add_apply, Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ih]
    exact hsum Finset.univ
  rw [hmv]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk0 : C.mulVec ((A ^ (k : ℕ)).mulVec z) i = 0 := by
    by_contra hnz; exact hno k (Finset.mem_univ k) (mem_vecSupp.mpr hnz)
  rw [hk0, mul_zero]


-- Helper: Matrix charpoly evaluated at r equals det (r • 1 - A)
private lemma matrix_charpoly_eval_eq_det {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (r : R) :
    A.charpoly.eval r = (r • (1 : Matrix (Fin n) (Fin n) R) - A).det := by
  rw [Matrix.charpoly, Matrix.charmatrix]
  change (Polynomial.evalRingHom r) (Matrix.scalar (Fin n) Polynomial.X - A.map Polynomial.C).det = _
  rw [RingHom.map_det]
  congr 1; ext i j
  by_cases hij : i = j <;> simp [Matrix.scalar_apply, Matrix.one_apply, hij]


-- Helper: 1-step linear recurrence decay: if v (t+1) - μ • v t = w t with ‖μ‖ < 1 and w → 0, then v → 0
private lemma recurrence_tendsto_zero {n : ℕ} {μ : ℂ} (hμ : ‖μ‖ < 1)
    (v w : ℕ → Fin n → ℂ) (hrec : ∀ t : ℕ, v (t + 1) - μ • v t = w t)
    (hw : Filter.Tendsto w Filter.atTop (nhds 0)) :
    Filter.Tendsto v Filter.atTop (nhds 0) := by
  have h1m : 0 < 1 - ‖μ‖ := by linarith
  -- First express v t = μ^t • v 0 + ∑ k < t, μ^(t-1-k) • w k
  have hform : ∀ t : ℕ, v t = μ ^ t • v 0 + ∑ k ∈ Finset.range t, μ ^ (t - 1 - k) • w k := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      have h1 : v (t + 1) = μ • v t + w t := by rw [← hrec t, add_sub_cancel]
      rw [h1, ih, smul_add, smul_smul, ← pow_succ', Finset.smul_sum, Finset.sum_range_succ, add_assoc]
      congr 1
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkt : k < t := Finset.mem_range.mp hk
      rw [smul_smul, ← pow_succ']
      congr 2; omega
  -- Prove norm bound via Metric.tendsto_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose N₁ so that for k ≥ N₁, ‖w k‖ < ε * (1 - ‖μ‖) / 2
  rcases Metric.tendsto_atTop.mp hw (ε * (1 - ‖μ‖) / 2) (by positivity) with ⟨N₁, hN₁⟩
  -- Define constant C_head := ‖v 0‖ + ∑ k ∈ range N₁, ‖w k‖
  let C_head : ℝ := ‖v 0‖ + ∑ k ∈ Finset.range N₁, ‖w k‖
  have hC0 : 0 ≤ C_head := add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  -- Choose N₂ so that for m ≥ N₂, (C_head + 1) * ‖μ‖ ^ m < ε / 2
  have hpow0 : Filter.Tendsto (fun m : ℕ => (C_head + 1) * ‖μ‖ ^ m) Filter.atTop (nhds 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg μ) hμ
    simpa using hp.const_mul (C_head + 1)
  rcases Metric.tendsto_atTop.mp hpow0 (ε / 2) (by positivity) with ⟨N₂, hN₂⟩
  refine ⟨N₁ + N₂, fun t ht => ?_⟩
  rw [dist_zero_right, hform t]
  have htri : ‖μ ^ t • v 0 + ∑ k ∈ Finset.range t, μ ^ (t - 1 - k) • w k‖ ≤
      ‖μ‖ ^ t * ‖v 0‖ + ∑ k ∈ Finset.range t, ‖μ‖ ^ (t - 1 - k) * ‖w k‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_pow]
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_smul, norm_pow]
  -- Split range t into range N₁ and (range t \ range N₁)
  have hsub : Finset.range N₁ ⊆ Finset.range t := Finset.range_mono (by omega)
  have hsplit : ∑ k ∈ Finset.range t, ‖μ‖ ^ (t - 1 - k) * ‖w k‖ =
      (∑ k ∈ Finset.range N₁, ‖μ‖ ^ (t - 1 - k) * ‖w k‖) +
      (∑ k ∈ Finset.range t \ Finset.range N₁, ‖μ‖ ^ (t - 1 - k) * ‖w k‖) :=
    (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
  -- Head bound: for k < N₁, t - 1 - k ≥ t - N₁ ≥ N₂ (wait: if N₁ = 0, range N₁ is empty!)
  have hhead : ‖μ‖ ^ t * ‖v 0‖ + ∑ k ∈ Finset.range N₁, ‖μ‖ ^ (t - 1 - k) * ‖w k‖ ≤
      C_head * ‖μ‖ ^ (t - N₁) := by
    have h0 : ‖μ‖ ^ t * ‖v 0‖ ≤ ‖v 0‖ * ‖μ‖ ^ (t - N₁) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg μ) (le_of_lt hμ) (by omega)) (norm_nonneg _)
    have h1 : ∑ k ∈ Finset.range N₁, ‖μ‖ ^ (t - 1 - k) * ‖w k‖ ≤
        (∑ k ∈ Finset.range N₁, ‖w k‖) * ‖μ‖ ^ (t - N₁) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      have hklt : k < N₁ := Finset.mem_range.mp hk
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg μ) (le_of_lt hμ) (by omega)) (norm_nonneg _)
    dsimp only [C_head]; linarith
  -- Tail bound: for k ≥ N₁, ‖w k‖ < ε*(1-‖μ‖)/2, and ∑ ‖μ‖^j ≤ 1 / (1 - ‖μ‖)
  have htail : ∑ k ∈ Finset.range t \ Finset.range N₁, ‖μ‖ ^ (t - 1 - k) * ‖w k‖ ≤ ε / 2 := by
    have h1 : ∑ k ∈ Finset.range t \ Finset.range N₁, ‖μ‖ ^ (t - 1 - k) * ‖w k‖ ≤
        ∑ k ∈ Finset.range t \ Finset.range N₁, ‖μ‖ ^ (t - 1 - k) * (ε * (1 - ‖μ‖) / 2) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkge : N₁ ≤ k := Nat.le_of_not_lt (fun h => (Finset.mem_sdiff.mp hk).2 (Finset.mem_range.mpr h))
      have hwk : ‖w k‖ < ε * (1 - ‖μ‖) / 2 := by simpa [dist_zero_right] using hN₁ k hkge
      exact mul_le_mul_of_nonneg_left (le_of_lt hwk) (pow_nonneg (norm_nonneg μ) _)
    rw [← Finset.sum_mul] at h1
    have hgeom : ∑ k ∈ Finset.range t \ Finset.range N₁, ‖μ‖ ^ (t - 1 - k) ≤ 1 / (1 - ‖μ‖) := by
      have hle_all : ∑ k ∈ Finset.range t \ Finset.range N₁, ‖μ‖ ^ (t - 1 - k) ≤
          ∑ k ∈ Finset.range t, ‖μ‖ ^ (t - 1 - k) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => pow_nonneg (norm_nonneg μ) _
      have hrev : ∑ k ∈ Finset.range t, ‖μ‖ ^ (t - 1 - k) = ∑ j ∈ Finset.range t, ‖μ‖ ^ j := by
        refine Finset.sum_bij (fun k _ => t - 1 - k)
          (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
          (fun k₁ hk₁ k₂ hk₂ heq => by
            have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
          (fun j hj => ⟨t - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
            by have := Finset.mem_range.mp hj; omega⟩)
          (fun _ _ => rfl)
      have hsum_geom : ∑ j ∈ Finset.range t, ‖μ‖ ^ j ≤ 1 / (1 - ‖μ‖) := by
        rw [geom_sum_eq (ne_of_lt hμ)]
        have hrew : (‖μ‖ ^ t - 1) / (‖μ‖ - 1) = (1 - ‖μ‖ ^ t) / (1 - ‖μ‖) := by
          have hne : 1 - ‖μ‖ ≠ 0 := ne_of_gt h1m
          have hne' : ‖μ‖ - 1 ≠ 0 := by linarith
          field_simp; ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (norm_nonneg μ) t]) (le_of_lt h1m)
      linarith
    have h2 := mul_le_mul_of_nonneg_right hgeom (by positivity : 0 ≤ ε * (1 - ‖μ‖) / 2)
    have hcancel : 1 / (1 - ‖μ‖) * (ε * (1 - ‖μ‖) / 2) = ε / 2 := by
      have hne := ne_of_gt h1m; field_simp
    linarith
  have hhead_lt : C_head * ‖μ‖ ^ (t - N₁) < ε / 2 := by
    have h2 := hN₂ (t - N₁) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    have hle : C_head * ‖μ‖ ^ (t - N₁) ≤ (C_head + 1) * ‖μ‖ ^ (t - N₁) := by
      have := pow_nonneg (norm_nonneg μ) (t - N₁); nlinarith
    linarith
  linarith

-- Helper: If every complex eigenvalue μ of M ∈ ℂ^{n×n} satisfies ‖μ‖ < 1, then M^t *ᵥ u → 0
private lemma matrix_pow_mulVec_tendsto_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hspec : ∀ μ : ℂ, M.charpoly.IsRoot μ → ‖μ‖ < 1) (u : Fin n → ℂ) :
    Filter.Tendsto (fun t : ℕ => (M ^ t).mulVec u) Filter.atTop (nhds 0) := by
  have hch : Polynomial.aeval M M.charpoly = 0 := Matrix.aeval_self_charpoly M
  have hsplit : M.charpoly = (M.charpoly.roots.map fun μ => Polynomial.X - Polynomial.C μ).prod :=
    Polynomial.Splits.eq_prod_roots_of_monic (IsAlgClosed.splits M.charpoly) (Matrix.charpoly_monic M)
  -- Convert Multiset to List to induct cleanly
  let L : List ℂ := M.charpoly.roots.toList
  have hL_prod : (L.map fun μ => M - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).prod = 0 := by
    have hm_eq : (M.charpoly.roots.map fun μ => Polynomial.X - Polynomial.C μ).prod =
        (L.map fun μ => Polynomial.X - Polynomial.C μ).prod := by
      change (M.charpoly.roots.map fun μ => Polynomial.X - Polynomial.C μ).prod =
        ((↑L : Multiset ℂ).map fun μ => Polynomial.X - Polynomial.C μ).prod
      rw [Multiset.coe_toList]
    rw [hsplit, hm_eq, map_list_prod] at hch
    rw [List.map_map] at hch
    have heq : (List.map (⇑(Polynomial.aeval M) ∘ fun μ => Polynomial.X - Polynomial.C μ) L) =
        L.map (fun μ => M - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
      refine List.map_congr_left fun μ _ => ?_
      simp [Function.comp, Algebra.smul_def, Matrix.algebraMap_eq_diagonal]
    rw [← heq]; exact hch
  have hL_norm : ∀ μ ∈ L, ‖μ‖ < 1 := fun μ hμ => by
    have hmem : μ ∈ M.charpoly.roots := Multiset.mem_toList.mp hμ
    exact hspec μ (Polynomial.isRoot_of_mem_roots hmem)
  -- Walk backwards along L using recurrence_tendsto_zero!
  have hwalk : ∀ (L' : List ℂ), (∀ μ ∈ L', ‖μ‖ < 1) →
      ∀ (B : Matrix (Fin n) (Fin n) ℂ),
        (∀ t : ℕ, (L'.map fun μ => M - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).prod * (M ^ t) =
          (M ^ t) * (L'.map fun μ => M - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).prod) →
        Filter.Tendsto (fun t : ℕ => ((L'.map fun μ => M - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).prod * (M ^ t)).mulVec u)
          Filter.atTop (nhds 0) →
        Filter.Tendsto (fun t : ℕ => (M ^ t).mulVec u) Filter.atTop (nhds 0) := by
    intro L'; induction L' with
    | nil =>
      intro _ _ _ htend
      simpa using htend
    | cons μ tail ih =>
      intro hnorm _ _ htend
      have hμ : ‖μ‖ < 1 := hnorm μ List.mem_cons_self
      have htail_norm : ∀ ν ∈ tail, ‖ν‖ < 1 := fun ν hν => hnorm ν (List.mem_cons_of_mem _ hν)
      let Ptail : Matrix (Fin n) (Fin n) ℂ := (tail.map fun ν => M - ν • (1 : Matrix (Fin n) (Fin n) ℂ)).prod
      have hcomm_tail : ∀ t : ℕ, Ptail * M ^ t = M ^ t * Ptail := by
        have hM_comm : M * Ptail = Ptail * M := by
          have hgen : ∀ (ts : List ℂ),
              M * (ts.map fun ν => M - ν • (1 : Matrix (Fin n) (Fin n) ℂ)).prod =
              (ts.map fun ν => M - ν • (1 : Matrix (Fin n) (Fin n) ℂ)).prod * M := by
            intro ts; induction ts with
            | nil => simp
            | cons ν rest ihr =>
              simp only [List.map_cons, List.prod_cons]
              have hf : M * (M - ν • 1) = (M - ν • 1) * M := by
                rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
              rw [← Matrix.mul_assoc, hf, Matrix.mul_assoc, ihr, ← Matrix.mul_assoc]
          exact hgen tail
        intro t; induction t with
        | zero => simp
        | succ t iht => rw [pow_succ, ← Matrix.mul_assoc, iht, Matrix.mul_assoc, ← hM_comm, ← Matrix.mul_assoc]
      have hstep_tend : Filter.Tendsto (fun t : ℕ => (Ptail * M ^ t).mulVec u) Filter.atTop (nhds 0) := by
        refine recurrence_tendsto_zero hμ (fun t => (Ptail * M ^ t).mulVec u)
          (fun t => (((μ :: tail).map fun ν => M - ν • (1 : Matrix (Fin n) (Fin n) ℂ)).prod * M ^ t).mulVec u)
          (fun t => ?_) htend
        simp only [List.map_cons, List.prod_cons]
        have heq : (M - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) * Ptail * M ^ t =
            Ptail * M ^ (t + 1) - μ • (Ptail * M ^ t) := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.smul_mul]
          have h1 : M * Ptail * M ^ t = Ptail * M ^ (t + 1) := by
            calc M * Ptail * M ^ t = M * (M ^ t * Ptail) := by rw [Matrix.mul_assoc, hcomm_tail t]
              _ = M ^ (t + 1) * Ptail := by rw [← Matrix.mul_assoc, ← pow_succ']
              _ = Ptail * M ^ (t + 1) := (hcomm_tail (t + 1)).symm
          rw [h1]
        rw [heq, Matrix.sub_mulVec, Matrix.smul_mulVec]
      exact ih htail_norm 1 hcomm_tail hstep_tend
  refine hwalk L hL_norm 1 (fun t => by rw [hL_prod, Matrix.zero_mul, Matrix.mul_zero]) ?_
  simp [hL_prod, Matrix.zero_mul, Matrix.zero_mulVec]



-- Proof of claim_1 (Theorem 1: separation of estimation and control)
theorem prove_claim_1 : claim_1 := by
  intro n m p q hn A B C Klaw κ α hκ hα0 hα1 hspec hstabFin
  have hstab : ∀ (x₀ : Fin n → ℝ) (e : ℕ → Fin p → ℝ),
      (∃ K : Finset (Fin p), K.card ≤ q ∧ ∀ t : ℕ, vecSupp (e t) ⊆ K) →
      ∀ t : ℕ, ‖runCtrlState A B C Klaw x₀ e t‖ ≤ κ * α ^ t * ‖x₀‖ := by
    intro x₀ e ⟨K, hK, hsupp⟩ t
    have hfin := hstabFin (t + 1) (Nat.succ_pos t) x₀ (fun s : Fin (t + 1) => e s.val)
      ⟨K, hK, fun s => hsupp s.val⟩ ⟨t, Nat.lt_succ_of_lt (Nat.lt_succ_self t)⟩
    rwa [runCtrlStateFin_eq_runCtrlState A B C Klaw x₀ e t (Nat.le_succ t)] at hfin
  by_contra hnot
  rw [areCorrectable_iff_support (T := n) (q := q) A C] at hnot
  push Not at hnot
  rcases hnot with ⟨xbar, hxbar, hScard⟩
  let S : Finset (Fin p) := Finset.univ.biUnion fun k : Fin n => vecSupp (C.mulVec ((A ^ (k : ℕ)).mulVec xbar))
  rcases split_finset_two_le hScard with ⟨La, Lb, hdisj, hunion, hLa, hLb⟩
  classical
  let ea : ℕ → Fin p → ℝ := fun t i => if i ∈ La then -(C.mulVec ((A ^ t).mulVec xbar) i) else 0
  let eb : ℕ → Fin p → ℝ := fun t i => if i ∈ Lb then C.mulVec ((A ^ t).mulVec xbar) i else 0
  have hea_supp : ∀ t : ℕ, vecSupp (ea t) ⊆ La := fun t i hi => by
    rw [mem_vecSupp] at hi; dsimp only [ea] at hi; by_contra h; simp [h] at hi
  have heb_supp : ∀ t : ℕ, vecSupp (eb t) ⊆ Lb := fun t i hi => by
    rw [mem_vecSupp] at hi; dsimp only [eb] at hi; by_contra h; simp [h] at hi
  have hout_match : ∀ t : ℕ, C.mulVec ((A ^ t).mulVec xbar) + ea t = eb t := fun t => by
    ext i
    simp only [Pi.add_apply, ea, eb]
    by_cases hval : C.mulVec ((A ^ t).mulVec xbar) i = 0
    · simp [hval]
    · have hmem : i ∈ La ∪ Lb := by
        rw [hunion]; exact cayley_hamilton_supp_subset A C xbar t (mem_vecSupp.mpr hval)
      rcases Finset.mem_union.mp hmem with hA | hB
      · have hB' : i ∉ Lb := Finset.disjoint_left.mp hdisj hA
        simp [hA, hB']
      · have hA' : i ∉ La := Finset.disjoint_right.mp hdisj hB
        simp [hA', hB]
  -- Execution 2 (x₀ = 0, e = eb) stays identically 0, hence B * Klaw t (eb|_{≤t}) = 0 for all t
  have hzero_exec : ∀ t : ℕ, runCtrlState A B C Klaw 0 eb t = 0 := fun t => by
    have hbd := hstab 0 eb ⟨Lb, hLb, heb_supp⟩ t
    rw [norm_zero, mul_zero] at hbd
    exact norm_le_zero_iff.mp hbd
  have hBu_zero : ∀ t : ℕ, B.mulVec (Klaw t fun s : Fin (t + 1) => eb s.val) = 0 := fun t => by
    have h1 := hzero_exec (t + 1)
    rw [runCtrlState] at h1
    simp only [hzero_exec, Matrix.mulVec_zero, zero_add] at h1
    exact h1
  -- Execution 1 (x₀ = xbar, e = ea) satisfies x(t) = A^t xbar for all t
  have hexec1 : ∀ t : ℕ, runCtrlState A B C Klaw xbar ea t = (A ^ t).mulVec xbar := by
    intro t; induction t using Nat.strong_induction_on with
    | ind t ih =>
      cases t with
      | zero => simp [runCtrlState]
      | succ t =>
        simp only [runCtrlState]
        have hyhist : (fun s : Fin (t + 1) => C.mulVec (runCtrlState A B C Klaw xbar ea s.val) + ea s.val) =
            fun s : Fin (t + 1) => eb s.val := by
          ext s i
          rw [ih s.val s.isLt]
          exact congrFun (hout_match s.val) i
        rw [hyhist, hBu_zero t, add_zero, ih t (Nat.lt_succ_self t), Matrix.mulVec_mulVec, ← pow_succ']
  -- Therefore ‖A^t xbar‖ ≤ κ * α^t * ‖xbar‖ for all t
  have hdecay : ∀ t : ℕ, ‖(A ^ t).mulVec xbar‖ ≤ κ * α ^ t * ‖xbar‖ := fun t => by
    rw [← hexec1 t]; exact hstab xbar ea ⟨La, hLa, hea_supp⟩ t
  -- Lift to ℂ
  let Ac : Matrix (Fin n) (Fin n) ℂ := A.map (algebraMap ℝ ℂ)
  let xc : Fin n → ℂ := fun i => (xbar i : ℂ)
  have hxc_ne : xc ≠ 0 := fun h0 => hxbar (funext fun i => Complex.ofReal_eq_zero.mp (congrFun h0 i))
  have hAc_pow : ∀ t : ℕ, (Ac ^ t).mulVec xc = fun i => ((A ^ t).mulVec xbar i : ℂ) := fun t => by
    have hmap : Ac ^ t = (A ^ t).map (algebraMap ℝ ℂ) := (Matrix.map_pow A (algebraMap ℝ ℂ) t).symm
    rw [hmap]; ext i; simp [Matrix.mulVec, dotProduct, xc]
  have hAc_decay : ∀ t : ℕ, ‖(Ac ^ t).mulVec xc‖ ≤ κ * α ^ t * ‖xbar‖ := fun t => by
    rw [hAc_pow t]
    have hnorm_eq : ‖(fun i : Fin n => ((A ^ t).mulVec xbar i : ℂ))‖ = ‖(A ^ t).mulVec xbar‖ := by
      simp [Pi.norm_def, Complex.norm_real]
    rw [hnorm_eq]; exact hdecay t
  -- Ac is invertible (otherwise 0 is an eigenvalue, contradicting α < ‖0‖ = 0)
  have hAc_det : Ac.det ≠ 0 := by
    intro hdet0
    have hroot0 : Ac.charpoly.IsRoot 0 := by
      rw [Polynomial.IsRoot, matrix_charpoly_eval_eq_det]
      simp [Matrix.det_neg, hdet0]
    have hlt := hspec 0 hroot0
    rw [norm_zero] at hlt; linarith
  by_cases hαz : α = 0
  · subst hαz
    have h1 := hAc_decay 1
    simp only [pow_one, zero_mul, mul_zero] at h1
    have hv0 : Ac.mulVec xc = 0 := norm_le_zero_iff.mp h1
    exact hAc_det ((Matrix.exists_mulVec_eq_zero_iff).mp ⟨xc, hxc_ne, hv0⟩)
  · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
    let M : Matrix (Fin n) (Fin n) ℂ := (α : ℂ) • Ac⁻¹
    have hMAc : M * Ac = (α : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      dsimp only [M]; rw [Matrix.smul_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hAc_det)]
    have hAcM : Ac * M = (α : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      dsimp only [M]; rw [Matrix.mul_smul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hAc_det)]
    -- Every eigenvalue μ of M has ‖μ‖ < 1
    have hM_spec : ∀ μ : ℂ, M.charpoly.IsRoot μ → ‖μ‖ < 1 := by
      intro μ hroot
      rw [Polynomial.IsRoot, matrix_charpoly_eval_eq_det] at hroot
      rcases (Matrix.exists_mulVec_eq_zero_iff).mpr hroot with ⟨v, hv, hker⟩
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hker
      have hMv : M.mulVec v = μ • v := hker.symm
      have hAcv : Ac.mulVec (μ • v) = (α : ℂ) • v := by
        rw [← hMv, Matrix.mulVec_mulVec, hAcM, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hμ_ne : μ ≠ 0 := by
        intro h0; subst h0; rw [zero_smul, Matrix.mulVec_zero] at hAcv
        rcases smul_eq_zero.mp hAcv.symm with hαc | hv0
        · exact hαz (Complex.ofReal_eq_zero.mp hαc)
        · exact hv hv0
      have hAcv' : Ac.mulVec v = ((α : ℂ) / μ) • v := by
        rw [Matrix.mulVec_smul] at hAcv
        have h := congrArg (fun w => μ⁻¹ • w) hAcv
        simp only [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul] at h
        rw [div_eq_inv_mul]; exact h
      have hrootA : Ac.charpoly.IsRoot ((α : ℂ) / μ) := by
        rw [Polynomial.IsRoot, matrix_charpoly_eval_eq_det]
        refine (Matrix.exists_mulVec_eq_zero_iff).mp ⟨v, hv, ?_⟩
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAcv', sub_self]
      have hgt := hspec ((α : ℂ) / μ) hrootA
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hα0] at hgt
      have hμpos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ_ne
      rw [lt_div_iff₀ hμpos] at hgt
      nlinarith
    -- Every entry (M^t) i j → 0 as t → ∞
    have hM_entry : ∀ i j : Fin n, Filter.Tendsto (fun t : ℕ => ‖(M ^ t) i j‖) Filter.atTop (nhds 0) := by
      intro i j
      have ht := matrix_pow_mulVec_tendsto_zero M hM_spec (Pi.single j 1)
      have hcoord : Filter.Tendsto (fun t : ℕ => ((M ^ t).mulVec (Pi.single j 1)) i) Filter.atTop (nhds 0) :=
        (continuous_apply i).continuousAt.tendsto.comp ht
      have hnorm := hcoord.norm
      have hcol : ∀ t : ℕ, ((M ^ t).mulVec (Pi.single j 1)) i = (M ^ t) i j := fun t => by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      simp only [norm_zero, hcol] at hnorm
      exact hnorm
    -- Identity: xc = (M^t) *ᵥ ((α⁻¹)^t • (Ac^t *ᵥ xc))
    have hxc_id : ∀ t : ℕ, xc = (M ^ t).mulVec (((α⁻¹ : ℝ) : ℂ) ^ t • (Ac ^ t).mulVec xc) := by
      intro t
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      have hpow : M ^ t * Ac ^ t = (α : ℂ) ^ t • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        have hcomm : Commute M Ac := by rw [Commute, SemiconjBy, hMAc, hAcM]
        rw [← hcomm.mul_pow, hMAc, smul_pow, one_pow]
      rw [hpow, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, ← mul_pow]
      have h1 : ((α⁻¹ : ℝ) : ℂ) * (α : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hαz, Complex.ofReal_one]
      rw [h1, one_pow, one_smul]
    -- Bounding ‖xc‖ → 0 gives contradiction with hxc_ne!
    have hxc_norm_pos : 0 < ‖xc‖ := norm_pos_iff.mpr hxc_ne
    have hsum_tend : Filter.Tendsto
        (fun t : ℕ => (∑ i : Fin n, ∑ j : Fin n, ‖(M ^ t) i j‖) * (κ * ‖xbar‖))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun t : ℕ => ∑ i : Fin n, ∑ j : Fin n, ‖(M ^ t) i j‖) Filter.atTop (nhds 0) := by
        have hz : (0 : ℝ) = ∑ _i : Fin n, ∑ _j : Fin n, (0 : ℝ) := by simp
        rw [hz]
        exact tendsto_sum_finset Finset.univ _ (fun _ => ∑ _j : Fin n, (0 : ℝ)) fun i _ =>
          tendsto_sum_finset Finset.univ _ (fun _ => 0) fun j _ => hM_entry i j
      simpa using h0.mul_const (κ * ‖xbar‖)
    rcases Metric.tendsto_atTop.mp hsum_tend (‖xc‖ / 2) (by positivity) with ⟨N, hN⟩
    have hnn_N : 0 ≤ (∑ i : Fin n, ∑ j : Fin n, ‖(M ^ N) i j‖) * (κ * ‖xbar‖) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (mul_nonneg (le_of_lt hκ) (norm_nonneg _))
    have hle_N : ‖xc‖ ≤ (∑ i : Fin n, ∑ j : Fin n, ‖(M ^ N) i j‖) * (κ * ‖xbar‖) := by
      rw [pi_norm_le_iff_of_nonneg hnn_N]
      intro i
      conv_lhs => rw [hxc_id N]
      simp only [Matrix.mulVec, dotProduct]
      have hvec_bd : ∀ j : Fin n, ‖(((α⁻¹ : ℝ) : ℂ) ^ N • (Ac ^ N).mulVec xc) j‖ ≤ κ * ‖xbar‖ := fun j => by
        rw [Pi.smul_apply, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hα0)]
        have h1 : ‖(Ac ^ N).mulVec xc j‖ ≤ ‖(Ac ^ N).mulVec xc‖ := norm_le_pi_norm _ j
        have h2 := hAc_decay N
        have h3 : (α⁻¹) ^ N * ‖(Ac ^ N).mulVec xc j‖ ≤ (α⁻¹) ^ N * (κ * α ^ N * ‖xbar‖) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (pow_nonneg (inv_nonneg.mpr hα0) N)
        have hcancel : (α⁻¹) ^ N * (κ * α ^ N * ‖xbar‖) = κ * ‖xbar‖ := by
          rw [inv_pow]; have : α ^ N ≠ 0 := pow_ne_zero N hαz; field_simp
        linarith
      calc ‖∑ j : Fin n, (M ^ N) i j * (((α⁻¹ : ℝ) : ℂ) ^ N • (Ac ^ N).mulVec xc) j‖
          ≤ ∑ j : Fin n, ‖(M ^ N) i j‖ * ‖(((α⁻¹ : ℝ) : ℂ) ^ N • (Ac ^ N).mulVec xc) j‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_mul])
        _ ≤ ∑ j : Fin n, ‖(M ^ N) i j‖ * (κ * ‖xbar‖) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hvec_bd j) (norm_nonneg _)
        _ = (∑ j : Fin n, ‖(M ^ N) i j‖) * (κ * ‖xbar‖) := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ i' : Fin n, ∑ j : Fin n, ‖(M ^ N) i' j‖) * (κ * ‖xbar‖) :=
            mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
              (mul_nonneg (le_of_lt hκ) (norm_nonneg _))
    have hlt_N := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_N] at hlt_N
    linarith

end Audit.A7471
