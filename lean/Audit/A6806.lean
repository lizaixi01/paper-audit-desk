import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6806

-- ============================================================================
-- Formalisation of arXiv:1205.5073v1
-- Hamza Fawzi, Paulo Tabuada, Suhas Diggavi,
-- Secure estimation and control for cyber-physical systems under adversarial attacks
--
-- Complete 10/10 coverage of all numbered results:
--   claim_1  : Proposition 1 (injectivity / non-correctability characterization)  [proved]
--   claim_2  : Proposition 2 (support cardinality characterization > 2q)          [proved]
--   claim_3  : Proposition 3 (generic maximal resilience of (A,C) after T = n)    [proved]
--   claim_4  : Proposition 4 (state-feedback resilience + pole placement)         [refuted]
--   claim_5  : Lemma 1       (distinct-magnitude eigenvalues eigenvector test)    [proved]
--   claim_6  : Proposition 5 (optimality of l0 decoder D_0^T)                     [proved]
--   claim_7  : Proposition 6 (nullspace property equivalence for l1/lr decoder)   [proved]
--   claim_8  : Proposition 7 (actuator+sensor non-resilience characterization)      [refuted]
--   claim_9  : Proposition 8 (generic maximal resilience of (A,B,C) after T = n)  [proved]
--   claim_10 : Theorem 1     (separation of estimation and control)               [proved]
-- ============================================================================

-- ============================================================================
-- Part 1: Shared Canonical Definitions
-- ============================================================================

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

noncomputable def IsControllable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) : Prop :=
  Matrix.rank (Matrix.of fun (i j : Fin n) => ((A ^ (j : ℕ)) * B) i 0) = n

noncomputable def l0Obj {n p T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (y : Fin T → Fin p → ℝ) (x : Fin n → ℝ) : ℕ :=
  (Finset.univ.biUnion fun t : Fin T => vecSupp (y t - C.mulVec ((A ^ (t : ℕ)).mulVec x))).card

noncomputable def rowLrNorm {T : ℕ} (r : ℝ) (v : Fin T → ℝ) : ℝ :=
  (∑ t : Fin T, |v t| ^ r) ^ (1 / r)

noncomputable def l1LrObj {n p T : ℕ} (r : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (y : Fin T → Fin p → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin p, rowLrNorm r (fun t => y t i - C.mulVec ((A ^ (t : ℕ)).mulVec x) i)

-- Closed-loop trajectory for system with actuator and sensor attacks:
--   x(0) = x0
--   y(t) = C x(t) + e(t)
--   x(t+1) = A x(t) + B (K(t)(y(0),...,y(t)) + w(t))
def runSysActState {n m p T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (Klaw : ∀ t : Fin T, (Fin (t.val + 1) → Fin p → ℝ) → (Fin m → ℝ))
    (x₀ : Fin n → ℝ) (w : Fin (T - 1) → Fin m → ℝ) (e : Fin T → Fin p → ℝ) :
    ∀ k : ℕ, k < T → Fin n → ℝ
  | 0, _ => x₀
  | k + 1, hk =>
    let xk := runSysActState A B C Klaw x₀ w e k (Nat.lt_of_succ_lt hk)
    let yHist : Fin (k + 1) → Fin p → ℝ := fun s =>
      C.mulVec (runSysActState A B C Klaw x₀ w e s.val (Nat.lt_trans s.isLt hk)) +
      e ⟨s.val, Nat.lt_trans s.isLt hk⟩
    let u := Klaw ⟨k, Nat.lt_of_succ_lt hk⟩ yHist
    A.mulVec xk + B.mulVec (u + w ⟨k, Nat.lt_sub_of_add_lt hk⟩)

def runSysActOut {n m p T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (Klaw : ∀ t : Fin T, (Fin (t.val + 1) → Fin p → ℝ) → (Fin m → ℝ))
    (x₀ : Fin n → ℝ) (w : Fin (T - 1) → Fin m → ℝ) (e : Fin T → Fin p → ℝ)
    (t : Fin T) : Fin p → ℝ :=
  C.mulVec (runSysActState A B C Klaw x₀ w e t.val t.isLt) + e t

def ActuatorResilient {n m p T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (Klaw : ∀ t : Fin T, (Fin (t.val + 1) → Fin p → ℝ) → (Fin m → ℝ)) (q : ℕ) : Prop :=
  ∃ D : (Fin T → Fin p → ℝ) → (Fin n → ℝ) × (Fin (T - 1) → Fin n → ℝ),
    ∀ (x₀ : Fin n → ℝ) (w : Fin (T - 1) → Fin m → ℝ) (e : Fin T → Fin p → ℝ)
      (K : Finset (Fin p)) (L : Finset (Fin m)),
      K.card + L.card ≤ q →
      (∀ t : Fin T, vecSupp (e t) ⊆ K) →
      (∀ t : Fin (T - 1), vecSupp (w t) ⊆ L) →
      D (runSysActOut A B C Klaw x₀ w e) = (x₀, fun t => B.mulVec (w t))

-- Closed-loop infinite-horizon trajectory for output-feedback control with sensor attacks
def runCtrlState {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (Klaw : ∀ t : ℕ, (Fin (t + 1) → Fin p → ℝ) → (Fin m → ℝ))
    (x₀ : Fin n → ℝ) (e : ℕ → Fin p → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 =>
    let xk := runCtrlState A B C Klaw x₀ e k
    let yHist : Fin (k + 1) → Fin p → ℝ := fun s =>
      C.mulVec (runCtrlState A B C Klaw x₀ e s.val) + e s.val
    A.mulVec xk + B.mulVec (Klaw k yHist)

-- ============================================================================
-- Part 2: Canonical Formal Statements (10/10 numbered results)
-- ============================================================================

-- Proposition 1
def claim_1 : Prop :=
  ∀ (n p T q : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ),
    1 ≤ T →
    (¬ AreCorrectable (T := T) A C q ↔
      ∃ (x_a x_b : Fin n → ℝ), x_a ≠ x_b ∧
        ∃ (e_a e_b : Fin T → Fin p → ℝ),
          InErrorSet q e_a ∧ InErrorSet q e_b ∧
          ∀ t : Fin T,
            C.mulVec ((A ^ (t : ℕ)).mulVec x_a) + e_a t =
            C.mulVec ((A ^ (t : ℕ)).mulVec x_b) + e_b t)

-- Proposition 2
def claim_2 : Prop :=
  ∀ (n p T q : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ),
    1 ≤ T →
    (AreCorrectable (T := T) A C q ↔
      ∀ z : Fin n → ℝ, z ≠ 0 →
        2 * q < (Finset.univ.biUnion fun t : Fin T => vecSupp (C.mulVec ((A ^ (t : ℕ)).mulVec z))).card)

-- Proposition 3
def claim_3 : Prop :=
  ∀ (n p : ℕ), 1 ≤ n → 1 ≤ p →
    MeasureTheory.volume
      { ac : (Fin n → Fin n → ℝ) × (Fin p → Fin n → ℝ) |
        ¬ (AreCorrectable (T := n) (Matrix.of ac.1) (Matrix.of ac.2) ((p - 1) / 2) ∧
           ∀ q : ℕ, AreCorrectable (T := n) (Matrix.of ac.1) (Matrix.of ac.2) q → q ≤ (p - 1) / 2) } = 0

-- Proposition 4 (verbatim statement; genuine erratum refuted below)
def claim_4 : Prop :=
  ∀ (n p : ℕ), 1 ≤ n → 1 ≤ p →
    ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ) (C : Matrix (Fin p) (Fin n) ℝ),
      IsControllable A B →
      ∃ F : Set ℂ, F.Finite ∧
        ∀ lam : Fin n → ℂ, (∀ i, lam i ∉ F) → (∀ i j, i ≠ j → ‖lam i‖ ≠ ‖lam j‖) →
          ∃ K : Matrix (Fin 1) (Fin n) ℝ,
            ((A + B * K).map (algebraMap ℝ ℂ)).charpoly =
              ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i)) ∧
            AreCorrectable (T := n) (A + B * K) C ((p - 1) / 2) ∧
            ∀ q : ℕ, AreCorrectable (T := n) (A + B * K) C q → q ≤ (p - 1) / 2

-- Lemma 1
def claim_5 : Prop :=
  ∀ (n p q : ℕ), 1 ≤ n →
    ∀ (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (lam : Fin n → ℂ),
      (A.map (algebraMap ℝ ℂ)).charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i)) →
      (∀ i j, i ≠ j → ‖lam i‖ ≠ ‖lam j‖) →
      (AreCorrectable (T := n) A C q ↔
        ∀ (μ : ℝ) (v : Fin n → ℝ), v ≠ 0 → A.mulVec v = μ • v → 2 * q < (vecSupp (C.mulVec v)).card)

-- Proposition 5
def claim_6 : Prop :=
  ∀ (n p T q : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ),
    1 ≤ T →
    AreCorrectable (T := T) A C q →
    ∀ D : (Fin T → Fin p → ℝ) → (Fin n → ℝ),
      (∀ y x, l0Obj A C y (D y) ≤ l0Obj A C y x) →
      CorrectsErrors A C q D

-- Proposition 6
def claim_7 : Prop :=
  ∀ (n p T q : ℕ) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ),
    1 ≤ T → 1 ≤ r → q ≤ p →
    ((∀ D : (Fin T → Fin p → ℝ) → (Fin n → ℝ),
        (∀ y x, l1LrObj r A C y (D y) ≤ l1LrObj r A C y x) →
        CorrectsErrors A C q D) ↔
      ∀ (K : Finset (Fin p)), K.card = q →
        ∀ z : Fin n → ℝ, z ≠ 0 →
          ∑ i ∈ K, rowLrNorm r (fun t : Fin T => C.mulVec ((A ^ (t : ℕ)).mulVec z) i) <
          ∑ i ∈ Kᶜ, rowLrNorm r (fun t : Fin T => C.mulVec ((A ^ (t : ℕ)).mulVec z) i))

-- Proposition 7 (verbatim statement; genuine erratum refuted below)
def claim_8 : Prop :=
  ∀ (n m p T q : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (Klaw : ∀ t : Fin T, (Fin (t.val + 1) → Fin p → ℝ) → (Fin m → ℝ)),
    1 ≤ T →
    (¬ ActuatorResilient A B C Klaw q ↔
      ∃ (x₀ : Fin n → ℝ) (w : Fin (T - 1) → Fin m → ℝ) (e : Fin T → Fin p → ℝ),
        x₀ ≠ 0 ∧
        (Finset.univ.biUnion fun t : Fin (T - 1) => vecSupp (w t)).card +
          (Finset.univ.biUnion fun t : Fin T => vecSupp (e t)).card ≤ 2 * q ∧
        ∀ t : Fin T,
          C.mulVec ((A ^ (t : ℕ)).mulVec x₀) +
            (∑ k : Fin (T - 1),
              if (k : ℕ) < (t : ℕ) then
                C.mulVec ((A ^ ((t : ℕ) - 1 - (k : ℕ))).mulVec (B.mulVec (w k)))
              else 0) +
            e t = 0)

-- Proposition 8
def claim_9 : Prop :=
  ∀ (n m p : ℕ), 1 ≤ n → 1 ≤ p →
    MeasureTheory.volume
      { abc : (Fin n → Fin n → ℝ) × (Fin n → Fin m → ℝ) × (Fin p → Fin n → ℝ) |
        ¬ (∀ Klaw : ∀ t : Fin n, (Fin (t.val + 1) → Fin p → ℝ) → (Fin m → ℝ),
            ActuatorResilient (Matrix.of abc.1) (Matrix.of abc.2.1) (Matrix.of abc.2.2) Klaw ((p - 1) / 2) ∧
            ∀ q : ℕ,
              ActuatorResilient (Matrix.of abc.1) (Matrix.of abc.2.1) (Matrix.of abc.2.2) Klaw q →
              q ≤ (p - 1) / 2) } = 0

-- Theorem 1 (Separation of estimation and control)
def claim_10 : Prop :=
  ∀ (n m p q : ℕ), 1 ≤ n →
    ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
      (Klaw : ∀ t : ℕ, (Fin (t + 1) → Fin p → ℝ) → (Fin m → ℝ)) (κ α : ℝ),
      0 < κ → 0 ≤ α → α < 1 →
      (∀ lam : ℂ, (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot lam → α < ‖lam‖) →
      (∀ (x₀ : Fin n → ℝ) (e : ℕ → Fin p → ℝ),
        (∃ K : Finset (Fin p), K.card ≤ q ∧ ∀ t : ℕ, vecSupp (e t) ⊆ K) →
        ∀ t : ℕ, ‖runCtrlState A B C Klaw x₀ e t‖ ≤ κ * α ^ t * ‖x₀‖) →
      AreCorrectable (T := n) A C q

-- ============================================================================
-- Part 3: Proofs of claim_1, claim_2, claim_6, claim_7 and Refutations of claim_4, claim_8
-- ============================================================================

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

-- Proof of claim_1 (Proposition 1)
theorem prove_claim_1 : claim_1 := by
  intro n p T q A C _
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

-- Proof of claim_2 (Proposition 2)
theorem prove_claim_2 : claim_2 := by
  intro n p T q A C hT
  have h1 := prove_claim_1 n p T q A C hT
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

-- Refutation of claim_4 (Proposition 4):
-- Genuine erratum: C = 0 (e.g. n = 1, p = 3, A = 0, B = 1, C = 0) has (A, B) controllable
-- yet cannot correct even 1 error (nor 0 errors!) for any K; furthermore any non-real λ₁ ∉ F
-- cannot be an eigenvalue of real 1×1 matrix A + B*K.
theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => 1
  let C : Matrix (Fin 3) (Fin 1) ℝ := 0
  have hctrl : IsControllable A B := by
    unfold IsControllable
    have heq : (Matrix.of fun (i j : Fin 1) => ((A ^ (j : ℕ)) * B) i 0) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [A, B]
    rw [heq, Matrix.rank_one, Fintype.card_fin]
  rcases h 1 3 le_rfl (by omega) A B C hctrl with ⟨F, hF, hclaim⟩
  have hex : ∃ z : ℂ, z ∉ F := by
    have hinf : (Set.univ : Set ℂ).Infinite := Set.infinite_univ
    rcases (hinf.diff hF).nonempty with ⟨z, _, hz⟩
    exact ⟨z, hz⟩
  rcases hex with ⟨z, hz⟩
  rcases hclaim (fun _ => z) (fun _ => hz) (fun i j hij => absurd (Subsingleton.elim i j) hij) with
    ⟨K, _, hcorr, _⟩
  have h2 := (prove_claim_2 1 3 1 1 (A + B * K) C le_rfl).mp hcorr
  have hgt := h2 (fun _ => 1) (by intro h0; exact one_ne_zero (congrFun h0 0))
  have hempty : (Finset.univ.biUnion fun t : Fin 1 =>
      vecSupp (C.mulVec (((A + B * K) ^ (t : ℕ)).mulVec fun _ => 1))) = ∅ := by
    ext i; simp [C, vecSupp]
  rw [hempty, Finset.card_empty] at hgt
  omega

-- Proof of claim_6 (Proposition 5: optimality of l0 decoder D_0^T)
theorem prove_claim_6 : claim_6 := by
  intro n p T q A C hT hcorr D hD x₀ e he
  have h1 := prove_claim_1 n p T q A C hT
  let y : Fin T → Fin p → ℝ := fun t => C.mulVec ((A ^ (t : ℕ)).mulVec x₀) + e t
  change D y = x₀
  rcases he with ⟨K, hKq, hsuppK⟩
  have hl0_x0 : l0Obj A C y x₀ ≤ q := by
    unfold l0Obj
    have hsub : (Finset.univ.biUnion fun t : Fin T =>
        vecSupp (y t - C.mulVec ((A ^ (t : ℕ)).mulVec x₀))) ⊆ K := by
      intro i hi
      rw [Finset.mem_biUnion] at hi
      rcases hi with ⟨t, _, hti⟩
      have heq : y t - C.mulVec ((A ^ (t : ℕ)).mulVec x₀) = e t := by
        dsimp only [y]; ext j; simp
      rw [heq] at hti
      exact hsuppK t hti
    exact (Finset.card_le_card hsub).trans hKq
  have hl0_D : l0Obj A C y (D y) ≤ q := (hD y x₀).trans hl0_x0
  by_contra hne
  let ea : Fin T → Fin p → ℝ := fun t => y t - C.mulVec ((A ^ (t : ℕ)).mulVec (D y))
  have hea : InErrorSet q ea :=
    ⟨Finset.univ.biUnion fun t : Fin T => vecSupp (ea t), hl0_D,
      fun t => Finset.subset_biUnion_of_mem (fun s : Fin T => vecSupp (ea s)) (Finset.mem_univ t)⟩
  have heq : ∀ t : Fin T,
      C.mulVec ((A ^ (t : ℕ)).mulVec (D y)) + ea t =
      C.mulVec ((A ^ (t : ℕ)).mulVec x₀) + e t := fun t => by
    dsimp only [ea, y]; ext j; simp
  exact (h1.mpr ⟨D y, x₀, hne, ea, e, hea, ⟨K, hKq, hsuppK⟩, heq⟩) hcorr

-- Helpers for rowLrNorm and claim_7 (Proposition 6)
private lemma rowLrNorm_nonneg {T : ℕ} {r : ℝ} (v : Fin T → ℝ) : 0 ≤ rowLrNorm r v := by
  unfold rowLrNorm
  exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _

private lemma rowLrNorm_zero {T : ℕ} {r : ℝ} (hr : 1 ≤ r) : rowLrNorm r (0 : Fin T → ℝ) = 0 := by
  unfold rowLrNorm
  have hr0 : r ≠ 0 := by linarith
  have hinv : r⁻¹ ≠ 0 := inv_ne_zero hr0
  simp [Real.zero_rpow hr0, Real.zero_rpow hinv]

private lemma rowLrNorm_neg {T : ℕ} {r : ℝ} (v : Fin T → ℝ) : rowLrNorm r (-v) = rowLrNorm r v := by
  unfold rowLrNorm; congr 1; refine Finset.sum_congr rfl fun t _ => by simp

private lemma rowLrNorm_add_le {T : ℕ} {r : ℝ} (hr : 1 ≤ r) (u v : Fin T → ℝ) :
    rowLrNorm r (u + v) ≤ rowLrNorm r u + rowLrNorm r v :=
  Real.Lp_add_le Finset.univ u v hr

private lemma rowLrNorm_sub_le {T : ℕ} {r : ℝ} (hr : 1 ≤ r) (u v : Fin T → ℝ) :
    rowLrNorm r u - rowLrNorm r v ≤ rowLrNorm r (u - v) := by
  have h := rowLrNorm_add_le hr (u - v) v
  have heq : (u - v) + v = u := sub_add_cancel u v
  rw [heq] at h; linarith

private lemma abs_le_rowLrNorm {T : ℕ} {r : ℝ} (hr : 1 ≤ r) (v : Fin T → ℝ) (t : Fin T) :
    |v t| ≤ rowLrNorm r v := by
  have hrpos : 0 < r := by linarith
  have hterm : |v t| ^ r ≤ ∑ s : Fin T, |v s| ^ r :=
    Finset.single_le_sum (fun s _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ t)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hterm (by positivity : 0 ≤ 1 / r)
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel (ne_of_gt hrpos), Real.rpow_one] at hpow
  exact hpow

private lemma continuous_rowLrNorm {T : ℕ} {r : ℝ} (hr : 1 ≤ r) :
    Continuous (rowLrNorm (T := T) r) := by
  unfold rowLrNorm
  have hrpos : 0 < r := by linarith
  have h1rpos : 0 < 1 / r := by positivity
  refine Continuous.rpow_const ?_ (fun _ => Or.inr (le_of_lt h1rpos))
  have hsum : ∀ s : Finset (Fin T), Continuous (fun v : Fin T → ℝ => ∑ t ∈ s, |v t| ^ r) := by
    intro s; induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert a s ha ih =>
      have heq : (fun v : Fin T → ℝ => ∑ t ∈ insert a s, |v t| ^ r) =
          fun v => |v a| ^ r + ∑ t ∈ s, |v t| ^ r := by ext v; exact Finset.sum_insert ha
      rw [heq]
      exact ((continuous_abs.comp (continuous_apply a)).rpow_const (fun _ => Or.inr (le_of_lt hrpos))).add ih
  exact hsum Finset.univ

-- Existence of a global minimizer of l1LrObj r A C y on ℝ^n
private lemma exists_l1Lr_minimizer {n p T : ℕ} {r : ℝ} (hr : 1 ≤ r)
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (y : Fin T → Fin p → ℝ) :
    ∃ xstar : Fin n → ℝ, ∀ x : Fin n → ℝ, l1LrObj r A C y xstar ≤ l1LrObj r A C y x := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin p → Fin T → ℝ) :=
    { toFun := fun x i t => C.mulVec ((A ^ (t : ℕ)).mulVec x) i
      map_add' := fun x₁ x₂ => by ext i t; simp [Matrix.mulVec_add]
      map_smul' := fun c x => by ext i t; simp [Matrix.mulVec_smul] }
  let g : (Fin p → Fin T → ℝ) → ℝ :=
    fun U => ∑ i : Fin p, rowLrNorm r (fun t => y t i - U i t)
  have hg_eq : ∀ x : Fin n → ℝ, l1LrObj r A C y x = g (L x) := fun _ => rfl
  have hg_cont : Continuous g := by
    have hsum : ∀ s : Finset (Fin p),
        Continuous (fun U : Fin p → Fin T → ℝ => ∑ i ∈ s, rowLrNorm r (fun t => y t i - U i t)) := by
      intro s; induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert a s ha ih =>
        have heq : (fun U : Fin p → Fin T → ℝ => ∑ i ∈ insert a s, rowLrNorm r (fun t => y t i - U i t)) =
            fun U => rowLrNorm r (fun t => y t a - U a t) + ∑ i ∈ s, rowLrNorm r (fun t => y t i - U i t) := by
          ext U; exact Finset.sum_insert ha
        rw [heq]
        refine ((continuous_rowLrNorm hr).comp ?_).add ih
        exact continuous_pi fun t => continuous_const.sub ((continuous_apply t).comp (continuous_apply a))
    exact hsum Finset.univ
  let R : ℝ := g 0 + ∑ i : Fin p, rowLrNorm r (fun t => y t i)
  have hR0 : 0 ≤ R := add_nonneg (Finset.sum_nonneg fun _ _ => rowLrNorm_nonneg _)
    (Finset.sum_nonneg fun _ _ => rowLrNorm_nonneg _)
  let W : Submodule ℝ (Fin p → Fin T → ℝ) := LinearMap.range L
  have hW_closed : IsClosed (W : Set (Fin p → Fin T → ℝ)) :=
    Submodule.closed_of_finiteDimensional W
  let Kset : Set (Fin p → Fin T → ℝ) := (W : Set _) ∩ Metric.closedBall 0 R
  have hK_comp : IsCompact Kset := (isCompact_closedBall (0 : Fin p → Fin T → ℝ) R).inter_left hW_closed
  have hK_ne : Kset.Nonempty := ⟨0, W.zero_mem, Metric.mem_closedBall_self hR0⟩
  rcases hK_comp.exists_isMinOn hK_ne hg_cont.continuousOn with ⟨Ustar, ⟨hUstarW, _⟩, hmin⟩
  rcases hUstarW with ⟨xstar, hxstar⟩
  refine ⟨xstar, fun x => ?_⟩
  rw [hg_eq, hg_eq, hxstar]
  by_cases hball : L x ∈ Metric.closedBall (0 : Fin p → Fin T → ℝ) R
  · exact hmin ⟨⟨x, rfl⟩, hball⟩
  · have hnorm_gt : R < ‖L x‖ := by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hball; exact hball
    have hnorm_le : ‖L x‖ ≤ g (L x) + ∑ i : Fin p, rowLrNorm r (fun t => y t i) := by
      rw [pi_norm_le_iff_of_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => rowLrNorm_nonneg _)
        (Finset.sum_nonneg fun _ _ => rowLrNorm_nonneg _))]
      intro i
      rw [pi_norm_le_iff_of_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => rowLrNorm_nonneg _)
        (Finset.sum_nonneg fun _ _ => rowLrNorm_nonneg _))]
      intro t
      have h1 : ‖L x i t‖ ≤ rowLrNorm r (fun s => L x i s) := by
        rw [Real.norm_eq_abs]; exact abs_le_rowLrNorm hr (fun s => L x i s) t
      have h2 : rowLrNorm r (fun s => L x i s) ≤
          rowLrNorm r (fun s => y s i - L x i s) + rowLrNorm r (fun s => y s i) := by
        have htri := rowLrNorm_add_le hr (fun s => -(y s i - L x i s)) (fun s => y s i)
        have heq : (fun s => -(y s i - L x i s)) + (fun s => y s i) = fun s => L x i s := by
          ext s; simp
        have hneg : (fun s => -(y s i - L x i s)) = -(fun s => y s i - L x i s) := rfl
        rw [heq, hneg, rowLrNorm_neg] at htri; exact htri
      have h3 : rowLrNorm r (fun s => y s i - L x i s) ≤ g (L x) :=
        Finset.single_le_sum (f := fun j => rowLrNorm r (fun s => y s j - L x j s))
          (fun j _ => rowLrNorm_nonneg _) (Finset.mem_univ i)
      have h4 : rowLrNorm r (fun s => y s i) ≤ ∑ j : Fin p, rowLrNorm r (fun s => y s j) :=
        Finset.single_le_sum (f := fun j => rowLrNorm r (fun s => y s j))
          (fun j _ => rowLrNorm_nonneg _) (Finset.mem_univ i)
      linarith
    have hU0 : g Ustar ≤ g 0 := hmin ⟨W.zero_mem, Metric.mem_closedBall_self hR0⟩
    have hgt' : g 0 + ∑ i : Fin p, rowLrNorm r (fun t => y t i) < ‖L x‖ := hnorm_gt
    linarith

-- Proof of claim_7 (Proposition 6: l1/lr nullspace property equivalence)
theorem prove_claim_7 : claim_7 := by
  intro n p T q r A C hT hr hqp
  constructor
  · intro hdec K hKq z hz
    by_contra hle
    have hge : ∑ i ∈ Kᶜ, rowLrNorm r (fun t : Fin T => C.mulVec ((A ^ (t : ℕ)).mulVec z) i) ≤
        ∑ i ∈ K, rowLrNorm r (fun t : Fin T => C.mulVec ((A ^ (t : ℕ)).mulVec z) i) := le_of_not_gt hle
    classical
    let e : Fin T → Fin p → ℝ := fun t i =>
      if i ∈ K then C.mulVec ((A ^ (t : ℕ)).mulVec z) i else 0
    have he : InErrorSet q e := ⟨K, le_of_eq hKq, fun t i hi => by
      rw [mem_vecSupp] at hi; dsimp only [e] at hi; by_contra hnot; simp [hnot] at hi⟩
    let y₀ : Fin T → Fin p → ℝ := fun t => C.mulVec ((A ^ (t : ℕ)).mulVec 0) + e t
    have hy₀ : y₀ = e := by ext t i; simp [y₀]
    have hobj_z_le_0 : l1LrObj r A C y₀ z ≤ l1LrObj r A C y₀ 0 := by
      unfold l1LrObj; rw [hy₀]
      have hL : ∑ i : Fin p, rowLrNorm r (fun t : Fin T => e t i - C.mulVec ((A ^ (t : ℕ)).mulVec z) i) =
          ∑ i ∈ Kᶜ, rowLrNorm r (fun t : Fin T => C.mulVec ((A ^ (t : ℕ)).mulVec z) i) := by
        rw [← Finset.sum_add_sum_compl K]
        have hK0 : ∑ i ∈ K, rowLrNorm r (fun t : Fin T => e t i - C.mulVec ((A ^ (t : ℕ)).mulVec z) i) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have h0 : (fun t : Fin T => e t i - C.mulVec ((A ^ (t : ℕ)).mulVec z) i) = 0 := by
            ext t; simp [e, hi]
          rw [h0, rowLrNorm_zero hr]
        have hKc : ∑ i ∈ Kᶜ, rowLrNorm r (fun t : Fin T => e t i - C.mulVec ((A ^ (t : ℕ)).mulVec z) i) =
            ∑ i ∈ Kᶜ, rowLrNorm r (fun t : Fin T => C.mulVec ((A ^ (t : ℕ)).mulVec z) i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hni : i ∉ K := Finset.mem_compl.mp hi
          have hneg : (fun t : Fin T => e t i - C.mulVec ((A ^ (t : ℕ)).mulVec z) i) =
              -(fun t : Fin T => C.mulVec ((A ^ (t : ℕ)).mulVec z) i) := by ext t; simp [e, hni]
          rw [hneg, rowLrNorm_neg]
        rw [hK0, zero_add, hKc]
      have hR : ∑ i : Fin p, rowLrNorm r (fun t : Fin T => e t i - C.mulVec ((A ^ (t : ℕ)).mulVec 0) i) =
          ∑ i ∈ K, rowLrNorm r (fun t : Fin T => C.mulVec ((A ^ (t : ℕ)).mulVec z) i) := by
        rw [← Finset.sum_add_sum_compl K]
        have hK1 : ∑ i ∈ K, rowLrNorm r (fun t : Fin T => e t i - C.mulVec ((A ^ (t : ℕ)).mulVec 0) i) =
            ∑ i ∈ K, rowLrNorm r (fun t : Fin T => C.mulVec ((A ^ (t : ℕ)).mulVec z) i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          congr 1; ext t; simp [e, hi]
        have hKc0 : ∑ i ∈ Kᶜ, rowLrNorm r (fun t : Fin T => e t i - C.mulVec ((A ^ (t : ℕ)).mulVec 0) i) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hni : i ∉ K := Finset.mem_compl.mp hi
          have h0 : (fun t : Fin T => e t i - C.mulVec ((A ^ (t : ℕ)).mulVec 0) i) = 0 := by
            ext t; simp [e, hni]
          rw [h0, rowLrNorm_zero hr]
        rw [hK1, hKc0, add_zero]
      rw [hL, hR]; exact hge
    -- Pick a global minimizer x_bad ≠ 0 at y₀
    rcases exists_l1Lr_minimizer hr A C y₀ with ⟨xstar, hxstar⟩
    have hex_bad : ∃ xbad : Fin n → ℝ, xbad ≠ 0 ∧ ∀ x, l1LrObj r A C y₀ xbad ≤ l1LrObj r A C y₀ x := by
      by_cases h0 : xstar = 0
      · subst h0; exact ⟨z, hz, fun x => hobj_z_le_0.trans (hxstar x)⟩
      · exact ⟨xstar, h0, hxstar⟩
    rcases hex_bad with ⟨xbad, hxbad_ne, hxbad_min⟩
    let D : (Fin T → Fin p → ℝ) → (Fin n → ℝ) := fun y =>
      if y = y₀ then xbad else Classical.choose (exists_l1Lr_minimizer hr A C y)
    have hD_min : ∀ y x, l1LrObj r A C y (D y) ≤ l1LrObj r A C y x := fun y x => by
      dsimp only [D]
      by_cases hy : y = y₀
      · subst hy; rw [if_pos rfl]; exact hxbad_min x
      · rw [if_neg hy]; exact Classical.choose_spec (exists_l1Lr_minimizer hr A C y) x
    have hcorr := hdec D hD_min 0 e he
    change D y₀ = 0 at hcorr
    simp only [D, ite_true] at hcorr
    exact hxbad_ne hcorr
  · intro hnsp D hD x₀ e ⟨K₀, hK₀q, hsuppK₀⟩
    -- Pad K₀ to K with K.card = q (possible since q ≤ p and K₀.card ≤ q)
    have hexK : ∃ K : Finset (Fin p), K₀ ⊆ K ∧ K.card = q := by
      have hcard_c : q - K₀.card ≤ K₀ᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]; omega
      rcases Finset.exists_subset_card_eq hcard_c with ⟨S, hSKc, hSc⟩
      have hdisj : Disjoint K₀ S := Finset.disjoint_left.mpr fun i hiK hiS =>
        (Finset.mem_compl.mp (hSKc hiS)) hiK
      refine ⟨K₀ ∪ S, Finset.subset_union_left, ?_⟩
      rw [Finset.card_union_of_disjoint hdisj, hSc]; omega
    rcases hexK with ⟨K, hK₀K, hKq⟩
    let y : Fin T → Fin p → ℝ := fun t => C.mulVec ((A ^ (t : ℕ)).mulVec x₀) + e t
    change D y = x₀
    by_contra hne
    let z : Fin n → ℝ := D y - x₀
    have hz : z ≠ 0 := sub_ne_zero.mpr hne
    have hmin : l1LrObj r A C y (D y) ≤ l1LrObj r A C y x₀ := hD y x₀
    let U : Fin p → Fin T → ℝ := fun i t => y t i - C.mulVec ((A ^ (t : ℕ)).mulVec x₀) i
    let V : Fin p → Fin T → ℝ := fun i t => y t i - C.mulVec ((A ^ (t : ℕ)).mulVec (D y)) i
    let G : Fin p → Fin T → ℝ := fun i t => C.mulVec ((A ^ (t : ℕ)).mulVec z) i
    have hG_eq : ∀ i, G i = U i - V i := fun i => by
      ext t; dsimp only [G, U, V, z]
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub]; simp
    have hU_zero : ∀ i ∈ Kᶜ, U i = 0 := fun i hi => by
      ext t; dsimp only [U, y]
      have hni : i ∉ K₀ := fun h => (Finset.mem_compl.mp hi) (hK₀K h)
      have he0 : e t i = 0 := by
        by_contra hnz; exact hni (hsuppK₀ t (mem_vecSupp.mpr hnz))
      simp [he0]
    have hG_Kc : ∀ i ∈ Kᶜ, rowLrNorm r (G i) = rowLrNorm r (V i) := fun i hi => by
      rw [hG_eq i, hU_zero i hi, zero_sub, rowLrNorm_neg]
    have hU_sum : ∑ i ∈ K, rowLrNorm r (U i) = l1LrObj r A C y x₀ := by
      unfold l1LrObj
      rw [← Finset.sum_add_sum_compl K]
      have hKc0 : ∑ i ∈ Kᶜ, rowLrNorm r (U i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hU_zero i hi, rowLrNorm_zero hr]
      change ∑ i ∈ K, rowLrNorm r (U i) = ∑ i ∈ K, rowLrNorm r (U i) + ∑ i ∈ Kᶜ, rowLrNorm r (U i)
      rw [hKc0, add_zero]
    have hV_sum : ∑ i ∈ K, rowLrNorm r (V i) + ∑ i ∈ Kᶜ, rowLrNorm r (V i) = l1LrObj r A C y (D y) :=
      Finset.sum_add_sum_compl K (fun i => rowLrNorm r (V i))
    have hK_ge : ∑ i ∈ K, rowLrNorm r (U i) - ∑ i ∈ K, rowLrNorm r (V i) ≤ ∑ i ∈ K, rowLrNorm r (G i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hG_eq i]; exact rowLrNorm_sub_le hr (U i) (V i)
    have hKc_eq : ∑ i ∈ Kᶜ, rowLrNorm r (G i) = ∑ i ∈ Kᶜ, rowLrNorm r (V i) :=
      Finset.sum_congr rfl fun i hi => hG_Kc i hi
    have hge : ∑ i ∈ Kᶜ, rowLrNorm r (G i) ≤ ∑ i ∈ K, rowLrNorm r (G i) := by linarith
    exact not_lt.mpr hge (hnsp K hKq z hz)

-- Refutation of claim_8 (Proposition 7):
-- Genuine erratum: Condition (ii) requires x₀ ≠ 0, missing pure actuator-vs-sensor
-- indistinguishability when x₀ = 0 and B w ≠ 0.
-- Counterexample: n = 2, m = 1, p = 4, T = 2, q = 1, Klaw = 0,
-- A = [[0, 0], [1, 0]], B = [[1], [0]], C = [[1, 0], [0, 1], [0, 1], [0, 1]].
theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
  let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let C : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 1; 0, 1]
  let Klaw : ∀ t : Fin 2, (Fin (t.val + 1) → Fin 4 → ℝ) → (Fin 1 → ℝ) := fun _ _ => 0
  have hiff := h 2 1 4 2 1 A B C Klaw (by omega)
  -- (i) The plant is NOT resilient against q = 1 attack after T = 2 steps
  have hnot_res : ¬ ActuatorResilient A B C Klaw 1 := by
    rintro ⟨D, hD⟩
    let wa : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
    let ea : Fin 2 → Fin 4 → ℝ := fun _ _ => 0
    let wb : Fin 1 → Fin 1 → ℝ := fun _ _ => 0
    let eb : Fin 2 → Fin 4 → ℝ := fun t i => if t = 1 ∧ i = 0 then 1 else 0
    have ha := hD 0 wa ea ∅ {0} (by decide)
      (fun t i hi => by rw [mem_vecSupp] at hi; exact absurd rfl hi)
      (fun t j _ => by fin_cases j; simp)
    have hb := hD 0 wb eb {0} ∅ (by decide)
      (fun t i hi => by
        rw [mem_vecSupp] at hi; dsimp only [eb] at hi
        fin_cases i <;> fin_cases t <;> simp at hi ⊢)
      (fun t j hj => by rw [mem_vecSupp] at hj; exact absurd rfl hj)
    have hout : runSysActOut A B C Klaw 0 wa ea = runSysActOut A B C Klaw 0 wb eb := by
      ext t i
      fin_cases t <;> fin_cases i <;>
        simp [runSysActOut, runSysActState, A, B, C, Klaw, wa, ea, wb, eb,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hout, hb] at ha
    have hbw := congrFun (congrFun (congrArg Prod.snd ha) 0) 0
    simp [B, wa, wb, Matrix.mulVec, dotProduct] at hbw
  -- (ii) No x₀ ≠ 0 satisfies condition (ii) with total support ≤ 2
  rcases hiff.mp hnot_res with ⟨x₀, w, e, hx₀, hcard, hzero⟩
  have he0 : ∀ i : Fin 4, C.mulVec x₀ i + e 0 i = 0 := fun i => by
    have h0 := congrFun (hzero 0) i
    simpa [Fin.sum_univ_one] using h0
  have he1 : ∀ i : Fin 4, C.mulVec (A.mulVec x₀) i + C.mulVec (B.mulVec (w 0)) i + e 1 i = 0 := fun i => by
    have h1 := congrFun (hzero 1) i
    simpa [Fin.sum_univ_one] using h1
  have hge3 : 3 ≤ (Finset.univ.biUnion fun t : Fin 2 => vecSupp (e t)).card := by
    have hsub : ({1, 2, 3} : Finset (Fin 4)) ⊆ Finset.univ.biUnion fun t : Fin 2 => vecSupp (e t) := by
      have hcases : x₀ 0 ≠ 0 ∨ x₀ 1 ≠ 0 := by
        by_contra hboth; push Not at hboth
        exact hx₀ (funext fun j => by fin_cases j <;> simp [hboth.1, hboth.2])
      rcases hcases with hx0 | hx1
      · intro i hi
        rw [Finset.mem_biUnion]
        refine ⟨1, Finset.mem_univ 1, mem_vecSupp.mpr ?_⟩
        have h1 := he1 i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;>
          (simp [A, B, C, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1; intro h0; rw [h0] at h1; exact hx0 (by linarith))
      · intro i hi
        rw [Finset.mem_biUnion]
        refine ⟨0, Finset.mem_univ 0, mem_vecSupp.mpr ?_⟩
        have h0 := he0 i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;>
          (simp [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0; intro hz; rw [hz] at h0; exact hx1 (by linarith))
    have h3 : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
    rw [← h3]; exact Finset.card_le_card hsub
  omega

-- ============================================================================
-- Part 4: Multivariate Polynomial Zero-Set Measure-Zero Engine + claim_3, claim_9
-- ============================================================================

private structure HasPolyNull (E ι : Type) [MeasurableSpace E] (μ : MeasureTheory.Measure E) (c : E → ι → ℝ) : Prop where
  null_of_ne_zero : ∀ P : MvPolynomial ι ℝ, P ≠ 0 → μ { x : E | MvPolynomial.eval (c x) P = 0 } = 0

private lemma measurable_mvPolynomial_eval {E ι : Type} [MeasurableSpace E]
    (c : E → ι → ℝ) (hc : ∀ i, Measurable fun x => c x i) :
    ∀ P : MvPolynomial ι ℝ, Measurable fun x => MvPolynomial.eval (c x) P := by
  intro P; induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact measurable_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (hc i)

private lemma hasPolyNull_real :
    HasPolyNull ℝ Unit MeasureTheory.volume (fun x _ => x) := by
  have hQ_eval_gen : ∀ (P' : MvPolynomial Unit ℝ) (x : ℝ),
      Polynomial.eval x (MvPolynomial.aeval (fun _ : Unit => (Polynomial.X : Polynomial ℝ)) P') =
        MvPolynomial.eval (fun _ : Unit => x) P' := by
    intro P' x; induction P' using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_X, hp]
  refine ⟨fun P hP => ?_⟩
  let Q : Polynomial ℝ := MvPolynomial.aeval (fun _ : Unit => (Polynomial.X : Polynomial ℝ)) P
  have hQ_eval : ∀ x : ℝ, Polynomial.eval x Q = MvPolynomial.eval (fun _ : Unit => x) P :=
    hQ_eval_gen P
  have hQ_ne : Q ≠ 0 := by
    intro h0
    apply hP
    have hinv : ∀ P' : MvPolynomial Unit ℝ,
        Polynomial.aeval (MvPolynomial.X () : MvPolynomial Unit ℝ)
          (MvPolynomial.aeval (fun _ : Unit => (Polynomial.X : Polynomial ℝ)) P') = P' := by
      intro P'; induction P' using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp => cases i; simp only [map_mul, MvPolynomial.aeval_X, Polynomial.aeval_X, hp]
    have h1 := hinv P
    dsimp only [Q] at h0
    rw [h0, map_zero] at h1
    exact h1.symm
  have hsub : { x : ℝ | MvPolynomial.eval (fun _ : Unit => x) P = 0 } ⊆ (Q.roots.toFinset : Set ℝ) := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    rw [← hQ_eval x] at hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
    exact hx
  exact MeasureTheory.measure_mono_null hsub (Q.roots.toFinset.finite_toSet.countable.measure_zero _)

private lemma hasPolyNull_prod {E₁ E₂ ι₁ ι₂ : Type}
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ₁ : MeasureTheory.Measure E₁} {μ₂ : MeasureTheory.Measure E₂}
    [MeasureTheory.SFinite μ₂]
    {c₁ : E₁ → ι₁ → ℝ} {c₂ : E₂ → ι₂ → ℝ}
    (h₁ : HasPolyNull E₁ ι₁ μ₁ c₁) (h₂ : HasPolyNull E₂ ι₂ μ₂ c₂)
    (hc₁ : ∀ i, Measurable fun x => c₁ x i) (hc₂ : ∀ j, Measurable fun y => c₂ y j) :
    HasPolyNull (E₁ × E₂) (ι₁ ⊕ ι₂) (μ₁.prod μ₂) (fun p => Sum.elim (c₁ p.1) (c₂ p.2)) := by
  refine ⟨fun P hP => ?_⟩
  let φ : MvPolynomial (ι₁ ⊕ ι₂) ℝ →ₐ[ℝ] MvPolynomial ι₂ (MvPolynomial ι₁ ℝ) :=
    MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.C (MvPolynomial.X i)) (fun j => MvPolynomial.X j))
  let ψ : MvPolynomial ι₂ (MvPolynomial ι₁ ℝ) →+* MvPolynomial (ι₁ ⊕ ι₂) ℝ :=
    MvPolynomial.eval₂Hom (MvPolynomial.rename Sum.inl).toRingHom (fun j => MvPolynomial.X (Sum.inr j))
  have hψφ : ∀ P' : MvPolynomial (ι₁ ⊕ ι₂) ℝ, ψ (φ P') = P' := by
    intro P'; induction P' using MvPolynomial.induction_on with
    | C a => simp [φ, ψ]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p k hp =>
      cases k with
      | inl i => simp only [map_mul, hp]; simp [φ, ψ]
      | inr j => simp only [map_mul, hp]; simp [φ, ψ]
  have heval_eq : ∀ (P' : MvPolynomial (ι₁ ⊕ ι₂) ℝ) (x : E₁) (y : E₂),
      MvPolynomial.eval (c₂ y) (MvPolynomial.map (MvPolynomial.eval (c₁ x)) (φ P')) =
        MvPolynomial.eval (Sum.elim (c₁ x) (c₂ y)) P' := by
    intro P' x y; induction P' using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p k hp =>
      cases k with
      | inl i => simp only [map_mul, hp]; simp [φ]
      | inr j => simp only [map_mul, hp]; simp [φ]
  let S : Set (E₁ × E₂) := { p | MvPolynomial.eval (Sum.elim (c₁ p.1) (c₂ p.2)) P = 0 }
  have hS_meas : MeasurableSet S := by
    have hmeas : Measurable fun p : E₁ × E₂ => MvPolynomial.eval (Sum.elim (c₁ p.1) (c₂ p.2)) P :=
      measurable_mvPolynomial_eval _ (fun k => by
        cases k with
        | inl i => exact (hc₁ i).comp measurable_fst
        | inr j => exact (hc₂ j).comp measurable_snd) P
    exact hmeas (measurableSet_singleton 0)
  rw [MeasureTheory.Measure.measure_prod_null hS_meas]
  let Q : MvPolynomial ι₂ (MvPolynomial ι₁ ℝ) := φ P
  have hQ_ne : Q ≠ 0 := by
    intro h0; apply hP
    have h1 := hψφ P; dsimp only [Q] at h0; rw [h0, map_zero] at h1; exact h1.symm
  rcases MvPolynomial.support_nonempty.mpr hQ_ne with ⟨m, hm⟩
  have hnull₁ : μ₁ { x : E₁ | MvPolynomial.eval (c₁ x) (Q.coeff m) = 0 } = 0 :=
    h₁.null_of_ne_zero (Q.coeff m) (MvPolynomial.mem_support_iff.mp hm)
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null (fun x hx => ?_) hnull₁
  simp only [Set.mem_setOf_eq, Pi.zero_apply] at hx ⊢
  by_contra hnz
  let Qx : MvPolynomial ι₂ ℝ := MvPolynomial.map (MvPolynomial.eval (c₁ x)) Q
  have hQx_ne : Qx ≠ 0 := by
    intro h0
    have hcm := congrArg (fun f : MvPolynomial ι₂ ℝ => f.coeff m) h0
    simp only [Qx, MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at hcm
    exact hnz hcm
  have hslice : Prod.mk x ⁻¹' S = { y : E₂ | MvPolynomial.eval (c₂ y) Qx = 0 } := by
    ext y; simp only [Set.mem_preimage, Set.mem_setOf_eq, S, Qx, Q, heval_eq]
  rw [hslice] at hx
  exact hx (h₂.null_of_ne_zero Qx hQx_ne)

private lemma hasPolyNull_equiv {E₁ E₂ ι₁ ι₂ : Type}
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ₁ : MeasureTheory.Measure E₁} {μ₂ : MeasureTheory.Measure E₂}
    (e : E₁ ≃ᵐ E₂) (he : MeasureTheory.MeasurePreserving e μ₁ μ₂)
    (eι : ι₁ ≃ ι₂) (c₁ : E₁ → ι₁ → ℝ) (c₂ : E₂ → ι₂ → ℝ)
    (hcompat : ∀ (x : E₁) (i : ι₁), c₂ (e x) (eι i) = c₁ x i)
    (h₂ : HasPolyNull E₂ ι₂ μ₂ c₂) :
    HasPolyNull E₁ ι₁ μ₁ c₁ := by
  refine ⟨fun P hP => ?_⟩
  let P₂ : MvPolynomial ι₂ ℝ := MvPolynomial.rename eι P
  have hP₂_ne : P₂ ≠ 0 := by
    intro h0; apply hP
    have h := congrArg (MvPolynomial.rename eι.symm) h0
    rw [MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id, map_zero] at h
    exact h
  have hpre : { x : E₁ | MvPolynomial.eval (c₁ x) P = 0 } =
      e ⁻¹' { y : E₂ | MvPolynomial.eval (c₂ y) P₂ = 0 } := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, P₂, MvPolynomial.eval_rename]
    have hfun : c₂ (e x) ∘ eι = c₁ x := funext fun i => hcompat x i
    rw [hfun]
  rw [hpre, MeasureTheory.MeasurePreserving.measure_preimage_emb he e.measurableEmbedding _]
  exact h₂.null_of_ne_zero P₂ hP₂_ne

private lemma hasPolyNull_empty {E : Type} [MeasurableSpace E] (μ : MeasureTheory.Measure E) :
    HasPolyNull E Empty μ (fun _ => Empty.elim) := by
  refine ⟨fun P hP => ?_⟩
  have hC_gen : ∀ P' : MvPolynomial Empty ℝ, P' = MvPolynomial.C (MvPolynomial.eval Empty.elim P') := by
    intro P'; induction P' using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add]; conv_lhs => rw [hp, hq]
    | mul_X _ i => exact Empty.elim i
  have hc_ne : MvPolynomial.eval Empty.elim P ≠ 0 := by
    intro hc0; apply hP; rw [hC_gen P, hc0, map_zero]
  have hemp : { x : E | MvPolynomial.eval Empty.elim P = 0 } = ∅ := by
    ext x; simp [hc_ne]
  rw [hemp, MeasureTheory.measure_empty]

private lemma hasPolyNull_vec :
    ∀ k : ℕ, HasPolyNull (Fin k → ℝ) (Fin k) MeasureTheory.volume (fun f i => f i) := by
  intro k; induction k with
  | zero =>
    refine hasPolyNull_equiv (MeasurableEquiv.refl _) (MeasureTheory.MeasurePreserving.id _)
      (Equiv.equivOfIsEmpty (Fin 0) Empty) _ _ (fun _ i => Fin.elim0 i) (hasPolyNull_empty _)
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have he := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hprod := hasPolyNull_prod hasPolyNull_real ih (fun _ => measurable_id) (fun j => measurable_pi_apply j)
    let eι : Fin (k + 1) ≃ (Unit ⊕ Fin k) :=
      { toFun := fun j => Fin.cases (Sum.inl ()) Sum.inr j
        invFun := Sum.elim (fun _ => 0) Fin.succ
        left_inv := fun j => by refine Fin.cases ?_ ?_ j <;> simp
        right_inv := fun s => by cases s <;> simp }
    refine hasPolyNull_equiv e he eι _ _ (fun f j => ?_) hprod
    refine Fin.cases ?_ ?_ j <;> simp [e, eι, Fin.tail]

private lemma hasPolyNull_mat (b : ℕ) :
    ∀ a : ℕ, HasPolyNull (Fin a → Fin b → ℝ) (Fin a × Fin b) MeasureTheory.volume (fun M q => M q.1 q.2) := by
  intro a; induction a with
  | zero =>
    refine hasPolyNull_equiv (MeasurableEquiv.refl _) (MeasureTheory.MeasurePreserving.id _)
      (Equiv.equivOfIsEmpty (Fin 0 × Fin b) Empty) _ _ (fun _ q => Fin.elim0 q.1) (hasPolyNull_empty _)
  | succ a ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (a + 1) => Fin b → ℝ) 0
    have he := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (a + 1) => Fin b → ℝ) 0
    have hprod := hasPolyNull_prod (hasPolyNull_vec b) ih
      (fun j => measurable_pi_apply j)
      (fun q => (measurable_pi_apply q.2).comp (measurable_pi_apply q.1))
    let eι : (Fin (a + 1) × Fin b) ≃ (Fin b ⊕ (Fin a × Fin b)) :=
      { toFun := fun q => Fin.cases (Sum.inl q.2) (fun r => Sum.inr (r, q.2)) q.1
        invFun := Sum.elim (fun c => (0, c)) (fun rc => (rc.1.succ, rc.2))
        left_inv := fun ⟨r, c⟩ => by refine Fin.cases ?_ ?_ r <;> simp
        right_inv := fun s => by cases s <;> simp }
    refine hasPolyNull_equiv e he eι _ _ (fun M ⟨r, c⟩ => ?_) hprod
    refine Fin.cases ?_ ?_ r <;> simp [e, eι, Fin.tail]

private lemma hasPolyNull_AC (n p : ℕ) :
    HasPolyNull ((Fin n → Fin n → ℝ) × (Fin p → Fin n → ℝ))
      ((Fin n × Fin n) ⊕ (Fin p × Fin n))
      MeasureTheory.volume
      (fun ac => Sum.elim (fun q => ac.1 q.1 q.2) (fun q => ac.2 q.1 q.2)) :=
  hasPolyNull_prod (hasPolyNull_mat n n) (hasPolyNull_mat n p)
    (fun q => (measurable_pi_apply q.2).comp (measurable_pi_apply q.1))
    (fun q => (measurable_pi_apply q.2).comp (measurable_pi_apply q.1))

private lemma hasPolyNull_ABC (n m p : ℕ) :
    HasPolyNull ((Fin n → Fin n → ℝ) × (Fin n → Fin m → ℝ) × (Fin p → Fin n → ℝ))
      ((Fin n × Fin n) ⊕ ((Fin n × Fin m) ⊕ (Fin p × Fin n)))
      MeasureTheory.volume
      (fun abc => Sum.elim (fun q => abc.1 q.1 q.2)
        (Sum.elim (fun q => abc.2.1 q.1 q.2) (fun q => abc.2.2 q.1 q.2))) := by
  have hBC := hasPolyNull_prod (hasPolyNull_mat m n) (hasPolyNull_mat n p)
    (fun q => (measurable_pi_apply q.2).comp (measurable_pi_apply q.1))
    (fun q => (measurable_pi_apply q.2).comp (measurable_pi_apply q.1))
  exact hasPolyNull_prod (hasPolyNull_mat n n) hBC
    (fun q => (measurable_pi_apply q.2).comp (measurable_pi_apply q.1))
    (fun q => by
      cases q with
      | inl q1 =>
        have h1 : Measurable fun B : Fin n → Fin m → ℝ => B q1.1 q1.2 :=
          (measurable_pi_apply q1.2).comp (measurable_pi_apply q1.1)
        exact h1.comp measurable_fst
      | inr q2 =>
        have h2 : Measurable fun C : Fin p → Fin n → ℝ => C q2.1 q2.2 :=
          (measurable_pi_apply q2.2).comp (measurable_pi_apply q2.1)
        exact h2.comp measurable_snd)

-- Helper: upper-triangular nilpotent shift matrix A_shift (i, j) = 1 iff j = i + 1
private def shiftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i.val + 1 = j.val then 1 else 0

private lemma shiftMatrix_mulVec {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    (shiftMatrix n).mulVec v i = if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, shiftMatrix, Matrix.of_apply]
  by_cases h : i.val + 1 < n
  · rw [dif_pos h]
    rw [Finset.sum_eq_single ⟨i.val + 1, h⟩]
    · simp
    · intro j _ hj
      have hne : i.val + 1 ≠ j.val := fun heq => hj (Fin.ext heq.symm)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : i.val + 1 ≠ j.val := by omega
    simp [hne]

private lemma shiftMatrix_pow_mulVec {n : ℕ} :
    ∀ (t : ℕ) (v : Fin n → ℝ) (i : Fin n),
      ((shiftMatrix n) ^ t).mulVec v i = if h : i.val + t < n then v ⟨i.val + t, h⟩ else 0 := by
  intro t; induction t with
  | zero => intro v i; simp [i.isLt]
  | succ t ih =>
    intro v i
    rw [pow_succ', ← Matrix.mulVec_mulVec, shiftMatrix_mulVec]
    by_cases h1 : i.val + 1 < n
    · rw [dif_pos h1, ih v ⟨i.val + 1, h1⟩]
      by_cases h2 : i.val + 1 + t < n
      · rw [dif_pos h2, dif_pos (by omega : i.val + (t + 1) < n)]
        congr 1; apply Fin.ext; simp; omega
      · rw [dif_neg h2, dif_neg (by omega : ¬ (i.val + (t + 1) < n))]
    · rw [dif_neg h1, dif_neg (by omega : ¬ (i.val + (t + 1) < n))]

-- Helper: maximum correctable errors for (A, C) is at most (p - 1) / 2 when n ≥ 1, p ≥ 1
private lemma correctable_le_max {n p T q : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) (hT : 1 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hcorr : AreCorrectable (T := T) A C q) :
    q ≤ (p - 1) / 2 := by
  have h2 := (prove_claim_2 n p T q A C hT).mp hcorr
  let z : Fin n → ℝ := fun _ => 1
  have hz : z ≠ 0 := fun h0 => one_ne_zero (congrFun h0 ⟨0, by omega⟩)
  have hgt := h2 z hz
  have hle : (Finset.univ.biUnion fun t : Fin T => vecSupp (C.mulVec ((A ^ (t : ℕ)).mulVec z))).card ≤ p := by
    have := Finset.card_le_univ (Finset.univ.biUnion fun t : Fin T => vecSupp (C.mulVec ((A ^ (t : ℕ)).mulVec z)))
    rwa [Fintype.card_fin] at this
  omega

-- Proof of claim_3 (Proposition 3: generic maximal resilience of (A, C) after T = n)
theorem prove_claim_3 : claim_3 := by
  intro n p hn hp
  -- Establish HasPolyNull on (Fin n → Fin n → ℝ) × (Fin p → Fin n → ℝ)
  let ι := (Fin n × Fin n) ⊕ (Fin p × Fin n)
  let coords : (Fin n → Fin n → ℝ) × (Fin p → Fin n → ℝ) → ι → ℝ :=
    fun ac => Sum.elim (fun q => ac.1 q.1 q.2) (fun q => ac.2 q.1 q.2)
  have hNull : HasPolyNull ((Fin n → Fin n → ℝ) × (Fin p → Fin n → ℝ)) ι MeasureTheory.volume coords :=
    hasPolyNull_AC n p
  -- Build universal polynomial matrices A_poly, C_poly over MvPolynomial ι ℝ
  let Ap : Matrix (Fin n) (Fin n) (MvPolynomial ι ℝ) :=
    Matrix.of fun i j => MvPolynomial.X (Sum.inl (i, j))
  let Cp : Matrix (Fin p) (Fin n) (MvPolynomial ι ℝ) :=
    Matrix.of fun i j => MvPolynomial.X (Sum.inr (i, j))
  let Op : Fin p → Matrix (Fin n) (Fin n) (MvPolynomial ι ℝ) :=
    fun i => Matrix.of fun t j => (Cp * Ap ^ (t : ℕ)) i j
  let detP : Fin p → MvPolynomial ι ℝ := fun i => (Op i).det
  -- Evaluating Op i at coords (A, C) gives the single-sensor observability matrix
  have heval_O : ∀ (ac : (Fin n → Fin n → ℝ) × (Fin p → Fin n → ℝ)) (i : Fin p),
      (Op i).map (MvPolynomial.eval (coords ac)) =
        Matrix.of fun (t j : Fin n) => (Matrix.of ac.2 * (Matrix.of ac.1) ^ (t : ℕ)) i j := by
    intro ac i
    have hAp : Ap.map (MvPolynomial.eval (coords ac)) = Matrix.of ac.1 := by
      ext r c; simp [Ap, coords]
    have hCp : Cp.map (MvPolynomial.eval (coords ac)) = Matrix.of ac.2 := by
      ext r c; simp [Cp, coords]
    ext t j
    simp only [Op, Matrix.map_apply, Matrix.of_apply]
    have hmul : (Cp * Ap ^ (t : ℕ)).map (MvPolynomial.eval (coords ac)) =
        Matrix.of ac.2 * (Matrix.of ac.1) ^ (t : ℕ) := by
      rw [Matrix.map_mul, Matrix.map_pow, hCp, hAp]
    exact congrFun (congrFun hmul i) j
  -- Each detP i is a nonzero polynomial (witnessed by shiftMatrix n and row i = e_0^T)
  have hdet_ne : ∀ i : Fin p, detP i ≠ 0 := by
    intro i h0
    let A₀ : Fin n → Fin n → ℝ := fun r c => shiftMatrix n r c
    let C₀ : Fin p → Fin n → ℝ := fun r c => if c.val = 0 then 1 else 0
    have hev := congrArg (MvPolynomial.eval (coords (A₀, C₀))) h0
    rw [map_zero] at hev
    have hdet_val : MvPolynomial.eval (coords (A₀, C₀)) (detP i) =
        ((Op i).map (MvPolynomial.eval (coords (A₀, C₀)))).det :=
      RingHom.map_det (MvPolynomial.eval (coords (A₀, C₀))) (Op i)
    rw [hdet_val, heval_O] at hev
    have hid : (Matrix.of fun (t j : Fin n) => (Matrix.of C₀ * (Matrix.of A₀) ^ (t : ℕ)) i j) =
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext t j
      simp only [Matrix.of_apply]
      have hA₀ : Matrix.of A₀ = shiftMatrix n := by ext r c; rfl
      have hmv : ((Matrix.of C₀ * (Matrix.of A₀) ^ (t : ℕ)) i j) =
          (Matrix.of C₀).mulVec (((shiftMatrix n) ^ (t : ℕ)).mulVec (Pi.single j 1)) i := by
        rw [hA₀, Matrix.mul_apply]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        rw [Finset.sum_eq_single j]
        · simp [Pi.single_apply]
        · intro l _ hl; simp [Pi.single_apply, hl]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hmv, Matrix.mulVec, dotProduct]
      have hC0 : ∀ k : Fin n, Matrix.of C₀ i k = if k = ⟨0, by omega⟩ then 1 else 0 := fun k => by
        by_cases hk : k.val = 0
        · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk
          simp [Matrix.of_apply, C₀, hk, hkeq]
        · have hkne : k ≠ ⟨0, by omega⟩ := fun h => hk (congrArg Fin.val h)
          simp [Matrix.of_apply, C₀, hk, hkne]
      simp only [hC0]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp only [ite_true, one_mul, shiftMatrix_pow_mulVec, zero_add, t.isLt, dite_true]
        simp [Pi.single_apply, Matrix.one_apply]
      · intro k _ hk; simp [hk]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hid, Matrix.det_one] at hev
    exact one_ne_zero hev
  -- Bad set is contained in ⋃ i, { ac | eval (coords ac) (detP i) = 0 }
  have hsub :
      { ac : (Fin n → Fin n → ℝ) × (Fin p → Fin n → ℝ) |
        ¬ (AreCorrectable (T := n) (Matrix.of ac.1) (Matrix.of ac.2) ((p - 1) / 2) ∧
           ∀ q : ℕ, AreCorrectable (T := n) (Matrix.of ac.1) (Matrix.of ac.2) q → q ≤ (p - 1) / 2) } ⊆
      ⋃ i : Fin p, { ac | MvPolynomial.eval (coords ac) (detP i) = 0 } := by
    intro ac hac
    simp only [Set.mem_setOf_eq, Set.mem_iUnion] at hac ⊢
    by_contra hall
    push Not at hall
    apply hac
    refine ⟨?_, fun q hq => correctable_le_max hn hp hn _ _ hq⟩
    rw [prove_claim_2 n p n ((p - 1) / 2) (Matrix.of ac.1) (Matrix.of ac.2) hn]
    intro z hz
    have hfull : (Finset.univ.biUnion fun t : Fin n =>
        vecSupp ((Matrix.of ac.2).mulVec (((Matrix.of ac.1) ^ (t : ℕ)).mulVec z))) = Finset.univ := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      by_contra hno
      push Not at hno
      have hdet_nz : ((Op i).map (MvPolynomial.eval (coords ac))).det ≠ 0 := by
        have hdm : MvPolynomial.eval (coords ac) (detP i) = ((Op i).map (MvPolynomial.eval (coords ac))).det :=
          RingHom.map_det (MvPolynomial.eval (coords ac)) (Op i)
        rw [← hdm]; exact hall i
      have hker : ((Op i).map (MvPolynomial.eval (coords ac))).mulVec z = 0 := by
        ext t
        rw [heval_O ac i]
        have hti : (Matrix.of ac.2).mulVec (((Matrix.of ac.1) ^ (t : ℕ)).mulVec z) i = 0 := by
          by_contra hnz; exact hno t (mem_vecSupp.mpr hnz)
        rw [Matrix.mulVec_mulVec] at hti
        simpa [Matrix.mulVec, dotProduct] using hti
      exact hdet_nz ((Matrix.exists_mulVec_eq_zero_iff).mp ⟨z, hz, hker⟩)
    rw [hfull, Finset.card_univ, Fintype.card_fin]
    omega
  refine MeasureTheory.measure_mono_null hsub ?_
  rw [MeasureTheory.measure_iUnion_null_iff]
  intro i
  exact hNull.null_of_ne_zero (detP i) (hdet_ne i)

-- Helper: Linearized open-loop expression for runSysActOut difference of two executions with identical outputs
private lemma runSysAct_diff_eq {n m p T : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Klaw : ∀ t : Fin T, (Fin (t.val + 1) → Fin p → ℝ) → (Fin m → ℝ))
    (xa xb : Fin n → ℝ) (wa wb : Fin (T - 1) → Fin m → ℝ) (ea eb : Fin T → Fin p → ℝ)
    (hout : runSysActOut A B C Klaw xa wa ea = runSysActOut A B C Klaw xb wb eb) :
    ∀ (k : ℕ) (hk : k < T),
      runSysActState A B C Klaw xa wa ea k hk - runSysActState A B C Klaw xb wb eb k hk =
        (A ^ k).mulVec (xa - xb) +
        ∑ s : Fin (T - 1), if (s : ℕ) < k then
          (A ^ (k - 1 - (s : ℕ))).mulVec (B.mulVec (wa s - wb s))
        else 0 := by
  intro k; induction k with
  | zero =>
    intro hk
    simp [runSysActState]
  | succ k ih =>
    intro hk
    have hk' : k < T := Nat.lt_of_succ_lt hk
    have hyhist :
        (fun s : Fin (k + 1) =>
          C.mulVec (runSysActState A B C Klaw xa wa ea s.val (Nat.lt_trans s.isLt hk)) +
          ea ⟨s.val, Nat.lt_trans s.isLt hk⟩) =
        (fun s : Fin (k + 1) =>
          C.mulVec (runSysActState A B C Klaw xb wb eb s.val (Nat.lt_trans s.isLt hk)) +
          eb ⟨s.val, Nat.lt_trans s.isLt hk⟩) := by
      ext s i
      exact congrFun (congrFun hout ⟨s.val, Nat.lt_trans s.isLt hk⟩) i
    simp only [runSysActState]
    rw [hyhist]
    let uB := Klaw ⟨k, hk'⟩ (fun s : Fin (k + 1) =>
      C.mulVec (runSysActState A B C Klaw xb wb eb s.val (Nat.lt_trans s.isLt hk)) +
      eb ⟨s.val, Nat.lt_trans s.isLt hk⟩)
    have hstep :
        (A.mulVec (runSysActState A B C Klaw xa wa ea k hk') +
          B.mulVec (uB + wa ⟨k, Nat.lt_sub_of_add_lt hk⟩)) -
        (A.mulVec (runSysActState A B C Klaw xb wb eb k hk') +
          B.mulVec (uB + wb ⟨k, Nat.lt_sub_of_add_lt hk⟩)) =
        A.mulVec (runSysActState A B C Klaw xa wa ea k hk' - runSysActState A B C Klaw xb wb eb k hk') +
        B.mulVec (wa ⟨k, Nat.lt_sub_of_add_lt hk⟩ - wb ⟨k, Nat.lt_sub_of_add_lt hk⟩) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub]; ext i; simp; ring
    change (A.mulVec (runSysActState A B C Klaw xa wa ea k hk') +
          B.mulVec (uB + wa ⟨k, Nat.lt_sub_of_add_lt hk⟩)) -
        (A.mulVec (runSysActState A B C Klaw xb wb eb k hk') +
          B.mulVec (uB + wb ⟨k, Nat.lt_sub_of_add_lt hk⟩)) = _
    rw [hstep, ih hk', Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ']
    have hmul_sum : ∀ (S : Finset (Fin (T - 1))) (f : Fin (T - 1) → Fin n → ℝ),
        A.mulVec (∑ s ∈ S, f s) = ∑ s ∈ S, A.mulVec (f s) := by
      intro S f; induction S using Finset.induction with
      | empty => simp [Matrix.mulVec_zero]
      | insert a t ha iht => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, iht]
    rw [hmul_sum, add_assoc]; congr 1
    let kfin : Fin (T - 1) := ⟨k, Nat.lt_sub_of_add_lt hk⟩
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kfin)]
    have hkfin_term :
        (if (kfin : ℕ) < k + 1 then
          (A ^ (k + 1 - 1 - (kfin : ℕ))).mulVec (B.mulVec (wa kfin - wb kfin))
        else 0) = B.mulVec (wa kfin - wb kfin) := by
      simp [kfin]
    rw [hkfin_term, add_comm]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kfin)]
    have hkfin0 : A.mulVec (if (kfin : ℕ) < k then
        (A ^ (k - 1 - (kfin : ℕ))).mulVec (B.mulVec (wa kfin - wb kfin)) else 0) = 0 := by
      simp [kfin, Matrix.mulVec_zero]
    rw [hkfin0, zero_add]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsne : (s : ℕ) ≠ k := fun heq => (Finset.ne_of_mem_erase hs) (Fin.ext heq)
    by_cases hlt : (s : ℕ) < k
    · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt), Matrix.mulVec_mulVec, ← pow_succ']
      congr 2; omega
    · rw [if_neg hlt, if_neg (by omega : ¬ ((s : ℕ) < k + 1)), Matrix.mulVec_zero]

-- Helper: actuator resilience upper bound q ≤ (p - 1) / 2 when n ≥ 1, p ≥ 1
private lemma actuatorResilient_le_max {n m p T q : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) (hT : 1 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Klaw : ∀ t : Fin T, (Fin (t.val + 1) → Fin p → ℝ) → (Fin m → ℝ))
    (hres : ActuatorResilient A B C Klaw q) :
    q ≤ (p - 1) / 2 := by
  -- Actuator resilience implies sensor-only correctability (setting w = 0)
  have hcorr : AreCorrectable (T := T) A C q := by
    by_contra hnot
    rcases (prove_claim_1 n p T q A C hT).mp hnot with
      ⟨xa, xb, hne, ea, eb, ⟨Ka, hKa, hsa⟩, ⟨Kb, hKb, hsb⟩, heq⟩
    rcases hres with ⟨D, hD⟩
    -- With w = 0, runSysActOut at (xa, 0, ea) and (xb, 0, eb) agree by strong induction on k!
    have hsame : ∀ (k : ℕ) (hk : k < T),
        runSysActOut A B C Klaw xa 0 ea ⟨k, hk⟩ = runSysActOut A B C Klaw xb 0 eb ⟨k, hk⟩ ∧
        runSysActState A B C Klaw xa 0 ea k hk - runSysActState A B C Klaw xb 0 eb k hk =
          (A ^ k).mulVec (xa - xb) := by
      intro k; induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        cases k with
        | zero =>
          refine ⟨?_, by simp [runSysActState]⟩
          have h0 := heq ⟨0, hk⟩
          simp only [pow_zero, Matrix.one_mulVec] at h0
          simpa [runSysActOut, runSysActState] using h0
        | succ k =>
          have hk' : k < T := Nat.lt_of_succ_lt hk
          have hyhist :
              (fun s : Fin (k + 1) =>
                C.mulVec (runSysActState A B C Klaw xa 0 ea s.val (Nat.lt_trans s.isLt hk)) +
                ea ⟨s.val, Nat.lt_trans s.isLt hk⟩) =
              (fun s : Fin (k + 1) =>
                C.mulVec (runSysActState A B C Klaw xb 0 eb s.val (Nat.lt_trans s.isLt hk)) +
                eb ⟨s.val, Nat.lt_trans s.isLt hk⟩) := by
            ext s i
            exact congrFun (ih s.val s.isLt (Nat.lt_trans s.isLt hk)).1 i
          have hstate :
              runSysActState A B C Klaw xa 0 ea (k + 1) hk -
              runSysActState A B C Klaw xb 0 eb (k + 1) hk =
              (A ^ (k + 1)).mulVec (xa - xb) := by
            simp only [runSysActState]
            rw [hyhist]
            have hprev := (ih k (Nat.lt_succ_self k) hk').2
            let uB := Klaw ⟨k, hk'⟩ (fun s : Fin (k + 1) =>
              C.mulVec (runSysActState A B C Klaw xb 0 eb s.val (Nat.lt_trans s.isLt hk)) +
              eb ⟨s.val, Nat.lt_trans s.isLt hk⟩)
            have hstep :
                (A.mulVec (runSysActState A B C Klaw xa 0 ea k hk') + B.mulVec (uB + 0)) -
                (A.mulVec (runSysActState A B C Klaw xb 0 eb k hk') + B.mulVec (uB + 0)) =
                A.mulVec (runSysActState A B C Klaw xa 0 ea k hk' - runSysActState A B C Klaw xb 0 eb k hk') := by
              rw [Matrix.mulVec_sub]; ext i; simp
            change (A.mulVec (runSysActState A B C Klaw xa 0 ea k hk') + B.mulVec (uB + 0)) -
                (A.mulVec (runSysActState A B C Klaw xb 0 eb k hk') + B.mulVec (uB + 0)) = _
            rw [hstep, hprev, Matrix.mulVec_mulVec, ← pow_succ']
          refine ⟨?_, hstate⟩
          simp only [runSysActOut]
          have hCdiff : C.mulVec (runSysActState A B C Klaw xa 0 ea (k + 1) hk) -
              C.mulVec (runSysActState A B C Klaw xb 0 eb (k + 1) hk) =
              C.mulVec ((A ^ (k + 1)).mulVec xa) - C.mulVec ((A ^ (k + 1)).mulVec xb) := by
            rw [← Matrix.mulVec_sub, hstate, Matrix.mulVec_sub, Matrix.mulVec_sub]
          have htarget := heq ⟨k + 1, hk⟩
          ext i
          have h1 := congrFun hCdiff i
          have h2 := congrFun htarget i
          simp only [Pi.sub_apply, Pi.add_apply] at h1 h2 ⊢
          linarith
    have hout_eq : runSysActOut A B C Klaw xa 0 ea = runSysActOut A B C Klaw xb 0 eb :=
      funext fun t => (hsame t.val t.isLt).1
    have h1 := hD xa 0 ea Ka ∅ (by simpa using hKa) hsa (fun t i hi => by rw [mem_vecSupp] at hi; exact absurd rfl hi)
    have h2 := hD xb 0 eb Kb ∅ (by simpa using hKb) hsb (fun t i hi => by rw [mem_vecSupp] at hi; exact absurd rfl hi)
    rw [hout_eq, h2] at h1
    exact hne (congrArg Prod.fst h1).symm
  exact correctable_le_max hn hp hT A C hcorr

-- Proof of claim_9 (Proposition 8: generic maximal resilience of (A, B, C) after T = n)
theorem prove_claim_9 : claim_9 := by
  intro n m p hn hp
  -- Establish HasPolyNull on (Fin n → Fin n → ℝ) × (Fin n → Fin m → ℝ) × (Fin p → Fin n → ℝ)
  let ι := (Fin n × Fin n) ⊕ ((Fin n × Fin m) ⊕ (Fin p × Fin n))
  let coords : (Fin n → Fin n → ℝ) × (Fin n → Fin m → ℝ) × (Fin p → Fin n → ℝ) → ι → ℝ :=
    fun abc => Sum.elim (fun q => abc.1 q.1 q.2)
      (Sum.elim (fun q => abc.2.1 q.1 q.2) (fun q => abc.2.2 q.1 q.2))
  have hNull : HasPolyNull ((Fin n → Fin n → ℝ) × (Fin n → Fin m → ℝ) × (Fin p → Fin n → ℝ))
      ι MeasureTheory.volume coords :=
    hasPolyNull_ABC n m p
  -- Universal polynomial matrices Ap, Bp, Cp
  let Ap : Matrix (Fin n) (Fin n) (MvPolynomial ι ℝ) :=
    Matrix.of fun i j => MvPolynomial.X (Sum.inl (i, j))
  let Bp : Matrix (Fin n) (Fin m) (MvPolynomial ι ℝ) :=
    Matrix.of fun i j => MvPolynomial.X (Sum.inr (Sum.inl (i, j)))
  let Cp : Matrix (Fin p) (Fin n) (MvPolynomial ι ℝ) :=
    Matrix.of fun i j => MvPolynomial.X (Sum.inr (Sum.inr (i, j)))
  -- For each pair (K, L) with |K| + |L| ≤ 2 * ((p - 1) / 2) < p, build a nonzero polynomial P_{K,L}
  -- such that P_{K,L}(A, B, C) ≠ 0 implies injectivity on (x, B w) for error supports (K, L).
  let GoodPair := { kl : Finset (Fin p) × Finset (Fin m) // kl.1.card + kl.2.card ≤ 2 * ((p - 1) / 2) }
  have hpair_null : ∀ kl : GoodPair,
      MeasureTheory.volume
        { abc : (Fin n → Fin n → ℝ) × (Fin n → Fin m → ℝ) × (Fin p → Fin n → ℝ) |
          ∃ (x : Fin n → ℝ) (w : Fin (n - 1) → Fin m → ℝ),
            (x ≠ 0 ∨ ∃ t : Fin (n - 1), (Matrix.of abc.2.1).mulVec (w t) ≠ 0) ∧
            (∀ t : Fin (n - 1), vecSupp (w t) ⊆ kl.1.2) ∧
            (∀ (t : Fin n) (i : Fin p), i ∉ kl.1.1 →
              (Matrix.of abc.2.2).mulVec (((Matrix.of abc.1) ^ (t : ℕ)).mulVec x) i +
              (∑ s : Fin (n - 1), if (s : ℕ) < (t : ℕ) then
                (Matrix.of abc.2.2).mulVec (((Matrix.of abc.1) ^ ((t : ℕ) - 1 - (s : ℕ))).mulVec
                  ((Matrix.of abc.2.1).mulVec (w s))) i else 0) = 0) } = 0 := by
    intro ⟨⟨K, L⟩, hKL⟩
    dsimp only at hKL
    have hKc_ge : L.card + 1 ≤ Kᶜ.card := by
      have hKp : K.card ≤ p := by simpa using Finset.card_le_univ K
      rw [Finset.card_compl, Fintype.card_fin]; omega
    by_cases hKc_big : n ≤ Kᶜ.card
    · -- Case 1: |Kᶜ| ≥ n. Pick n distinct rows of Kᶜ; C restricted to those n rows is generically invertible!
      rcases Finset.exists_subset_card_eq hKc_big with ⟨R, hRKc, hRc⟩
      let eR : Fin n ≃ { i // i ∈ R } := (Fintype.equivFinOfCardEq (by simp [hRc])).symm
      let Mp : Matrix (Fin n) (Fin n) (MvPolynomial ι ℝ) :=
        Matrix.of fun r c => Cp (eR r).1 c
      have hdet_ne : Mp.det ≠ 0 := by
        intro h0
        let A₀ : Fin n → Fin n → ℝ := fun _ _ => 0
        let B₀ : Fin n → Fin m → ℝ := fun _ _ => 0
        let C₀ : Fin p → Fin n → ℝ := fun i j => if h : i ∈ R then if (eR.symm ⟨i, h⟩) = j then 1 else 0 else 0
        have hev := congrArg (MvPolynomial.eval (coords (A₀, B₀, C₀))) h0
        rw [map_zero] at hev
        have hdet_val : MvPolynomial.eval (coords (A₀, B₀, C₀)) Mp.det =
            (Mp.map (MvPolynomial.eval (coords (A₀, B₀, C₀)))).det :=
          RingHom.map_det (MvPolynomial.eval (coords (A₀, B₀, C₀))) Mp
        rw [hdet_val] at hev
        have hid : Mp.map (MvPolynomial.eval (coords (A₀, B₀, C₀))) = 1 := by
          ext r c; simp [Mp, Cp, coords, C₀, (eR r).2, Matrix.one_apply]
        rw [hid, Matrix.det_one] at hev
        exact one_ne_zero hev
      refine MeasureTheory.measure_mono_null (fun abc habc => ?_) (hNull.null_of_ne_zero Mp.det hdet_ne)
      rcases habc with ⟨x, w, hne, _, hzero⟩
      simp only [Set.mem_setOf_eq]
      have hdm : MvPolynomial.eval (coords abc) Mp.det = (Mp.map (MvPolynomial.eval (coords abc))).det :=
        RingHom.map_det (MvPolynomial.eval (coords abc)) Mp
      rw [hdm]
      have hMp_val : Mp.map (MvPolynomial.eval (coords abc)) =
          Matrix.of fun r c => (Matrix.of abc.2.2) (eR r).1 c := by
        ext r c; simp [Mp, Cp, coords]
      rw [hMp_val]
      -- If det ≠ 0, then x = 0 and inductively B w s = 0 for all s < n - 1!
      by_contra hdet_nz
      have hinj : ∀ v : Fin n → ℝ,
          (∀ i ∈ R, (Matrix.of abc.2.2).mulVec v i = 0) → v = 0 := fun v hv => by
        by_contra hv0
        have hker : (Matrix.of fun r c => (Matrix.of abc.2.2) (eR r).1 c).mulVec v = 0 := by
          ext r; exact hv (eR r).1 (eR r).2
        exact hdet_nz ((Matrix.exists_mulVec_eq_zero_iff).mp ⟨v, hv0, hker⟩)
      have hx0 : x = 0 := hinj x fun i hi => by
        have h0 := hzero ⟨0, by omega⟩ i (Finset.mem_compl.mp (hRKc hi))
        simpa using h0
      have hBw : ∀ (k : ℕ) (hk : k < n - 1), (Matrix.of abc.2.1).mulVec (w ⟨k, hk⟩) = 0 := by
        intro k; induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro hk
          refine hinj _ fun i hi => ?_
          have ht := hzero ⟨k + 1, by omega⟩ i (Finset.mem_compl.mp (hRKc hi))
          rw [hx0, Matrix.mulVec_zero, Matrix.mulVec_zero, Pi.zero_apply, zero_add] at ht
          have hsum_single :
              (∑ s : Fin (n - 1), if (s : ℕ) < k + 1 then
                (Matrix.of abc.2.2).mulVec (((Matrix.of abc.1) ^ (k + 1 - 1 - (s : ℕ))).mulVec
                  ((Matrix.of abc.2.1).mulVec (w s))) i else 0) =
              (Matrix.of abc.2.2).mulVec ((Matrix.of abc.2.1).mulVec (w ⟨k, hk⟩)) i := by
            rw [Finset.sum_eq_single ⟨k, hk⟩]
            · simp
            · intro s _ hsne
              by_cases hslt : (s : ℕ) < k + 1
              · rw [if_pos hslt]
                have hsltk : (s : ℕ) < k := by
                  have : (s : ℕ) ≠ k := fun h => hsne (Fin.ext h)
                  omega
                rw [ih s.val hsltk s.isLt, Matrix.mulVec_zero, Matrix.mulVec_zero]; rfl
              · rw [if_neg hslt]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rw [hsum_single] at ht; exact ht
      rcases hne with hxne | ⟨t, hwt⟩
      · exact hxne hx0
      · exact hwt (hBw t.val t.isLt)
    · -- Case 2: |Kᶜ| < n, hence |L| < |Kᶜ| < n!
      -- Use exact d × d square polynomial matrix with d = n + |L| * (n - 1):
      --   Columns: Fin n ⊕ (Fin (n - 1) × Fin |L|)
      --   Rows:    (Fin (n - |L|)) ⊕ (Fin |L|) ⊕ (Fin (n - 1) × Fin |L|)
      --            evaluating row r_* at t < n - |L|, rows r_k at t = 0, and rows r_k at t ∈ {1, ..., n - 1}.
      have hLn : L.card < n := by omega
      let l := L.card
      have hl1 : l + 1 ≤ Kᶜ.card := hKc_ge
      rcases Finset.exists_subset_card_eq hl1 with ⟨R, hRKc, hRc⟩
      let eR : Fin (l + 1) ≃ { i // i ∈ R } := (Fintype.equivFinOfCardEq (by simp [hRc])).symm
      let eL : Fin l ≃ { j // j ∈ L } := (Fintype.equivFinOfCardEq (by simp [l])).symm
      let rStar : Fin p := (eR ⟨l, Nat.lt_succ_self l⟩).1
      let rRow : Fin l → Fin p := fun k => (eR ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).1
      -- Index type for rows and columns: both are equivalent to Fin (n + (n - 1) * l)
      let RowIdx := Fin (n - l) ⊕ Fin l ⊕ (Fin (n - 1) × Fin l)
      let ColIdx := Fin n ⊕ (Fin (n - 1) × Fin l)
      let eIdx : RowIdx ≃ ColIdx :=
        { toFun := fun r => match r with
            | Sum.inl t => Sum.inl ⟨t.val, by omega⟩
            | Sum.inr (Sum.inl k) => Sum.inl ⟨n - l + k.val, by omega⟩
            | Sum.inr (Sum.inr sk) => Sum.inr sk
          invFun := fun c => match c with
            | Sum.inl j => if h : j.val < n - l then Sum.inl ⟨j.val, h⟩
                           else Sum.inr (Sum.inl ⟨j.val - (n - l), by omega⟩)
            | Sum.inr sk => Sum.inr (Sum.inr sk)
          left_inv := fun r => by
            cases r with
            | inl t => simp [t.isLt]
            | inr r2 =>
              cases r2 with
              | inl k =>
                have hnot : ¬ (n - l + k.val < n - l) := by omega
                simp only [dif_neg hnot]; congr 2; apply Fin.ext; simp
              | inr sk => rfl
          right_inv := fun c => by
            cases c with
            | inl j =>
              by_cases h : j.val < n - l
              · simp [dif_pos h]
              · simp only [dif_neg h]; congr 1; apply Fin.ext; simp; omega
            | inr sk => rfl }
      -- Entry function for a general matrix triple (A, B, C) over any CommRing R
      let buildEntry : ∀ {R : Type} [CommRing R],
          Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin m) R → Matrix (Fin p) (Fin n) R →
          Fin p → ℕ → ColIdx → R := fun A B C i t c =>
        match c with
        | Sum.inl j => (C * A ^ t) i j
        | Sum.inr (s, k) =>
          if (s : ℕ) < t then (C * A ^ (t - 1 - (s : ℕ)) * B) i (eL k).1 else 0
      let rowInfo : RowIdx → Fin p × ℕ := fun r =>
        match r with
        | Sum.inl t => (rStar, t.val)
        | Sum.inr (Sum.inl k) => (rRow k, 0)
        | Sum.inr (Sum.inr (s, k)) => (rRow k, s.val + 1)
      let Mp : Matrix ColIdx ColIdx (MvPolynomial ι ℝ) :=
        Matrix.of fun r c =>
          let ri := rowInfo (eIdx.symm r)
          buildEntry Ap Bp Cp ri.1 ri.2 c
      -- Evaluate Mp at coords (A, B, C)
      have hMp_eval : ∀ abc : (Fin n → Fin n → ℝ) × (Fin n → Fin m → ℝ) × (Fin p → Fin n → ℝ),
          Mp.map (MvPolynomial.eval (coords abc)) =
            Matrix.of fun r c =>
              let ri := rowInfo (eIdx.symm r)
              buildEntry (Matrix.of abc.1) (Matrix.of abc.2.1) (Matrix.of abc.2.2) ri.1 ri.2 c := by
        intro abc
        have hAp : Ap.map (MvPolynomial.eval (coords abc)) = Matrix.of abc.1 := by
          ext r c; simp [Ap, coords]
        have hBp : Bp.map (MvPolynomial.eval (coords abc)) = Matrix.of abc.2.1 := by
          ext r c; simp [Bp, coords]
        have hCp : Cp.map (MvPolynomial.eval (coords abc)) = Matrix.of abc.2.2 := by
          ext r c; simp [Cp, coords]
        ext r c
        simp only [Mp, Matrix.map_apply, Matrix.of_apply, buildEntry]
        cases c with
        | inl j =>
          have hm : (Cp * Ap ^ (rowInfo (eIdx.symm r)).2).map (MvPolynomial.eval (coords abc)) =
              Matrix.of abc.2.2 * (Matrix.of abc.1) ^ (rowInfo (eIdx.symm r)).2 := by
            rw [Matrix.map_mul, Matrix.map_pow, hCp, hAp]
          exact congrFun (congrFun hm (rowInfo (eIdx.symm r)).1) j
        | inr sk =>
          rcases sk with ⟨s, k⟩
          simp only [buildEntry]
          by_cases hlt : (s : ℕ) < (rowInfo (eIdx.symm r)).2
          · rw [if_pos hlt, if_pos hlt]
            have hm : (Cp * Ap ^ ((rowInfo (eIdx.symm r)).2 - 1 - (s : ℕ)) * Bp).map
                  (MvPolynomial.eval (coords abc)) =
                Matrix.of abc.2.2 * (Matrix.of abc.1) ^ ((rowInfo (eIdx.symm r)).2 - 1 - (s : ℕ)) *
                  Matrix.of abc.2.1 := by
              rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_pow, hCp, hAp, hBp]
            exact congrFun (congrFun hm (rowInfo (eIdx.symm r)).1) (eL k).1
          · rw [if_neg hlt, if_neg hlt, map_zero]
      -- Witness (A₀, B₀, C₀): A₀ = shiftMatrix n, B₀ sends eL k to e_{n-l+k}, C₀ has rStar = e_0^T, rRow k = e_{n-l+k}^T
      have hdet_ne : Mp.det ≠ 0 := by
        intro h0
        let A₀ : Fin n → Fin n → ℝ := fun r c => shiftMatrix n r c
        let B₀ : Fin n → Fin m → ℝ := fun i j =>
          if h : j ∈ L then if i.val = n - l + (eL.symm ⟨j, h⟩).val then 1 else 0 else 0
        let C₀ : Fin p → Fin n → ℝ := fun i j =>
          if h : i ∈ R then
            let idx := (eR.symm ⟨i, h⟩).val
            if idx = l then (if j.val = 0 then 1 else 0)
            else (if j.val = n - l + idx then 1 else 0)
          else 0
        have hev := congrArg (MvPolynomial.eval (coords (A₀, B₀, C₀))) h0
        have hdm : MvPolynomial.eval (coords (A₀, B₀, C₀)) Mp.det =
            (Mp.map (MvPolynomial.eval (coords (A₀, B₀, C₀)))).det :=
          RingHom.map_det (MvPolynomial.eval (coords (A₀, B₀, C₀))) Mp
        rw [map_zero, hdm, hMp_eval] at hev
        -- Show the witness matrix has trivial kernel, contradicting det = 0!
        rcases (Matrix.exists_mulVec_eq_zero_iff).mpr hev with ⟨v, hv_ne, hker⟩
        let xv : Fin n → ℝ := fun j => v (Sum.inl j)
        let wv : Fin (n - 1) → Fin l → ℝ := fun s k => v (Sum.inr (s, k))
        -- Helper: action of B₀ on wv s
        have hB₀_col : ∀ k : Fin l, ∀ i : Fin n,
            Matrix.of B₀ i (eL k).1 = if i.val = n - l + k.val then 1 else 0 := fun k i => by
          simp [Matrix.of_apply, B₀, (eL k).2]
        have hC₀_rStar : ∀ j : Fin n, Matrix.of C₀ rStar j = if j.val = 0 then 1 else 0 := fun j => by
          simp [Matrix.of_apply, C₀, rStar, (eR ⟨l, Nat.lt_succ_self l⟩).2]
        have hC₀_rRow : ∀ k : Fin l, ∀ j : Fin n,
            Matrix.of C₀ (rRow k) j = if j.val = n - l + k.val then 1 else 0 := fun k j => by
          have hne : k.val ≠ l := ne_of_lt k.isLt
          simp [Matrix.of_apply, C₀, rRow, (eR ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).2, hne]
        -- Helper: row equation evaluated at rowIdx r
        have hrow_eq : ∀ r : RowIdx,
            (Matrix.of C₀).mulVec (((shiftMatrix n) ^ (rowInfo r).2).mulVec xv) (rowInfo r).1 +
            ∑ s : Fin (n - 1), ∑ k : Fin l,
              (if (s : ℕ) < (rowInfo r).2 then
                (Matrix.of C₀).mulVec (((shiftMatrix n) ^ ((rowInfo r).2 - 1 - (s : ℕ))).mulVec
                  (fun i => Matrix.of B₀ i (eL k).1)) (rowInfo r).1 * wv s k
              else 0) = 0 := fun r => by
          have hA₀ : Matrix.of A₀ = shiftMatrix n := by ext r' c'; rfl
          have hk := congrFun hker (eIdx r)
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Equiv.symm_apply_apply,
            Pi.zero_apply, ColIdx, Fintype.sum_sum_type, Fintype.sum_prod_type] at hk
          refine Eq.trans ?_ hk
          congr 1
          · have heq : (Matrix.of C₀).mulVec (((shiftMatrix n) ^ (rowInfo r).2).mulVec xv) (rowInfo r).1 =
                ((Matrix.of C₀) * ((shiftMatrix n) ^ (rowInfo r).2)).mulVec xv (rowInfo r).1 :=
              congrFun (Matrix.mulVec_mulVec xv (Matrix.of C₀) ((shiftMatrix n) ^ (rowInfo r).2)) _
            rw [heq]
            simp only [Matrix.mulVec, dotProduct, buildEntry, hA₀, xv]
          · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => ?_
            simp only [buildEntry, wv, hA₀]
            by_cases hlt : (s : ℕ) < (rowInfo r).2
            · rw [if_pos hlt, if_pos hlt]; congr 1
              have heq : (Matrix.of C₀ * (shiftMatrix n) ^ ((rowInfo r).2 - 1 - (s : ℕ)) * Matrix.of B₀)
                    (rowInfo r).1 (eL k).1 =
                  (Matrix.of C₀).mulVec (((shiftMatrix n) ^ ((rowInfo r).2 - 1 - (s : ℕ))).mulVec
                    (fun i => Matrix.of B₀ i (eL k).1)) (rowInfo r).1 := by
                have h1 := congrFun (Matrix.mulVec_mulVec (fun i => Matrix.of B₀ i (eL k).1)
                  (Matrix.of C₀) ((shiftMatrix n) ^ ((rowInfo r).2 - 1 - (s : ℕ)))) (rowInfo r).1
                rw [h1]
                simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
              exact heq.symm
            · rw [if_neg hlt, if_neg hlt, zero_mul]
        -- Helper: evaluate C₀ rStar (shiftMatrix^d u) = (shiftMatrix^d u) 0
        have hC₀_rStar_mv : ∀ u : Fin n → ℝ, (Matrix.of C₀).mulVec u rStar = u ⟨0, by omega⟩ := fun u => by
          simp only [Matrix.mulVec, dotProduct, hC₀_rStar]
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp
          · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have hC₀_rRow_mv : ∀ (k : Fin l) (u : Fin n → ℝ),
            (Matrix.of C₀).mulVec u (rRow k) = u ⟨n - l + k.val, by omega⟩ := fun k u => by
          simp only [Matrix.mulVec, dotProduct, hC₀_rRow]
          rw [Finset.sum_eq_single ⟨n - l + k.val, by omega⟩]
          · simp
          · intro j _ hj; have : j.val ≠ n - l + k.val := fun h => hj (Fin.ext h); simp [this]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        -- Step 1: xv j = 0 for all j < n - l (from rowInfo (Sum.inl t))
        have hxv_low : ∀ t : Fin (n - l), xv ⟨t.val, by omega⟩ = 0 := fun t => by
          have hr := hrow_eq (Sum.inl t)
          simp only [rowInfo, hC₀_rStar_mv, shiftMatrix_pow_mulVec, zero_add] at hr
          have hsum0 : ∑ s : Fin (n - 1), ∑ k : Fin l,
              (if (s : ℕ) < t.val then
                (if h : t.val - 1 - (s : ℕ) < n then Matrix.of B₀ ⟨t.val - 1 - (s : ℕ), h⟩ (eL k).1 else 0) * wv s k
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun k _ => ?_
            by_cases hlt : (s : ℕ) < t.val
            · rw [if_pos hlt]
              have hlt_n : t.val - 1 - (s : ℕ) < n := by omega
              rw [dif_pos hlt_n, hB₀_col]
              have hne : t.val - 1 - (s : ℕ) ≠ n - l + k.val := by omega
              simp [hne]
            · rw [if_neg hlt]
          rw [hsum0, add_zero, dif_pos (by omega : t.val < n)] at hr
          exact hr
        -- Step 2: xv (n - l + k) = 0 for all k < l (from rowInfo (Sum.inr (Sum.inl k)))
        have hxv_hi : ∀ k : Fin l, xv ⟨n - l + k.val, by omega⟩ = 0 := fun k => by
          have hr := hrow_eq (Sum.inr (Sum.inl k))
          simp only [rowInfo, hC₀_rRow_mv, shiftMatrix_pow_mulVec, add_zero,
            show n - l + k.val < n by omega, dite_true, Nat.not_lt_zero, ite_false,
            Finset.sum_const_zero] at hr
          linarith
        have hxv0 : xv = 0 := by
          ext j
          by_cases hlt : j.val < n - l
          · exact hxv_low ⟨j.val, hlt⟩
          · have h2 := hxv_hi ⟨j.val - (n - l), by omega⟩
            have heq : (⟨n - l + (j.val - (n - l)), by omega⟩ : Fin n) = j := by apply Fin.ext; simp; omega
            rw [heq] at h2; exact h2
        -- Step 3: wv s k = 0 by strong induction on s (from rowInfo (Sum.inr (Sum.inr (s, k))))
        have hwv0 : ∀ (s : ℕ) (hs : s < n - 1) (k : Fin l), wv ⟨s, hs⟩ k = 0 := by
          intro s; induction s using Nat.strong_induction_on with
          | ind s ih =>
            intro hs k
            have hr := hrow_eq (Sum.inr (Sum.inr (⟨s, hs⟩, k)))
            simp only [rowInfo, hxv0, Matrix.mulVec_zero, Pi.zero_apply, zero_add] at hr
            have hsum_single :
                (∑ s' : Fin (n - 1), ∑ k' : Fin l,
                  if (s' : ℕ) < s + 1 then
                    (Matrix.of C₀).mulVec (((shiftMatrix n) ^ (s + 1 - 1 - (s' : ℕ))).mulVec
                      (fun i => Matrix.of B₀ i (eL k').1)) (rRow k) * wv s' k'
                  else 0) = wv ⟨s, hs⟩ k := by
              rw [Finset.sum_eq_single ⟨s, hs⟩]
              · rw [Finset.sum_eq_single k]
                · simp [Nat.lt_succ_self, hC₀_rRow_mv, shiftMatrix_pow_mulVec,
                    show n - l + k.val < n by omega, hB₀_col]
                · intro k' _ hk'ne
                  have hval : (k : ℕ) ≠ (k' : ℕ) := fun h => hk'ne (Fin.ext h).symm
                  simp [Nat.lt_succ_self, hC₀_rRow_mv, shiftMatrix_pow_mulVec,
                    show n - l + k.val < n by omega, hB₀_col, hval]
                · intro hnot; exact absurd (Finset.mem_univ _) hnot
              · intro s' _ hs'ne
                refine Finset.sum_eq_zero fun k' _ => ?_
                by_cases hlt : (s' : ℕ) < s + 1
                · rw [if_pos hlt]
                  have hlt_s : (s' : ℕ) < s := by
                    have : (s' : ℕ) ≠ s := fun h => hs'ne (Fin.ext h)
                    omega
                  rw [ih s'.val hlt_s s'.isLt k', mul_zero]
                · rw [if_neg hlt]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            rw [hsum_single] at hr; exact hr
        apply hv_ne
        ext c
        cases c with
        | inl j => exact congrFun hxv0 j
        | inr sk => exact hwv0 sk.1.val sk.1.isLt sk.2
      -- Now show the bad set for (K, L) is contained in { abc | eval (coords abc) Mp.det = 0 }
      refine MeasureTheory.measure_mono_null (fun abc habc => ?_) (hNull.null_of_ne_zero Mp.det hdet_ne)
      rcases habc with ⟨x, w, hne, hw_supp, hzero⟩
      simp only [Set.mem_setOf_eq]
      have hdm : MvPolynomial.eval (coords abc) Mp.det = (Mp.map (MvPolynomial.eval (coords abc))).det :=
        RingHom.map_det (MvPolynomial.eval (coords abc)) Mp
      rw [hdm, hMp_eval]
      -- Construct nonzero kernel vector v : ColIdx → ℝ
      let v : ColIdx → ℝ := Sum.elim x (fun sk => w sk.1 (eL sk.2).1)
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hx0 : x = 0 := funext fun j => congrFun hv0 (Sum.inl j)
        have hw0 : ∀ (s : Fin (n - 1)) (j : Fin m), w s j = 0 := fun s j => by
          by_cases hj : j ∈ L
          · have h := congrFun hv0 (Sum.inr (s, eL.symm ⟨j, hj⟩))
            simpa [v] using h
          · by_contra hnz; exact hj (hw_supp s (mem_vecSupp.mpr hnz))
        rcases hne with hxne | ⟨t, hwt⟩
        · exact hxne hx0
        · apply hwt; have : w t = 0 := funext (hw0 t); rw [this, Matrix.mulVec_zero]
      have hker : (Matrix.of fun r c =>
          let ri := rowInfo (eIdx.symm r)
          buildEntry (Matrix.of abc.1) (Matrix.of abc.2.1) (Matrix.of abc.2.2) ri.1 ri.2 c).mulVec v = 0 := by
        ext r
        let ri := rowInfo (eIdx.symm r)
        have hri_t : ri.2 < n := by
          cases h : eIdx.symm r with
          | inl t => dsimp only [ri]; rw [h]; simp [rowInfo]; omega
          | inr r2 =>
            cases r2 with
            | inl k => dsimp only [ri]; rw [h]; simp [rowInfo]; omega
            | inr sk => dsimp only [ri]; rw [h]; simp [rowInfo]; omega
        have hri_notK : ri.1 ∉ K := by
          have hmemR : ri.1 ∈ R := by
            cases h : eIdx.symm r with
            | inl t => dsimp only [ri]; rw [h]; exact (eR ⟨l, Nat.lt_succ_self l⟩).2
            | inr r2 =>
              cases r2 with
              | inl k => dsimp only [ri]; rw [h]; exact (eR ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).2
              | inr sk => dsimp only [ri]; rw [h]; exact (eR ⟨sk.2.val, Nat.lt_succ_of_lt sk.2.isLt⟩).2
          exact Finset.mem_compl.mp (hRKc hmemR)
        have hz := hzero ⟨ri.2, hri_t⟩ ri.1 hri_notK
        rw [Pi.zero_apply, ← hz]
        change (∑ c : Fin n ⊕ (Fin (n - 1) × Fin l),
          buildEntry (Matrix.of abc.1) (Matrix.of abc.2.1) (Matrix.of abc.2.2) ri.1 ri.2 c * v c) = _
        simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, v, Sum.elim_inl, Sum.elim_inr, buildEntry]
        congr 1
        · have heq := congrFun (Matrix.mulVec_mulVec x (Matrix.of abc.2.2) ((Matrix.of abc.1) ^ ri.2)) ri.1
          rw [heq]; simp [Matrix.mulVec, dotProduct]
        · refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hlt : (s : ℕ) < ri.2
          · rw [if_pos hlt]
            simp only [if_pos hlt]
            have hmul := congrFun (Matrix.mulVec_mulVec (w s)
              ((Matrix.of abc.2.2) * (Matrix.of abc.1) ^ (ri.2 - 1 - (s : ℕ))) (Matrix.of abc.2.1)) ri.1
            have hmul2 := congrFun (Matrix.mulVec_mulVec ((Matrix.of abc.2.1).mulVec (w s))
              (Matrix.of abc.2.2) ((Matrix.of abc.1) ^ (ri.2 - 1 - (s : ℕ)))) ri.1
            rw [hmul2, hmul]
            simp only [Matrix.mulVec, dotProduct]
            have hLsum : ∑ k : Fin l, ((Matrix.of abc.2.2 * (Matrix.of abc.1) ^ (ri.2 - 1 - (s : ℕ)) *
                  Matrix.of abc.2.1) ri.1 (eL k).1 * w s (eL k).1) =
                ∑ j ∈ L, (Matrix.of abc.2.2 * (Matrix.of abc.1) ^ (ri.2 - 1 - (s : ℕ)) *
                  Matrix.of abc.2.1) ri.1 j * w s j := by
              rw [← Finset.sum_attach L]
              exact Fintype.sum_equiv eL _ _ fun _ => rfl
            rw [hLsum]
            refine Finset.sum_subset (Finset.subset_univ L) fun j _ hj => ?_
            have hw0 : w s j = 0 := by by_contra hnz; exact hj (hw_supp s (mem_vecSupp.mpr hnz))
            rw [hw0, mul_zero]
          · rw [if_neg hlt]
            exact Finset.sum_eq_zero fun k _ => by simp [hlt]
      exact (Matrix.exists_mulVec_eq_zero_iff).mp ⟨v, hv_ne, hker⟩
  -- Union over all finitely many GoodPair (K, L) has Lebesgue measure 0
  have hsub :
      { abc : (Fin n → Fin n → ℝ) × (Fin n → Fin m → ℝ) × (Fin p → Fin n → ℝ) |
        ¬ (∀ Klaw : ∀ t : Fin n, (Fin (t.val + 1) → Fin p → ℝ) → (Fin m → ℝ),
            ActuatorResilient (Matrix.of abc.1) (Matrix.of abc.2.1) (Matrix.of abc.2.2) Klaw ((p - 1) / 2) ∧
            ∀ q : ℕ,
              ActuatorResilient (Matrix.of abc.1) (Matrix.of abc.2.1) (Matrix.of abc.2.2) Klaw q →
              q ≤ (p - 1) / 2) } ⊆
      ⋃ kl : GoodPair,
        { abc | ∃ (x : Fin n → ℝ) (w : Fin (n - 1) → Fin m → ℝ),
            (x ≠ 0 ∨ ∃ t : Fin (n - 1), (Matrix.of abc.2.1).mulVec (w t) ≠ 0) ∧
            (∀ t : Fin (n - 1), vecSupp (w t) ⊆ kl.1.2) ∧
            (∀ (t : Fin n) (i : Fin p), i ∉ kl.1.1 →
              (Matrix.of abc.2.2).mulVec (((Matrix.of abc.1) ^ (t : ℕ)).mulVec x) i +
              (∑ s : Fin (n - 1), if (s : ℕ) < (t : ℕ) then
                (Matrix.of abc.2.2).mulVec (((Matrix.of abc.1) ^ ((t : ℕ) - 1 - (s : ℕ))).mulVec
                  ((Matrix.of abc.2.1).mulVec (w s))) i else 0) = 0) } := by
    intro abc habc
    simp only [Set.mem_setOf_eq, Set.mem_iUnion] at habc ⊢
    by_contra hall
    push Not at hall
    apply habc
    intro Klaw
    refine ⟨?_, fun q hq => actuatorResilient_le_max hn hp hn _ _ _ Klaw hq⟩
    -- Build decoder by classical choice since the forward map is injective on (x, B w)!
    classical
    let A := Matrix.of abc.1
    let B := Matrix.of abc.2.1
    let C := Matrix.of abc.2.2
    let GoodIn (x₀ : Fin n → ℝ) (w : Fin (n - 1) → Fin m → ℝ) (e : Fin n → Fin p → ℝ) : Prop :=
      ∃ (K : Finset (Fin p)) (L : Finset (Fin m)),
        K.card + L.card ≤ (p - 1) / 2 ∧
        (∀ t : Fin n, vecSupp (e t) ⊆ K) ∧
        (∀ t : Fin (n - 1), vecSupp (w t) ⊆ L)
    refine ⟨fun y =>
      if h : ∃ xwe : (Fin n → ℝ) × (Fin (n - 1) → Fin m → ℝ) × (Fin n → Fin p → ℝ),
          GoodIn xwe.1 xwe.2.1 xwe.2.2 ∧ runSysActOut A B C Klaw xwe.1 xwe.2.1 xwe.2.2 = y
      then ((Classical.choose h).1, fun t => B.mulVec ((Classical.choose h).2.1 t))
      else (0, 0), ?_⟩
    intro x₀ w e K L hKL he hw
    have hex : ∃ xwe : (Fin n → ℝ) × (Fin (n - 1) → Fin m → ℝ) × (Fin n → Fin p → ℝ),
        GoodIn xwe.1 xwe.2.1 xwe.2.2 ∧
        runSysActOut A B C Klaw xwe.1 xwe.2.1 xwe.2.2 = runSysActOut A B C Klaw x₀ w e :=
      ⟨(x₀, w, e), ⟨K, L, hKL, he, hw⟩, rfl⟩
    dsimp only
    rw [dif_pos hex]
    rcases Classical.choose_spec hex with ⟨⟨K', L', hKL', he', hw'⟩, hout⟩
    let xa := (Classical.choose hex).1
    let wa := (Classical.choose hex).2.1
    let ea := (Classical.choose hex).2.2
    have hdiff := runSysAct_diff_eq A B C Klaw xa x₀ wa w ea e hout
    by_contra hne
    have hne' : (xa - x₀ ≠ 0) ∨ ∃ t : Fin (n - 1), B.mulVec (wa t - w t) ≠ 0 := by
      by_contra hboth; push Not at hboth
      apply hne
      apply Prod.ext
      · exact sub_eq_zero.mp hboth.1
      · ext t i
        have := congrFun (hboth.2 t) i
        rw [Matrix.mulVec_sub, Pi.sub_apply] at this; exact sub_eq_zero.mp this
    have hcard_union : (K' ∪ K).card + (L' ∪ L).card ≤ 2 * ((p - 1) / 2) := by
      have h1 := Finset.card_union_le K' K
      have h2 := Finset.card_union_le L' L
      omega
    have hw_sub : ∀ t : Fin (n - 1), vecSupp (wa t - w t) ⊆ L' ∪ L := fun t =>
      (vecSupp_sub_subset _ _).trans (Finset.union_subset_union (hw' t) (hw t))
    have hzero : ∀ (t : Fin n) (i : Fin p), i ∉ K' ∪ K →
        C.mulVec ((A ^ (t : ℕ)).mulVec (xa - x₀)) i +
        (∑ s : Fin (n - 1), if (s : ℕ) < (t : ℕ) then
          C.mulVec ((A ^ ((t : ℕ) - 1 - (s : ℕ))).mulVec (B.mulVec (wa s - w s))) i else 0) = 0 := by
      intro t i hi
      have hi1 : i ∉ K' := fun h => hi (Finset.mem_union_left K h)
      have hi2 : i ∉ K := fun h => hi (Finset.mem_union_right K' h)
      have hea0 : ea t i = 0 := by by_contra hnz; exact hi1 (he' t (mem_vecSupp.mpr hnz))
      have he0 : e t i = 0 := by by_contra hnz; exact hi2 (he t (mem_vecSupp.mpr hnz))
      have hy_eq : C.mulVec (runSysActState A B C Klaw xa wa ea t.val t.isLt) i + ea t i =
          C.mulVec (runSysActState A B C Klaw x₀ w e t.val t.isLt) i + e t i :=
        congrFun (congrFun hout t) i
      rw [hea0, he0, add_zero, add_zero] at hy_eq
      have hC_diff : C.mulVec (runSysActState A B C Klaw xa wa ea t.val t.isLt -
          runSysActState A B C Klaw x₀ w e t.val t.isLt) i = 0 := by
        rw [Matrix.mulVec_sub, Pi.sub_apply, hy_eq, sub_self]
      rw [hdiff t.val t.isLt, Matrix.mulVec_add] at hC_diff
      have hmul_sum : ∀ (S : Finset (Fin (n - 1))) (f : Fin (n - 1) → Fin n → ℝ),
          C.mulVec (∑ s ∈ S, f s) i = ∑ s ∈ S, C.mulVec (f s) i := by
        intro S f; induction S using Finset.induction with
        | empty => simp [Matrix.mulVec_zero]
        | insert a u ha ihu => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, Pi.add_apply, ihu]
      rw [Pi.add_apply, hmul_sum] at hC_diff
      refine Eq.trans ?_ hC_diff
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hlt : (s : ℕ) < (t : ℕ)
      · rw [if_pos hlt, if_pos hlt]
      · rw [if_neg hlt, if_neg hlt, Matrix.mulVec_zero, Pi.zero_apply]
    rcases hall ⟨(K' ∪ K, L' ∪ L), hcard_union⟩ (xa - x₀) (fun t => wa t - w t) hne' hw_sub with ⟨t, i, hi, hne0⟩
    exact hne0 (hzero t i hi)
  refine MeasureTheory.measure_mono_null hsub ?_
  rw [MeasureTheory.measure_iUnion_null_iff]
  exact hpair_null

-- ============================================================================
-- Part 5: Cayley-Hamilton Support Invariance, Lemma 1 (claim_5), Theorem 1 (claim_10)
-- ============================================================================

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

-- Helper: Linear independence of eigenvectors with distinct eigenvalues
private lemma eigenvectors_linIndep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {μ : Fin n → ℝ} {v : Fin n → Fin n → ℝ}
    (hμ_inj : Function.Injective μ)
    (hv_ne : ∀ i, v i ≠ 0)
    (hv_eig : ∀ i, A.mulVec (v i) = μ i • v i) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnot
  let S : Finset (Fin n) := Finset.univ.filter fun j => c j ≠ 0
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hnot; intro j
    by_contra hcj
    have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩
    rw [hemp] at this; exact Finset.notMem_empty j this
  -- General induction on cardinality of support of a linear relation
  have hgen : ∀ (k : ℕ) (g : Fin n → ℝ),
      (Finset.univ.filter fun j => g j ≠ 0).card ≤ k →
      (∑ j : Fin n, g j • v j = 0) →
      ∀ j, g j = 0 := by
    intro k; induction k with
    | zero =>
      intro g hcard _ j
      by_contra hgj
      have : 1 ≤ (Finset.univ.filter fun j => g j ≠ 0).card :=
        Finset.one_le_card.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgj⟩⟩
      omega
    | succ k ih =>
      intro g hcard hrel
      by_cases hemp : (Finset.univ.filter fun j => g j ≠ 0) = ∅
      · intro j; by_contra hgj
        have hmem : j ∈ Finset.univ.filter (fun j => g j ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgj⟩
        rw [hemp] at hmem; exact Finset.notMem_empty j hmem
      · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨j₀, hj₀⟩
        have hgj₀ : g j₀ ≠ 0 := (Finset.mem_filter.mp hj₀).2
        let g' : Fin n → ℝ := fun j => (μ j - μ j₀) * g j
        have hrel' : ∑ j : Fin n, g' j • v j = 0 := by
          have hA : A.mulVec (∑ j : Fin n, g j • v j) = 0 := by rw [hrel, Matrix.mulVec_zero]
          have hsmul : μ j₀ • (∑ j : Fin n, g j • v j) = 0 := by rw [hrel, smul_zero]
          have hAmv : A.mulVec (∑ j : Fin n, g j • v j) = ∑ j : Fin n, (μ j * g j) • v j := by
            have hlin : ∀ (T : Finset (Fin n)), A.mulVec (∑ j ∈ T, g j • v j) = ∑ j ∈ T, (μ j * g j) • v j := by
              intro T; induction T using Finset.induction with
              | empty => simp [Matrix.mulVec_zero]
              | insert a s ha ihs =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, Matrix.mulVec_smul,
                    hv_eig a, smul_smul, mul_comm (g a) (μ a), ihs]
            exact hlin Finset.univ
          have hSsmul : μ j₀ • (∑ j : Fin n, g j • v j) = ∑ j : Fin n, (μ j₀ * g j) • v j := by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]
          have hsub : (∑ j : Fin n, (μ j * g j) • v j) - (∑ j : Fin n, (μ j₀ * g j) • v j) = 0 := by
            rw [← hAmv, ← hSsmul, hA, hsmul, sub_zero]
          rw [← Finset.sum_sub_distrib] at hsub
          rw [← hsub]
          refine Finset.sum_congr rfl fun j _ => by dsimp only [g']; rw [sub_mul, sub_smul]
        have hsub : (Finset.univ.filter fun j => g' j ≠ 0) ⊆ (Finset.univ.filter fun j => g j ≠ 0).erase j₀ := by
          intro j hj
          have hgj' : (μ j - μ j₀) * g j ≠ 0 := (Finset.mem_filter.mp hj).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ j, right_ne_zero_of_mul hgj'⟩⟩
          intro heq; subst heq; exact hgj' (by simp)
        have hcard' : (Finset.univ.filter fun j => g' j ≠ 0).card ≤ k := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hj₀] at h1
          omega
        have hg'0 := ih g' hcard' hrel'
        have hother : ∀ j : Fin n, j ≠ j₀ → g j = 0 := fun j hjne => by
          have h0 := hg'0 j
          dsimp only [g'] at h0
          rcases mul_eq_zero.mp h0 with hμeq | hgj
          · exact absurd (hμ_inj (sub_eq_zero.mp hμeq)) hjne
          · exact hgj
        rw [Finset.sum_eq_single j₀ (fun j _ hjne => by rw [hother j hjne, zero_smul])
            (fun h => absurd (Finset.mem_univ j₀) h)] at hrel
        rcases smul_eq_zero.mp hrel with hg0 | hv0
        · exact absurd hg0 hgj₀
        · exact absurd hv0 (hv_ne j₀)
  exact hnot (hgen (Finset.univ.filter fun j => c j ≠ 0).card c le_rfl hc)

-- Helper: Matrix charpoly evaluated at r equals det (r • 1 - A)
private lemma matrix_charpoly_eval_eq_det {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (r : R) :
    A.charpoly.eval r = (r • (1 : Matrix (Fin n) (Fin n) R) - A).det := by
  rw [Matrix.charpoly, Matrix.charmatrix]
  change (Polynomial.evalRingHom r) (Matrix.scalar (Fin n) Polynomial.X - A.map Polynomial.C).det = _
  rw [RingHom.map_det]
  congr 1; ext i j
  by_cases hij : i = j <;> simp [Matrix.scalar_apply, Matrix.one_apply, hij]

-- Proof of claim_5 (Lemma 1: eigenvector characterization under distinct-magnitude eigenvalues)
theorem prove_claim_5 : claim_5 := by
  intro n p q hn A C lam hchar hdist
  rw [prove_claim_2 n p n q A C hn]
  constructor
  · intro hall μ v hv heig
    have hpow : ∀ t : ℕ, (A ^ t).mulVec v = μ ^ t • v := by
      intro t; induction t with
      | zero => simp
      | succ t ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, mul_comm, ← pow_succ']
    have hsub : (Finset.univ.biUnion fun t : Fin n => vecSupp (C.mulVec ((A ^ (t : ℕ)).mulVec v))) ⊆
        vecSupp (C.mulVec v) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi
      rcases hi with ⟨t, _, hti⟩
      rw [hpow (t : ℕ), Matrix.mulVec_smul, mem_vecSupp, Pi.smul_apply, smul_eq_mul] at hti
      exact mem_vecSupp.mpr (right_ne_zero_of_mul hti)
    exact lt_of_lt_of_le (hall v hv) (Finset.card_le_card hsub)
  · intro heig_supp
    -- Step 1: Every lam i is real (conjugate pairs have equal norm, contradicting hdist)
    have hreal : ∀ i : Fin n, (lam i).im = 0 := by
      intro i
      have hroot_i : (A.map (algebraMap ℝ ℂ)).charpoly.eval (lam i) = 0 := by
        rw [hchar, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      have hroot_conj : (A.map (algebraMap ℝ ℂ)).charpoly.eval (star (lam i)) = 0 := by
        rw [Matrix.charpoly_map] at hroot_i ⊢
        have hconj := congrArg (starRingEnd ℂ) hroot_i
        rw [map_zero] at hconj
        have hpoly : ∀ P : Polynomial ℝ,
            (starRingEnd ℂ) ((P.map (algebraMap ℝ ℂ)).eval (lam i)) =
              (P.map (algebraMap ℝ ℂ)).eval (star (lam i)) := by
          intro P; induction P using Polynomial.induction_on' with
          | add p₁ p₂ hp₁ hp₂ => simp only [Polynomial.map_add, Polynomial.eval_add, map_add, hp₁, hp₂]
          | monomial k a =>
            simp only [Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_pow,
              Complex.conj_ofReal]; rfl
        rw [hpoly A.charpoly] at hconj; exact hconj
      rw [hchar, Polynomial.eval_prod] at hroot_conj
      rcases Finset.prod_eq_zero_iff.mp hroot_conj with ⟨j, _, hj⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
      have hnorm : ‖lam i‖ = ‖lam j‖ := by rw [← hj, norm_star]
      have hij : i = j := by by_contra hne; exact hdist i j hne hnorm
      subst hij
      have him := congrArg Complex.im hj
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    -- Step 2: Real eigenvalues μ i = (lam i).re with distinct |μ i|
    let μ : Fin n → ℝ := fun i => (lam i).re
    have hlam_eq : ∀ i : Fin n, lam i = (μ i : ℂ) := fun i => by
      apply Complex.ext <;> simp [μ, hreal i]
    have hμ_abs_dist : ∀ i j : Fin n, i ≠ j → |μ i| ≠ |μ j| := fun i j hij => by
      have h := hdist i j hij
      rw [hlam_eq i, hlam_eq j, Complex.norm_real, Complex.norm_real] at h
      exact h
    have hμ_inj : Function.Injective μ := fun i j hij => by
      by_contra hne; exact hμ_abs_dist i j hne (congrArg abs hij)
    -- Step 3: Eigenvectors v i ∈ ℝ^n
    have hex_v : ∀ i : Fin n, ∃ v : Fin n → ℝ, v ≠ 0 ∧ A.mulVec v = μ i • v := by
      intro i
      have hrootC : (A.map (algebraMap ℝ ℂ)).charpoly.eval (μ i : ℂ) = 0 := by
        rw [← hlam_eq i, hchar, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [Matrix.charpoly_map] at hrootC
      have hmap_eval : ∀ (P : Polynomial ℝ) (x : ℝ),
          (P.map (algebraMap ℝ ℂ)).eval (Complex.ofReal x) = Complex.ofReal (P.eval x) := by
        intro P x; induction P using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ => simp only [Polynomial.map_add, Polynomial.eval_add, Complex.ofReal_add, hp₁, hp₂]
        | monomial k a => simp [Polynomial.map_monomial, Polynomial.eval_monomial]
      rw [hmap_eval] at hrootC
      have hrootR : A.charpoly.eval (μ i) = 0 := Complex.ofReal_eq_zero.mp hrootC
      rw [matrix_charpoly_eval_eq_det] at hrootR
      rcases (Matrix.exists_mulVec_eq_zero_iff).mpr hrootR with ⟨v, hv, hker⟩
      refine ⟨v, hv, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hker
      exact hker.symm
    choose v hv_ne hv_eig using hex_v
    have hv_pow : ∀ (j : Fin n) (t : ℕ), (A ^ t).mulVec (v j) = (μ j) ^ t • v j := by
      intro j t; induction t with
      | zero => simp
      | succ t ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv_eig j, smul_smul, mul_comm, ← pow_succ']
    -- Step 4: v is a basis of Fin n → ℝ
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hli : LinearIndependent ℝ v := eigenvectors_linIndep A hμ_inj hv_ne hv_eig
    let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp [Module.finrank_fin_fun])
    -- Step 5: For any z ≠ 0, expand z in eigenbasis and use dominant mode + Cayley-Hamilton
    intro z hz
    let c : Fin n → ℝ := fun j => b.repr z j
    have hz_eq : z = ∑ j : Fin n, c j • v j := by
      have h := (b.sum_repr z).symm
      simpa [b, c, coe_basisOfLinearIndependentOfCardEqFinrank] using h
    let S : Finset (Fin n) := Finset.univ.filter fun j => c j ≠ 0
    have hSne : S.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hz; rw [hz_eq]; refine Finset.sum_eq_zero fun j _ => ?_
      have hj0 : c j = 0 := by
        by_contra hcj
        have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩
        rw [hemp] at this; exact Finset.notMem_empty j this
      rw [hj0, zero_smul]
    rcases Finset.exists_max_image S (fun j => |μ j|) hSne with ⟨j₀, hj₀S, hj₀max⟩
    have hcj₀ : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
    have hsupp_sub : vecSupp (C.mulVec (v j₀)) ⊆
        Finset.univ.biUnion fun k : Fin n => vecSupp (C.mulVec ((A ^ (k : ℕ)).mulVec z)) := by
      intro i hi
      have hvi_ne : C.mulVec (v j₀) i ≠ 0 := mem_vecSupp.mp hi
      by_cases hsingleton : S.erase j₀ = ∅
      · -- z = c j₀ • v j₀, check at t = 0
        have hz_sing : z = c j₀ • v j₀ := by
          rw [hz_eq, Finset.sum_eq_single j₀]
          · intro j _ hne
            by_contra hnz
            have hcj : c j ≠ 0 := fun h => hnz (by rw [h, zero_smul])
            have hmem : j ∈ S.erase j₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩⟩
            rw [hsingleton] at hmem; exact Finset.notMem_empty j hmem
          · intro h; exact absurd (Finset.mem_univ j₀) h
        rw [Finset.mem_biUnion]
        refine ⟨⟨0, by omega⟩, Finset.mem_univ _, mem_vecSupp.mpr ?_⟩
        rw [pow_zero, Matrix.one_mulVec, hz_sing, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_ne_zero hcj₀ hvi_ne
      · rcases Finset.nonempty_iff_ne_empty.mpr hsingleton with ⟨j₁, hj₁⟩
        have hj₁_ne : j₁ ≠ j₀ := (Finset.mem_erase.mp hj₁).1
        have hj₁_S : j₁ ∈ S := (Finset.mem_erase.mp hj₁).2
        have hlt_abs : ∀ j ∈ S.erase j₀, |μ j| < |μ j₀| := fun j hj =>
          lt_of_le_of_ne (hj₀max j (Finset.mem_erase.mp hj).2)
            (hμ_abs_dist j j₀ (Finset.mem_erase.mp hj).1)
        have hμ0_pos : 0 < |μ j₀| := lt_of_le_of_lt (abs_nonneg _) (hlt_abs j₁ hj₁)
        have hμ0_ne : μ j₀ ≠ 0 := abs_pos.mp hμ0_pos
        -- (C * A^t * z)_i / (μ j₀)^t → c j₀ * (C * v j₀)_i ≠ 0
        have htend : Filter.Tendsto
            (fun t : ℕ => C.mulVec ((A ^ t).mulVec z) i / (μ j₀) ^ t)
            Filter.atTop (nhds (c j₀ * C.mulVec (v j₀) i)) := by
          have hformula : ∀ t : ℕ,
              C.mulVec ((A ^ t).mulVec z) i / (μ j₀) ^ t =
                c j₀ * C.mulVec (v j₀) i +
                ∑ j ∈ S.erase j₀, c j * C.mulVec (v j) i * (μ j / μ j₀) ^ t := by
            intro t
            have hmv : C.mulVec ((A ^ t).mulVec z) i =
                ∑ j ∈ S, c j * (μ j) ^ t * C.mulVec (v j) i := by
              rw [hz_eq]
              have hsum : ∀ (T : Finset (Fin n)),
                  C.mulVec ((A ^ t).mulVec (∑ j ∈ T, c j • v j)) i =
                    ∑ j ∈ T, c j * (μ j) ^ t * C.mulVec (v j) i := by
                intro T; induction T using Finset.induction with
                | empty => simp [Matrix.mulVec_zero]
                | insert a u ha ihu =>
                  rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, Matrix.mulVec_add,
                      Pi.add_apply, Matrix.mulVec_smul, hv_pow a t, Matrix.mulVec_smul, Matrix.mulVec_smul,
                      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ihu]; ring
              rw [hsum Finset.univ]
              symm; refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
              have hcj0 : c j = 0 := by
                by_contra hnz; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩)
              rw [hcj0, zero_mul, zero_mul]
            rw [hmv, ← Finset.add_sum_erase _ _ hj₀S, add_div, Finset.sum_div]
            have hpowne : (μ j₀) ^ t ≠ 0 := pow_ne_zero t hμ0_ne
            congr 1
            · field_simp
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [div_pow]; field_simp
          simp_rw [hformula]
          have hsum_zero : Filter.Tendsto
              (fun t : ℕ => ∑ j ∈ S.erase j₀, c j * C.mulVec (v j) i * (μ j / μ j₀) ^ t)
              Filter.atTop (nhds 0) := by
            have h0 : (0 : ℝ) = ∑ _j ∈ S.erase j₀, (0 : ℝ) := by simp
            rw [h0]
            refine tendsto_sum_finset (S.erase j₀) _ (fun _ => 0) fun j hj => ?_
            have hratio : |μ j / μ j₀| < 1 := by
              rw [abs_div, div_lt_one hμ0_pos]; exact hlt_abs j hj
            have hp : Filter.Tendsto (fun t : ℕ => (μ j / μ j₀) ^ t) Filter.atTop (nhds 0) :=
              tendsto_pow_atTop_nhds_zero_of_abs_lt_one hratio
            simpa using hp.const_mul (c j * C.mulVec (v j) i)
          simpa using hsum_zero.const_add (c j₀ * C.mulVec (v j₀) i)
        have hlim_ne : c j₀ * C.mulVec (v j₀) i ≠ 0 := mul_ne_zero hcj₀ hvi_ne
        have hev := htend.eventually_ne hlim_ne
        rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
        have hnz : C.mulVec ((A ^ N).mulVec z) i ≠ 0 := fun h0 => hN N le_rfl (by simp [h0])
        exact cayley_hamilton_supp_subset A C z N (mem_vecSupp.mpr hnz)
    exact lt_of_lt_of_le (heig_supp (μ j₀) (v j₀) (hv_ne j₀) (hv_eig j₀)) (Finset.card_le_card hsupp_sub)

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

-- Proof of claim_10 (Theorem 1: separation of estimation and control)
theorem prove_claim_10 : claim_10 := by
  intro n m p q hn A B C Klaw κ α hκ hα0 hα1 hspec hstab
  by_contra hnot
  rw [prove_claim_2 n p n q A C hn] at hnot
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

end Audit.A6806
