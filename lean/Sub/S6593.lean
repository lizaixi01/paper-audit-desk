import Audit.A4292

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6593

open Audit.A4292
open Friedman0405020LateReadback Friedman0405020WalkReadback Friedman0405020TangleReadback
open Friedman0405020PolynomialReadback
open scoped BigOperators Matrix Polynomial Topology
open Classical

-- ============================================================
-- Part 1: Spectral Moment Lower Bound at s = 2, k = 2
-- ============================================================

private lemma trace_adj_sq_eq_sum_eig_sq {n : ℕ} {E : Type} [Fintype E]
    (G : PairedGraph (Fin n) E) :
    Matrix.trace (adjacency G * adjacency G) =
      ∑ i : Fin n, (sortedSpectrum G i) ^ 2 := by
  let A := adjacency G
  have hA : A.IsHermitian := adjacencyHermitian G
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hA.eigenvalues
  have hspec : A = U * D * star U := by
    simpa [A, U, D, Function.comp_def] using hA.spectral_theorem
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have htr : Matrix.trace (A * A) = ∑ j : Fin n, (hA.eigenvalues j) ^ 2 := by
    calc Matrix.trace (A * A)
        = Matrix.trace ((U * D * star U) * (U * D * star U)) := by rw [hspec]
      _ = Matrix.trace (U * (D * (star U * U) * D) * star U) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (U * (D * D) * star U) := by rw [hUU, Matrix.mul_one]
      _ = Matrix.trace (star U * (U * (D * D))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((star U * U) * (D * D)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (D * D) := by rw [hUU, Matrix.one_mul]
      _ = ∑ j : Fin n, (hA.eigenvalues j) ^ 2 := by
            simp [D, Matrix.trace, Matrix.diag, Matrix.diagonal_mul_diagonal, sq]
  rw [htr]
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (by simp)
  let σ : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans e
  have hperm : ∀ i : Fin n, sortedSpectrum G i = hA.eigenvalues (σ i) := by
    intro i
    change hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) =
      hA.eigenvalues₀ (e.symm (e (Fin.cast (Fintype.card_fin n).symm i)))
    rw [Equiv.symm_apply_apply]
  have hsum : ∑ i : Fin n, (sortedSpectrum G i) ^ 2 = ∑ i : Fin n, (hA.eigenvalues (σ i)) ^ 2 := by
    apply Finset.sum_congr rfl; intro i _; rw [hperm i]
  rw [hsum]
  exact (Equiv.sum_comp σ (fun j => (hA.eigenvalues j) ^ 2)).symm

private lemma trace_adj_sq_ge_four_mul {n : ℕ} (p : Fin 2 → Equiv.Perm (Fin n)) :
    4 * (n : ℝ) ≤ Matrix.trace (adjacency (permutationGraph p) * adjacency (permutationGraph p)) := by
  let G := permutationGraph p
  have hsym : ∀ u v : Fin n, adjacency G v u = adjacency G u v := by
    intro u v
    have hH := congrFun (congrFun (adjacencyHermitian G) u) v
    simpa [Matrix.conjTranspose_apply] using hH
  have htr : Matrix.trace (adjacency G * adjacency G) =
      ∑ u : Fin n, ∑ v : Fin n, (adjacency G u v) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    rw [hsym u v, sq]
  rw [htr]
  have hrow : ∀ u : Fin n, (4 : ℝ) ≤ ∑ v : Fin n, (adjacency G u v) ^ 2 := by
    intro u
    have hle : ∑ v : Fin n, adjacency G u v ≤ ∑ v : Fin n, (adjacency G u v) ^ 2 := by
      apply Finset.sum_le_sum; intro v _
      unfold adjacency
      have hnat_sq : ∀ m : ℕ, (m : ℝ) ≤ (m : ℝ) ^ 2 := fun m => by
        have h1 : m ≤ m * m := Nat.le_mul_self m
        have h2 : (m : ℝ) ≤ (m : ℝ) * (m : ℝ) := by exact_mod_cast h1
        simpa [sq] using h2
      exact hnat_sq _
    have hsum_row : ∑ v : Fin n, adjacency G u v = 4 := by
      have hcard : ∑ v : Fin n, ((outgoing G u).filter fun e => G.target e = v).card =
          (outgoing G u).card := by
        simpa using Finset.sum_card_fiberwise_eq_card_filter (outgoing G u)
          (Finset.univ : Finset (Fin n)) G.target
      have hreg : (outgoing G u).card = 4 := permutationsRegular p u
      have hcast : (∑ v : Fin n, (((outgoing G u).filter fun e => G.target e = v).card : ℝ)) = 4 := by
        exact_mod_cast hcard.trans hreg
      rw [← hcast]
      apply Finset.sum_congr rfl; intro v _
      unfold adjacency
      congr 2; ext e; simp
    linarith
  calc 4 * (n : ℝ)
      = ∑ _u : Fin n, (4 : ℝ) := by simp [mul_comm]
    _ ≤ ∑ u : Fin n, ∑ v : Fin n, (adjacency G u v) ^ 2 := Finset.sum_le_sum (fun u _ => hrow u)

private lemma spectralMoment_two_ge {n : ℕ} (hn : 0 < n) :
    4 * (n : ℝ) - 16 ≤ spectralMoment 2 n 2 := by
  unfold spectralMoment
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin 2 → Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin 2 → Equiv.Perm (Fin n))
  rw [le_div_iff₀ hcard_pos]
  have hterm : ∀ p : Fin 2 → Equiv.Perm (Fin n),
      4 * (n : ℝ) - 16 ≤ ∑ i : Fin n, if 0 < i.val then (sortedSpectrum (permutationGraph p) i) ^ 2 else 0 := by
    intro p
    let G := permutationGraph p
    have hsplit : (∑ i : Fin n, (sortedSpectrum G i) ^ 2) =
        (sortedSpectrum G ⟨0, hn⟩) ^ 2 +
        ∑ i : Fin n, if 0 < i.val then (sortedSpectrum G i) ^ 2 else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
      congr 1
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext i
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
          ne_eq, Fin.ext_iff, Fin.val_mk]
        omega
      · intro i _; rfl
    have htr_ge : 4 * (n : ℝ) ≤ ∑ i : Fin n, (sortedSpectrum G i) ^ 2 := by
      rw [← trace_adj_sq_eq_sum_eig_sq G]
      exact trace_adj_sq_ge_four_mul p
    have hlam0 : (sortedSpectrum G ⟨0, hn⟩) ^ 2 ≤ 16 := by
      have habs : |sortedSpectrum G ⟨0, hn⟩| ≤ 4 := by
        simpa using regularAdjacencyBound G (permutationsRegular p) ⟨0, hn⟩
      nlinarith [abs_le.mp habs]
    linarith
  calc (4 * (n : ℝ) - 16) * (Fintype.card (Fin 2 → Equiv.Perm (Fin n)) : ℝ)
      = ∑ _p : Fin 2 → Equiv.Perm (Fin n), (4 * (n : ℝ) - 16) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p : Fin 2 → Equiv.Perm (Fin n),
          ∑ i : Fin n, if 0 < i.val then (sortedSpectrum (permutationGraph p) i) ^ 2 else 0 :=
          Finset.sum_le_sum (fun p _ => hterm p)

-- ============================================================
-- Part 2: Counting Irreducible Words & Order-0 Structure
-- ============================================================

private lemma letter_reverse_ne (a : Letter 2) : a ≠ a.reverse := by
  intro h
  have hb := congrArg Prod.snd h
  cases h2 : a.2 <;> simp [Letter.reverse, h2] at hb

private lemma letter_reverse_invol (a : Letter 2) : a.reverse.reverse = a := by
  cases a with | mk j b => cases b <;> rfl

private lemma card_letter_ne_rev (a : Letter 2) :
    ((Finset.univ : Finset (Letter 2)).filter (fun b => b ≠ a.reverse)).card = 3 := by
  have hcard : (Finset.univ : Finset (Letter 2)).card = 4 := by decide
  have h1 : ((Finset.univ : Finset (Letter 2)).filter (fun b => b ≠ a.reverse)) =
      Finset.univ.erase a.reverse := by
    ext b; simp [Finset.mem_erase]
  rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), hcard]

private lemma card_irreducible_words : ∀ k : ℕ, 0 < k →
    ((Finset.univ : Finset (Word 2 k)).filter irreducible).card = 4 * 3 ^ (k - 1) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hall : (Finset.univ : Finset (Word 2 1)).filter irreducible = Finset.univ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro i j hij
        omega
      rw [hall]
      decide
    | succ r =>
      have hih := ih (Nat.succ_pos r)
      let prev := (Finset.univ : Finset (Word 2 (r + 1))).filter irreducible
      let fib : Word 2 (r + 1) → Finset (Letter 2) := fun u =>
        Finset.univ.filter (fun b => b ≠ (u (Fin.last r)).reverse)
      let cur := (Finset.univ : Finset (Word 2 (r + 2))).filter irreducible
      have hbij : cur.card = (prev.sigma fib).card := by
        apply Finset.card_bij (fun w _ => ⟨Fin.init w, w (Fin.last (r + 1))⟩)
        · intro w hw
          have hirr : irreducible w := (Finset.mem_filter.mp hw).2
          rw [Finset.mem_sigma]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          · intro i j hij
            exact hirr i.castSucc j.castSucc hij
          · exact hirr ⟨r, by omega⟩ (Fin.last (r + 1)) rfl
        · intro w₁ _ w₂ _ heq
          have h1 : Fin.init w₁ = Fin.init w₂ := congrArg Sigma.fst heq
          have h2 : w₁ (Fin.last (r + 1)) = w₂ (Fin.last (r + 1)) := by
            have := eq_of_heq (Sigma.mk.inj heq).2
            exact this
          funext i
          by_cases hi : i.val < r + 1
          · have := congrFun h1 ⟨i.val, hi⟩
            simpa [Fin.init] using this
          · have := i.isLt
            have hlast : i = Fin.last (r + 1) := Fin.ext (by simp; omega)
            rw [hlast, h2]
        · rintro ⟨u, b⟩ hmem
          rw [Finset.mem_sigma] at hmem
          have hu : irreducible u := (Finset.mem_filter.mp hmem.1).2
          have hb : b ≠ (u (Fin.last r)).reverse := (Finset.mem_filter.mp hmem.2).2
          refine ⟨Fin.snoc (α := fun _ => Letter 2) u b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro i j hij
            by_cases hj : j.val < r + 1
            · have hi : i.val < r + 1 := by omega
              have hi_eq : i = (⟨i.val, hi⟩ : Fin (r + 1)).castSucc := Fin.ext rfl
              have hj_eq : j = (⟨j.val, hj⟩ : Fin (r + 1)).castSucc := Fin.ext rfl
              rw [hi_eq, hj_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hu ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
            · have := j.isLt
              have hjlast : j = Fin.last (r + 1) := Fin.ext (by simp; omega)
              have hi_eq : i = (Fin.last r).castSucc := Fin.ext (by simp; omega)
              rw [hi_eq, hjlast, Fin.snoc_castSucc, Fin.snoc_last]
              exact hb
          · apply Sigma.ext
            · simp [Fin.init_snoc]
            · simp [Fin.snoc_last]
      rw [hbij, Finset.card_sigma]
      have hfib : ∀ u ∈ prev, (fib u).card = 3 := fun u _ => card_letter_ne_rev _
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hih]
      simp [pow_succ, mul_assoc, mul_comm, mul_left_comm]

private lemma edgeKey_eq_cases {s k : ℕ} {x : WalkPair s (k + 1) k}
    {p : Fin s → Equiv.Perm (Fin (k + 1))} (hp : walkConstraints24 p x)
    {c a : Fin k} (h : edgeKey24 x c = edgeKey24 x a) :
    ((x.1 a = x.1 c ∧ x.2 a.castSucc = x.2 c.castSucc ∧ x.2 a.succ = x.2 c.succ) ∨
     (x.1 a = (x.1 c).reverse ∧ x.2 a.castSucc = x.2 c.succ ∧ x.2 a.succ = x.2 c.castSucc)) := by
  have h' : (x.1 c).1 = (x.1 a).1 ∧ source x.1 x.2 c = source x.1 x.2 a := by
    simpa [edgeKey24] using h
  have h1 : (x.1 c).1 = (x.1 a).1 := h'.1
  have hS : source x.1 x.2 c = source x.1 x.2 a := h'.2
  have hT : target x.1 x.2 c = target x.1 x.2 a := by
    have hc := hp c; have ha := hp a
    rw [h1, hS] at hc
    exact hc.symm.trans ha
  cases hbc : (x.1 c).2 <;> cases hba : (x.1 a).2
  · left
    refine ⟨Prod.ext h1.symm (by rw [hbc, hba]), ?_, ?_⟩
    · simpa [source, hbc, hba] using hS.symm
    · simpa [target, hbc, hba] using hT.symm
  · right
    refine ⟨Prod.ext h1.symm (by simp [Letter.reverse, hbc, hba]), ?_, ?_⟩
    · simpa [target, source, hbc, hba] using hT.symm
    · simpa [source, target, hbc, hba] using hS.symm
  · right
    refine ⟨Prod.ext h1.symm (by simp [Letter.reverse, hbc, hba]), ?_, ?_⟩
    · simpa [source, target, hbc, hba] using hS.symm
    · simpa [target, source, hbc, hba] using hT.symm
  · left
    refine ⟨Prod.ext h1.symm (by rw [hbc, hba]), ?_, ?_⟩
    · simpa [target, hbc, hba] using hT.symm
    · simpa [source, hbc, hba] using hS.symm

-- Construct a Perm on Fin n extending a bijection between two finsets via injective src/tgt on A
private lemma exists_perm_of_injOn {n : ℕ} {α : Type*} [DecidableEq α]
    (A : Finset α) (f g : α → Fin n)
    (hf : Set.InjOn f A) (hg : Set.InjOn g A) :
    ∃ p : Equiv.Perm (Fin n), ∀ i ∈ A, p (f i) = g i := by
  let S : Finset (Fin n) := A.image f
  let T : Finset (Fin n) := A.image g
  have hSc : S.card = A.card := Finset.card_image_of_injOn hf
  have hTc : T.card = A.card := Finset.card_image_of_injOn hg
  have hST : S.card = T.card := hSc.trans hTc.symm
  have hcompl : Fintype.card {x : Fin n // x ∉ S} = Fintype.card {x : Fin n // x ∉ T} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hST]
  let eOut : {x : Fin n // x ∉ S} ≃ {x : Fin n // x ∉ T} := Fintype.equivOfCardEq hcompl
  have hInF : ∀ x : {x : Fin n // x ∈ S}, ∃ i : α, i ∈ A ∧ f i = x.1 := fun x =>
    Finset.mem_image.mp x.2
  have hInG : ∀ y : {y : Fin n // y ∈ T}, ∃ i : α, i ∈ A ∧ g i = y.1 := fun y =>
    Finset.mem_image.mp y.2
  let eIn : {x : Fin n // x ∈ S} ≃ {y : Fin n // y ∈ T} := {
    toFun := fun x => ⟨g (hInF x).choose, Finset.mem_image.mpr ⟨_, (hInF x).choose_spec.1, rfl⟩⟩
    invFun := fun y => ⟨f (hInG y).choose, Finset.mem_image.mpr ⟨_, (hInG y).choose_spec.1, rfl⟩⟩
    left_inv := fun x => by
      apply Subtype.ext
      dsimp only
      have hx := (hInF x).choose_spec
      have hy := (hInG ⟨g (hInF x).choose, Finset.mem_image.mpr ⟨_, hx.1, rfl⟩⟩).choose_spec
      have heq : (hInG ⟨g (hInF x).choose, Finset.mem_image.mpr ⟨_, hx.1, rfl⟩⟩).choose =
          (hInF x).choose := hg hy.1 hx.1 hy.2
      rw [heq, hx.2]
    right_inv := fun y => by
      apply Subtype.ext
      dsimp only
      have hy := (hInG y).choose_spec
      have hx := (hInF ⟨f (hInG y).choose, Finset.mem_image.mpr ⟨_, hy.1, rfl⟩⟩).choose_spec
      have heq : (hInF ⟨f (hInG y).choose, Finset.mem_image.mpr ⟨_, hy.1, rfl⟩⟩).choose =
          (hInG y).choose := hf hx.1 hy.1 hx.2
      rw [heq, hy.2]
  }
  let p : Equiv.Perm (Fin n) := {
    toFun := fun x => if hx : x ∈ S then (eIn ⟨x, hx⟩).1 else (eOut ⟨x, hx⟩).1
    invFun := fun y => if hy : y ∈ T then (eIn.symm ⟨y, hy⟩).1 else (eOut.symm ⟨y, hy⟩).1
    left_inv := fun x => by
      dsimp only
      by_cases hx : x ∈ S
      · rw [dif_pos hx, dif_pos (eIn ⟨x, hx⟩).2]
        simpa using congrArg Subtype.val (eIn.symm_apply_apply ⟨x, hx⟩)
      · rw [dif_neg hx, dif_neg (eOut ⟨x, hx⟩).2]
        simpa using congrArg Subtype.val (eOut.symm_apply_apply ⟨x, hx⟩)
    right_inv := fun y => by
      dsimp only
      by_cases hy : y ∈ T
      · rw [dif_pos hy, dif_pos (eIn.symm ⟨y, hy⟩).2]
        simpa using congrArg Subtype.val (eIn.apply_symm_apply ⟨y, hy⟩)
      · rw [dif_neg hy, dif_neg (eOut.symm ⟨y, hy⟩).2]
        simpa using congrArg Subtype.val (eOut.apply_symm_apply ⟨y, hy⟩)
  }
  refine ⟨p, fun i hiA => ?_⟩
  have hmem : f i ∈ S := Finset.mem_image.mpr ⟨i, hiA, rfl⟩
  simp only [p, Equiv.coe_fn_mk, dif_pos hmem, eIn]
  have heq : (hInF ⟨f i, hmem⟩).choose = i :=
    hf (hInF ⟨f i, hmem⟩).choose_spec.1 hiA (hInF ⟨f i, hmem⟩).choose_spec.2
  rw [heq]

-- Canonical stem length and itinerary for any irreducible word w of length k > 0
private lemma exists_stemLen {k : ℕ} (hk : 0 < k) (w : Word 2 k) (hw : irreducible w) :
    ∃ a : ℕ, ∃ _ : 2 * a < k, w ⟨a, by omega⟩ ≠ (w ⟨k - 1 - a, by omega⟩).reverse := by
  by_cases hodd : k % 2 = 1
  · refine ⟨k / 2, by omega, ?_⟩
    have heq : k - 1 - k / 2 = k / 2 := by omega
    have : (⟨k - 1 - k / 2, by omega⟩ : Fin k) = ⟨k / 2, by omega⟩ := Fin.ext heq
    rw [this]
    exact letter_reverse_ne _
  · refine ⟨k / 2 - 1, by omega, ?_⟩
    have h1 : k - 1 - (k / 2 - 1) = (k / 2 - 1) + 1 := by omega
    intro hrev
    have hrev' : w ⟨k - 1 - (k / 2 - 1), by omega⟩ = (w ⟨k / 2 - 1, by omega⟩).reverse := by
      rw [hrev, letter_reverse_invol]
    exact hw ⟨k / 2 - 1, by omega⟩ ⟨k - 1 - (k / 2 - 1), by omega⟩ h1 hrev'

private noncomputable def stemLen {k : ℕ} (hk : 0 < k) (w : Word 2 k) (hw : irreducible w) : ℕ :=
  Nat.find (exists_stemLen hk w hw)

private lemma stemLen_lt {k : ℕ} (hk : 0 < k) (w : Word 2 k) (hw : irreducible w) :
    2 * stemLen hk w hw < k :=
  (Nat.find_spec (exists_stemLen hk w hw)).1

private lemma stemLen_spec {k : ℕ} (hk : 0 < k) (w : Word 2 k) (hw : irreducible w) :
    let a := stemLen hk w hw
    2 * a < k ∧
    (∀ ha : 2 * a < k, w ⟨a, by omega⟩ ≠ (w ⟨k - 1 - a, by omega⟩).reverse) ∧
    ∀ u : ℕ, ∀ hu : u < a,
      w ⟨u, by have := stemLen_lt hk w hw; omega⟩ =
        (w ⟨k - 1 - u, by have := stemLen_lt hk w hw; omega⟩).reverse := by
  have hspec := Nat.find_spec (exists_stemLen hk w hw)
  refine ⟨hspec.1, fun _ => hspec.2, fun u hu => ?_⟩
  by_contra hne
  exact Nat.find_min (exists_stemLen hk w hw) hu ⟨by have := stemLen_lt hk w hw; omega, hne⟩

private noncomputable def canonIt {k : ℕ} (hk : 0 < k) (w : Word 2 k) (hw : irreducible w) :
    Itinerary (k + 1) k :=
  fun u =>
    let a := stemLen hk w hw
    if _ : u.val < k - a then u else ⟨k - u.val, by have := u.isLt; omega⟩

private lemma canonIt_mem_S {k : ℕ} (hk : 0 < k) (w : Word 2 k) (hw : irreducible w) :
    let t := canonIt hk w hw
    walkFeasible w t ∧ t 0 = t (Fin.last k) ∧ initialNaming t ∧ order w t = 0 := by
  let a := stemLen hk w hw
  have hspec := stemLen_spec hk w hw
  have ha2 : 2 * a < k := hspec.1
  have hneq : w ⟨a, by omega⟩ ≠ (w ⟨k - 1 - a, by omega⟩).reverse := hspec.2.1 ha2
  have hrev : ∀ u : ℕ, (hu : u < a) → w ⟨u, by omega⟩ = (w ⟨k - 1 - u, by omega⟩).reverse :=
    hspec.2.2
  let t : Itinerary (k + 1) k := canonIt hk w hw
  have ht_lt : ∀ u : Fin (k + 1), u.val < k - a → (t u).val = u.val := fun u hu => by
    dsimp [t, canonIt]; rw [if_pos hu]
  have ht_ge : ∀ u : Fin (k + 1), k - a ≤ u.val → (t u).val = k - u.val := fun u hu => by
    dsimp [t, canonIt]; rw [if_neg (by omega)]
  have hclosed : t 0 = t (Fin.last k) := by
    apply Fin.ext
    rw [ht_lt 0 (by simp; omega), ht_ge (Fin.last k) (by simp)]
    simp
  have hinit : initialNaming t := by
    intro i v hv
    have hv_lt := v.isLt
    have hi_lt := i.isLt
    by_cases hi : i.val < k - a
    · rw [ht_lt i hi] at hv
      refine ⟨v, Fin.mk_le_mk.mpr (le_of_lt hv), Fin.ext ?_⟩
      exact ht_lt v (by omega)
    · rw [ht_ge i (by omega)] at hv
      refine ⟨v, Fin.mk_le_mk.mpr (by omega), Fin.ext ?_⟩
      exact ht_lt v (by omega)
  have hvisited : visited t = k - a := by
    have himg : Finset.univ.image t = Finset.univ.filter (fun v : Fin (k + 1) => v.val < k - a) := by
      ext v
      have hv_lt := v.isLt
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨u, rfl⟩
        have hu_lt := u.isLt
        by_cases hu : u.val < k - a
        · rw [ht_lt u hu]; exact hu
        · rw [ht_ge u (by omega)]; omega
      · intro hv
        exact ⟨v, Fin.ext (ht_lt v hv)⟩
    rw [visited, himg]
    have hcard : (Finset.univ.filter (fun v : Fin (k + 1) => v.val < k - a)).card =
        (Finset.univ : Finset (Fin (k - a))).card := by
      apply Finset.card_bij (fun (v : Fin (k + 1)) hv => (⟨v.val, (Finset.mem_filter.mp hv).2⟩ : Fin (k - a)))
      · intro _ _; exact Finset.mem_univ _
      · intro v₁ _ v₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro y _
        exact ⟨⟨y.val, by have := y.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, rfl⟩
    simpa using hcard
  -- Reverse-step symmetry: for i ≥ k - a, step i has identical gen, source, target as step k - 1 - i
  have hstep_sym : ∀ i : Fin k, k - a ≤ i.val →
      (w i).1 = (w ⟨k - 1 - i.val, by omega⟩).1 ∧
      source w t i = source w t ⟨k - 1 - i.val, by omega⟩ ∧
      target w t i = target w t ⟨k - 1 - i.val, by omega⟩ := by
    intro i hi
    have hi_lt := i.isLt
    have hu : k - 1 - i.val < a := by omega
    have hw_eq : w i = (w ⟨k - 1 - i.val, by omega⟩).reverse := by
      have h1 := hrev (k - 1 - i.val) hu
      have hidx : (⟨k - 1 - (k - 1 - i.val), by omega⟩ : Fin k) = i := Fin.ext (by simp; omega)
      rw [hidx] at h1
      rw [h1, letter_reverse_invol]
    have h1 : (w i).1 = (w ⟨k - 1 - i.val, by omega⟩).1 := by
      rw [hw_eq]; rfl
    have h2 : (w i).2 = !(w ⟨k - 1 - i.val, by omega⟩).2 := by
      rw [hw_eq]; rfl
    have ht1 : t i.castSucc = t (⟨k - 1 - i.val, by omega⟩ : Fin k).succ := by
      apply Fin.ext
      rw [ht_ge i.castSucc hi, ht_lt _ (by simp; omega)]
      simp; omega
    have ht2 : t i.succ = t (⟨k - 1 - i.val, by omega⟩ : Fin k).castSucc := by
      apply Fin.ext
      rw [ht_ge i.succ (by simp; omega), ht_lt _ (by simp; omega)]
      simp; omega
    refine ⟨h1, ?_, ?_⟩
    · cases hb : (w ⟨k - 1 - i.val, by omega⟩).2 <;> simp [source, h2, hb, ht1, ht2]
    · cases hb : (w ⟨k - 1 - i.val, by omega⟩).2 <;> simp [target, h2, hb, ht1, ht2]
  -- Endpoints of steps i < k - a
  have hstep_pts : ∀ i : Fin k, i.val < k - a →
      (t i.castSucc).val = i.val ∧
      (t i.succ).val = if i.val + 1 = k - a then a else i.val + 1 := by
    intro i hi
    refine ⟨ht_lt i.castSucc hi, ?_⟩
    by_cases hlast : i.val + 1 = k - a
    · rw [if_pos hlast, ht_ge i.succ (by simp; omega)]; simp; omega
    · rw [if_neg hlast, ht_lt i.succ (by simp; omega)]; simp
  -- Core injectivity of source on active steps A_j = {i : Fin k | i < k - a ∧ (w i).1 = j}
  have hsrc_ne : ∀ (i₁ i₂ : Fin k), i₁.val < k - a → i₂.val < k - a → i₁ < i₂ →
      (w i₁).1 = (w i₂).1 → source w t i₁ ≠ source w t i₂ := by
    intro i₁ i₂ hi₁ hi₂ hlt hgen hs
    have h1 := hstep_pts i₁ hi₁
    have h2 := hstep_pts i₂ hi₂
    have h1last : i₁.val + 1 ≠ k - a := by omega
    rw [if_neg h1last] at h1
    have heq := congrArg Fin.val hs
    cases hb₁ : (w i₁).2 <;> cases hb₂ : (w i₂).2 <;>
      simp only [source, hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at heq
    · rw [h1.1, h2.1] at heq; omega
    · rw [h1.1, h2.2] at heq
      split_ifs at heq with h2last
      · have hi1a : i₁ = ⟨a, by omega⟩ := Fin.ext heq
        have hi2e : i₂ = ⟨k - 1 - a, by omega⟩ := Fin.ext (by simp; omega)
        apply hneq
        rw [← hi1a, ← hi2e]
        exact Prod.ext hgen (by simp [Letter.reverse, hb₁, hb₂])
      · omega
    · rw [h1.2, h2.1] at heq
      exact hw i₁ i₂ heq.symm (Prod.ext hgen.symm (by simp [Letter.reverse, hb₁, hb₂]))
    · rw [h1.2, h2.2] at heq
      split_ifs at heq with h2last
      · have hi1 : i₁.val = a - 1 := by omega
        have hi2 : i₂.val = k - 1 - a := by omega
        have hw_rev := hrev (a - 1) (by omega)
        have h_i1_eq : (⟨a - 1, by omega⟩ : Fin k) = i₁ := Fin.ext hi1.symm
        have h_ka_eq : (⟨k - 1 - (a - 1), by omega⟩ : Fin k) = ⟨k - a, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [h_i1_eq, h_ka_eq] at hw_rev
        have hconsec : (⟨k - a, by omega⟩ : Fin k).val = i₂.val + 1 := by simp; omega
        apply hw i₂ ⟨k - a, by omega⟩ hconsec
        have hw2_eq : w i₂ = w i₁ := Prod.ext hgen.symm (by rw [hb₁, hb₂])
        rw [hw2_eq, hw_rev, letter_reverse_invol]
      · omega
  have hsrc_inj : ∀ (j : Fin 2),
      Set.InjOn (source w t) ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < k - a ∧ (w i).1 = j)) := by
    intro j i₁ hi₁ i₂ hi₂ hsrc
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi₁ hi₂
    rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
    · exact absurd hsrc (hsrc_ne i₁ i₂ hi₁.1 hi₂.1 hlt (hi₁.2.trans hi₂.2.symm))
    · exact heq
    · exact absurd hsrc.symm (hsrc_ne i₂ i₁ hi₂.1 hi₁.1 hgt (hi₂.2.trans hi₁.2.symm))
  have htgt_inj : ∀ (j : Fin 2),
      Set.InjOn (target w t) ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < k - a ∧ (w i).1 = j)) := by
    intro j i₁ hi₁ i₂ hi₂ htgt
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi₁ hi₂
    suffices hlt_abs : ∀ (u v : Fin k), u.val < k - a → v.val < k - a → u < v →
        (w u).1 = (w v).1 → target w t u ≠ target w t v by
      rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
      · exact absurd htgt (hlt_abs i₁ i₂ hi₁.1 hi₂.1 hlt (hi₁.2.trans hi₂.2.symm))
      · exact heq
      · exact absurd htgt.symm (hlt_abs i₂ i₁ hi₂.1 hi₁.1 hgt (hi₂.2.trans hi₁.2.symm))
    intro u v hu hv hlt hgen heq_t
    have h1 := hstep_pts u hu
    have h2 := hstep_pts v hv
    have h1last : u.val + 1 ≠ k - a := by omega
    rw [if_neg h1last] at h1
    have hval := congrArg Fin.val heq_t
    cases hbu : (w u).2 <;> cases hbv : (w v).2 <;>
      simp only [target, hbu, hbv, Bool.false_eq_true, ↓reduceIte] at hval
    · -- succ u = succ v
      rw [h1.2, h2.2] at hval
      split_ifs at hval with h2last
      · have hw_rev := hrev (a - 1) (by omega)
        have hu_eq : (⟨a - 1, by omega⟩ : Fin k) = u := Fin.ext (by simp; omega)
        have hka_eq : (⟨k - 1 - (a - 1), by omega⟩ : Fin k) = ⟨k - a, by omega⟩ := Fin.ext (by simp; omega)
        rw [hu_eq, hka_eq] at hw_rev
        apply hw v ⟨k - a, by omega⟩ (by simp; omega)
        have hwv : w v = w u := Prod.ext hgen.symm (by rw [hbu, hbv])
        rw [hwv, hw_rev, letter_reverse_invol]
      · omega
    · -- succ u = castSucc v
      rw [h1.2, h2.1] at hval
      exact hw u v hval.symm (Prod.ext hgen.symm (by simp [Letter.reverse, hbu, hbv]))
    · -- castSucc u = succ v
      rw [h1.1, h2.2] at hval
      split_ifs at hval with h2last
      · have hua : u = ⟨a, by omega⟩ := Fin.ext hval
        have hve : v = ⟨k - 1 - a, by omega⟩ := Fin.ext (by simp; omega)
        apply hneq
        rw [← hua, ← hve]
        exact Prod.ext hgen (by simp [Letter.reverse, hbu, hbv])
      · omega
    · -- castSucc u = castSucc v
      rw [h1.1, h2.1] at hval; omega
  have hfeas : walkFeasible w t := by
    have hex : ∀ j : Fin 2, ∃ pj : Equiv.Perm (Fin (k + 1)),
        ∀ i : Fin k, i.val < k - a → (w i).1 = j → pj (source w t i) = target w t i := by
      intro j
      obtain ⟨pj, hpj⟩ := exists_perm_of_injOn
        ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < k - a ∧ (w i).1 = j))
        (source w t) (target w t) (hsrc_inj j) (htgt_inj j)
      exact ⟨pj, fun i hi hgen => hpj i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hgen⟩)⟩
    choose p hp using hex
    refine ⟨p, fun i => ?_⟩
    by_cases hi : i.val < k - a
    · exact hp (w i).1 i hi rfl
    · obtain ⟨hg, hs, ht'⟩ := hstep_sym i (by omega)
      rw [hg, hs, ht']
      exact hp _ ⟨k - 1 - i.val, by omega⟩ (by simp; omega) rfl
  have hforced : forced w t = k - a := by
    have hpres : ∀ j : Fin 2, prescribed w t j =
        ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < k - a ∧ (w i).1 = j)).card := by
      intro j
      unfold prescribed
      have himg : (stepPositions w j).image (source w t) =
          ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < k - a ∧ (w i).1 = j)).image (source w t) := by
        ext v
        simp only [Finset.mem_image, stepPositions, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hgi, rfl⟩
          by_cases hi : i.val < k - a
          · exact ⟨i, ⟨hi, hgi⟩, rfl⟩
          · obtain ⟨hg, hs, _⟩ := hstep_sym i (by omega)
            exact ⟨⟨k - 1 - i.val, by omega⟩, ⟨by simp; omega, hg.symm.trans hgi⟩, hs.symm⟩
        · rintro ⟨i, ⟨_, hgi⟩, rfl⟩
          exact ⟨i, hgi, rfl⟩
      rw [himg, Finset.card_image_of_injOn (hsrc_inj j)]
    unfold forced
    rw [Finset.sum_congr rfl (fun j _ => hpres j)]
    have hsum : (∑ j : Fin 2, ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < k - a ∧ (w i).1 = j)).card) =
        ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < k - a)).card := by
      have h1 := Finset.sum_card_fiberwise_eq_card_filter
        ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < k - a))
        (Finset.univ : Finset (Fin 2)) (fun i => (w i).1)
      have h2 : ∀ j : Fin 2,
          (((Finset.univ : Finset (Fin k)).filter (fun i => i.val < k - a)).filter (fun i => (w i).1 = j)) =
          (Finset.univ : Finset (Fin k)).filter (fun i => i.val < k - a ∧ (w i).1 = j) := by
        intro j; ext i; simp [Finset.mem_filter]
      simpa only [h2, Finset.mem_univ, Finset.filter_true] using h1
    rw [hsum]
    have hcard : ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < k - a)).card =
        (Finset.univ : Finset (Fin (k - a))).card := by
      apply Finset.card_bij (fun (i : Fin k) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (k - a)))
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro y _
        exact ⟨⟨y.val, by have := y.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, rfl⟩
    simpa using hcard
  refine ⟨hfeas, hclosed, hinit, ?_⟩
  unfold order
  rw [hforced, hvisited, sub_self]

-- ============================================================
-- Part 3: Classification of ALL Order-0 Walks (Steps A, B, C)
-- ============================================================

private lemma coinc_card_eq_one {k : ℕ} {x : WalkPair 2 (k + 1) k}
    {p : Fin 2 → Equiv.Perm (Fin (k + 1))} (hp : walkConstraints24 p x)
    (hord : order x.1 x.2 = 0) :
    (coincidences58 x).card = 1 := by
  have hC := Finset.card_sdiff_add_card_eq_card (freshForNew58 hp)
  have hV := countNewVertices58 x.2
  have hE := countEdgeKeys58 x
  change (forced x.1 x.2 : ℤ) - (visited x.2 : ℤ) = 0 at hord
  change (coincidences58 x).card + (newVertices58 x.2).card = (reps24 (edgeKey24 x)).card at hC
  omega

private lemma order_zero_steps_AB {k : ℕ} {x : WalkPair 2 (k + 1) k}
    {p : Fin 2 → Equiv.Perm (Fin (k + 1))} (hp : walkConstraints24 p x)
    (hirr : irreducible x.1) (hclosed : x.2 0 = x.2 (Fin.last k))
    (hinit : initialNaming x.2)
    {i₀ : Fin k} (hcoinc : coincidences58 x = {i₀}) :
    (∀ u : Fin (k + 1), u.val ≤ i₀.val → x.2 u = u) ∧
    (∀ a : Fin k, i₀ < a → ∃ c : Fin k, c ≤ i₀ ∧ edgeKey24 x c = edgeKey24 x a) := by
  -- Step A: every step a < i₀ is a fresh edge and fresh vertex
  have hbefore : ∀ a : Fin k, a < i₀ → a ∈ reps24 (edgeKey24 x) ∧ a ∈ newVertices58 x.2 := by
    suffices ∀ m : ℕ, ∀ (a : Fin k), a.val = m → a < i₀ →
        a ∈ reps24 (edgeKey24 x) ∧ a ∈ newVertices58 x.2 from fun a ha => this a.val a rfl ha
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro a hm ha_lt
      have ih' : ∀ c : Fin k, c < a → c < i₀ → c ∈ reps24 (edgeKey24 x) ∧ c ∈ newVertices58 x.2 :=
        fun c hca hci => ih c.val (by change c.val < a.val at hca; omega) c rfl hci
      have hdist : ∀ u v : Fin (k + 1), u < v → v ≤ a.castSucc → x.2 u ≠ x.2 v := by
        intro u v huv hv_le heq
        have hv_pos : 0 < v.val := by omega
        have ha_lt_k := a.isLt
        let c : Fin k := ⟨v.val - 1, by change v.val ≤ a.val at hv_le; omega⟩
        have hc_lt : c < a := by change v.val - 1 < a.val; change v.val ≤ a.val at hv_le; omega
        have hc_new : c ∈ newVertices58 x.2 := (ih' c hc_lt (hc_lt.trans ha_lt)).2
        have hfirst : first24 x.2 c.succ = c.succ := (Finset.mem_filter.mp hc_new).2
        have hcsucc : c.succ = v := Fin.ext (by simp [c]; omega)
        rw [hcsucc] at hfirst
        exact (firstIff58 x.2 v).mp hfirst ⟨u, huv, heq⟩
      have hrep : a ∈ reps24 (edgeKey24 x) := by
        rw [memReps58, firstIff58]
        rintro ⟨b, hba, hkey⟩
        rcases edgeKey_eq_cases hp hkey with ⟨_, hcs, _⟩ | ⟨hrev, hcs, _⟩
        · exact hdist b.castSucc a.castSucc (by change b.val < a.val; exact hba) le_rfl hcs.symm
        · have hle : b.succ ≤ a.castSucc := by change b.val + 1 ≤ a.val; exact hba
          by_cases heq_idx : b.succ = a.castSucc
          · have hval : a.val = b.val + 1 := (congrArg Fin.val heq_idx).symm
            exact hirr b a hval hrev
          · exact hdist b.succ a.castSucc (lt_of_le_of_ne hle heq_idx) le_rfl hcs.symm
      have hnew : a ∈ newVertices58 x.2 := by
        by_contra hnot
        have hmem : a ∈ coincidences58 x := Finset.mem_sdiff.mpr ⟨hrep, hnot⟩
        rw [hcoinc, Finset.mem_singleton] at hmem
        exact (ne_of_lt ha_lt) hmem
      exact ⟨hrep, hnew⟩
  -- Clean strong-induction proof of x.2 u = u for all u ≤ i₀
  have hprefix' : ∀ u : Fin (k + 1), u.val ≤ i₀.val → x.2 u = u := by
    suffices ∀ m : ℕ, ∀ (u : Fin (k + 1)), u.val = m → u.val ≤ i₀.val → x.2 u = u from
      fun u hu => this u.val u rfl hu
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro u hm hu_le
      have ih' : ∀ j : Fin (k + 1), j < u → j.val ≤ i₀.val → x.2 j = j :=
        fun j hju hji => ih j.val (by change j.val < u.val at hju; omega) j rfl hji
      have hi0_lt := i₀.isLt
      by_cases hu0 : u.val = 0
      · have hu_eq : u = 0 := Fin.ext hu0
        rw [hu_eq]; exact firstVertex58 hinit
      · let a : Fin k := ⟨u.val - 1, by omega⟩
        have ha_lt : a < i₀ := by change u.val - 1 < i₀.val; omega
        have hasucc : a.succ = u := Fin.ext (by simp [a]; omega)
        have hfirst : first24 x.2 u = u := by
          rw [← hasucc]; exact (Finset.mem_filter.mp (hbefore a ha_lt).2).2
        have hne_prev : ∀ j : Fin (k + 1), j < u → x.2 j ≠ x.2 u := fun j hj hEq =>
          (firstIff58 x.2 u).mp hfirst ⟨j, hj, hEq⟩
        apply Fin.ext
        apply le_antisymm
        · by_contra hgt
          have hlt : u.val < (x.2 u).val := by omega
          obtain ⟨j, hju, hjv⟩ := hinit u u hlt
          by_cases heq : j = u
          · rw [heq] at hjv; exact (ne_of_gt hlt) (congrArg Fin.val hjv)
          · have hj_lt : j < u := lt_of_le_of_ne hju heq
            have hj_eq : x.2 j = j := ih' j hj_lt (by change j.val < u.val at hj_lt; omega)
            rw [hj_eq] at hjv
            exact (ne_of_lt hj_lt) hjv
        · by_contra hlt
          have hlt' : (x.2 u).val < u.val := by omega
          have hj_lt : x.2 u < u := hlt'
          have hj_eq : x.2 (x.2 u) = x.2 u := ih' (x.2 u) hj_lt (by omega)
          exact hne_prev (x.2 u) hj_lt hj_eq
  -- Step B: no step a > i₀ can be in reps24 (edgeKey24 x)
  have hno_fresh_after : ∀ a : Fin k, i₀ < a → a ∉ reps24 (edgeKey24 x) := by
    intro a₀ ha₀ hrep₀
    have hnew_from : ∀ m : ℕ, (hm : a₀.val ≤ m) → (hmk : m < k) →
        (⟨m, hmk⟩ : Fin k) ∈ newVertices58 x.2 := by
      intro m hm hmk
      induction m with
      | zero => omega
      | succ r ih =>
        by_cases hbase : a₀.val = r + 1
        · have heq : (⟨r + 1, hmk⟩ : Fin k) = a₀ := Fin.ext hbase.symm
          rw [heq]
          by_contra hnot
          have hmem : a₀ ∈ coincidences58 x := Finset.mem_sdiff.mpr ⟨hrep₀, hnot⟩
          rw [hcoinc, Finset.mem_singleton] at hmem
          exact (ne_of_gt ha₀) hmem
        · have hr_new : (⟨r, by omega⟩ : Fin k) ∈ newVertices58 x.2 := ih (by omega) (by omega)
          have hfirst_r : first24 x.2 (⟨r, by omega⟩ : Fin k).succ = (⟨r, by omega⟩ : Fin k).succ :=
            (Finset.mem_filter.mp hr_new).2
          have hne_r : ∀ u : Fin (k + 1), u < (⟨r, by omega⟩ : Fin k).succ →
              x.2 u ≠ x.2 (⟨r, by omega⟩ : Fin k).succ := fun u hu hEq =>
            (firstIff58 x.2 _).mp hfirst_r ⟨u, hu, hEq⟩
          have hrep_r1 : (⟨r + 1, hmk⟩ : Fin k) ∈ reps24 (edgeKey24 x) := by
            rw [memReps58, firstIff58]
            rintro ⟨c, hc_lt, hkey⟩
            have hcast_eq : (⟨r + 1, hmk⟩ : Fin k).castSucc = (⟨r, by omega⟩ : Fin k).succ :=
              Fin.ext rfl
            rcases edgeKey_eq_cases hp hkey with ⟨_, hcs, _⟩ | ⟨hrev, hcs, _⟩
            · rw [hcast_eq] at hcs
              exact hne_r c.castSucc (by change c.val < r + 1; exact hc_lt) hcs.symm
            · rw [hcast_eq] at hcs
              by_cases hcr : c.val = r
              · exact hirr c ⟨r + 1, hmk⟩ (by simp; omega) hrev
              · exact hne_r c.succ (by change c.val + 1 < r + 1; change c.val < r + 1 at hc_lt; omega) hcs.symm
          by_contra hnot
          have hmem : (⟨r + 1, hmk⟩ : Fin k) ∈ coincidences58 x := Finset.mem_sdiff.mpr ⟨hrep_r1, hnot⟩
          rw [hcoinc, Finset.mem_singleton] at hmem
          have hval : r + 1 = i₀.val := congrArg Fin.val hmem
          have : i₀.val < a₀.val := ha₀
          omega
    have hk_pos : 0 < k := by omega
    have hlast_new := hnew_from (k - 1) (by omega) (by omega)
    have hfirst_last : first24 x.2 (Fin.last k) = Fin.last k := by
      have heq : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := Fin.ext (by simp; omega)
      rw [← heq]
      exact (Finset.mem_filter.mp hlast_new).2
    exact (firstIff58 x.2 (Fin.last k)).mp hfirst_last ⟨0, Fin.pos_of_ne_zero (by intro h; simp [Fin.ext_iff] at h; omega), hclosed⟩
  refine ⟨hprefix', fun a ha => ?_⟩
  let c := first24 (edgeKey24 x) a
  have hc_rep : c ∈ reps24 (edgeKey24 x) := (memReps58 _ _).mpr (by
    rw [firstIff58]
    rintro ⟨b, hbc, hfb⟩
    have h1 : edgeKey24 x b = edgeKey24 x a := hfb.trans (firstValue24 (edgeKey24 x) a)
    exact (not_le_of_gt hbc) (firstMinimal24 (edgeKey24 x) a b h1))
  have hc_le : c ≤ i₀ := by
    by_contra hgt
    exact hno_fresh_after c (lt_of_not_ge hgt) hc_rep
  exact ⟨c, hc_le, firstValue24 (edgeKey24 x) a⟩

-- Step C: Exact closed-form structure for all order-0 walks
private lemma order_zero_explicit_form {k : ℕ} {x : WalkPair 2 (k + 1) k}
    {p : Fin 2 → Equiv.Perm (Fin (k + 1))} (hp : walkConstraints24 p x)
    (hirr : irreducible x.1) (hclosed : x.2 0 = x.2 (Fin.last k))
    (hinit : initialNaming x.2)
    {i₀ : Fin k} (hcoinc : coincidences58 x = {i₀}) :
    let j₀ := earlierIndex58 x i₀ (by simp [hcoinc])
    let L := i₀.val + 1 - j₀.val
    2 * j₀.val < k ∧ L ∣ (k - 2 * j₀.val) ∧
    (∀ u : Fin (k + 1),
      (u.val < j₀.val → (x.2 u).val = u.val) ∧
      (j₀.val ≤ u.val → u.val < k - j₀.val → (x.2 u).val = j₀.val + (u.val - j₀.val) % L) ∧
      (k - j₀.val ≤ u.val → (x.2 u).val = k - u.val)) ∧
    (∀ a : Fin k,
      (j₀.val ≤ a.val → a.val < k - j₀.val →
        x.1 a = x.1 ⟨j₀.val + (a.val - j₀.val) % L, by
          have hj0_le : (earlierIndex58 x i₀ (hcoinc.symm ▸ Finset.mem_singleton_self i₀)).val ≤ i₀.val :=
            earlierIndexLe58 x i₀ (hcoinc.symm ▸ Finset.mem_singleton_self i₀)
          have hi0_lt := i₀.isLt
          have hL : 0 < i₀.val + 1 - (earlierIndex58 x i₀ (hcoinc.symm ▸ Finset.mem_singleton_self i₀)).val := by omega
          have hmod := Nat.mod_lt (a.val - (earlierIndex58 x i₀ (hcoinc.symm ▸ Finset.mem_singleton_self i₀)).val) hL
          have hsum_lt : (earlierIndex58 x i₀ (hcoinc.symm ▸ Finset.mem_singleton_self i₀)).val +
              (a.val - (earlierIndex58 x i₀ (hcoinc.symm ▸ Finset.mem_singleton_self i₀)).val) %
              (i₀.val + 1 - (earlierIndex58 x i₀ (hcoinc.symm ▸ Finset.mem_singleton_self i₀)).val) < k := by omega
          exact hsum_lt⟩) ∧
      (k - j₀.val ≤ a.val →
        x.1 a = (x.1 ⟨k - 1 - a.val, by have := a.isLt; omega⟩).reverse)) := by
  have hi₀_mem : i₀ ∈ coincidences58 x := by simp [hcoinc]
  let j₀ : Fin k := earlierIndex58 x i₀ hi₀_mem
  have hj₀_le : j₀.val ≤ i₀.val := earlierIndexLe58 x i₀ hi₀_mem
  have hi0_lt : i₀.val < k := i₀.isLt
  let L : ℕ := i₀.val + 1 - j₀.val
  have hL_def : L = i₀.val + 1 - j₀.val := rfl
  have hL_pos : 0 < L := by omega
  obtain ⟨hpref, hafter⟩ := order_zero_steps_AB hp hirr hclosed hinit hcoinc
  have ht_i0succ : (x.2 i₀.succ).val = j₀.val := by
    have hval := (earlierIndexValue58 x i₀ hi₀_mem).symm
    have hj := hpref j₀.castSucc hj₀_le
    rw [hval, hj]; rfl
  -- Helper: endpoints of edge c ≤ i₀
  have hedge_pts : ∀ c : Fin k, c ≤ i₀ →
      (x.2 c.castSucc).val = c.val ∧
      (x.2 c.succ).val = if c.val = i₀.val then j₀.val else c.val + 1 := by
    intro c hc
    refine ⟨by rw [hpref c.castSucc hc]; rfl, ?_⟩
    by_cases hci : c.val = i₀.val
    · have hceq : c = i₀ := Fin.ext hci
      rw [if_pos hci, hceq, ht_i0succ]
    · rw [if_neg hci, hpref c.succ (by change c.val + 1 ≤ i₀.val; change c.val ≤ i₀.val at hc; omega)]
      rfl
  -- Phase invariant for m ∈ [i₀ + 1, k]
  let Phase1 (m : ℕ) : Prop :=
    (∀ a : Fin k, i₀.val < a.val → a.val < m →
      (x.2 a.castSucc).val = j₀.val + (a.val - j₀.val) % L ∧
      x.1 a = x.1 ⟨j₀.val + (a.val - j₀.val) % L, by have := Nat.mod_lt (a.val - j₀.val) hL_pos; omega⟩) ∧
    (∀ hm : m ≤ k, (x.2 ⟨m, by omega⟩).val = j₀.val + (m - j₀.val) % L) ∧
    (∀ hm : m ≤ k, x.1 ⟨m - 1, by omega⟩ =
      x.1 ⟨j₀.val + (m - 1 - j₀.val) % L, by have := Nat.mod_lt (m - 1 - j₀.val) hL_pos; omega⟩)
  let Phase2 (m : ℕ) : Prop :=
    ∃ a_ret : ℕ, i₀.val < a_ret ∧ a_ret < m ∧ L ∣ (a_ret - j₀.val) ∧ m - a_ret ≤ j₀.val ∧
    (∀ a : Fin k, i₀.val < a.val → a.val < a_ret →
      (x.2 a.castSucc).val = j₀.val + (a.val - j₀.val) % L ∧
      x.1 a = x.1 ⟨j₀.val + (a.val - j₀.val) % L, by have := Nat.mod_lt (a.val - j₀.val) hL_pos; omega⟩) ∧
    (∀ a : Fin k, a_ret ≤ a.val → a.val < m →
      (x.2 a.castSucc).val = j₀.val - (a.val - a_ret) ∧
      x.1 a = (x.1 ⟨j₀.val - 1 - (a.val - a_ret), by omega⟩).reverse) ∧
    (∀ hm : m ≤ k, (x.2 ⟨m, by omega⟩).val = j₀.val - (m - a_ret))
  have hphase : ∀ m : ℕ, i₀.val + 1 ≤ m → m ≤ k → Phase1 m ∨ Phase2 m := by
    intro m hm_lo hm_hi
    induction m with
    | zero => omega
    | succ r ih =>
      by_cases hbase : r = i₀.val
      · left
        refine ⟨fun a ha1 ha2 => by omega, fun _ => ?_, fun _ => ?_⟩
        · have heq : (⟨r + 1, by omega⟩ : Fin (k + 1)) = i₀.succ := Fin.ext (by simp [hbase])
          rw [heq, ht_i0succ]
          have hsub : r + 1 - j₀.val = L := by omega
          rw [hsub, Nat.mod_self, add_zero]
        · have hi0_lt := i₀.isLt
          have heq1 : (⟨r + 1 - 1, by omega⟩ : Fin k) = i₀ := Fin.ext (by simp [hbase])
          have hsub : r + 1 - 1 - j₀.val = L - 1 := by omega
          have hmod : (L - 1) % L = L - 1 := Nat.mod_eq_of_lt (by omega)
          have hlt_mod : j₀.val + (r + 1 - 1 - j₀.val) % L < k := by rw [hsub, hmod]; omega
          have heq2 : (⟨j₀.val + (r + 1 - 1 - j₀.val) % L, hlt_mod⟩ : Fin k) = i₀ :=
            Fin.ext (by change j₀.val + (r + 1 - 1 - j₀.val) % L = i₀.val; rw [hsub, hmod]; omega)
          rw [heq1, heq2]
      · have hr_lo : i₀.val + 1 ≤ r := by omega
        have hr_lt : r < k := by omega
        let a : Fin k := ⟨r, hr_lt⟩
        have ha_val : a.val = r := rfl
        have ha_gt : i₀ < a := by change i₀.val < r; omega
        obtain ⟨c, hc_le, hkey⟩ := hafter a ha_gt
        have hc_pts := hedge_pts c hc_le
        rcases ih hr_lo (by omega) with ⟨h1_all, h1_at, h1_prev⟩ | ⟨a_ret, ha_lo, ha_lt, hdvd, hdist, h2_cyc, h2_stem, h2_at⟩
        · -- From Phase 1 at r
          have htr : (x.2 a.castSucc).val = j₀.val + (r - j₀.val) % L := h1_at (by omega)
          have hprev_w := h1_prev (by omega)
          rcases edgeKey_eq_cases hp hkey with ⟨hw_eq, hcs, hsc⟩ | ⟨hw_rev, hcs, hsc⟩
          · -- Forward edge c
            have hcv : c.val = j₀.val + (r - j₀.val) % L := by
              have := congrArg Fin.val hcs; rw [htr, hc_pts.1] at this; exact this.symm
            have hceq : c = ⟨j₀.val + (r - j₀.val) % L, by have := Nat.mod_lt (r - j₀.val) hL_pos; omega⟩ :=
              Fin.ext hcv
            have hsucc_v : (x.2 a.succ).val = j₀.val + (r + 1 - j₀.val) % L := by
              have := congrArg Fin.val hsc; rw [hc_pts.2] at this
              by_cases hci : c.val = i₀.val
              · rw [if_pos hci] at this
                have hmod : (r + 1 - j₀.val) % L = 0 := by
                  have h1 : (r - j₀.val) % L = L - 1 := by omega
                  have h2 : r + 1 - j₀.val = (r - j₀.val) + 1 := by omega
                  rw [h2, Nat.add_mod, h1]
                  by_cases hL1 : L = 1
                  · simp [hL1]
                  · rw [Nat.mod_eq_of_lt (by omega : 1 < L)]
                    have hLsum : L - 1 + 1 = L := by omega
                    rw [hLsum, Nat.mod_self]
                rw [hmod, add_zero]; exact this
              · rw [if_neg hci] at this
                have hmod : (r + 1 - j₀.val) % L = (r - j₀.val) % L + 1 := by
                  have hlt : (r - j₀.val) % L + 1 < L := by omega
                  have h2 : r + 1 - j₀.val = (r - j₀.val) + 1 := by omega
                  rw [h2, ← Nat.mod_add_mod, Nat.mod_eq_of_lt hlt]
                rw [hmod]; omega
            left
            refine ⟨fun b hb1 hb2 => ?_, fun _ => hsucc_v, fun _ => ?_⟩
            · by_cases hbr : b.val < r
              · exact h1_all b hb1 hbr
              · have hba : b = a := Fin.ext (by omega)
                rw [hba]; exact ⟨htr, by rw [hw_eq, hceq]⟩
            · have heq_a : (⟨r + 1 - 1, by omega⟩ : Fin k) = a := Fin.ext (by simp [ha_val])
              rw [heq_a, hw_eq, hceq]
              exact congrArg x.1 (Fin.ext (by simp))
          · -- Backward edge c
            have hcv := congrArg Fin.val hcs
            rw [htr, hc_pts.2] at hcv
            by_cases hci : c.val = i₀.val
            · -- c = i₀: forces (r - j₀) % L = 0 and w a = (w i₀).reverse = (w (r-1)).reverse!
              rw [if_pos hci] at hcv
              have hmod0 : (r - j₀.val) % L = 0 := by omega
              have hmod_prev : (r - 1 - j₀.val) % L = L - 1 := by
                have hdiv : L ∣ (r - j₀.val) := Nat.dvd_of_mod_eq_zero hmod0
                obtain ⟨q, hq⟩ := hdiv
                have hq_pos : 0 < q := by
                  by_contra hq0
                  have hqz : q = 0 := by omega
                  rw [hqz, mul_zero] at hq
                  omega
                have hsub : r - 1 - j₀.val = (q - 1) * L + (L - 1) := by
                  have hqmul : L * q = (q - 1) * L + L := by
                    cases q with
                    | zero => omega
                    | succ q' => rw [Nat.mul_succ, Nat.add_sub_cancel, mul_comm]
                  omega
                rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
              have hprev_i0 : x.1 ⟨r - 1, by omega⟩ = x.1 i₀ := by
                rw [hprev_w]; exact congrArg x.1 (Fin.ext (by simp [hmod_prev]; omega))
              have hceq : c = i₀ := Fin.ext hci
              rw [hceq] at hw_rev
              exact False.elim (hirr ⟨r - 1, by omega⟩ a (by simp [ha_val]; omega) (by rw [hw_rev, hprev_i0]))
            · rw [if_neg hci] at hcv
              by_cases hr0 : (r - j₀.val) % L = 0
              · -- Leaving cycle into stem at a_ret = r!
                have hcval : c.val = j₀.val - 1 := by omega
                have hj0_pos : 0 < j₀.val := by omega
                have hceq : c = ⟨j₀.val - 1, by omega⟩ := Fin.ext hcval
                have hsucc_v : (x.2 a.succ).val = j₀.val - 1 := by
                  have := congrArg Fin.val hsc; rw [hc_pts.1] at this; omega
                right
                refine ⟨r, by omega, by omega, Nat.dvd_of_mod_eq_zero hr0, by omega,
                  h1_all, fun b hb1 hb2 => ?_, fun _ => by simpa [a, Nat.add_sub_cancel_left] using hsucc_v⟩
                have hba : b = a := Fin.ext (by omega)
                rw [hba]
                refine ⟨by simp [htr, hr0, ha_val], ?_⟩
                rw [hw_rev, hceq]
                exact congrArg Letter.reverse (congrArg x.1 (Fin.ext (by simp [ha_val])))
              · -- (r - j₀) % L > 0: backward along cycle contradicts irreducible!
                have hcval : c.val = j₀.val + ((r - j₀.val) % L - 1) := by omega
                have hmod_prev : (r - 1 - j₀.val) % L = (r - j₀.val) % L - 1 := by
                  have hdiv := Nat.div_add_mod (r - j₀.val) L
                  have hsub : r - 1 - j₀.val = L * ((r - j₀.val) / L) + ((r - j₀.val) % L - 1) := by omega
                  rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                have hceq : c = ⟨j₀.val + (r - 1 - j₀.val) % L, by have := Nat.mod_lt (r - 1 - j₀.val) hL_pos; omega⟩ :=
                  Fin.ext (by simp [hcval, hmod_prev])
                rw [hceq] at hw_rev
                exact False.elim (hirr ⟨r - 1, by omega⟩ a (by simp [ha_val]; omega) (by rw [hw_rev, hprev_w]))
        · -- From Phase 2 at r
          have htr : (x.2 a.castSucc).val = j₀.val - (r - a_ret) := h2_at (by omega)
          have hprev_stem := h2_stem ⟨r - 1, by omega⟩ (by simp; omega) (by simp; omega)
          rcases edgeKey_eq_cases hp hkey with ⟨hw_eq, hcs, _⟩ | ⟨hw_rev, hcs, hsc⟩
          · -- Forward edge c: c.val = j₀ - (r - a_ret) = j₀ - 1 - (r - 1 - a_ret), contradicts irreducible!
            have hcv : c.val = j₀.val - 1 - (r - 1 - a_ret) := by
              have := congrArg Fin.val hcs; rw [htr, hc_pts.1] at this; omega
            have hceq : c = ⟨j₀.val - 1 - (r - 1 - a_ret), by omega⟩ := Fin.ext hcv
            have hrev_prev : (x.1 ⟨r - 1, by omega⟩).reverse = x.1 c := by
              rw [hprev_stem.2, letter_reverse_invol, hceq]
            exact False.elim (hirr ⟨r - 1, by omega⟩ a (by simp [ha_val]; omega) (by rw [hw_eq, hrev_prev]))
          · -- Backward edge c: c.succ = j₀ - (r - a_ret) < j₀, so c < i₀ and c + 1 = j₀ - (r - a_ret)
            have hcv := congrArg Fin.val hcs
            rw [htr, hc_pts.2] at hcv
            have hci : c.val ≠ i₀.val := by
              intro hEq; rw [if_pos hEq] at hcv; omega
            rw [if_neg hci] at hcv
            have hd_lt : r - a_ret < j₀.val := by omega
            have hcval : c.val = j₀.val - 1 - (r - a_ret) := by omega
            have hceq : c = ⟨j₀.val - 1 - (r - a_ret), by omega⟩ := Fin.ext hcval
            have hsucc_v : (x.2 a.succ).val = j₀.val - (r + 1 - a_ret) := by
              have := congrArg Fin.val hsc; rw [hc_pts.1] at this; omega
            right
            refine ⟨a_ret, ha_lo, by omega, hdvd, by omega, h2_cyc, fun b hb1 hb2 => ?_, fun _ => hsucc_v⟩
            by_cases hbr : b.val < r
            · exact h2_stem b hb1 hbr
            · have hba : b = a := Fin.ext (by omega)
              rw [hba]
              exact ⟨htr, by rw [hw_rev, hceq]⟩
  -- Apply hphase at m = k
  have hk_end := hphase k (by omega) le_rfl
  have htk0 : (x.2 (Fin.last k)).val = 0 := by
    rw [← hclosed, firstVertex58 hinit]; rfl
  rcases hk_end with ⟨h1_all, h1_at, _⟩ | ⟨a_ret, ha_lo, ha_lt, hdvd, hdist, h2_cyc, h2_stem, h2_at⟩
  · -- Phase 1 at k: j₀ = 0 and L ∣ k
    have hk_at : (x.2 (Fin.last k)).val = j₀.val + (k - j₀.val) % L := h1_at le_rfl
    rw [htk0] at hk_at
    have hj0_zero : j₀.val = 0 := by omega
    have hL_dvd : L ∣ k := by
      apply Nat.dvd_of_mod_eq_zero
      have h1 : (k - j₀.val) % L = 0 := by omega
      simpa [hj0_zero] using h1
    refine ⟨by omega, by have hsub0 : k - 2 * j₀.val = k := (by omega); rw [hsub0]; exact hL_dvd,
      fun u => ⟨fun hu => by omega, fun hu1 hu2 => ?_, fun hu3 => ?_⟩,
      fun a => ⟨fun ha1 _ => ?_, fun ha => by omega⟩⟩
    · by_cases hui : u.val ≤ i₀.val
      · have hmod : (u.val - j₀.val) % L = u.val - j₀.val := Nat.mod_eq_of_lt (by omega)
        rw [hpref u hui, hmod]; omega
      · have hu_lt : u.val < k := by omega
        exact (h1_all ⟨u.val, hu_lt⟩ (by simp; omega) (by simp; omega)).1
    · have hu_le := u.isLt
      have hulast : u = Fin.last k := Fin.ext (by simp; omega)
      rw [hulast, htk0]; simp
    · by_cases hai : a.val ≤ i₀.val
      · exact congrArg x.1 (Fin.ext (by
          have hmod : (a.val - j₀.val) % L = a.val - j₀.val := Nat.mod_eq_of_lt (by omega)
          change a.val = j₀.val + (a.val - j₀.val) % L; rw [hmod]; omega))
      · exact (h1_all a (by omega) a.isLt).2
  · -- Phase 2 at k: a_ret = k - j₀ and L ∣ (k - 2 * j₀)
    have hk_at : (x.2 (Fin.last k)).val = j₀.val - (k - a_ret) := h2_at le_rfl
    rw [htk0] at hk_at
    have ha_ret_eq : a_ret = k - j₀.val := by omega
    have h2j_lt : 2 * j₀.val < k := by omega
    have hL_dvd : L ∣ (k - 2 * j₀.val) := by
      have : a_ret - j₀.val = k - 2 * j₀.val := by omega
      rwa [← this]
    refine ⟨h2j_lt, hL_dvd, fun u => ⟨fun hu => by rw [hpref u (by omega)], fun hu1 hu2 => ?_, fun hu3 => ?_⟩,
      fun a => ⟨fun ha1 ha2 => ?_, fun ha => ?_⟩⟩
    · by_cases hui : u.val ≤ i₀.val
      · have hmod : (u.val - j₀.val) % L = u.val - j₀.val := Nat.mod_eq_of_lt (by omega)
        rw [hpref u hui, hmod]; omega
      · exact (h2_cyc ⟨u.val, by omega⟩ (by simp; omega) (by simp; omega)).1
    · by_cases hulast : u.val = k
      · have heq : u = Fin.last k := Fin.ext hulast
        rw [heq, htk0]; omega
      · have hu_lt : u.val < k := by have := u.isLt; omega
        have hstem := (h2_stem ⟨u.val, hu_lt⟩ (by simp; omega) (by simp; omega)).1
        have hval_eq : j₀.val - (u.val - a_ret) = k - u.val := by omega
        exact hstem.trans hval_eq
    · by_cases hai : a.val ≤ i₀.val
      · exact congrArg x.1 (Fin.ext (by
          have hmod : (a.val - j₀.val) % L = a.val - j₀.val := Nat.mod_eq_of_lt (by omega)
          change a.val = j₀.val + (a.val - j₀.val) % L; rw [hmod]; omega))
      · exact (h2_cyc a (by omega) (by omega)).2
    · have hstem := (h2_stem a (by omega) a.isLt).2
      rw [hstem]
      exact congrArg Letter.reverse (congrArg x.1 (Fin.ext (by have := a.isLt; simp; omega)))

-- ============================================================
-- Part 4: Proof of dTreelike 4 (gCoefficient 2 0)
-- ============================================================

private lemma dTreelike_g0 : dTreelike 4 (gCoefficient 2 0) := by
  unfold dTreelike ramanujanOrder
  refine ⟨Real.sqrt_pos.mpr (by norm_num), Polynomial.C (4 / 3 : ℝ), 4, by norm_num, fun k hk => ?_⟩
  let S : Finset (WalkPair 2 (k + 1) k) := Finset.univ.filter fun x =>
    x ∈ irreducibleClosedCollection (s := 2) (k + 1) k ∧ initialNaming x.2 ∧
    0 ≤ order x.1 x.2 ∧ order x.1 x.2 ≤ (0 : ℤ)
  have hg0 : gCoefficient 2 0 k = (S.card : ℝ) := by
    unfold gCoefficient walkCollectionCoefficient
    have hS_eq : (Finset.univ.filter fun x : WalkPair 2 (k + 1) k =>
        x ∈ irreducibleClosedCollection (s := 2) (k + 1) k ∧ initialNaming x.2 ∧
        0 ≤ order x.1 x.2 ∧ order x.1 x.2 ≤ ((0 : ℕ) : ℤ)) = S := by
      ext x; simp [S]
    have hterm : ∀ x ∈ S, coefficient x.1 x.2 ((((0 : ℕ) : ℤ) - order x.1 x.2).toNat) = 1 := by
      intro x hx
      have hord : order x.1 x.2 = 0 := le_antisymm (Finset.mem_filter.mp hx).2.2.2.2 (Finset.mem_filter.mp hx).2.2.2.1
      rw [hord]; simp [coefficient_zero]
    rw [hS_eq, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  let IrrW : Finset (Word 2 k) := Finset.univ.filter irreducible
  have hIrr_card : IrrW.card = 4 * 3 ^ (k - 1) := card_irreducible_words k hk
  -- Lower bound: IrrW.card ≤ S.card via w ↦ (w, canonIt hk w hw)
  have hlower : IrrW.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn
      (fun w => if hw : w ∈ IrrW then (w, canonIt hk w (Finset.mem_filter.mp hw).2) else (w, fun _ => 0))
    · intro w hw
      simp only [Finset.mem_coe] at hw ⊢
      rw [dif_pos hw]
      have hirr : irreducible w := (Finset.mem_filter.mp hw).2
      obtain ⟨hfeas, hcl, hinit, hord⟩ := canonIt_mem_S hk w hirr
      have hmem_col : (w, canonIt hk w hirr) ∈ irreducibleClosedCollection (s := 2) (k + 1) k :=
        ⟨hfeas, hirr, hcl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_col, hinit, le_of_eq hord.symm, le_of_eq hord⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      simp only [Finset.mem_coe] at hw₁ hw₂
      dsimp only at heq
      rw [dif_pos hw₁, dif_pos hw₂] at heq
      exact congrArg Prod.fst heq
  -- For every x ∈ S, extract its unique coincidence i₀ and j₀
  have hS_coinc : ∀ x ∈ S, ∃ i₀ : Fin k, coincidences58 x = {i₀} := by
    intro x hx
    have hmem := (Finset.mem_filter.mp hx).2
    obtain ⟨p, hp⟩ := hmem.1.1
    have hord : order x.1 x.2 = 0 := le_antisymm hmem.2.2.2 hmem.2.2.1
    exact Finset.card_eq_one.mp (coinc_card_eq_one hp hord)
  -- Split S into S_main (L = k - 2*j₀, i.e., i₀ + 1 = k - j₀) and S_extra (2*(i₀ + 1) ≤ k)
  let isMain : WalkPair 2 (k + 1) k → Prop := fun x =>
    ∃ i₀ : Fin k, ∃ hi : coincidences58 x = {i₀},
      i₀.val + 1 = k - (earlierIndex58 x i₀ (hi.symm ▸ Finset.mem_singleton_self i₀)).val
  let S_main := S.filter isMain
  let S_extra := S.filter (fun x => ¬ isMain x)
  have hsplit_card : S.card = S_main.card + S_extra.card := by
    have hunion : S_main ∪ S_extra = S := by
      ext x
      simp only [S_main, S_extra, Finset.mem_union, Finset.mem_filter]
      by_cases h : isMain x <;> simp [h]
    have hdisj : Disjoint S_main S_extra :=
      Finset.disjoint_filter.mpr (fun _ _ h hn => hn h)
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  -- Bound 1: S_main.card ≤ IrrW.card via x ↦ x.1
  have hmain_le : S_main.card ≤ IrrW.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro x hx
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxS).2.1.2.1⟩
    · intro x₁ hx₁ x₂ hx₂ hw_eq
      simp only [Finset.mem_coe, S_main, Finset.mem_filter] at hx₁ hx₂
      obtain ⟨i₁, hi₁, hm₁⟩ := hx₁.2
      obtain ⟨i₂, hi₂, hm₂⟩ := hx₂.2
      have hmem1 := (Finset.mem_filter.mp hx₁.1).2
      have hmem2 := (Finset.mem_filter.mp hx₂.1).2
      obtain ⟨p₁, hp₁⟩ := hmem1.1.1
      obtain ⟨p₂, hp₂⟩ := hmem2.1.1
      have hf₁ := order_zero_explicit_form hp₁ hmem1.1.2.1 hmem1.1.2.2 hmem1.2.1 hi₁
      have hf₂ := order_zero_explicit_form hp₂ hmem2.1.2.1 hmem2.1.2.2 hmem2.2.1 hi₂
      let j₁ := earlierIndex58 x₁ i₁ (hi₁.symm ▸ Finset.mem_singleton_self i₁)
      let j₂ := earlierIndex58 x₂ i₂ (hi₂.symm ▸ Finset.mem_singleton_self i₂)
      -- Show w j₁ ≠ (w (k - 1 - j₁)).reverse for any main walk
      have hneq_j : ∀ (y : WalkPair 2 (k + 1) k) (py : Fin 2 → Equiv.Perm (Fin (k + 1)))
          (hpy : walkConstraints24 py y) (hyirr : irreducible y.1) (hycl : y.2 0 = y.2 (Fin.last k))
          (hyinit : initialNaming y.2) (iy : Fin k) (hiy : coincidences58 y = {iy})
          (hmy : iy.val + 1 = k - (earlierIndex58 y iy (hiy.symm ▸ Finset.mem_singleton_self iy)).val),
          let jy := earlierIndex58 y iy (hiy.symm ▸ Finset.mem_singleton_self iy)
          y.1 jy ≠ (y.1 iy).reverse := by
        intro y py hpy hyirr hycl hyinit iy hiy hmy jy
        have hiy_mem : iy ∈ coincidences58 y := hiy.symm ▸ Finset.mem_singleton_self iy
        have hjy_le : jy.val ≤ iy.val := earlierIndexLe58 y iy hiy_mem
        by_cases heq : jy = iy
        · rw [heq]; exact letter_reverse_ne _
        · have hjy_lt : jy < iy := lt_of_le_of_ne hjy_le heq
          have hiy_rep : iy ∈ reps24 (edgeKey24 y) := (Finset.mem_sdiff.mp hiy_mem).1
          have hkey_ne : edgeKey24 y jy ≠ edgeKey24 y iy := fun hEq =>
            (firstIff58 (edgeKey24 y) iy).mp ((memReps58 _ _).mp hiy_rep) ⟨jy, hjy_lt, hEq⟩
          intro hrev
          apply hkey_ne
          symm
          rw [priorKeyTest58 hpy jy iy]
          have hpref_y := (order_zero_steps_AB hpy hyirr hycl hyinit hiy).1
          have ht_j : y.2 jy.castSucc = jy.castSucc := hpref_y jy.castSucc hjy_le
          have ht_isucc : y.2 iy.succ = jy.castSucc := by
            rw [← earlierIndexValue58 y iy hiy_mem, ht_j]
          refine ⟨by rw [hrev]; rfl, ?_⟩
          have hby : (y.1 iy).2 = !(y.1 jy).2 := by
            have := congrArg Prod.snd hrev; cases h1 : (y.1 jy).2 <;> cases h2 : (y.1 iy).2 <;>
              simp_all [Letter.reverse]
          cases hbj : (y.1 jy).2 <;> simp [source, target, hbj, hby, ht_j, ht_isucc]
      have hneq1 : x₁.1 j₁ ≠ (x₁.1 i₁).reverse :=
        hneq_j x₁ p₁ hp₁ hmem1.1.2.1 hmem1.1.2.2 hmem1.2.1 i₁ hi₁ hm₁
      have hneq2 : x₂.1 j₂ ≠ (x₂.1 i₂).reverse :=
        hneq_j x₂ p₂ hp₂ hmem2.1.2.1 hmem2.1.2.2 hmem2.2.1 i₂ hi₂ hm₂
      have hj_eq : j₁.val = j₂.val := by
        rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
        · exfalso
          have hrev2 := (hf₂.2.2.2 ⟨k - 1 - j₁.val, by omega⟩).2 (by simp; omega)
          have hj1_eq : (⟨k - 1 - (k - 1 - j₁.val), by omega⟩ : Fin k) = j₁ := Fin.ext (by simp; omega)
          have hi1_eq : (⟨k - 1 - j₁.val, by omega⟩ : Fin k) = i₁ := Fin.ext (by simp; omega)
          rw [hj1_eq, hi1_eq] at hrev2
          apply hneq1
          rw [hw_eq, hrev2, letter_reverse_invol]
        · exact heq
        · exfalso
          have hrev1 := (hf₁.2.2.2 ⟨k - 1 - j₂.val, by omega⟩).2 (by simp; omega)
          have hj2_eq : (⟨k - 1 - (k - 1 - j₂.val), by omega⟩ : Fin k) = j₂ := Fin.ext (by simp; omega)
          have hi2_eq : (⟨k - 1 - j₂.val, by omega⟩ : Fin k) = i₂ := Fin.ext (by simp; omega)
          rw [hj2_eq, hi2_eq] at hrev1
          apply hneq2
          rw [← hw_eq, hrev1, letter_reverse_invol]
      apply Prod.ext hw_eq
      funext u
      apply Fin.ext
      by_cases hu1 : u.val < j₁.val
      · rw [(hf₁.2.2.1 u).1 hu1, (hf₂.2.2.1 u).1 (by omega)]
      · by_cases hu2 : u.val < k - j₁.val
        · have hL1 : i₁.val + 1 - j₁.val = k - 2 * j₁.val := by omega
          have hL2 : i₂.val + 1 - j₂.val = k - 2 * j₂.val := by omega
          rw [(hf₁.2.2.1 u).2.1 (by omega) hu2, (hf₂.2.2.1 u).2.1 (by omega) (by omega)]
          rw [hL1, hL2, hj_eq]
        · rw [(hf₁.2.2.1 u).2.2 (by omega), (hf₂.2.2.1 u).2.2 (by omega)]
  -- Bound 2: S_extra.card ≤ k * k * 4 * (√3)^k (via injection into fibers (j₀, i₀, initial segment of length i₀+1))
  have hextra_le : (S_extra.card : ℝ) ≤ 4 * (k : ℝ) ^ 2 * (Real.sqrt 3) ^ k := by
    let idxSet : Finset (Fin k × Fin k) :=
      Finset.univ.filter (fun p : Fin k × Fin k => p.1.val ≤ p.2.val ∧ 2 * (p.2.val + 1) ≤ k)
    let fiber (p : Fin k × Fin k) : Finset (Word 2 (p.2.val + 1)) :=
      Finset.univ.filter irreducible
    -- Map S_extra into idxSet.sigma fiber
    have hcard_le : S_extra.card ≤ (idxSet.sigma fiber).card := by
      have hprop : ∀ x ∈ S_extra,
          ∃ i₀ : Fin k, ∃ hi : coincidences58 x = {i₀},
            let j₀ := earlierIndex58 x i₀ (hi.symm ▸ Finset.mem_singleton_self i₀)
            j₀.val ≤ i₀.val ∧ 2 * (i₀.val + 1) ≤ k := by
        intro x hx
        have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
        have hnotm : ¬ isMain x := (Finset.mem_filter.mp hx).2
        obtain ⟨i₀, hi₀⟩ := hS_coinc x hxS
        have hmem := (Finset.mem_filter.mp hxS).2
        obtain ⟨p, hp⟩ := hmem.1.1
        have hf := order_zero_explicit_form hp hmem.1.2.1 hmem.1.2.2 hmem.2.1 hi₀
        let j₀ := earlierIndex58 x i₀ (hi₀.symm ▸ Finset.mem_singleton_self i₀)
        have hj_le : j₀.val ≤ i₀.val := earlierIndexLe58 x i₀ (hi₀.symm ▸ Finset.mem_singleton_self i₀)
        have hne : i₀.val + 1 ≠ k - j₀.val := fun hEq => hnotm ⟨i₀, hi₀, hEq⟩
        obtain ⟨q, hq⟩ := hf.2.1
        have hq2 : 2 ≤ q := by
          by_contra hlt
          have : q = 0 ∨ q = 1 := by omega
          rcases this with rfl | rfl
          · have := hf.1; omega
          · apply hne; omega
        refine ⟨i₀, hi₀, hj_le, ?_⟩
        have hL_ge : 2 * (i₀.val + 1 - j₀.val) ≤ k - 2 * j₀.val := by
          calc 2 * (i₀.val + 1 - j₀.val) ≤ q * (i₀.val + 1 - j₀.val) := Nat.mul_le_mul_right _ hq2
            _ = (i₀.val + 1 - j₀.val) * q := Nat.mul_comm _ _
            _ = k - 2 * j₀.val := hq.symm
        omega
      let enc : ∀ x : WalkPair 2 (k + 1) k,
          Sigma (fun p : Fin k × Fin k => Word 2 (p.2.val + 1)) := fun x =>
        if hx : x ∈ S_extra then
          let i₀ := (hprop x hx).choose
          let hi₀ := (hprop x hx).choose_spec.choose
          let j₀ := earlierIndex58 x i₀ (hi₀.symm ▸ Finset.mem_singleton_self i₀)
          ⟨(j₀, i₀), fun r => x.1 ⟨r.val, by have := r.isLt; have := i₀.isLt; omega⟩⟩
        else ⟨(⟨0, hk⟩, ⟨0, hk⟩), fun _ => (0, false)⟩
      apply Finset.card_le_card_of_injOn enc
      · intro x hx
        simp only [Finset.mem_coe] at hx ⊢
        simp only [enc, dif_pos hx, Finset.mem_sigma, idxSet, fiber, Finset.mem_filter,
          Finset.mem_univ, true_and]
        have hsp := (hprop x hx).choose_spec.choose_spec
        refine ⟨hsp, fun a b hab => ?_⟩
        have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
        exact (Finset.mem_filter.mp hxS).2.1.2.1 ⟨a.val, by have := a.isLt; have := (hprop x hx).choose.isLt; omega⟩
          ⟨b.val, by have := b.isLt; have := (hprop x hx).choose.isLt; omega⟩ hab
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_coe] at hx₁ hx₂
        simp only [enc, dif_pos hx₁, dif_pos hx₂] at heq
        let i₁ := (hprop x₁ hx₁).choose
        let hi₁ := (hprop x₁ hx₁).choose_spec.choose
        let j₁ := earlierIndex58 x₁ i₁ (hi₁.symm ▸ Finset.mem_singleton_self i₁)
        let i₂ := (hprop x₂ hx₂).choose
        let hi₂ := (hprop x₂ hx₂).choose_spec.choose
        let j₂ := earlierIndex58 x₂ i₂ (hi₂.symm ▸ Finset.mem_singleton_self i₂)
        have hp_eq : (j₁, i₁) = (j₂, i₂) := congrArg Sigma.fst heq
        have hj_eq : j₁ = j₂ := congrArg Prod.fst hp_eq
        have hi_eq : i₁ = i₂ := congrArg Prod.snd hp_eq
        have hheq_apply : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (f₁ : Fin m₁ → Letter 2) (f₂ : Fin m₂ → Letter 2),
            HEq f₁ f₂ → ∀ (r : ℕ) (hr : r < m₁), f₁ ⟨r, hr⟩ = f₂ ⟨r, hm ▸ hr⟩ := by
          rintro _ _ rfl _ _ h r hr
          exact congrFun (eq_of_heq h) ⟨r, hr⟩
        have hw_pref : ∀ r : ℕ, (hr : r ≤ i₁.val) →
            x₁.1 ⟨r, by have := i₁.isLt; omega⟩ = x₂.1 ⟨r, by have := i₁.isLt; omega⟩ := by
          intro r hr
          have hheq : HEq (fun m : Fin (i₁.val + 1) => x₁.1 ⟨m.val, by have := m.isLt; have := i₁.isLt; omega⟩)
              (fun m : Fin (i₂.val + 1) => x₂.1 ⟨m.val, by have := m.isLt; have := i₂.isLt; omega⟩) :=
            (Sigma.mk.inj heq).2
          have hres := hheq_apply (congrArg (fun z : Fin k => z.val + 1) hi_eq) _ _ hheq r (by omega)
          simpa using hres
        have hmem1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2
        have hmem2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2
        obtain ⟨p₁, hp₁⟩ := hmem1.1.1
        obtain ⟨p₂, hp₂⟩ := hmem2.1.1
        have hf₁ := order_zero_explicit_form hp₁ hmem1.1.2.1 hmem1.1.2.2 hmem1.2.1 hi₁
        have hf₂ := order_zero_explicit_form hp₂ hmem2.1.2.1 hmem2.1.2.2 hmem2.2.1 hi₂
        have hj_val : j₁.val = j₂.val := congrArg Fin.val hj_eq
        have hi_val : i₁.val = i₂.val := congrArg Fin.val hi_eq
        have hj_le1 : j₁.val ≤ i₁.val := (hprop x₁ hx₁).choose_spec.choose_spec.1
        have hL_pos : 0 < i₁.val + 1 - j₁.val := by omega
        have hi1_lt := i₁.isLt
        have hw_all : x₁.1 = x₂.1 := by
          funext a
          by_cases ha1 : a.val < j₁.val
          · exact hw_pref a.val (by omega)
          · by_cases ha2 : a.val < k - j₁.val
            · rw [(hf₁.2.2.2 a).1 (show j₁.val ≤ a.val by omega) (show a.val < k - j₁.val by omega),
                  (hf₂.2.2.2 a).1 (show j₂.val ≤ a.val by omega) (show a.val < k - j₂.val by omega)]
              have hmod_le : j₁.val + (a.val - j₁.val) % (i₁.val + 1 - j₁.val) ≤ i₁.val := by
                have := Nat.mod_lt (a.val - j₁.val) hL_pos; omega
              have hidx : (⟨j₂.val + (a.val - j₂.val) % (i₂.val + 1 - j₂.val), by
                  have hL2 : 0 < i₂.val + 1 - j₂.val := by omega
                  have := Nat.mod_lt (a.val - j₂.val) hL2; omega⟩ : Fin k) =
                  ⟨j₁.val + (a.val - j₁.val) % (i₁.val + 1 - j₁.val), by omega⟩ :=
                Fin.ext (by simp [hj_val, hi_val])
              rw [hidx]
              exact hw_pref _ hmod_le
            · rw [(hf₁.2.2.2 a).2 (show k - j₁.val ≤ a.val by omega),
                  (hf₂.2.2.2 a).2 (show k - j₂.val ≤ a.val by omega)]
              congr 1
              exact hw_pref (k - 1 - a.val) (by omega)
        have ht_all : x₁.2 = x₂.2 := by
          funext u
          apply Fin.ext
          by_cases hu1 : u.val < j₁.val
          · rw [(hf₁.2.2.1 u).1 (show u.val < j₁.val by omega),
                (hf₂.2.2.1 u).1 (show u.val < j₂.val by omega)]
          · by_cases hu2 : u.val < k - j₁.val
            · rw [(hf₁.2.2.1 u).2.1 (show j₁.val ≤ u.val by omega) (show u.val < k - j₁.val by omega),
                  (hf₂.2.2.1 u).2.1 (show j₂.val ≤ u.val by omega) (show u.val < k - j₂.val by omega)]
              change j₁.val + (u.val - j₁.val) % (i₁.val + 1 - j₁.val) =
                j₂.val + (u.val - j₂.val) % (i₂.val + 1 - j₂.val)
              rw [hj_val, hi_val]
            · rw [(hf₁.2.2.1 u).2.2 (show k - j₁.val ≤ u.val by omega),
                  (hf₂.2.2.1 u).2.2 (show k - j₂.val ≤ u.val by omega)]
        exact Prod.ext hw_all ht_all
    have hsigma_le : ((idxSet.sigma fiber).card : ℝ) ≤ 4 * (k : ℝ) ^ 2 * (Real.sqrt 3) ^ k := by
      rw [Finset.card_sigma, Nat.cast_sum]
      have hterm : ∀ p ∈ idxSet, ((fiber p).card : ℝ) ≤ 4 * (Real.sqrt 3) ^ k := by
        intro p hp
        have hp2 : 2 * (p.2.val + 1) ≤ k := (Finset.mem_filter.mp hp).2.2
        have hfc : (fiber p).card = 4 * 3 ^ p.2.val := by
          simpa [fiber] using card_irreducible_words (p.2.val + 1) (Nat.succ_pos _)
        rw [hfc]
        push_cast
        have h3_le : (3 : ℝ) ^ p.2.val ≤ (Real.sqrt 3) ^ k := by
          have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by
            simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 3 by norm_num)
          calc (3 : ℝ) ^ p.2.val
              = ((Real.sqrt 3) ^ 2) ^ p.2.val := by rw [Real.sq_sqrt (by norm_num)]
            _ = (Real.sqrt 3) ^ (2 * p.2.val) := by rw [← pow_mul]
            _ ≤ (Real.sqrt 3) ^ k := pow_le_pow_right₀ h1 (by omega)
        linarith
      calc ∑ p ∈ idxSet, ((fiber p).card : ℝ)
          ≤ ∑ _p ∈ idxSet, (4 * (Real.sqrt 3) ^ k) := Finset.sum_le_sum hterm
        _ = (idxSet.card : ℝ) * (4 * (Real.sqrt 3) ^ k) := by simp
        _ ≤ ((k * k : ℕ) : ℝ) * (4 * (Real.sqrt 3) ^ k) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast (Finset.card_le_univ idxSet).trans (by simp [Fintype.card_prod])
        _ = 4 * (k : ℝ) ^ 2 * (Real.sqrt 3) ^ k := by push_cast; ring
    exact (Nat.cast_le.mpr hcard_le).trans hsigma_le
  -- Combine lower and upper bounds
  have hmain_val : (((4 : ℕ) : ℝ) - 1) ^ k * (Polynomial.C (4 / 3 : ℝ)).eval (k : ℝ) =
      (IrrW.card : ℝ) := by
    rw [hIrr_card, Polynomial.eval_C]
    have hpow : (3 : ℝ) ^ k = (3 : ℝ) ^ (k - 1) * 3 := by
      cases k with
      | zero => omega
      | succ m => simp [pow_succ]
    push_cast
    have h41 : ((4 : ℝ) - 1) = 3 := by norm_num
    rw [h41, hpow]
    ring
  rw [hg0, hmain_val]
  have hge : (IrrW.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hlower
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  have hdiff_le : (S.card : ℝ) - (IrrW.card : ℝ) ≤ (S_extra.card : ℝ) := by
    have h1 : (S.card : ℝ) = (S_main.card : ℝ) + (S_extra.card : ℝ) := by exact_mod_cast hsplit_card
    have h2 : (S_main.card : ℝ) ≤ (IrrW.card : ℝ) := by exact_mod_cast hmain_le
    linarith
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2_le_k4 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ (4 : ℝ) := by
    have h1 : (k : ℝ) ^ (2 : ℕ) ≤ (k : ℝ) ^ (4 : ℕ) := pow_le_pow_right₀ hk_ge1 (by omega)
    simpa [Real.rpow_natCast] using h1
  have hsqrt4 : Real.sqrt (((4 : ℕ) : ℝ) - 1) = Real.sqrt 3 := by norm_num
  rw [hsqrt4]
  calc (S.card : ℝ) - (IrrW.card : ℝ)
      ≤ (S_extra.card : ℝ) := hdiff_le
    _ ≤ 4 * (k : ℝ) ^ 2 * (Real.sqrt 3) ^ k := hextra_le
    _ ≤ 4 * (k : ℝ) ^ (4 : ℝ) * (Real.sqrt 3) ^ k := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hk2_le_k4 (by norm_num)

-- ============================================================
-- Part 5: Final Refutation of Audit.A4292.claim_12
-- ============================================================

theorem solution : ¬ Audit.A4292.claim_12 := by
  intro h12
  have h0 : ∀ i : ℕ, i ≤ 0 → dTreelike (2 * 2) (gCoefficient 2 i) := by
    intro i hi
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    exact dTreelike_g0
  obtain ⟨C, hC⟩ := h12 2 0 (by decide) (by decide) h0
  -- Show log(log n) / log n -> 0 and log n -> +∞
  have hlog_top : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_zero : Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 : ℝ)) Filter.atTop (𝓝 0) :=
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num) |>.congr (fun x => by simp)
    have h2 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (𝓝 0) := by
      simpa using h1
    exact h2.comp hlog_top
  have hCll_zero : Filter.Tendsto
      (fun n : ℕ => C * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) Filter.atTop (𝓝 0) := by
    have := hll_zero.const_mul C
    simpa [mul_div_assoc] using this
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop, 21 ≤ n := Filter.eventually_ge_atTop 21
  have hroot_pos : 0 < rootEdge 4 := by
    unfold rootEdge; positivity
  have hratio_gt1 : 1 < (4 : ℝ) / rootEdge 4 := by
    rw [one_lt_div hroot_pos]
    unfold rootEdge
    push_cast
    have hsq : Real.sqrt (4 - 1 : ℝ) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hden_pos : 0 < Real.log ((4 : ℝ) / rootEdge 4) := Real.log_pos hratio_gt1
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ≤ (1 : ℝ) * Real.log (n : ℝ) / Real.log ((4 : ℝ) / rootEdge 4) := by
    have hlim := hlog_top.eventually (Filter.eventually_ge_atTop (2 * Real.log ((4 : ℝ) / rootEdge 4)))
    filter_upwards [hlim] with n hn
    rw [one_mul, le_div_iff₀ hden_pos]
    exact hn
  have hev3 : ∀ᶠ n : ℕ in Filter.atTop,
      |C * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)| ≤ 1 := by
    have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
    filter_upwards [hCll_zero.eventually hball] with n hn
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hn
    exact le_of_lt hn
  obtain ⟨n, hn21, hkle, hsmall⟩ := (hev1.and (hev2.and hev3)).exists
  have hn_pos : 0 < n := by omega
  have hle_k : ((2 : ℕ) : ℝ) ≤ ((0 : ℕ) + 1 : ℝ) * Real.log (n : ℝ) /
      Real.log ((2 * (2 : ℕ) : ℝ) / rootEdge (2 * 2)) := by
    have h1 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    have h2 : ((0 : ℕ) + 1 : ℝ) = 1 := by norm_num
    have h3 : (2 * (2 : ℕ) : ℝ) = 4 := by norm_num
    have h4 : (2 * 2 : ℕ) = 4 := rfl
    rw [h3, h1, h2, h4]
    exact hkle
  have hspec := hC n 2 hn_pos (by decide) hle_k
  have hbase : rootEdge (2 * 2) * ((2 * (2 : ℕ) : ℝ) / rootEdge (2 * 2)) ^ (1 / ((0 : ℕ) + 1 : ℝ)) = 4 := by
    have hne : rootEdge (2 * 2) ≠ 0 := ne_of_gt hroot_pos
    rw [show (1 : ℝ) / ((0 : ℕ) + 1 : ℝ) = 1 by norm_num, Real.rpow_one, mul_div_cancel₀ _ hne]
    norm_num
  rw [hbase] at hspec
  have hfactor : |1 + C * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)| ≤ 2 := by
    have h1 := abs_le.mp hsmall
    rw [abs_le]
    constructor <;> linarith
  have hrhs_le : (4 * (1 + C * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) ^ 2 ≤ 64 := by
    have h1 := abs_le.mp hfactor
    nlinarith
  have hlhs_ge : 4 * (n : ℝ) - 16 ≤ spectralMoment 2 n 2 := spectralMoment_two_ge hn_pos
  have hn_real : (21 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn21
  linarith

end Sub.S6593
