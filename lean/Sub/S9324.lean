import Mathlib
import Audit.A3374

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9324

open Audit.A3374 Matrix
open scoped BigOperators

theorem w559_balanced_of_signing {V : Type} {A : SgM V} (hA : sgGraph A)
    (ε : V → ℝ) (hε : ∀ i, (ε i) ^ 2 = 1)
    (h : ∀ i j, A i j = ε i * ε j * |A i j|) : sgBalanced A := by
  intro n v hcyc
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hcyc.1; omega⟩
  have hfactor : ∀ i ∈ Finset.range (m + 1),
      A (v i) (v (i + 1)) = ε (v i) * ε (v (i + 1)) := by
    intro i hi
    have hne : A (v i) (v (i + 1)) ≠ 0 :=
      hcyc.2.2.2 i (Finset.mem_range.mp hi)
    have habs : |A (v i) (v (i + 1))| = 1 := by
      rcases hA.2.2 (v i) (v (i + 1)) with h0 | h1 | h1
      · exact absurd h0 hne
      · rw [h1]; norm_num
      · rw [h1]; norm_num
    rw [h (v i) (v (i + 1)), habs, mul_one]
  rw [sgProd, Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
  have hshift : (∏ i ∈ Finset.range (m + 1), ε (v (i + 1)))
      = ∏ i ∈ Finset.range (m + 1), ε (v i) := by
    have hvn : v (m + 1) = v 0 := hcyc.2.1
    rw [Finset.prod_range_succ, Finset.prod_range_succ', hvn, mul_comm]
  rw [hshift, ← sq, ← Finset.prod_pow]
  simp [hε]

theorem w559_graph_cartesian {V W : Type} [DecidableEq V] [DecidableEq W]
    {A : SgM V} {B : SgM W} (hA : sgGraph A) (hB : sgGraph B) :
    sgGraph (sgCartesian A B) := by
  refine ⟨fun x => ?_, fun x y => ?_, fun x y => ?_⟩
  · show (if x.1 = x.1 then B x.2 x.2 else if x.2 = x.2 then A x.1 x.1 else 0) = 0
    rw [if_pos rfl]; exact hB.1 x.2
  · show (if x.1 = y.1 then B x.2 y.2 else if x.2 = y.2 then A x.1 y.1 else 0)
        = (if y.1 = x.1 then B y.2 x.2 else if y.2 = x.2 then A y.1 x.1 else 0)
    by_cases h1 : x.1 = y.1
    · rw [if_pos h1, if_pos h1.symm]; exact hB.2.1 x.2 y.2
    · by_cases h2 : x.2 = y.2
      · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 h.symm), if_pos h2.symm]
        exact hA.2.1 x.1 y.1
      · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 h.symm),
          if_neg (fun h => h2 h.symm)]
  · by_cases h1 : x.1 = y.1
    · simp only [sgCartesian, Matrix.of_apply, if_pos h1]
      exact hB.2.2 x.2 y.2
    · by_cases h2 : x.2 = y.2
      · simp only [sgCartesian, Matrix.of_apply, if_neg h1, if_pos h2]
        exact hA.2.2 x.1 y.1
      · simp only [sgCartesian, Matrix.of_apply, if_neg h1, if_neg h2]
        exact Or.inl rfl

theorem w559_balanced_cartesian {V W : Type} [DecidableEq V] [DecidableEq W]
    {A : SgM V} {B : SgM W} (hA : sgGraph A) (hB : sgGraph B)
    (εA : V → ℝ) (hεA : ∀ i, (εA i) ^ 2 = 1)
    (hsA : ∀ i j, A i j = εA i * εA j * |A i j|)
    (εB : W → ℝ) (hεB : ∀ i, (εB i) ^ 2 = 1)
    (hsB : ∀ i j, B i j = εB i * εB j * |B i j|) :
    sgBalanced (sgCartesian A B) := by
  apply w559_balanced_of_signing (w559_graph_cartesian hA hB)
    (fun x => εA x.1 * εB x.2)
  · intro x
    rw [mul_pow, hεA, hεB, mul_one]
  · intro x y
    by_cases h1 : x.1 = y.1
    · have e1 : (εA x.1) ^ 2 = 1 := hεA x.1
      simp only [sgCartesian, Matrix.of_apply, if_pos h1]
      conv_lhs => rw [hsB x.2 y.2]
      rw [← h1]
      have : εA x.1 * εB x.2 * (εA x.1 * εB y.2)
          = εB x.2 * εB y.2 := by
        have h2 : εA x.1 * εA x.1 = 1 := by
          rw [← sq]; exact e1
        calc εA x.1 * εB x.2 * (εA x.1 * εB y.2)
            = (εA x.1 * εA x.1) * (εB x.2 * εB y.2) := by ring
          _ = εB x.2 * εB y.2 := by rw [h2, one_mul]
      rw [this]
    · by_cases h2 : x.2 = y.2
      · have e2 : (εB x.2) ^ 2 = 1 := hεB x.2
        simp only [sgCartesian, Matrix.of_apply, if_neg h1, if_pos h2]
        conv_lhs => rw [hsA x.1 y.1]
        rw [← h2]
        have h2' : εB x.2 * εB x.2 = 1 := by rw [← sq]; exact e2
        have : εA x.1 * εB x.2 * (εA y.1 * εB x.2)
            = εA x.1 * εA y.1 := by
          calc εA x.1 * εB x.2 * (εA y.1 * εB x.2)
              = (εB x.2 * εB x.2) * (εA x.1 * εA y.1) := by ring
            _ = εA x.1 * εA y.1 := by rw [h2', one_mul]
        rw [this]
      · simp only [sgCartesian, Matrix.of_apply, if_neg h1, if_neg h2]
        simp

noncomputable def w559_eps {n : ℕ} (A : SgM (Fin n)) (i : Fin n) : ℝ :=
  ∏ k ∈ Finset.range i.val,
    if h : k + 1 < n then A ⟨k, by omega⟩ ⟨k + 1, h⟩ else 1

theorem w559_eps_zero {n : ℕ} (A : SgM (Fin n)) (i : Fin n) (hi : i.val = 0) :
    w559_eps A i = 1 := by
  simp [w559_eps, hi]

theorem w559_eps_succ {n : ℕ} (A : SgM (Fin n)) {i j : Fin n}
    (hij : j.val = i.val + 1) :
    w559_eps A j = w559_eps A i * A i j := by
  have hlt : i.val + 1 < n := by rw [← hij]; exact j.isLt
  unfold w559_eps
  rw [hij, Finset.prod_range_succ, dif_pos hlt]
  congr 2
  exact Fin.ext hij.symm

theorem w559_eps_sq {n : ℕ} {A : SgM (Fin n)}
    (hadj : ∀ k (hk : k + 1 < n), |A ⟨k, by omega⟩ ⟨k + 1, hk⟩| = 1)
    (i : Fin n) : (w559_eps A i) ^ 2 = 1 := by
  unfold w559_eps
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro k hk
  rw [Finset.mem_range] at hk
  have hlt : k + 1 < n := by
    have := i.isLt; omega
  rw [dif_pos hlt, ← sq_abs, hadj k hlt, one_pow]

theorem w559_signing_adjacent {n : ℕ} {A : SgM (Fin n)} (hA : sgGraph A)
    (hadj : ∀ k (hk : k + 1 < n), |A ⟨k, by omega⟩ ⟨k + 1, hk⟩| = 1)
    {i j : Fin n} (hij : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    A i j = w559_eps A i * w559_eps A j * |A i j| := by
  have habs : |A i j| = 1 := by
    rcases hij with h | h
    · have h2 := hadj i.val (by rw [← h]; exact j.isLt)
      rw [← h2]
      congr 2 <;> exact Fin.ext (by simp [h])
    · have h2 := hadj j.val (by rw [← h]; exact i.isLt)
      rw [hA.2.1 i j, ← h2]
      congr 2 <;> exact Fin.ext (by simp [h])
  rw [habs, mul_one]
  rcases hij with h | h
  · rw [w559_eps_succ A h]
    have hsq : w559_eps A i * w559_eps A i = 1 := by
      rw [← sq]; exact w559_eps_sq hadj i
    calc A i j = (w559_eps A i * w559_eps A i) * A i j := by
          rw [hsq, one_mul]
      _ = w559_eps A i * (w559_eps A i * A i j) := by ring
  · rw [w559_eps_succ A h, hA.2.1 j i]
    have hsq : w559_eps A j * w559_eps A j = 1 := by
      rw [← sq]; exact w559_eps_sq hadj j
    calc A i j = (w559_eps A j * w559_eps A j) * A i j := by
          rw [hsq, one_mul]
      _ = (w559_eps A j * A i j) * w559_eps A j := by ring

theorem w559_path_signing {n : ℕ} {r : ℕ} {A : SgM (Fin n)} (h : sgPath A r) :
    ∃ ε : Fin n → ℝ, (∀ i, (ε i) ^ 2 = 1) ∧
      ∀ i j, A i j = ε i * ε j * |A i j| := by
  have hadj : ∀ k (hk : k + 1 < n), |A ⟨k, by omega⟩ ⟨k + 1, hk⟩| = 1 := by
    intro k hk
    rw [h.2.2.2.2]
    simp [sgNext, show ¬ (k + 1 + 1 = k) by omega]
  refine ⟨w559_eps A, fun i => w559_eps_sq hadj i, fun i j => ?_⟩
  by_cases h0 : A i j = 0
  · rw [h0]; simp
  · apply w559_signing_adjacent h.2.2.1 hadj
    by_cases c1 : i.val + 1 = j.val
    · exact Or.inl c1.symm
    · by_cases c2 : j.val + 1 = i.val
      · exact Or.inr c2.symm
      · exfalso
        apply h0
        have hf := h.2.2.2.2 i j
        simp [sgNext, c1, c2] at hf
        exact hf

def w559_next {n : ℕ} (k : Fin n) : Fin n :=
  ⟨(k.val + 1) % n, Nat.mod_lt _ (by have := k.isLt; omega)⟩

def w559_prev {n : ℕ} (k : Fin n) : Fin n :=
  ⟨(k.val + n - 1) % n, Nat.mod_lt _ (by have := k.isLt; omega)⟩

theorem w559_next_val {n : ℕ} (k : Fin n) :
    (w559_next k).val = if k.val + 1 < n then k.val + 1 else 0 := by
  show (k.val + 1) % n = if k.val + 1 < n then k.val + 1 else 0
  by_cases hk : k.val + 1 < n
  · rw [if_pos hk, Nat.mod_eq_of_lt hk]
  · rw [if_neg hk]
    have h1 : k.val + 1 = n := by have := k.isLt; omega
    rw [h1, Nat.mod_self]

theorem w559_prev_val {n : ℕ} (k : Fin n) :
    (w559_prev k).val = if k.val = 0 then n - 1 else k.val - 1 := by
  show (k.val + n - 1) % n = if k.val = 0 then n - 1 else k.val - 1
  by_cases hk : k.val = 0
  · rw [if_pos hk, hk]
    simp only [zero_add]
    exact Nat.mod_eq_of_lt (by have := k.isLt; omega)
  · rw [if_neg hk]
    have h1 : k.val + n - 1 = (k.val - 1) + n := by
      have := k.isLt; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := k.isLt; omega)]

theorem w559_prev_next {n : ℕ} (k : Fin n) : w559_prev (w559_next k) = k := by
  apply Fin.ext
  rw [w559_prev_val, w559_next_val]
  by_cases hk : k.val + 1 < n
  · rw [if_pos hk, if_neg (by omega)]; omega
  · rw [if_neg hk, if_pos rfl]
    have := k.isLt; omega

theorem w559_next_prev {n : ℕ} (k : Fin n) : w559_next (w559_prev k) = k := by
  apply Fin.ext
  rw [w559_next_val, w559_prev_val]
  by_cases hk : k.val = 0
  · rw [if_pos hk, if_neg (by have := k.isLt; omega), hk]
  · rw [if_neg hk, if_pos (by have := k.isLt; omega)]; omega

theorem w559_next_ne_prev {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    w559_next k ≠ w559_prev k := by
  intro h
  have hv := congrArg Fin.val h
  rw [w559_next_val, w559_prev_val] at hv
  have := k.isLt
  split_ifs at hv <;> omega

theorem w559_ring_adjacent {n r : ℕ} {A : SgM (Fin n)} (h : sgRing A r)
    {i j : Fin n} (hij : A i j ≠ 0) : j = w559_next i ∨ j = w559_prev i := by
  by_cases c1 : i.val + 1 = j.val
  · left
    apply Fin.ext
    rw [w559_next_val, if_pos (by rw [c1]; exact j.isLt), c1]
  · by_cases c2 : j.val + 1 = i.val
    · right
      apply Fin.ext
      rw [w559_prev_val, if_neg (by omega)]; omega
    · by_cases c3 : i.val = 0 ∧ j.val + 1 = n
      · right
        apply Fin.ext
        rw [w559_prev_val, if_pos c3.1]; omega
      · by_cases c4 : j.val = 0 ∧ i.val + 1 = n
        · left
          apply Fin.ext
          rw [w559_next_val, if_neg (by omega), c4.1]
        · exfalso
          apply hij
          have hf := h.2.2.2.2 i j
          simp [sgNext, c1, c2, c3, c4] at hf
          exact hf

theorem w559_ring_hadj {n r : ℕ} {A : SgM (Fin n)} (h : sgRing A r)
    (k : ℕ) (hk : k + 1 < n) : |A ⟨k, by omega⟩ ⟨k + 1, hk⟩| = 1 := by
  rw [h.2.2.2.2]
  have hn3 := h.1
  have h3 : ¬ (k = 0 ∧ k + 1 + 1 = n) := by
    rintro ⟨rfl, hkn⟩; omega
  simp [sgNext, h3, show ¬ (k + 1 + 1 = k) by omega,
    show ¬ (k + 1 = 0) by omega]

theorem w559_ring_abs_next {n r : ℕ} {A : SgM (Fin n)} (h : sgRing A r)
    (k : Fin n) : |A k (w559_next k)| = 1 := by
  by_cases hk : k.val + 1 < n
  · have h2 := w559_ring_hadj h k.val hk
    rw [← h2]
    congr 2 <;> apply Fin.ext <;> simp [w559_next_val, hk]
  · have hk1 : k.val = n - 1 := by have := k.isLt; omega
    rw [h.2.2.2.2]
    have hn3 := h.1
    have e1 : (w559_next k).val = 0 := by rw [w559_next_val, if_neg hk]
    simp [sgNext, e1, hk1, show ¬ (1 = n - 1) by omega,
      show k.val ≠ 0 by omega, show k.val + 1 = n by omega,
      show ¬ (n - 1 = 0) by omega, show n - 1 + 1 = n by omega, show n ≠ 0 by omega]

theorem w559_ring_neg_card {n r : ℕ} {A : SgM (Fin n)} (h : sgRing A r) :
    (Finset.univ.filter (fun k => A k (w559_next k) = -1)).card = r := by
  have hsum : (∑ i, ∑ j, (if A i j = -1 then (1 : ℝ) else 0))
      = 2 * ((Finset.univ.filter (fun k => A k (w559_next k) = -1)).card : ℝ) := by
    have hpoint : ∀ i : Fin n,
        (∑ j, (if A i j = -1 then (1 : ℝ) else 0))
          = (if A i (w559_next i) = -1 then (1 : ℝ) else 0)
            + (if A i (w559_prev i) = -1 then (1 : ℝ) else 0) := by
      intro i
      rw [← Finset.sum_subset (Finset.subset_univ {w559_next i, w559_prev i})
        (fun j _ hj => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          rw [if_neg]
          intro hneg
          rcases w559_ring_adjacent h (by rw [hneg]; norm_num) with h1 | h1
          · exact hj.1 h1
          · exact hj.2 h1),
        Finset.sum_pair (w559_next_ne_prev h.1 i)]
    rw [Finset.sum_congr rfl (fun i _ => hpoint i), Finset.sum_add_distrib]
    have hreindex : (∑ i, (if A i (w559_prev i) = -1 then (1 : ℝ) else 0))
        = ∑ i, (if A i (w559_next i) = -1 then (1 : ℝ) else 0) := by
      let e : Fin n ≃ Fin n :=
        ⟨w559_next, w559_prev, w559_prev_next, w559_next_prev⟩
      have := Equiv.sum_comp e
        (fun i => (if A i (w559_prev i) = -1 then (1 : ℝ) else 0))
      rw [← this]
      apply Finset.sum_congr rfl
      intro i _
      show (if A (w559_next i) (w559_prev (w559_next i)) = -1 then (1 : ℝ) else 0) = _
      rw [w559_prev_next, h.2.2.1.2.1 (w559_next i) i]
    rw [hreindex]
    have hcard : (∑ i, (if A i (w559_next i) = -1 then (1 : ℝ) else 0))
        = ((Finset.univ.filter (fun k => A k (w559_next k) = -1)).card : ℝ) := by
      rw [Finset.sum_boole]
    rw [hcard]; ring
  have hneg : sgNegEdges A = r := h.2.2.2.1
  unfold sgNegEdges at hneg
  rw [hsum] at hneg
  have : ((Finset.univ.filter (fun k => A k (w559_next k) = -1)).card : ℝ)
      = (r : ℝ) := by linarith
  exact_mod_cast this

theorem w559_ring_prod_next {n r : ℕ} {A : SgM (Fin n)} (h : sgRing A r) :
    (∏ k, A k (w559_next k)) = (-1 : ℝ) ^ r := by
  have hfactor : ∀ k : Fin n, A k (w559_next k)
      = if A k (w559_next k) = -1 then (-1 : ℝ) else 1 := by
    intro k
    have habs := w559_ring_abs_next h k
    rcases eq_or_eq_neg_of_abs_eq habs with h1 | h1
    · rw [if_neg (by rw [h1]; norm_num), h1]
    · rw [if_pos h1, h1]
  rw [Finset.prod_congr rfl (fun k _ => hfactor k),
    ← Finset.prod_filter, Finset.prod_const, w559_ring_neg_card h]

theorem w559_ring_signing {n r : ℕ} {A : SgM (Fin n)} (h : sgRing A r)
    (hr : Even r) :
    ∃ ε : Fin n → ℝ, (∀ i, (ε i) ^ 2 = 1) ∧
      ∀ i j, A i j = ε i * ε j * |A i j| := by
  have hadj : ∀ k (hk : k + 1 < n), |A ⟨k, by omega⟩ ⟨k + 1, hk⟩| = 1 :=
    fun k hk => w559_ring_hadj h k hk
  have hn3 := h.1
  have hwrap : ∀ i j : Fin n, i.val = n - 1 → j.val = 0 →
      A i j = w559_eps A i * w559_eps A j * |A i j| := by
    intro i j hi hj
    have hprod : (∏ k, A k (w559_next k))
        = w559_eps A i * A i j := by
      have hrange : (∏ k, A k (w559_next k))
          = ∏ k ∈ Finset.range n,
            if hk : k < n then A ⟨k, hk⟩ (w559_next ⟨k, hk⟩) else 1 :=
        Finset.prod_fin_eq_prod_range _
      have hrange_eq : Finset.range n
          = insert (n - 1) (Finset.range (n - 1)) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert]
        omega
      rw [hrange, hrange_eq,
        Finset.prod_insert (by simp [Finset.mem_range])]
      have hlast : (if hk : n - 1 < n then
            A ⟨n - 1, hk⟩ (w559_next ⟨n - 1, hk⟩) else 1) = A i j := by
        rw [dif_pos (by omega)]
        have e1 : (⟨n - 1, by omega⟩ : Fin n) = i := Fin.ext hi.symm
        have e2 : w559_next i = j := by
          apply Fin.ext
          rw [w559_next_val, if_neg (by omega), hj]
        rw [e1, e2]
      rw [hlast, mul_comm]
      congr 1
      unfold w559_eps
      rw [hi]
      apply Finset.prod_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [dif_pos (by omega : k < n), dif_pos (by omega : k + 1 < n)]
      congr 2
      apply Fin.ext
      rw [w559_next_val, if_pos (by omega : k + 1 < n)]
    have hprod1 : (∏ k, A k (w559_next k)) = 1 := by
      rw [w559_ring_prod_next h]
      exact Even.neg_one_pow hr
    have habs : |A i j| = 1 := by
      have := w559_ring_abs_next h i
      have hnext : w559_next i = j := by
        apply Fin.ext
        rw [w559_next_val, if_neg (by omega), hj]
      rwa [hnext] at this
    have hepsj : w559_eps A j = 1 := w559_eps_zero A j hj
    rw [habs, hepsj, mul_one, mul_one]
    have heq : w559_eps A i * A i j = 1 := by rw [← hprod]; exact hprod1
    have hsq : w559_eps A i * w559_eps A i = 1 := by
      rw [← sq]; exact w559_eps_sq hadj i
    calc A i j = (w559_eps A i * w559_eps A i) * A i j := by
          rw [hsq, one_mul]
      _ = w559_eps A i * (w559_eps A i * A i j) := by ring
      _ = w559_eps A i := by rw [heq, mul_one]
  refine ⟨w559_eps A, fun i => w559_eps_sq hadj i, fun i j => ?_⟩
  by_cases h0 : A i j = 0
  · rw [h0]; simp
  · rcases w559_ring_adjacent h h0 with hnext | hprev
    · by_cases hadjv : j.val = i.val + 1
      · exact w559_signing_adjacent h.2.2.1 hadj (Or.inl hadjv)
      · apply hwrap
        · have hv : j.val = (w559_next i).val := by rw [hnext]
          rw [w559_next_val] at hv
          by_cases hk : i.val + 1 < n
          · rw [if_pos hk] at hv; omega
          · have := i.isLt; omega
        · have hv : j.val = (w559_next i).val := by rw [hnext]
          rw [w559_next_val] at hv
          by_cases hk : i.val + 1 < n
          · rw [if_pos hk] at hv; omega
          · rwa [if_neg hk] at hv
    · by_cases hadjv : i.val = j.val + 1
      · exact w559_signing_adjacent h.2.2.1 hadj (Or.inr hadjv)
      · have hw := hwrap j i (by
          have hv : j.val = (w559_prev i).val := by rw [hprev]
          rw [w559_prev_val] at hv
          by_cases hk : i.val = 0
          · rwa [if_pos hk] at hv
          · rw [if_neg hk] at hv
            have := i.isLt; omega) (by
          have hv : j.val = (w559_prev i).val := by rw [hprev]
          rw [w559_prev_val] at hv
          by_cases hk : i.val = 0
          · exact hk
          · rw [if_neg hk] at hv
            have := i.isLt; omega)
        calc A i j = A j i := h.2.2.1.2.1 i j
          _ = w559_eps A j * w559_eps A i * |A j i| := hw
          _ = w559_eps A i * w559_eps A j * |A i j| := by
              rw [h.2.2.1.2.1 j i]; ring

theorem prove_claim_68 : claim_68 := by
  constructor
  · intro m n r s A B hA hB
    obtain ⟨εA, hεA, hsA⟩ := w559_path_signing hA
    obtain ⟨εB, hεB, hsB⟩ := w559_path_signing hB
    exact w559_balanced_cartesian hA.2.2.1 hB.2.2.1 εA hεA hsA εB hεB hsB
  · intro m n hm hn
    set base : (Fin m × Fin n) → (Fin m × Fin n) → ℝ := fun i j =>
      sgNext i.1 j.1 * (if i.2 = j.2 then 1 else 0) +
      sgNext j.1 i.1 * (if i.2 = j.2 then 1 else 0) +
      (if i.1 = j.1 then 1 else 0) * (sgNext i.2 j.2 + sgNext j.2 i.2) with hbase
    set cond : (Fin m × Fin n) → (Fin m × Fin n) → Prop := fun i j =>
      (i.1.val = 0 ∧ i.2.val = 0 ∧ j.1.val = 1 ∧ j.2.val = 0) ∨
      (i.1.val = 1 ∧ i.2.val = 0 ∧ j.1.val = 0 ∧ j.2.val = 0) with hcond
    have hnext01 : ∀ x y : Fin m, sgNext x y = 0 ∨ sgNext x y = 1 := by
      intro x y
      unfold sgNext
      split <;> simp
    have hnext01' : ∀ x y : Fin n, sgNext x y = 0 ∨ sgNext x y = 1 := by
      intro x y
      unfold sgNext
      split <;> simp
    have hnextsum : ∀ x y : Fin m, sgNext x y + sgNext y x = 0
        ∨ sgNext x y + sgNext y x = 1 := by
      intro x y
      rcases hnext01 x y with h1 | h1 <;> rcases hnext01 y x with h2 | h2
      · exact Or.inl (by rw [h1, h2]; norm_num)
      · exact Or.inr (by rw [h1, h2]; norm_num)
      · exact Or.inr (by rw [h1, h2]; norm_num)
      · exfalso
        unfold sgNext at h1 h2
        split_ifs at h1 h2 with hc1 hc2
        · omega
        · norm_num at h2
        · norm_num at h1
        · norm_num at h1
    have hnextsum' : ∀ x y : Fin n, sgNext x y + sgNext y x = 0
        ∨ sgNext x y + sgNext y x = 1 := by
      intro x y
      rcases hnext01' x y with h1 | h1 <;> rcases hnext01' y x with h2 | h2
      · exact Or.inl (by rw [h1, h2]; norm_num)
      · exact Or.inr (by rw [h1, h2]; norm_num)
      · exact Or.inr (by rw [h1, h2]; norm_num)
      · exfalso
        unfold sgNext at h1 h2
        split_ifs at h1 h2 with hc1 hc2
        · omega
        · norm_num at h2
        · norm_num at h1
        · norm_num at h1
    have hbase01 : ∀ i j, base i j = 0 ∨ base i j = 1 := by
      intro i j
      by_cases h2 : i.2 = j.2
      · by_cases h1 : i.1 = j.1
        · left
          have hv1 : i.1.val = j.1.val := congrArg Fin.val h1
          have hv2 : i.2.val = j.2.val := congrArg Fin.val h2
          simp [hbase, sgNext, h1, h2, show ¬ (i.1.val + 1 = j.1.val) by omega,
            show ¬ (j.1.val + 1 = i.1.val) by omega,
            show ¬ (i.2.val + 1 = j.2.val) by omega,
            show ¬ (j.2.val + 1 = i.2.val) by omega]
        · have hsum := hnextsum i.1 j.1
          simp only [hbase, if_pos h2, if_neg h1, mul_one, zero_mul, add_zero]
          exact hsum
      · by_cases h1 : i.1 = j.1
        · have hsum := hnextsum' i.2 j.2
          simp only [hbase, if_neg h2, if_pos h1, mul_zero, add_zero, one_mul,
            zero_add]
          exact hsum
        · left
          simp [hbase, h1, h2]
    have hbase_nonneg : ∀ i j, 0 ≤ base i j := by
      intro i j
      rcases hbase01 i j with h | h <;> rw [h] <;> norm_num
    have hbase_symm : ∀ i j, base i j = base j i := by
      intro i j
      by_cases h2 : i.2 = j.2
      · by_cases h1 : i.1 = j.1
        · simp only [hbase, if_pos h2, if_pos h1, if_pos h2.symm, if_pos h1.symm]
          ring
        · simp only [hbase, if_pos h2, if_neg h1, if_pos h2.symm,
            if_neg (fun h : j.1 = i.1 => h1 h.symm)]
          ring
      · by_cases h1 : i.1 = j.1
        · simp only [hbase, if_neg h2, if_pos h1,
            if_neg (fun h : j.2 = i.2 => h2 h.symm), if_pos h1.symm]
          ring
        · simp only [hbase, if_neg h2, if_neg h1,
            if_neg (fun h : j.2 = i.2 => h2 h.symm),
            if_neg (fun h : j.1 = i.1 => h1 h.symm)]
          ring
    have hbase_flip : ∀ i j, cond i j → base i j = 1 := by
      intro i j hc
      rcases hc with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · have he2 : i.2 = j.2 := Fin.ext (by rw [h2, h4])
        have hne1 : i.1 ≠ j.1 := by
          intro hcon
          have := congrArg Fin.val hcon
          rw [h1, h3] at this
          norm_num at this
        simp [hbase, sgNext, he2, hne1, h1, h3]
      · have he2 : i.2 = j.2 := Fin.ext (by rw [h2, h4])
        have hne1 : i.1 ≠ j.1 := by
          intro hcon
          have := congrArg Fin.val hcon
          rw [h1, h3] at this
          norm_num at this
        simp [hbase, sgNext, he2, hne1, h1, h3]
    have hcond_symm : ∀ i j, cond i j → cond j i := by
      intro i j hc
      rcases hc with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · exact Or.inr ⟨h3, h4, h1, h2⟩
      · exact Or.inl ⟨h3, h4, h1, h2⟩
    refine ⟨fun i j => if cond i j then -base i j else base i j, ?_, ?_, ?_⟩
    · refine ⟨fun i => ?_, fun i j => ?_, fun i j => ?_⟩
      · dsimp only
        have hcondii : ¬ cond i i := by
          rintro (⟨h1, -, h3, -⟩ | ⟨h1, -, h3, -⟩) <;> omega
        rw [if_neg hcondii]
        rcases hbase01 i i with h0 | h1
        · exact h0
        · exfalso
          have hv1 : ¬ (i.1.val + 1 = i.1.val) := by omega
          have hv2 : ¬ (i.2.val + 1 = i.2.val) := by omega
          simp [hbase, sgNext, hv1, hv2] at h1
      · dsimp only
        by_cases hc : cond i j
        · rw [if_pos hc, if_pos (hcond_symm i j hc), hbase_symm]
        · have hc' : ¬ cond j i := fun h => hc (hcond_symm j i h)
          rw [if_neg hc, if_neg hc', hbase_symm]
      · dsimp only
        by_cases hc : cond i j
        · rw [if_pos hc, hbase_flip i j hc]
          exact Or.inr (Or.inr rfl)
        · rw [if_neg hc]
          rcases hbase01 i j with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
    · intro hbal
      set v : ℕ → Fin m × Fin n := fun k =>
        if k = 0 then (⟨0, by omega⟩, ⟨0, by omega⟩)
        else if k = 1 then (⟨1, by omega⟩, ⟨0, by omega⟩)
        else if k = 2 then (⟨1, by omega⟩, ⟨1, by omega⟩)
        else if k = 3 then (⟨0, by omega⟩, ⟨1, by omega⟩)
        else (⟨0, by omega⟩, ⟨0, by omega⟩) with hv
      have hval : ∀ i j, (if cond i j then -base i j else base i j)
          = if cond i j then -1 else base i j := by
        intro i j
        by_cases hc : cond i j
        · rw [if_pos hc, if_pos hc, hbase_flip i j hc]
        · rw [if_neg hc, if_neg hc]
      have hg01 : (if cond (v 0) (v 1) then -base (v 0) (v 1) else base (v 0) (v 1)) = -1 := by
        rw [hval, if_pos]
        exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      have hg12 : (if cond (v 1) (v 2) then -base (v 1) (v 2) else base (v 1) (v 2)) = 1 := by
        rw [hval, if_neg]
        · have e1 : (v 1).1 = (v 2).1 := rfl
          have e2 : (v 1).2 ≠ (v 2).2 := by
            intro hcon
            have hv2 := congrArg Fin.val hcon
            simp [hv] at hv2
          simp only [hbase, if_neg e2, if_pos e1]
          simp [hv, sgNext]
        · rintro (⟨h, -, -, -⟩ | ⟨-, -, h, -⟩) <;> simp [hv] at h
      have hg23 : (if cond (v 2) (v 3) then -base (v 2) (v 3) else base (v 2) (v 3)) = 1 := by
        rw [hval, if_neg]
        · have e2 : (v 2).2 = (v 3).2 := rfl
          have e1 : (v 2).1 ≠ (v 3).1 := by
            intro hcon
            have hv2 := congrArg Fin.val hcon
            simp [hv] at hv2
          simp only [hbase, if_pos e2, if_neg e1]
          simp [hv, sgNext]
        · rintro (⟨h, -, -, -⟩ | ⟨-, h, -, -⟩) <;> simp [hv] at h
      have hg30 : (if cond (v 3) (v 4) then -base (v 3) (v 4) else base (v 3) (v 4)) = 1 := by
        rw [hval, if_neg]
        · have e1 : (v 3).1 = (v 4).1 := rfl
          have e2 : (v 3).2 ≠ (v 4).2 := by
            intro hcon
            have hv2 := congrArg Fin.val hcon
            simp [hv] at hv2
          simp only [hbase, if_neg e2, if_pos e1]
          simp [hv, sgNext]
        · rintro (⟨-, h, -, -⟩ | ⟨h, -, -, -⟩) <;> simp [hv] at h
      have hcyc : sgCycle (fun i j => if cond i j then -base i j else base i j) 4 v := by
        refine ⟨by norm_num, rfl, ?_, ?_⟩
        · intro a ha b hb hab
          simp only [Set.mem_Iio] at ha hb
          have h1 := congrArg (fun p : Fin m × Fin n => p.1.val) hab
          have h2 := congrArg (fun p : Fin m × Fin n => p.2.val) hab
          interval_cases a <;> interval_cases b <;>
            first | rfl | (solve | norm_num [hv] at h1 | norm_num [hv] at h2)
        · intro i hi
          interval_cases i
          · show (if cond (v 0) (v 1) then -base (v 0) (v 1)
                else base (v 0) (v 1)) ≠ 0
            rw [hg01]; norm_num
          · show (if cond (v 1) (v 2) then -base (v 1) (v 2)
                else base (v 1) (v 2)) ≠ 0
            rw [hg12]; norm_num
          · show (if cond (v 2) (v 3) then -base (v 2) (v 3)
                else base (v 2) (v 3)) ≠ 0
            rw [hg23]; norm_num
          · show (if cond (v 3) (v 4) then -base (v 3) (v 4)
                else base (v 3) (v 4)) ≠ 0
            rw [hg30]; norm_num
      have h1 := hbal 4 v hcyc
      have hprod : (∏ i ∈ Finset.range 4,
          (fun i j => if cond i j then -base i j else base i j) (v i) (v (i + 1)))
          = -1 := by
        norm_num [Finset.prod_range_succ, hg01, hg12, hg23, hg30]
      unfold sgProd at h1
      have hcontra : (-1 : ℝ) = 1 := by
        rw [← hprod]
        exact h1
      exact absurd hcontra (by norm_num)
    · intro i j
      dsimp only
      by_cases hc : cond i j
      · rw [if_pos hc, abs_neg, abs_of_nonneg (hbase_nonneg i j)]
      · rw [if_neg hc, abs_of_nonneg (hbase_nonneg i j)]

end Sub.S9324
