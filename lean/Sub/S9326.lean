import Mathlib
import Audit.A3374

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9326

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

theorem w559_balanced_ring_left {m n r : ℕ} {A : SgM (Fin m)} {B : SgM (Fin n)}
    (hA : sgRing A r) (hn : 0 < n) (hbal : sgBalanced (sgCartesian A B)) :
    Even r := by
  have hm : 0 < m := by have := hA.1; omega
  set v : ℕ → Fin m × Fin n :=
    fun k => (⟨k % m, Nat.mod_lt _ hm⟩, ⟨0, hn⟩) with hv
  have hfactor : ∀ i (hi : i < m),
      sgCartesian A B (v i) (v (i + 1)) = A ⟨i, hi⟩ (w559_next ⟨i, hi⟩) := by
    intro i hi
    have e1 : (⟨i % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨i, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    have e2 : (⟨(i + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = w559_next ⟨i, hi⟩ := by
      apply Fin.ext
      rw [w559_next_val]
      show (i + 1) % m = if i + 1 < m then i + 1 else 0
      by_cases hk : i + 1 < m
      · rw [if_pos hk, Nat.mod_eq_of_lt hk]
      · rw [if_neg hk]
        have : i + 1 = m := by omega
        rw [this, Nat.mod_self]
    have hne : (⟨i % m, Nat.mod_lt _ hm⟩ : Fin m)
        ≠ ⟨(i + 1) % m, Nat.mod_lt _ hm⟩ := by
      rw [e1, e2]
      intro hcon
      have hv2 := congrArg Fin.val hcon
      rw [w559_next_val] at hv2
      have := hA.1
      split_ifs at hv2 <;> omega
    show sgCartesian A B (⟨i % m, Nat.mod_lt _ hm⟩, ⟨0, hn⟩)
        (⟨(i + 1) % m, Nat.mod_lt _ hm⟩, ⟨0, hn⟩) = _
    simp only [sgCartesian, Matrix.of_apply, if_neg hne, if_pos rfl, if_true]
    rw [e1, e2]
  have hcyc : sgCycle (sgCartesian A B) m v := by
    refine ⟨hA.1, ?_, ?_, ?_⟩
    · apply Prod.ext
      · apply Fin.ext
        simp [hv, Nat.mod_self, Nat.zero_mod]
      · rfl
    · intro a ha b hb hab
      simp only [Set.mem_Iio] at ha hb
      have h1 := congrArg (fun p : Fin m × Fin n => p.1.val) hab
      simp only [hv] at h1
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
      exact h1
    · intro i hi
      rw [hfactor i hi]
      have habs := w559_ring_abs_next hA ⟨i, hi⟩
      intro h0
      rw [h0] at habs
      norm_num at habs
  have hprod : sgProd (sgCartesian A B) m v = (-1 : ℝ) ^ r := by
    rw [sgProd, ← w559_ring_prod_next hA, Finset.prod_fin_eq_prod_range]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [dif_pos hi, hfactor i hi]
  have h1 := hbal m v hcyc
  rw [hprod] at h1
  exact (sgEven r).mp h1

theorem w559_balanced_ring_right {m n s : ℕ} {A : SgM (Fin m)} {B : SgM (Fin n)}
    (hB : sgRing B s) (hm : 0 < m) (hbal : sgBalanced (sgCartesian A B)) :
    Even s := by
  have hn : 0 < n := by have := hB.1; omega
  set v : ℕ → Fin m × Fin n :=
    fun k => (⟨0, hm⟩, ⟨k % n, Nat.mod_lt _ hn⟩) with hv
  have hfactor : ∀ i (hi : i < n),
      sgCartesian A B (v i) (v (i + 1)) = B ⟨i, hi⟩ (w559_next ⟨i, hi⟩) := by
    intro i hi
    have e1 : (⟨i % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨i, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    have e2 : (⟨(i + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = w559_next ⟨i, hi⟩ := by
      apply Fin.ext
      rw [w559_next_val]
      show (i + 1) % n = if i + 1 < n then i + 1 else 0
      by_cases hk : i + 1 < n
      · rw [if_pos hk, Nat.mod_eq_of_lt hk]
      · rw [if_neg hk]
        have : i + 1 = n := by omega
        rw [this, Nat.mod_self]
    show sgCartesian A B (⟨0, hm⟩, ⟨i % n, Nat.mod_lt _ hn⟩)
        (⟨0, hm⟩, ⟨(i + 1) % n, Nat.mod_lt _ hn⟩) = _
    simp only [sgCartesian, Matrix.of_apply, if_pos rfl, if_true]
    rw [e1, e2]
  have hcyc : sgCycle (sgCartesian A B) n v := by
    refine ⟨hB.1, ?_, ?_, ?_⟩
    · apply Prod.ext
      · rfl
      · apply Fin.ext
        simp [hv, Nat.mod_self, Nat.zero_mod]
    · intro a ha b hb hab
      simp only [Set.mem_Iio] at ha hb
      have h1 := congrArg (fun p : Fin m × Fin n => p.2.val) hab
      simp only [hv] at h1
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
      exact h1
    · intro i hi
      rw [hfactor i hi]
      have habs := w559_ring_abs_next hB ⟨i, hi⟩
      intro h0
      rw [h0] at habs
      norm_num at habs
  have hprod : sgProd (sgCartesian A B) n v = (-1 : ℝ) ^ s := by
    rw [sgProd, ← w559_ring_prod_next hB, Finset.prod_fin_eq_prod_range]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [dif_pos hi, hfactor i hi]
  have h1 := hbal n v hcyc
  rw [hprod] at h1
  exact (sgEven s).mp h1

theorem prove_claim_71 : claim_71 := by
  intro m n r s A B hA hB
  constructor
  · intro hbal
    exact ⟨w559_balanced_ring_left hA (by have := hB.1; omega) hbal,
      w559_balanced_ring_right hB (by have := hA.1; omega) hbal⟩
  · rintro ⟨hr, hs⟩
    obtain ⟨εA, hεA, hsA⟩ := w559_ring_signing hA hr
    obtain ⟨εB, hεB, hsB⟩ := w559_ring_signing hB hs
    exact w559_balanced_cartesian hA.2.2.1 hB.2.2.1 εA hεA hsA εB hεB hsB

end Sub.S9326
