import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8885

open Finset

abbrev Vec29 (n : ℕ) := Fin n → ℝ

noncomputable def total29 {n : ℕ} (x : Vec29 n) : ℝ := ∑ i, x i

noncomputable def quad29 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ) (x : Vec29 n) : ℝ :=
  ∑ i, ∑ j, if G.Adj i j then a * x i ^ 2 + (1-a) * x i * x j else 0

noncomputable def normSq29 {n : ℕ} (x : Vec29 n) : ℝ := ∑ i, x i ^ 2

def kth29 {n : ℕ} (q : Vec29 n → ℝ) (k : ℕ) (t : ℝ) : Prop :=
  (∃ W : Submodule ℝ (Vec29 n), k ≤ Module.finrank ℝ W ∧
    ∀ x ∈ W, t * normSq29 x ≤ q x) ∧
  ¬ ∃ W : Submodule ℝ (Vec29 n), k ≤ Module.finrank ℝ W ∧
    ∀ x ∈ W, x ≠ 0 → t * normSq29 x < q x

open scoped Classical in
noncomputable def hubs29 {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  univ.filter (fun i => ∀ j, i ≠ j → G.Adj i j)

def claim_1 : Prop :=
  ∀ (n k : ℕ), 2 ≤ k → k ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ), 1/2 < a → a ≤ 1 →
      (kth29 (quad29 G a) k (a * n - 1) ↔ k ≤ (hubs29 G).card)

theorem full29 {n : ℕ} (a : ℝ) (x : Vec29 n) :
    (∑ i, ∑ j, if i ≠ j then a * x i ^ 2 + (1-a) * x i * x j else 0) =
      (a * n - 1) * normSq29 x + (1-a) * total29 x ^ 2 := by
  have row (i : Fin n) :
      (∑ j, if i ≠ j then a * x i ^ 2 + (1-a) * x i * x j else 0) =
        (a * n - 1) * x i ^ 2 + (1-a) * total29 x * x i := by
    have term (j : Fin n) :
        (if i ≠ j then a * x i ^ 2 + (1-a) * x i * x j else 0) =
          (a * x i ^ 2 + (1-a) * x i * x j) - (if i = j then x i ^ 2 else 0) := by
      by_cases e : i = j
      · subst j
        simp
        ring
      · simp [e]
    simp_rw [term]
    rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    simp [total29]
    ring
  simp_rw [row]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  unfold normSq29 total29
  ring

theorem restrict29 {n : ℕ} (W : Submodule ℝ (Vec29 n)) (S : Finset (Fin n))
    (hw : 2 ≤ Module.finrank ℝ W)
    (h : ∀ x ∈ W, total29 x = 0 → ∀ i, i ∉ S → x i = 0) :
    Module.finrank ℝ W ≤ S.card := by
  classical
  let t : W →ₗ[ℝ] ℝ :=
    { toFun := fun x => total29 x.val
      map_add' := by intros; simp [total29, Finset.sum_add_distrib]
      map_smul' := by intros; simp [total29, Finset.mul_sum] }
  by_cases hs : S.Nonempty
  · obtain ⟨i,hi⟩ := hs
    let f : W →ₗ[ℝ] (↥S → ℝ) :=
      { toFun := fun x j => if j.val = i then t x else x.val j.val
        map_add' := by
          intro x y
          funext j
          by_cases hj : j.val = i <;> simp [hj]
        map_smul' := by
          intro a x
          funext j
          by_cases hj : j.val = i <;> simp [hj] }
    have inj : Function.Injective f := by
      apply (injective_iff_map_eq_zero f).mpr
      intro x hx
      have ht : total29 x.val = 0 := by
        have hi' := congrFun hx ⟨i,hi⟩
        change t x = 0
        simpa [f] using hi'
      have hz (j : Fin n) (ne : j ≠ i) : x.val j = 0 := by
        by_cases hj : j ∈ S
        · simpa [f,ne] using congrFun hx ⟨j,hj⟩
        · exact h x.val x.property ht j hj
      apply Subtype.ext
      funext j
      change x.val j = 0
      by_cases hj : j = i
      · subst j
        have eq : total29 x.val = x.val i :=
          Finset.sum_eq_single i (fun b _ hb => hz b hb) (by simp)
        exact eq.symm.trans ht
      · exact hz j hj
    simpa using LinearMap.finrank_le_finrank_of_injective inj
  · have inj : Function.Injective t := by
      apply (injective_iff_map_eq_zero t).mpr
      intro x hx
      apply Subtype.ext
      funext j
      exact h x.val x.property hx j (fun hj => hs ⟨j,hj⟩)
    have bad : Module.finrank ℝ W ≤ 1 := by
      simpa using LinearMap.finrank_le_finrank_of_injective inj
    omega

theorem loss29 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : ℝ) (ha : 1/2 < a) (hb : a ≤ 1) (x : Vec29 n) (ht : total29 x = 0) :
    quad29 G a x ≤ (a * n - 1) * normSq29 x ∧
    ((a * n - 1) * normSq29 x ≤ quad29 G a x → ∀ i, i ∉ hubs29 G → x i = 0) := by
  let d : Fin n → Fin n → ℝ := fun i j =>
    (if i ≠ j then a * x i ^ 2 + (1-a) * x i * x j else 0) -
    (if G.Adj i j then a * x i ^ 2 + (1-a) * x i * x j else 0)
  have hgap : ∀ i j, i ≠ j → ¬G.Adj i j →
      (2*a-1) * (x i)^2 ≤ d i j + d j i := by
    intro i j hij hn
    have hnr : ¬G.Adj j i := fun u => hn u.symm
    simp only [d, ite_eq_left hij, ite_eq_left (Ne.symm hij), ite_eq_right hn, ite_eq_right hnr]
    linarith only [mul_nonneg (show 0 ≤ 2*a-1 by linarith) (sq_nonneg (x j)),
      mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (x i+x j))]
  have nn (i j : Fin n) : 0 ≤ d i j + d j i := by
    by_cases hij : i = j
    · subst j
      simp [d]
    by_cases h : G.Adj i j
    · simp only [d, ite_eq_left h, ite_eq_left h.symm, ite_eq_left hij, ite_eq_left (Ne.symm hij), sub_self,
        add_zero, le_refl]
    exact (mul_nonneg (show 0 ≤ 2*a-1 by linarith) (sq_nonneg _)).trans (hgap i j hij h)
  have row (i : Fin n) : 0 ≤ ∑ j, (d i j + d j i) := sum_nonneg fun j _ => nn i j
  have hs : 0 ≤ ∑ i, ∑ j, (d i j + d j i) := sum_nonneg fun i _ => row i
  have hd : (∑ i, ∑ j, d i j) = (a * n - 1) * normSq29 x - quad29 G a x := by
    simp only [d, sum_sub_distrib, full29, ht, ne_eq, quad29]
    ring
  have he : (∑ i, ∑ j, (d i j + d j i)) =
      2 * ((a * n - 1) * normSq29 x - quad29 G a x) := by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun i j => d j i), hd, two_mul]
  constructor
  · linarith only [he, hs]
  intro h i hi
  have hz : (∑ i, ∑ j, (d i j + d j i)) = 0 := by linarith only [he, hs, h]
  have ri := (sum_eq_zero_iff_of_nonneg (fun i _ => row i)).mp hz i (mem_univ i)
  have heach := (sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).mp ri
  have missing : ¬ ∀ j, i ≠ j → G.Adj i j :=
    fun hall => hi (by simpa only [hubs29, mem_filter, mem_univ, true_and] using hall)
  push Not at missing
  obtain ⟨j, hij, hn⟩ := missing
  by_contra hx
  exact (mul_pos (show 0 < 2*a-1 by linarith) (sq_pos_of_ne_zero hx)).not_ge
    ((hgap i j hij hn).trans (heach j (mem_univ j)).le)

theorem space29 {n : ℕ} (S : Finset (Fin n)) :
    ∃ W : Submodule ℝ (Vec29 n), S.card ≤ Module.finrank ℝ W ∧
      ∀ x ∈ W, ∀ i, i ∉ S → x i = 0 := by
  let f : (↥S → ℝ) →ₗ[ℝ] Vec29 n :=
    { toFun := fun v i => if h : i ∈ S then v ⟨i, h⟩ else 0
      map_add' := by
        intro x y
        funext i
        by_cases h : i ∈ S <;> simp [h]
      map_smul' := by
        intro c x
        funext i
        by_cases h : i ∈ S <;> simp [h] }
  have hf : Function.Injective f := by
    intro x y eq
    funext i
    simpa [f, i.property] using congrFun eq i.val
  refine ⟨LinearMap.range f, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hf]
    simp
  · rintro x ⟨v, rfl⟩ i hi
    simp [f, hi]

theorem hub29 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : ℝ)
    (hb : a ≤ 1) (x : Vec29 n) (hs : ∀ i, i ∉ hubs29 G → x i = 0) :
    (a * n - 1) * normSq29 x ≤ quad29 G a x := by
  have term (i j : Fin n) :
      (if G.Adj i j then a * x i ^ 2 + (1-a) * x i * x j else 0) =
      (if i ≠ j then a * x i ^ 2 + (1-a) * x i * x j else 0) := by
    by_cases e : i = j
    · subst j
      simp
    by_cases h : i ∈ hubs29 G
    · simp only [hubs29, mem_filter, mem_univ, true_and] at h
      have adj := h j e
      simp [adj, e]
    · simp [hs i h]
  unfold quad29
  simp_rw [term]
  rw [full29]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg _))

theorem prove_claim_1 : claim_1 := by
  intro n k hk _ G _ a ha hb
  constructor
  · rintro ⟨⟨W, hw, h⟩, _⟩
    exact hw.trans (restrict29 W (hubs29 G) (hk.trans hw)
      (fun x hx ht => (loss29 G a ha hb x ht).2 (h x hx)))
  · intro enough
    obtain ⟨W, hw, h⟩ := space29 (hubs29 G)
    refine ⟨⟨W, enough.trans hw, fun x hx => hub29 G a hb x (h x hx)⟩, ?_⟩
    rintro ⟨U, hu, strict⟩
    have small := restrict29 U ∅ (hk.trans hu) (by
      intro x hx ht i _
      by_cases hx0 : x = 0
      · simp [hx0]
      exact False.elim ((not_lt_of_ge (loss29 G a ha hb x ht).1) (strict x hx hx0)))
    simp only [card_empty] at small
    omega

end Audit.A8885
