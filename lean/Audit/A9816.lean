import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9816

open Matrix Finset
variable {n : ℕ}
open scoped Classical
noncomputable def adjacency (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  G.adjMatrix ℝ

theorem adj_entry (G : SimpleGraph (Fin n)) (i j : Fin n) :
    adjacency G i j = if G.Adj i j then 1 else 0 := G.adjMatrix_apply i j

theorem adj_mem (G : SimpleGraph (Fin n)) (i j : Fin n) :
    adjacency G i j = 0 ∨ adjacency G i j = 1 := by
  rw [adj_entry]
  split <;> simp

abbrev Up (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}
abbrev Toss (n : ℕ) := Up n → Bool

def linked (w : Toss n) (i j : Fin n) : Prop :=
  if h : i < j then w ⟨(i,j),h⟩ = true else
  if h : j < i then w ⟨(j,i),h⟩ = true else False

def graphOf (w : Toss n) : SimpleGraph (Fin n) where
  Adj := linked w
  symm := ⟨by
    intro i j
    rcases lt_trichotomy i j with h|rfl|h
    · simp [linked, h, not_lt.mpr h.le]
    · exact id
    · simp [linked, h, not_lt.mpr h.le]⟩
  loopless := ⟨by intro i; simp [linked]⟩

noncomputable def graphEquiv (n : ℕ) : Toss n ≃ SimpleGraph (Fin n) where
  toFun := graphOf
  invFun G e := decide (G.Adj e.val.1 e.val.2)
  left_inv w := by
    funext e
    rcases e with ⟨⟨i,j⟩,h⟩
    change i < j at h
    simp [graphOf, linked, h]
  right_inv G := by
    ext i j
    rcases lt_trichotomy i j with h|rfl|h
    · simp [graphOf, linked, h]
    · simp [graphOf]
    · simp [graphOf, linked, h, not_lt.mpr h.le, G.adj_comm (v := j)]

noncomputable def adjT (w : Toss n) := adjacency (graphOf w)

theorem adjT_entry (w : Toss n) (e : Up n) :
    adjT w e.val.1 e.val.2 = if w e then 1 else 0 := by
  rcases e with ⟨⟨i,j⟩,h⟩
  change i < j at h
  simp [adjT, adj_entry, graphOf, linked, h]

def turn (e : Up n) (w : Toss n) : Toss n := fun r => if r = e then !(w r) else w r

def turnEquiv (e : Up n) : Toss n ≃ Toss n :=
  Function.Involutive.toPerm (turn e) (by
    intro w
    funext r
    by_cases h : r = e <;> simp [turn, h])

open scoped BigOperators

theorem avg_reindex {α β : Type} [Fintype α] [Fintype β] (u : α ≃ β) (f : β → ℝ) :
    (𝔼 a, f (u a)) = 𝔼 b, f b := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, u.sum_comp, card_univ,
    Fintype.card_congr u, card_univ]

theorem turn_avg (e : Up n) (f : Toss n → ℝ) :
    (𝔼 w, f (turn e w)) = 𝔼 w, f w := avg_reindex (turnEquiv e) f

theorem mean_entry (e : Up n) : (𝔼 w : Toss n, adjT w e.val.1 e.val.2) = 1/2 := by
  have t := turn_avg e (fun w => adjT w e.val.1 e.val.2)
  have hadd : (𝔼 w, (adjT w e.val.1 e.val.2 + adjT (turn e w) e.val.1 e.val.2)) = (1 : ℝ) := by
    have eq (w : Toss n) : adjT w e.val.1 e.val.2 + adjT (turn e w) e.val.1 e.val.2 = 1 := by
      rw [adjT_entry, adjT_entry]
      cases h : w e <;> simp [turn, h]
    simp_rw [eq]
    exact expect_const univ_nonempty _
  rw [expect_add_distrib, t] at hadd
  linarith

noncomputable def tossMean (f : Toss n → ℝ) : ℝ :=
  (∑ w : Toss n, f w) / (Fintype.card (Toss n) : ℝ)

theorem tossMean_eq (f : Toss n → ℝ) : tossMean f = 𝔼 w, f w := by
  rw [tossMean, Finset.expect_eq_sum_div_card,card_univ]

def independentModel : Prop :=
  ∀ n : ℕ, (∀ w : Toss n, (adjT w).IsSymm ∧ ∀ i, adjT w i i = 0) ∧
    ∀ f : Up n → ℝ → ℝ, tossMean (fun w : Toss n => ∏ e, f e (adjT w e.val.1 e.val.2)) =
      ∏ e, ((f e 1 + f e 0) / 2)

theorem derive_independentModel : independentModel := by
  intro n
  constructor
  · exact fun w => ⟨(graphOf w).isSymm_adjMatrix, fun i => by simp [adjT, adj_entry]⟩
  intro f
  let g : Up n → Bool → ℝ := fun e b => f e (if b then 1 else 0)
  rw [tossMean_eq]
  simp_rw [adjT_entry]
  rw [expect_eq_sum_div_card]
  change (∑ w : Toss n, ∏ e, g e (w e)) / _ = _
  rw [← Fintype.prod_sum, card_univ, Fintype.card_fun, Finset.prod_div_distrib]
  simp [g]

def fairMeanVariance : Prop :=
  ∀ n : ℕ, ∀ i j : Fin n, i < j →
    tossMean (fun w : Toss n => adjT w i j) = 1/2 ∧
    tossMean (fun w : Toss n => (adjT w i j ^ 2 - tossMean
      (fun v : Toss n => adjT v i j ^ 2)) ^ 2) = 1/4

theorem derive_fairMeanVariance : fairMeanVariance := by
  intro n i j h
  simp only [tossMean_eq]
  have hm : (𝔼 w : Toss n, adjT w i j) = 1/2 := mean_entry ⟨(i,j),h⟩
  have hp (w : Toss n) : adjT w i j ^ 2 = adjT w i j := by
    rcases adj_mem (graphOf w) i j with h|h <;> simp [adjT,h]
  refine ⟨hm,?_⟩
  simp_rw [hp, hm]
  have he (w : Toss n) : (adjT w i j - 1/2) ^ 2 = 1/4 := by
    rcases adj_mem (graphOf w) i j with h|h <;> norm_num [adjT,h]
  simp_rw [he]
  exact expect_const univ_nonempty _

def fairCylinder (n : ℕ) : Prop :=
  ∀ (S : Finset (Up n)) (b : Up n → Bool),
    tossMean (fun w : Toss n => if ∀ e ∈ S,
      adjT w e.val.1 e.val.2 = (if b e then 1 else 0) then 1 else 0) = (1/2 : ℝ) ^ S.card

def claim_1 : Prop :=
  ∀ n : ℕ, (∀ w : Toss n, (adjT w).IsSymm ∧ ∀ i, adjT w i i = 0) ∧ fairCylinder n

theorem prove_claim_1 : claim_1 := by
  intro n
  refine ⟨(derive_independentModel n).1, ?_⟩
  intro S b
  let hit : Up n → ℝ → ℝ := fun e x => if x = (if b e then 1 else 0) then 1 else 0
  let test : Up n → ℝ → ℝ := fun e x => if e ∈ S then hit e x else 1
  have he (w : Toss n) :
      (∏ e, test e (adjT w e.val.1 e.val.2)) =
      if ∀ e ∈ S, adjT w e.val.1 e.val.2 = (if b e then 1 else 0) then 1 else 0 := by
    simp only [test, prod_ite_mem, univ_inter, hit, prod_boole]
    split_ifs <;> rfl
  have hp (e : Up n) : (test e 1 + test e 0) / 2 =
      if e ∈ S then (1/2 : ℝ) else 1 := by
    by_cases h : e ∈ S <;> cases hb : b e <;> norm_num [test,hit,h,hb]
  have hh := (derive_independentModel n).2 test
  simp_rw [he,hp] at hh
  simpa only [prod_ite_mem,univ_inter,prod_const] using hh

noncomputable def varianceT (X : Toss n → ℝ) : ℝ :=
  let μ := tossMean X
  tossMean (fun w => (X w - μ)^2)

-- The whole sentence at L254-259, including the graph law independently
-- established above. The contradiction uses only the raw moment at k = 1.
def claim_2 : Prop :=
  ∀ n : ℕ, (∀ w : Toss n, (adjT w).IsSymm ∧ ∀ i, adjT w i i = 0) ∧
    fairCylinder n ∧ ∀ i j : Fin n, i < j →
    let X : Toss n → ℝ := fun w => adjT w i j
    tossMean X = 1/2 ∧ varianceT (fun w => X w ^ 2) = 1/4 ∧
    ∀ k : ℕ, 1 ≤ k → tossMean (fun w => X w ^ (2*k)) = 1 / (4 : ℝ) ^ k

theorem raw_and_centered (i j : Fin n) (h : i < j) (k : ℕ) (hk : 1 ≤ k) :
    tossMean (fun w : Toss n => adjT w i j ^ (2*k)) = 1/2 ∧
    tossMean (fun w : Toss n => (adjT w i j - 1/2) ^ (2*k)) = 1 / (4 : ℝ) ^ k := by
  have hr (w : Toss n) : adjT w i j ^ (2*k) = adjT w i j := by
    have hn : 2*k ≠ 0 := by omega
    rcases adj_mem (graphOf w) i j with he|he <;> simp [adjT,he,hn]
  have hc (w : Toss n) : (adjT w i j - 1/2) ^ (2*k) = 1 / (4 : ℝ) ^ k := by
    rw [pow_mul,show (adjT w i j - 1/2)^2 = 1/4 by
      rcases adj_mem (graphOf w) i j with hl|hl <;> norm_num [adjT,hl],one_div,inv_pow,one_div]
  simp_rw [hr,hc]
  refine ⟨(derive_fairMeanVariance n i j h).1,?_⟩
  rw [tossMean_eq]
  exact expect_const univ_nonempty _

theorem refute_claim_2 : ¬ claim_2 := by
  intro hyp
  have hp := ((hyp 2).2.2 0 1 (by decide)).2.2 1 le_rfl
  rw [(raw_and_centered 0 (1 : Fin 2) (by decide) 1 le_rfl).1] at hp
  norm_num at hp

-- With the original adjacency entries the first two numbers agree.
-- The last number instead holds for the centered even moments.
theorem complete_moment_calculation (i j : Fin n) (h : i < j) :
    let X : Toss n → ℝ := fun w => adjT w i j
    tossMean X = 1/2 ∧ varianceT (fun w => X w ^ 2) = 1/4 ∧
      ∀ k : ℕ, 1 ≤ k → tossMean (fun w => X w ^ (2*k)) = 1/2 ∧
        tossMean (fun w => (X w - tossMean X) ^ (2*k)) = 1 / (4 : ℝ) ^ k := by
  obtain ⟨hm,hv⟩ := derive_fairMeanVariance n i j h
  refine ⟨hm, hv, fun k hk => ?_⟩
  dsimp
  rw [hm]
  exact raw_and_centered i j h k hk

end Audit.A9816
