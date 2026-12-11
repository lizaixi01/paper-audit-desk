import Mathlib

set_option autoImplicit false

namespace Audit.A2443

open scoped BigOperators

universe u
def deltaCount (K : Type u) [Field K] [Fintype K] [DecidableEq K] (f : K → K) (a b : K) : ℕ :=
  (Finset.univ.filter (fun x : K => f (x + a) - f x = b)).card

def omegaCount (K : Type u) [Field K] [Fintype K] [DecidableEq K] (f : K → K) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : K × K => deltaCount K f p.1 p.2 = i)).card

def n4Type (K : Type u) [Field K] [Fintype K] [DecidableEq K] (f : K → K) : Type u :=
  {q : K × K × K × K // q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = 0 ∧
    f q.1 - f q.2.1 + f q.2.2.1 - f q.2.2.2 = 0}

def eqType (K : Type u) [Field K] [Fintype K] [DecidableEq K] (f : K → K) : Type u :=
  {p : K × K × K // f (p.2.1 + p.1) - f p.2.1 = f (p.2.2 + p.1) - f p.2.2}

def n4Equiv (K : Type u) [Field K] [Fintype K] [DecidableEq K] (f : K → K) :
    n4Type K f ≃ eqType K f where
  toFun q := ⟨(q.1.1 - q.1.2.1, q.1.2.1, q.1.2.2.1), by
    have h1 := q.2.1
    have h2 := q.2.2
    have hx1 : q.1.1 = q.1.2.1 + (q.1.1 - q.1.2.1) := by abel
    have hx4 : q.1.2.2.2 = q.1.2.2.1 + (q.1.1 - q.1.2.1) := by
      have h := eq_of_sub_eq_zero h1
      simpa [add_comm] using h.symm
    have h2' : (f q.1.1 - f q.1.2.1) - (f q.1.2.2.2 - f q.1.2.2.1) = 0 := by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h2
    have h2eq : f q.1.1 - f q.1.2.1 = f q.1.2.2.2 - f q.1.2.2.1 := sub_eq_zero.mp h2'
    rw [hx1, hx4] at h2eq
    simpa [add_comm] using h2eq
  ⟩
  invFun p := ⟨(p.1.2.1 + p.1.1, p.1.2.1, p.1.2.2, p.1.2.2 + p.1.1), by
    constructor
    · ring
    · rw [p.2]
      ring
  ⟩
  left_inv q := by
    apply Subtype.ext
    have hx4 : q.1.2.2.2 = q.1.2.2.1 + (q.1.1 - q.1.2.1) := by
      have h := eq_of_sub_eq_zero q.2.1
      simpa [add_comm] using h.symm
    ext <;> simp [hx4] <;> abel_nf
  right_inv p := by
    apply Subtype.ext
    ext <;> simp <;> abel_nf

lemma homega (K : Type u) [Field K] [Fintype K] [DecidableEq K] (f : K → K) (i : ℕ) :
    omegaCount K f i = ∑ p : K × K, if deltaCount K f p.1 p.2 = i then 1 else 0 := by
  unfold omegaCount
  rw [Finset.card_eq_sum_ones]
  rw [Finset.sum_filter]

lemma hsum_g (K : Type u) [Field K] [Fintype K] [DecidableEq K] (f : K → K)
    (g : ℕ → ℕ) :
    (∑ i ∈ Finset.range (Fintype.card K + 1), g i * omegaCount K f i) =
      ∑ p : K × K, g (deltaCount K f p.1 p.2) := by
  calc
    (∑ i ∈ Finset.range (Fintype.card K + 1), g i * omegaCount K f i)
        = ∑ i ∈ Finset.range (Fintype.card K + 1), ∑ p : K × K,
            g i * (if deltaCount K f p.1 p.2 = i then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [homega]
            rw [Finset.mul_sum]
    _ = ∑ p : K × K, ∑ i ∈ Finset.range (Fintype.card K + 1),
            g i * (if deltaCount K f p.1 p.2 = i then 1 else 0) := by
            rw [Finset.sum_comm]
    _ = ∑ p : K × K, g (deltaCount K f p.1 p.2) := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [Finset.sum_eq_single (deltaCount K f p.1 p.2)]
            · simp
            · intro b hb hne
              simp [Ne.symm hne]
            · intro hnot
              simp only [Finset.mem_range] at hnot
              have hle : deltaCount K f p.1 p.2 ≤ Fintype.card K := by
                unfold deltaCount
                exact Finset.card_filter_le _ _
              omega

lemma hdelta_sum (K : Type u) [Field K] [Fintype K] [DecidableEq K] (f : K → K) :
    (∑ p : K × K, deltaCount K f p.1 p.2) = (Fintype.card K) ^ 2 := by
  have hd (a : K) : (∑ b : K, deltaCount K f a b) = Fintype.card K := by
    calc
      (∑ b : K, deltaCount K f a b)
          = ∑ b : K, ∑ x : K, if f (x + a) - f x = b then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro b hb
              unfold deltaCount
              rw [Finset.card_eq_sum_ones]
              rw [Finset.sum_filter]
      _ = ∑ x : K, ∑ b : K, if f (x + a) - f x = b then 1 else 0 := by
              rw [Finset.sum_comm]
      _ = ∑ x : K, 1 := by
              apply Finset.sum_congr rfl
              intro x hx
              rw [Finset.sum_eq_single (f (x + a) - f x)]
              · simp
              · intro b hb hne
                simp [Ne.symm hne]
              · intro hnot
                simp at hnot
      _ = Fintype.card K := by simp
  calc
    (∑ p : K × K, deltaCount K f p.1 p.2) = ∑ a : K, ∑ b : K, deltaCount K f a b := by
      rw [Fintype.sum_prod_type]
    _ = ∑ a : K, Fintype.card K := by
      apply Finset.sum_congr rfl
      intro a ha
      exact hd a
    _ = (Fintype.card K) ^ 2 := by simp [pow_two]

def n4Count (K : Type u) [Field K] [Fintype K] [DecidableEq K] (f : K → K) : ℕ :=
  (Finset.univ.filter (fun q : K × K × K × K =>
    q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = 0 ∧
    f q.1 - f q.2.1 + f q.2.2.1 - f q.2.2.2 = 0)).card

def predE (K : Type u) [Field K] [Fintype K] [DecidableEq K] (f : K → K)
    (t : K × K × K) : Prop :=
  f (t.2.1 + t.1) - f t.2.1 = f (t.2.2 + t.1) - f t.2.2

def predEB (K : Type u) [Field K] [Fintype K] [DecidableEq K] (f : K → K)
    (t : K × K × K) : Bool :=
  decide (f (t.2.1 + t.1) - f t.2.1 = f (t.2.2 + t.1) - f t.2.2)

lemma hsq_sum (K : Type u) [Field K] [Fintype K] [DecidableEq K] (f : K → K) :
    (∑ p : K × K, deltaCount K f p.1 p.2 ^ 2) =
      ∑ t : K × K × K, if predEB K f t then 1 else 0 := by
  calc
    (∑ p : K × K, deltaCount K f p.1 p.2 ^ 2)
        = ∑ p : K × K, (∑ x : K, if f (x + p.1) - f x = p.2 then 1 else 0) *
            (∑ y : K, if f (y + p.1) - f y = p.2 then 1 else 0) := by
              apply Finset.sum_congr rfl
              intro p hp
              rw [pow_two]
              congr 1
              · unfold deltaCount
                rw [Finset.card_eq_sum_ones, Finset.sum_filter]
              · unfold deltaCount
                rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ p : K × K, ∑ x : K, ∑ y : K,
          (if f (x + p.1) - f x = p.2 then 1 else 0) *
          (if f (y + p.1) - f y = p.2 then 1 else 0) := by
              apply Finset.sum_congr rfl
              intro p hp
              rw [Finset.sum_mul_sum]
    _ = ∑ a : K, ∑ b : K, ∑ x : K, ∑ y : K,
          (if f (x + a) - f x = b then 1 else 0) *
          (if f (y + a) - f y = b then 1 else 0) := by
              rw [Fintype.sum_prod_type]
    _ = ∑ a : K, ∑ x : K, ∑ y : K, ∑ b : K,
          (if f (x + a) - f x = b then 1 else 0) *
          (if f (y + a) - f y = b then 1 else 0) := by
              apply Finset.sum_congr rfl
              intro a ha
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro b hb
              rw [Finset.sum_comm]
    _ = ∑ a : K, ∑ x : K, ∑ y : K, if f (x + a) - f x = f (y + a) - f y then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro a ha
              apply Finset.sum_congr rfl
              intro x hx
              apply Finset.sum_congr rfl
              intro y hy
              by_cases h : f (x + a) - f x = f (y + a) - f y
              · rw [← h]
                rw [Finset.sum_eq_single (f (x + a) - f x)]
                · simp
                · intro b hb hne
                  simp [Ne.symm hne]
                · intro hnot
                  simp at hnot
              · simp [h]
    _ = ∑ t : K × K × K, if predEB K f t then 1 else 0 := by
              rw [Fintype.sum_prod_type]
              apply Finset.sum_congr rfl
              intro a ha
              rw [Fintype.sum_prod_type]
              simp [predEB]

theorem theoremOneAux (K : Type u) [Field K] [Fintype K] [DecidableEq K] (f : K → K) :
    let q := Fintype.card K
    (∑ i ∈ Finset.range (q + 1), omegaCount K f i) = q ^ 2 ∧
    (∑ i ∈ Finset.range (q + 1), i * omegaCount K f i) = q ^ 2 ∧
    (∑ i ∈ Finset.range (q + 1), i ^ 2 * omegaCount K f i) = n4Count K f := by
  classical
  haveI : DecidablePred (predE K f) := fun t => by
    unfold predE
    infer_instance
  dsimp only
  constructor
  · rw [show (∑ i ∈ Finset.range (Fintype.card K + 1), omegaCount K f i) =
        ∑ i ∈ Finset.range (Fintype.card K + 1), 1 * omegaCount K f i by simp]
    rw [hsum_g K f (fun _ => 1)]
    simp [pow_two]
  constructor
  · rw [hsum_g K f (fun i => i)]
    simpa using hdelta_sum K f
  · rw [hsum_g K f (fun i => i ^ 2)]
    rw [hsq_sum]
    letI : Fintype (eqType K f) := by unfold eqType; infer_instance
    letI : Fintype (n4Type K f) := by unfold n4Type; infer_instance
    have hE : Fintype.card (eqType K f) =
        (Finset.univ.filter (fun t : K × K × K => predE K f t)).card := by
      unfold eqType
      rw [Fintype.card_subtype]
      apply congrArg Finset.card
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp [predE]
    have hN : Fintype.card (n4Type K f) = n4Count K f := by
      unfold n4Count
      unfold n4Type
      rw [Fintype.card_subtype]
    have hS : (∑ t : K × K × K, if predEB K f t then 1 else 0) =
        (Finset.univ.filter (fun t : K × K × K => predE K f t)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro t ht
      by_cases h : predE K f t
      · have h' : f (t.2.1 + t.1) - f t.2.1 = f (t.2.2 + t.1) - f t.2.2 := by
          simpa [predE] using h
        simp [predEB, h', h]
      · have hp : ¬ f (t.2.1 + t.1) - f t.2.1 = f (t.2.2 + t.1) - f t.2.2 := by
          simpa [predE] using h
        simp [predEB, hp, h]
    calc
      (∑ t : K × K × K, if predEB K f t then 1 else 0)
          = (Finset.univ.filter (fun t : K × K × K => predE K f t)).card := hS
      _ = Fintype.card (eqType K f) := hE.symm
      _ = Fintype.card (n4Type K f) := (Fintype.card_congr (n4Equiv K f)).symm
      _ = n4Count K f := hN


def claim_1 : Prop :=
  ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K] (f : K → K),
    let q := Fintype.card K
    (∑ i ∈ Finset.range (q + 1), omegaCount K f i) = q ^ 2 ∧
    (∑ i ∈ Finset.range (q + 1), i * omegaCount K f i) = q ^ 2 ∧
    (∑ i ∈ Finset.range (q + 1), i ^ 2 * omegaCount K f i) = n4Count K f

theorem prove_claim_1 : claim_1 := by
  intro K instF instFT instDE f
  exact theoremOneAux K f

def f7 (x : ZMod 7) : ZMod 7 := x ^ 5 + x ^ 2

def omega7 (i : ℕ) : ℕ :=
  letI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  omegaCount (ZMod 7) f7 i

def claim_2 : Prop :=
  omega7 0 = 18 ∧ omega7 1 = 12 ∧ omega7 2 = 18 ∧ omega7 7 = 1

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have h1 : omega7 1 = 18 := by decide
  have h2 : omega7 1 = 12 := h.2.1
  rw [h1] at h2
  norm_num at h2

end Audit.A2443
