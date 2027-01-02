import Mathlib
import Audit.A10232
import Audit.A10232s41

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s41

private lemma card_filter_eq_bool (n p : ℕ) (i : Fin n) (j : Fin p) (b : Bool) :
    (Finset.univ.filter (fun s : Fin n → Fin p → Bool => s i j = b)).card * 2 =
      Fintype.card (Fin n → Fin p → Bool) := by
  classical
  let e : (Fin n → Fin p → Bool) ≃ (Fin n → Fin p → Bool) :=
    { toFun := fun s i' j' => if i' = i ∧ j' = j then !s i' j' else s i' j'
      invFun := fun s i' j' => if i' = i ∧ j' = j then !s i' j' else s i' j'
      left_inv := fun s => by
        funext i' j'
        by_cases h : i' = i ∧ j' = j <;> simp [h]
      right_inv := fun s => by
        funext i' j'
        by_cases h : i' = i ∧ j' = j <;> simp [h] }
  have hbij : (Finset.univ.filter (fun s : Fin n → Fin p → Bool => s i j = b)).card =
      (Finset.univ.filter (fun s : Fin n → Fin p → Bool => s i j = !b)).card := by
    refine Finset.card_bij (fun s _ => e s) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      simp [e, hs]
    · intro s₁ _ s₂ _ h
      exact e.injective h
    · intro s hs
      refine ⟨e s, ?_, e.right_inv s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      simp [e, hs]
  have hpart : (Finset.univ.filter (fun s : Fin n → Fin p → Bool => s i j = b)).card +
      (Finset.univ.filter (fun s : Fin n → Fin p → Bool => s i j = !b)).card =
      Fintype.card (Fin n → Fin p → Bool) := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → Fin p → Bool)))
      (p := fun s => s i j = b)
    have hfilt : Finset.univ.filter (fun s : Fin n → Fin p → Bool => ¬s i j = b) =
        Finset.univ.filter (fun s : Fin n → Fin p → Bool => s i j = !b) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases s i j <;> cases b <;> simp
    rw [hfilt, Finset.card_univ] at h1
    exact h1
  omega

private lemma uniformProb_entry (n p : ℕ) (i : Fin n) (j : Fin p) (b : Bool) :
    Audit.A10232s41.uniformProb (fun s : Fin n → Fin p → Bool => s i j = b) = (1 / 2 : ℝ) := by
  unfold Audit.A10232s41.uniformProb
  have hc := card_filter_eq_bool n p i j b
  have hpos : (0 : ℝ) < (Fintype.card (Fin n → Fin p → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin n → Fin p → Bool)
  have hcR : ((Finset.univ.filter (fun s : Fin n → Fin p → Bool => s i j = b)).card : ℝ) * 2 =
      (Fintype.card (Fin n → Fin p → Bool) : ℝ) := by exact_mod_cast hc
  rw [div_eq_iff hpos.ne']
  linarith

private lemma uniformProb_singleton (n p : ℕ) (t : Fin n → Fin p → Bool) :
    Audit.A10232s41.uniformProb (fun s : Fin n → Fin p → Bool => s = t) =
      (1 / (2 : ℝ) ^ (n * p)) := by
  unfold Audit.A10232s41.uniformProb
  have hcard1 : (Finset.univ.filter (fun s : Fin n → Fin p → Bool => s = t)).card = 1 := by
    have : Finset.univ.filter (fun s : Fin n → Fin p → Bool => s = t) = {t} := by
      ext s; simp
    rw [this, Finset.card_singleton]
  have hcardA : Fintype.card (Fin n → Fin p → Bool) = 2 ^ (n * p) := by
    simp [Fintype.card_pi, ← pow_mul, mul_comm]
  rw [hcard1, hcardA]
  push_cast
  rfl

private lemma pooling_eq {n p : ℕ} (X ε : Audit.A10232.Mat n p) (b : Audit.A10232.V p)
    (hbin : Audit.A10232.binaryArray X ε) (i : Fin n) :
    (X.mulVec b) i =
      ((∑ j ∈ Finset.univ.filter (fun j => ε i j = 1), b j) -
       ∑ j ∈ Finset.univ.filter (fun j => ε i j = -1), b j) / Real.sqrt n := by
  have h1 : (X.mulVec b) i = ∑ j : Fin p, (ε i j * b j) / Real.sqrt n := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hbin i j).2]
    ring
  rw [h1, ← Finset.sum_div]
  congr 1
  have hpart := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun j : Fin p => ε i j = 1) (f := fun j => ε i j * b j)).symm
  rw [hpart, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [hj]
  · have hfilt : Finset.univ.filter (fun j : Fin p => ¬ε i j = 1) =
        Finset.univ.filter (fun j : Fin p => ε i j = -1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases (hbin i j).1 with h | h <;> simp [h] <;> norm_num
    rw [hfilt]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [hj]

theorem solution : Audit.A10232.claim_41 ↔ Audit.A10232s41.claim_1 := by
  constructor
  · intro h n p hn hp
    refine ⟨fun i j => uniformProb_entry n p i j true,
            fun i j => uniformProb_entry n p i j false,
            fun t => uniformProb_singleton n p t,
            fun _ _ _ => rfl,
            fun s j => ?_⟩
    let X : Audit.A10232.Mat n p := Audit.A10232s41.normalizedBinaryDesign n p s
    let ε : Audit.A10232.Mat n p := fun i j => Audit.A10232s41.signValue (s i j)
    have hbin : Audit.A10232.binaryArray X ε := fun i j => by
      refine ⟨?_, rfl⟩
      cases hs : s i j
      · exact Or.inr (by simp [ε, Audit.A10232s41.signValue, hs])
      · exact Or.inl (by simp [ε, Audit.A10232s41.signValue, hs])
    have hu := (h X ε 0 hn hbin).1 j
    change ∑ i : Fin n, X i j * X i j = 1 at hu
    simpa [sq, X] using hu
  · intro h n p X ε b hn hbin
    refine ⟨fun j => ?_, fun i => pooling_eq X ε b hbin i⟩
    have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j)
    let s : Fin n → Fin p → Bool := fun i j => decide (ε i j = 1)
    have hX : X = Audit.A10232s41.normalizedBinaryDesign n p s := by
      funext i j
      rw [(hbin i j).2]
      unfold Audit.A10232s41.normalizedBinaryDesign Audit.A10232s41.signValue
      rcases (hbin i j).1 with h1 | h1 <;> simp [s, h1] <;> norm_num
    have hu := (h n p hn hp).2.2.2.2 s j
    change ∑ i : Fin n, X i j * X i j = 1
    simpa [sq, hX] using hu

end Sub.S10232s41
