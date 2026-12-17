import Audit.A4248
import Audit.A4248s63

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6387

private def toNatSet {n : ℕ} (S : Finset (Fin n)) : Finset ℕ :=
  S.image (fun i : Fin n => i.val + 1)

private def toFinSet (n : ℕ) (S : Finset ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.val + 1 ∈ S)

private lemma succ_val_inj {n : ℕ} : Function.Injective (fun i : Fin n => i.val + 1) := by
  intro a b h
  exact Fin.ext (Nat.succ.inj h)

private lemma toNatSet_subset {n : ℕ} (S : Finset (Fin n)) :
    toNatSet S ⊆ Finset.Icc 1 n := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  simp only [Finset.mem_Icc]
  omega

private lemma toNatSet_univ (n : ℕ) :
    toNatSet (Finset.univ : Finset (Fin n)) = Finset.Icc 1 n := by
  ext x
  simp only [toNatSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨i, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x - 1, by omega⟩, by dsimp only; omega⟩

private lemma toNatSet_stPrefix {n : ℕ} (v : Fin n) :
    toNatSet (Audit.A4248.stPrefix v) = Finset.Icc 1 (v.val + 1) := by
  ext x
  simp only [toNatSet, Audit.A4248.stPrefix, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_Icc, Fin.le_def]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x - 1, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩

private lemma toNatSet_toFinSet {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n) :
    toNatSet (toFinSet n S) = S := by
  ext x
  simp only [toNatSet, toFinSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hx
    have hmem := Finset.mem_Icc.mp (hS hx)
    refine ⟨⟨x - 1, by omega⟩, ?_, by dsimp only; omega⟩
    have hEq : x - 1 + 1 = x := by omega
    rwa [hEq]

private lemma toNatSet_inter {n : ℕ} (A B : Finset (Fin n)) :
    toNatSet (A ∩ B) = toNatSet A ∩ toNatSet B :=
  Finset.image_inter _ _ succ_val_inj

private lemma toNatSet_card {n : ℕ} (S : Finset (Fin n)) :
    (toNatSet S).card = S.card :=
  Finset.card_image_of_injective S succ_val_inj

private lemma sum_toNatSet {n : ℕ} (S : Finset (Fin n)) (f : ℕ → ℝ) :
    ∑ x ∈ toNatSet S, f x = ∑ i ∈ S, f (i.val + 1) :=
  Finset.sum_image (fun _ _ _ _ h => succ_val_inj h)

theorem solution : Audit.A4248.claim_63 ↔ Audit.A4248s63.claim_1 := by
  constructor
  · intro h n k s t μ T C lam c η hk1 hkn hs ht hc hη hnn hsum hanti hTsub hCsub hT hC hk
    let μ' : Fin n → ℝ := fun i => μ (i.val + 1)
    let T' : Fin s → Finset (Fin n) := fun i => toFinSet n (T i)
    let C' : Fin t → Finset (Fin n) := fun j => toFinSet n (C j)
    let k' : Fin n := ⟨k - 1, by omega⟩
    have hanti' : Antitone μ' := fun a b hab =>
      hanti (a.val + 1) (b.val + 1) (by omega) (by exact Nat.add_le_add_right hab 1) (by omega)
    have hnn' : ∀ i : Fin n, 0 ≤ μ' i := fun i =>
      hnn (i.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hsum' : (∑ i : Fin n, μ' i) = 1 := by
      rw [← sum_toNatSet Finset.univ μ, toNatSet_univ, hsum]
    have hT' : ∀ i : Fin s, Audit.A4248.stMeasure μ' (T' i) ≤ lam := by
      intro i
      unfold Audit.A4248.stMeasure
      rw [← sum_toNatSet (T' i) μ, toNatSet_toFinSet (hTsub i)]
      exact hT i
    have hC' : ∀ j : Fin t, Audit.A4248.stMeasure μ' (C' j) ≤ 1 - c - η := by
      intro j
      unfold Audit.A4248.stMeasure
      rw [← sum_toNatSet (C' j) μ, toNatSet_toFinSet (hCsub j)]
      exact hC j
    have hk' : Audit.A4248.stMeasure μ' (Audit.A4248.stPrefix k') ≤ η * c := by
      unfold Audit.A4248.stMeasure
      rw [← sum_toNatSet (Audit.A4248.stPrefix k') μ, toNatSet_stPrefix]
      have hkEq : k'.val + 1 = k := by dsimp [k']; omega
      rw [hkEq]
      exact hk
    obtain ⟨v, hkv, hvT, hvC⟩ :=
      h n s t (by omega) (by omega) μ' hanti' hnn' hsum' T' C' lam c η hc hη hT' hC' k' hk'
    refine ⟨v.val + 1, by simp only [Fin.le_def, k'] at hkv; omega, by omega, ?_, ?_⟩
    · have hcard : ∀ i : Fin s, (T i ∩ Finset.Icc 1 (v.val + 1)).card =
          (T' i ∩ Audit.A4248.stPrefix v).card := by
        intro i
        rw [← toNatSet_card, toNatSet_inter, toNatSet_toFinSet (hTsub i), toNatSet_stPrefix]
      simp only [hcard, Nat.cast_add, Nat.cast_one]
      unfold Audit.A4248.stAveragePrefix at hvT
      simpa only [one_div, div_eq_inv_mul, mul_one] using hvT
    · have hcard : ∀ j : Fin t, (C j ∩ Finset.Icc 1 (v.val + 1)).card =
          (C' j ∩ Audit.A4248.stPrefix v).card := by
        intro j
        rw [← toNatSet_card, toNatSet_inter, toNatSet_toFinSet (hCsub j), toNatSet_stPrefix]
      simp only [hcard, Nat.cast_add, Nat.cast_one]
      unfold Audit.A4248.stAveragePrefix at hvC
      simpa only [one_div, div_eq_inv_mul, mul_one] using hvC
  · intro h n s t hs ht μ hanti hnn hsum T C lam c η hc hη hT hC k hk
    let μ' : ℕ → ℝ := fun x => if hx : 1 ≤ x ∧ x ≤ n then μ ⟨x - 1, by omega⟩ else 0
    let T' : Fin s → Finset ℕ := fun i => toNatSet (T i)
    let C' : Fin t → Finset ℕ := fun j => toNatSet (C j)
    have hμ' : ∀ i : Fin n, μ' (i.val + 1) = μ i := by
      intro i
      dsimp [μ']
      exact ite_eq_left ⟨by omega, by omega⟩
    have hnn' : ∀ x ∈ Finset.Icc 1 n, 0 ≤ μ' x := by
      intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hx
      dsimp [μ']
      rw [dite_eq_left ⟨h1, h2⟩]
      exact hnn _
    have hsum' : ∑ x ∈ Finset.Icc 1 n, μ' x = 1 := by
      rw [← toNatSet_univ, sum_toNatSet]
      simp only [hμ', hsum]
    have hanti' : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ n → μ' j ≤ μ' i := by
      intro i j hi hij hj
      dsimp [μ']
      rw [dite_eq_left ⟨by omega, hj⟩, dite_eq_left ⟨hi, by omega⟩]
      exact hanti (show (⟨i - 1, by omega⟩ : Fin n) ≤ ⟨j - 1, by omega⟩ by
        simp only [Fin.le_def]; omega)
    have hT' : ∀ i : Fin s, ∑ x ∈ T' i, μ' x ≤ lam := by
      intro i
      rw [sum_toNatSet]
      simp only [hμ']
      exact hT i
    have hC' : ∀ j : Fin t, ∑ x ∈ C' j, μ' x ≤ 1 - c - η := by
      intro j
      rw [sum_toNatSet]
      simp only [hμ']
      exact hC j
    have hk' : ∑ x ∈ Finset.Icc 1 (k.val + 1), μ' x ≤ η * c := by
      rw [← toNatSet_stPrefix k, sum_toNatSet]
      simp only [hμ']
      exact hk
    obtain ⟨v, hkv, hvn, hvT, hvC⟩ :=
      h n (k.val + 1) s t μ' T' C' lam c η (by omega) (by omega) hs ht hc hη
        hnn' hsum' hanti' (fun i => toNatSet_subset (T i)) (fun j => toNatSet_subset (C j))
        hT' hC' hk'
    let v' : Fin n := ⟨v - 1, by omega⟩
    have hvEq : v'.val + 1 = v := by dsimp [v']; omega
    refine ⟨v', by simp only [Fin.le_def, v']; omega, ?_, ?_⟩
    · have hcard : ∀ i : Fin s, (T' i ∩ Finset.Icc 1 v).card =
          (T i ∩ Audit.A4248.stPrefix v').card := by
        intro i
        rw [← hvEq, ← toNatSet_stPrefix v', ← toNatSet_inter, toNatSet_card]
      simp only [hcard] at hvT
      unfold Audit.A4248.stAveragePrefix
      rw [show (v'.val : ℝ) + 1 = (v : ℝ) by exact_mod_cast hvEq]
      simpa only [one_div, div_eq_inv_mul, mul_one] using hvT
    · have hcard : ∀ j : Fin t, (C' j ∩ Finset.Icc 1 v).card =
          (C j ∩ Audit.A4248.stPrefix v').card := by
        intro j
        rw [← hvEq, ← toNatSet_stPrefix v', ← toNatSet_inter, toNatSet_card]
      simp only [hcard] at hvC
      unfold Audit.A4248.stAveragePrefix
      rw [show (v'.val : ℝ) + 1 = (v : ℝ) by exact_mod_cast hvEq]
      simpa only [one_div, div_eq_inv_mul, mul_one] using hvC

end Sub.S6387
