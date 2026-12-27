import Mathlib
import Audit.A3004
import Audit.A3004s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3004s3

theorem solution : Audit.A3004.claim_3 ↔ Audit.A3004s3.claim_1 := by
  let enc : ℤ → Fin 3 := fun z => if z = -1 then 0 else if z = 0 then 1 else 2
  let dec : Fin 3 → ℤ := fun a => (a.val : ℤ) - 1
  have henc : ∀ z : ℤ, z = -1 ∨ z = 0 ∨ z = 1 → dec (enc z) = z := by
    intro z hz
    rcases hz with rfl | rfl | rfl <;> simp [enc, dec]
  have hdec : ∀ a : Fin 3, enc (dec a) = a := by
    intro a
    fin_cases a <;> simp [enc, dec]
  have hnegprod :
      ∀ x y : ℤ, (x = -1 ∨ x = 0 ∨ x = 1) →
        (y = -1 ∨ y = 0 ∨ y = 1) → x ≠ 0 → y ≠ 0 →
        x = -y → x * y = -1 := by
    intro x y hx hy hnx hny hxy
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
      simp [hx, hy] at hnx hny hxy ⊢
  have hprodneg :
      ∀ a b : Fin 3, dec a ≠ 0 → dec b ≠ 0 →
        dec a * dec b = -1 → dec a = -dec b := by
    intro a b ha hb hp
    fin_cases a <;> fin_cases b <;> simp [dec] at ha hb hp ⊢
  let tofin : ∀ n : Nat, Matrix (Fin n) (Fin n) ℤ → Fin n → Fin n → Fin 3 :=
    fun n M i j => enc (M i j)
  let toint : ∀ n : Nat, (Fin n → Fin n → Fin 3) → Matrix (Fin n) (Fin n) ℤ :=
    fun n M i j => dec (M i j)
  have hentry :
      ∀ {n : Nat} {M : Matrix (Fin n) (Fin n) ℤ},
        Audit.A3004.IsASM n M → ∀ i j, dec (enc (M i j)) = M i j := by
    intro n M hM i j
    exact henc (M i j) (hM.1 i j)
  have hforward :
      ∀ (n : Nat) (M : Matrix (Fin n) (Fin n) ℤ),
        Audit.A3004.IsASM n M →
        Audit.A3004s3.isASM n (tofin n M) := by
    intro n M hM
    rcases hM with ⟨hval, hrow, hcol, hrowalt, hcolalt⟩
    unfold Audit.A3004s3.isASM
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      change (∑ j : Fin n, dec (enc (M i j))) = 1
      calc
        (∑ j : Fin n, dec (enc (M i j))) = ∑ j : Fin n, M i j := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hentry ⟨hval, hrow, hcol, hrowalt, hcolalt⟩ i j
        _ = 1 := hrow i
    · intro j
      change (∑ i : Fin n, dec (enc (M i j))) = 1
      calc
        (∑ i : Fin n, dec (enc (M i j))) = ∑ i : Fin n, M i j := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hentry ⟨hval, hrow, hcol, hrowalt, hcolalt⟩ i j
        _ = 1 := hcol j
    · intro i
      unfold Audit.A3004s3.rowAlternates
      intro j1 j2 hj h1 h2 hz
      change dec (enc (M i j1)) ≠ 0 at h1
      change dec (enc (M i j2)) ≠ 0 at h2
      have hm1 : M i j1 ≠ 0 := by
        intro hm
        apply h1
        rw [hentry ⟨hval, hrow, hcol, hrowalt, hcolalt⟩ i j1, hm]
      have hm2 : M i j2 ≠ 0 := by
        intro hm
        apply h2
        rw [hentry ⟨hval, hrow, hcol, hrowalt, hcolalt⟩ i j2, hm]
      have hz' : ∀ j : Fin n, j1 < j → j < j2 → M i j = 0 := by
        intro j hj1 hj2
        have hz0 := hz j hj1 hj2
        change dec (enc (M i j)) = 0 at hz0
        rw [hentry ⟨hval, hrow, hcol, hrowalt, hcolalt⟩ i j] at hz0
        exact hz0
      have hh := hrowalt i j1 j2 hj hm1 hm2 hz'
      change dec (enc (M i j1)) * dec (enc (M i j2)) = -1
      rw [hentry ⟨hval, hrow, hcol, hrowalt, hcolalt⟩ i j1,
        hentry ⟨hval, hrow, hcol, hrowalt, hcolalt⟩ i j2]
      exact hnegprod (M i j1) (M i j2) (hval i j1) (hval i j2) hm1 hm2 hh
    · intro j
      unfold Audit.A3004s3.columnAlternates
      intro i1 i2 hi h1 h2 hz
      change dec (enc (M i1 j)) ≠ 0 at h1
      change dec (enc (M i2 j)) ≠ 0 at h2
      have hm1 : M i1 j ≠ 0 := by
        intro hm
        apply h1
        rw [hentry ⟨hval, hrow, hcol, hrowalt, hcolalt⟩ i1 j, hm]
      have hm2 : M i2 j ≠ 0 := by
        intro hm
        apply h2
        rw [hentry ⟨hval, hrow, hcol, hrowalt, hcolalt⟩ i2 j, hm]
      have hz' : ∀ i : Fin n, i1 < i → i < i2 → M i j = 0 := by
        intro i hi1 hi2
        have hz0 := hz i hi1 hi2
        change dec (enc (M i j)) = 0 at hz0
        rw [hentry ⟨hval, hrow, hcol, hrowalt, hcolalt⟩ i j] at hz0
        exact hz0
      have hh := hcolalt j i1 i2 hi hm1 hm2 hz'
      change dec (enc (M i1 j)) * dec (enc (M i2 j)) = -1
      rw [hentry ⟨hval, hrow, hcol, hrowalt, hcolalt⟩ i1 j,
        hentry ⟨hval, hrow, hcol, hrowalt, hcolalt⟩ i2 j]
      exact hnegprod (M i1 j) (M i2 j) (hval i1 j) (hval i2 j) hm1 hm2 hh
  have hreverse :
      ∀ (n : Nat) (M : Fin n → Fin n → Fin 3),
        Audit.A3004s3.isASM n M →
        Audit.A3004.IsASM n (toint n M) := by
    intro n M hM
    rcases hM with ⟨hrow, hcol, hrowalt, hcolalt⟩
    unfold Audit.A3004.IsASM
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      generalize h : M i j = a
      fin_cases a <;> simp [toint, dec, h]
    · intro i
      change (∑ j : Fin n, dec (M i j)) = 1
      exact hrow i
    · intro j
      change (∑ i : Fin n, dec (M i j)) = 1
      exact hcol j
    · intro i j1 j2 hj h1 h2 hz
      change dec (M i j1) ≠ 0 at h1
      change dec (M i j2) ≠ 0 at h2
      have hh := hrowalt i j1 j2 hj h1 h2 (by
        intro j hj1 hj2
        exact hz j hj1 hj2)
      change dec (M i j1) = -dec (M i j2)
      exact hprodneg (M i j1) (M i j2) h1 h2 hh
    · intro j i1 i2 hi h1 h2 hz
      change dec (M i1 j) ≠ 0 at h1
      change dec (M i2 j) ≠ 0 at h2
      have hh := hcolalt j i1 i2 hi h1 h2 (by
        intro i hi1 hi2
        exact hz i hi1 hi2)
      change dec (M i1 j) = -dec (M i2 j)
      exact hprodneg (M i1 j) (M i2 j) h1 h2 hh
  have heq (n : Nat) :
      {M : Matrix (Fin n) (Fin n) ℤ // Audit.A3004.IsASM n M} ≃
        {M : Fin n → Fin n → Fin 3 // Audit.A3004s3.isASM n M} := by
    refine
      { toFun := fun X => ⟨tofin n X.1, hforward n X.1 X.2⟩
        invFun := fun X => ⟨toint n X.1, hreverse n X.1 X.2⟩
        left_inv := ?_
        right_inv := ?_ }
    · intro X
      apply Subtype.ext
      funext i j
      change dec (enc (X.1 i j)) = X.1 i j
      exact hentry X.2 i j
    · intro X
      apply Subtype.ext
      funext i j
      change enc (dec (X.1 i j)) = X.1 i j
      exact hdec (X.1 i j)
  have hcount (n : Nat) :
      (Set.ncard {M : Matrix (Fin n) (Fin n) ℤ | Audit.A3004.IsASM n M} : ℚ) =
        (Audit.A3004s3.asmCount n : ℚ) := by
    change (Nat.card {M : Matrix (Fin n) (Fin n) ℤ // Audit.A3004.IsASM n M} : ℚ) =
      (Nat.card {M : Fin n → Fin n → Fin 3 // Audit.A3004s3.isASM n M} : ℚ)
    exact_mod_cast Nat.card_congr (heq n)
  have hformula (n : Nat) :
      (∏ i ∈ Finset.range n,
        ((3 * i + 1).factorial : ℚ) / ((n + i).factorial : ℚ)) =
        Audit.A3004s3.productFormula n := by
    simp [Audit.A3004s3.productFormula, Audit.A3004s3.factorialRatio,
      Audit.A3004s3.asmNumerator, Audit.A3004s3.asmDenominator,
      Finset.prod_div_distrib]
  have hratio (n : Nat) :
      Audit.A3004s3.factorialRatio n =
        Audit.A3004s3.productFormula n := by
    simp [Audit.A3004s3.productFormula, Audit.A3004s3.factorialRatio,
      Audit.A3004s3.asmNumerator, Audit.A3004s3.asmDenominator,
      Finset.prod_div_distrib]
  unfold Audit.A3004.claim_3 Audit.A3004s3.claim_1
  constructor
  · intro h n hn
    constructor
    · calc
        (Audit.A3004s3.asmCount n : ℚ) =
            Set.ncard {M : Matrix (Fin n) (Fin n) ℤ | Audit.A3004.IsASM n M} := (hcount n).symm
        _ = ∏ i ∈ Finset.range n,
            ((3 * i + 1).factorial : ℚ) / ((n + i).factorial : ℚ) := h n hn
        _ = Audit.A3004s3.productFormula n := hformula n
        _ = Audit.A3004s3.factorialRatio n := (hratio n).symm
    · exact hratio n
  · intro h n hn
    calc
      Set.ncard {M : Matrix (Fin n) (Fin n) ℤ | Audit.A3004.IsASM n M} =
          (Audit.A3004s3.asmCount n : ℚ) := hcount n
      _ = Audit.A3004s3.factorialRatio n := (h n hn).1
      _ = Audit.A3004s3.productFormula n := hratio n
      _ = ∏ i ∈ Finset.range n,
          ((3 * i + 1).factorial : ℚ) / ((n + i).factorial : ℚ) := (hformula n).symm

end Sub.S3004s3
