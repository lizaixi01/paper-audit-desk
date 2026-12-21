import Mathlib
import Audit.A7529

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9341

open Audit.A7529

theorem prove_claim_5 : Audit.A7529.claim_5 := by
  intro m n j k A B hA hB
  constructor
  · intro r hgA hgB C _hC hprod l c w hodd hclosed
    obtain ⟨hclose, hedge⟩ := hclosed
    by_cases hc : c < j
    · apply hgA l c (fun i => (w i).1) hodd
      constructor
      · exact congrArg Prod.fst hclose
      · intro i hi
        obtain ⟨hne, hcol⟩ := hedge i hi
        rcases hprod (w i) (w (i + 1)) hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1, by rw [← h2]; exact hcol⟩
        · exfalso
          have : c = j + B (w i).2 (w (i + 1)).2 := by rw [← hcol, h2]
          omega
    · apply hgB l (c - j) (fun i => (w i).2) hodd
      constructor
      · exact congrArg Prod.snd hclose
      · intro i hi
        obtain ⟨hne, hcol⟩ := hedge i hi
        rcases hprod (w i) (w (i + 1)) hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exfalso
          have hlt : A (w i).1 (w (i + 1)).1 < j := (hA _ _ h1).2
          rw [← h2, hcol] at hlt
          omega
        · refine ⟨h1, ?_⟩
          have : c = j + B (w i).2 (w (i + 1)).2 := by rw [← hcol, h2]
          show B (w i).2 (w (i + 1)).2 = c - j
          omega
  · intro r _hr hodd hfree hgB c w hclosed hinj
    obtain ⟨hclose, hedge⟩ := hclosed
    by_cases hc : c < j
    · apply hfree c (fun i => (w i).1)
      · constructor
        · exact congrArg Prod.fst hclose
        · intro i hi
          obtain ⟨hne, hcol⟩ := hedge i hi
          have h2 : (w i).2 = (w (i + 1)).2 := by
            by_contra hne2
            have : blowUp j A B (w i) (w (i + 1)) = j + B (w i).2 (w (i + 1)).2 := by
              simp [blowUp, hne2]
            rw [hcol] at this
            omega
          have h1 : (w i).1 ≠ (w (i + 1)).1 := by
            intro h1
            exact hne (Prod.ext h1 h2)
          refine ⟨h1, ?_⟩
          have : blowUp j A B (w i) (w (i + 1)) = A (w i).1 (w (i + 1)).1 := by
            simp [blowUp, h2]
          rw [hcol] at this
          exact this.symm
      · intro a ha b hb hab
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        have hconst : ∀ i : ℕ, i ≤ r → (w i).2 = (w 0).2 := by
          intro i
          induction i with
          | zero => intro _; rfl
          | succ i ih =>
            intro hi
            have hir : i < r := by omega
            obtain ⟨hne, hcol⟩ := hedge i hir
            have h2 : (w i).2 = (w (i + 1)).2 := by
              by_contra hne2
              have hbl : blowUp j A B (w i) (w (i + 1)) = j + B (w i).2 (w (i + 1)).2 := by
                simp [blowUp, hne2]
              rw [hcol] at hbl
              omega
            rw [← h2]
            exact ih (by omega)
        have hw : w a = w b := by
          apply Prod.ext hab
          rw [hconst a (by omega), hconst b (by omega)]
        exact hinj (by simp [ha]) (by simp [hb]) hw
    · have hclosedB : closedColour B r (c - j) (fun i => (w i).2) := by
        constructor
        · exact congrArg Prod.snd hclose
        · intro i hi
          obtain ⟨hne, hcol⟩ := hedge i hi
          have h2 : (w i).2 ≠ (w (i + 1)).2 := by
            intro h2
            have hbl : blowUp j A B (w i) (w (i + 1)) = A (w i).1 (w (i + 1)).1 := by
              simp [blowUp, h2]
            rw [hcol] at hbl
            have h1 : (w i).1 ≠ (w (i + 1)).1 := by
              intro h1
              exact hne (Prod.ext h1 h2)
            have hlt : A (w i).1 (w (i + 1)).1 < j := (hA _ _ h1).2
            omega
          refine ⟨h2, ?_⟩
          have hbl : blowUp j A B (w i) (w (i + 1)) = j + B (w i).2 (w (i + 1)).2 := by
            simp [blowUp, h2]
          rw [hcol] at hbl
          show B (w i).2 (w (i + 1)).2 = c - j
          omega
      have := hgB r (c - j) (fun i => (w i).2) hodd hclosedB
      omega

end Sub.S9341
