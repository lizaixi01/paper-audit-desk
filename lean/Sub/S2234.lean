import Mathlib
import Audit.A1648

set_option autoImplicit false

namespace Sub.S2234

def W1m1648 : Matrix (Fin 13) (Fin 13) ℤ := !![0, -1, 0, -1, -1, 1, -1, 0, 1, 0, 1, 1, -1; 0, 1, -1, -1, -1, -1, 1, 1, 0, 1, 0, 1, 0; 1, 0, -1, -1, 1, 0, -1, -1, -1, 0, 0, 1, 1; 1, -1, 0, 0, 0, -1, -1, 1, 1, 1, 0, -1, 1; -1, -1, 0, 1, 1, 0, 0, 1, -1, 1, 1, 1, 0; -1, 1, 1, -1, 1, 1, 0, 0, 1, 1, 0, 0, 1; 1, 1, -1, 0, 1, 1, 0, 1, 0, 0, 1, -1, -1; -1, -1, -1, -1, 0, 0, 1, 0, 0, -1, 1, -1, 1; 1, 0, 0, 1, -1, 1, 1, -1, 0, 1, 1, 0, 1; 0, 0, -1, 1, 0, 1, 0, 1, 1, -1, -1, 1, 1; 1, -1, 1, -1, 0, 1, 1, 1, -1, 0, -1, 0, 0; 1, 0, 1, 0, 1, -1, 1, 0, 1, -1, 1, 1, 0; 0, 1, 1, 0, -1, 0, -1, 1, -1, -1, 1, 0, 1]

def W2m1648 : Matrix (Fin 13) (Fin 13) ℤ := !![0, 1, -1, -1, 0, 1, -1, 0, 1, -1, 1, 0, 1; 1, 0, 0, 1, -1, 1, 0, 0, -1, -1, -1, -1, 1; 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1; 1, 1, -1, 0, -1, -1, -1, 0, 0, 1, 0, -1, -1; 1, 0, 1, 0, 0, 0, -1, -1, -1, -1, 1, 1, -1; 1, 0, -1, -1, 1, -1, 1, 1, -1, -1, 0, 0, 0; 1, 1, 0, -1, 0, 1, 1, -1, 0, 1, -1, 1, 0; 1, -1, 1, -1, -1, 0, 1, 0, 1, 0, 1, -1, 0; 1, -1, -1, 1, 0, -1, 0, -1, 1, 0, 0, 1, 1; 0, 1, 1, 0, -1, -1, 0, 1, 1, -1, -1, 1, 0; 1, -1, 0, 0, 1, 1, -1, 1, 1, 0, -1, 0, -1; 0, 0, 1, -1, 1, -1, -1, -1, 0, 0, -1, -1, 1; 0, 1, 0, 1, 1, 0, 1, -1, 1, -1, 0, -1, -1]

def Um1648 : Matrix (Fin 13) (Fin 13) ℤ := !![1, -1, -1, 0, 1, -1, 0, 1, 0, 0, 1, -1, -1; 0, -1, 0, 1, -1, 1, 1, 0, 0, 1, -1, -1, -1; 1, 0, 0, 0, 1, 1, 1, -1, 1, -1, 0, 1, -1; 0, 0, 1, 1, -1, 0, -1, 1, 1, 0, 1, 1, -1; -1, -1, 1, -1, 0, 0, -1, -1, 0, -1, 0, -1, -1; 1, -1, 1, -1, -1, -1, 1, 0, -1, 0, 0, 1, 0; 1, 0, 1, 1, 0, 1, 0, 0, -1, -1, 1, -1, 1; 1, 0, -1, -1, -1, 1, -1, 1, 0, -1, -1, 0, 0; 0, 1, 1, 0, 0, -1, 1, 1, 1, -1, -1, -1, 0; 1, 1, 0, -1, -1, 0, 0, -1, 1, 1, 1, -1, 0; -1, 1, 0, -1, 0, 1, 1, 1, -1, 0, 1, 0, -1; 0, -1, 1, -1, 1, 1, 0, 1, 1, 1, 0, 0, 1; 1, 1, 1, 0, 1, 0, -1, 0, -1, 1, -1, 0, -1]

theorem solution : Audit.A1648.claim_2 := by
  refine ⟨?_, ?_⟩
  · refine ⟨W1m1648, W2m1648, ⟨?_, by decide⟩, ⟨?_, by decide⟩, ⟨Um1648, ⟨?_, by decide⟩, by decide⟩⟩
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro n hn1 hn h
    obtain ⟨W, hW⟩ := h
    obtain ⟨hent, hprod⟩ := hW
    have hsq01 : ∀ i j, (W i j)^2 = 0 ∨ (W i j)^2 = 1 := by
      intro i j
      rcases hent i j with h | h | h <;> rw [h] <;> norm_num
    have hsqle : ∀ i j, (W i j)^2 ≤ 1 := by
      intro i j
      rcases hsq01 i j with h | h <;> rw [h] <;> norm_num
    have hrow : ∀ i, ∑ j, (W i j)^2 = 9 := by
      intro i
      have h := congrFun (congrFun hprod i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
      calc ∑ j, (W i j)^2 = ∑ j, W i j * W i j := by
              apply Finset.sum_congr rfl
              intro j _
              ring
        _ = 9 := h
    have hinner : ∀ i k, i ≠ k → ∑ j, W i j * W k j = 0 := by
      intro i k hik
      have h := congrFun (congrFun hprod i) k
      simpa [Matrix.mul_apply, Matrix.transpose_apply, hik] using h
    rcases hn with hnle | hn11
    · by_cases hn9 : n = 9
      · subst hn9
        have hall : ∀ i j, (W i j)^2 = 1 := by
          intro i j0
          rcases hsq01 i j0 with h0 | h1
          · exfalso
            have hsplit := Finset.add_sum_erase Finset.univ (fun j => (W i j)^2)
              (Finset.mem_univ j0)
            rw [hrow i, h0, zero_add] at hsplit
            have hle : ∑ j ∈ Finset.univ.erase j0, (W i j)^2 ≤ 8 := by
              calc ∑ j ∈ Finset.univ.erase j0, (W i j)^2
                  ≤ ∑ _j ∈ Finset.univ.erase j0, (1 : ℤ) :=
                    Finset.sum_le_sum fun j _ => hsqle i j
                _ = 8 := by simp
            omega
          · exact h1
        have hpm : ∀ i j, W i j = 1 ∨ W i j = -1 := by
          intro i j
          rcases hent i j with h | h | h
          · exact Or.inr h
          · exfalso
            have hh := hall i j
            rw [h] at hh
            norm_num at hh
          · exact Or.inl h
        let ha : Fin 9 := ⟨0, by norm_num⟩
        let hb : Fin 9 := ⟨1, by norm_num⟩
        have hab : ha ≠ hb := by decide
        have hsum0 := hinner ha hb hab
        have hcast : ((∑ j, W ha j * W hb j : ℤ) : ZMod 2) = 0 := by
          rw [hsum0]; simp
        push_cast at hcast
        have hterm2 : ∀ j, (W ha j : ZMod 2) * (W hb j : ZMod 2) = 1 := by
          intro j
          rcases hpm ha j with h | h <;> rcases hpm hb j with h' | h' <;> rw [h, h'] <;> decide
        rw [Finset.sum_congr rfl (g := fun _ => (1 : ZMod 2)) fun j _ => hterm2 j] at hcast
        have h9 : (∑ _j : Fin 9, (1 : ZMod 2)) = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          decide
        rw [h9] at hcast
        exact one_ne_zero hcast
      · have hn8 : n ≤ 8 := by omega
        have hi : Fin n := ⟨0, by omega⟩
        have hle : ∑ j, (W hi j)^2 ≤ ∑ _j : Fin n, (1 : ℤ) :=
          Finset.sum_le_sum fun j _ => hsqle hi j
        rw [hrow hi] at hle
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one] at hle
        omega
    · subst hn11
      have hS : ∀ i k, i ≠ k → ∑ j, (W i j)^2 * (W k j)^2 = 8 := by
        intro i k hik
        have hupper : ∑ j, (W i j)^2 * (W k j)^2 ≤ 9 := by
          calc ∑ j, (W i j)^2 * (W k j)^2 ≤ ∑ j, (W i j)^2 := by
                  apply Finset.sum_le_sum
                  intro j _
                  rcases hsq01 i j with hi | hi <;> rcases hsq01 k j with hk | hk <;>
                    rw [hi, hk] <;> norm_num
            _ = 9 := hrow i
        have hlower : 7 ≤ ∑ j, (W i j)^2 * (W k j)^2 := by
          have hterm : ∀ j, (W i j)^2 + (W k j)^2 - 1 ≤ (W i j)^2 * (W k j)^2 := by
            intro j
            rcases hsq01 i j with hi | hi <;> rcases hsq01 k j with hk | hk <;>
              rw [hi, hk] <;> norm_num
          have hle2 := Finset.sum_le_sum (s := Finset.univ)
            (f := fun j => (W i j)^2 + (W k j)^2 - 1)
            (g := fun j => (W i j)^2 * (W k j)^2) fun j _ => hterm j
          have hsumlow : ∑ j, ((W i j)^2 + (W k j)^2 - 1) = 7 := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hrow i, hrow k,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] <;> norm_num
          rw [hsumlow] at hle2
          exact hle2
        have hpar : ((∑ j, (W i j)^2 * (W k j)^2 : ℤ) : ZMod 2) = 0 := by
          have h0 := hinner i k hik
          have hc0 : ((∑ j, W i j * W k j : ℤ) : ZMod 2) = 0 := by rw [h0]; simp
          have hceq : ((∑ j, (W i j)^2 * (W k j)^2 : ℤ) : ZMod 2) =
              ((∑ j, W i j * W k j : ℤ) : ZMod 2) := by
            push_cast
            apply Finset.sum_congr rfl
            intro j _
            rcases hent i j with h | h | h <;> rcases hent k j with h' | h' | h' <;>
              rw [h, h'] <;> decide
          rw [hceq]; exact hc0
        obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hpar
        omega
      let B : Matrix (Fin 11) (Fin 11) ℤ := Matrix.of fun i j => 1 - (W i j)^2
      have hBapply : ∀ i j, B i j = 1 - (W i j)^2 := fun i j => rfl
      have hBB : B * Matrix.transpose B = 1 + Matrix.of (fun _ _ => (1 : ℤ)) := by
        ext i k
        have hexp : (B * Matrix.transpose B) i k =
            ∑ j, (1 - (W i j)^2 - (W k j)^2 + (W i j)^2 * (W k j)^2) := by
          rw [Matrix.mul_apply]
          apply Finset.sum_congr rfl
          intro j _
          rw [Matrix.transpose_apply, hBapply i j, hBapply k j]
          ring
        rw [hexp]
        have hsum : ∑ j, (1 - (W i j)^2 - (W k j)^2 + (W i j)^2 * (W k j)^2) =
            11 - 9 - 9 + ∑ j, (W i j)^2 * (W k j)^2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hrow i, hrow k,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] <;> ring
        rw [hsum]
        by_cases hik : i = k
        · subst hik
          have hdiagS : ∑ j, (W i j)^2 * (W i j)^2 = 9 := by
            calc ∑ j, (W i j)^2 * (W i j)^2 = ∑ j, (W i j)^2 := by
                    apply Finset.sum_congr rfl
                    intro j _
                    rcases hsq01 i j with h | h <;> rw [h] <;> norm_num
              _ = 9 := hrow i
          rw [hdiagS]
          norm_num [Matrix.add_apply]
        · rw [hS i k hik]
          norm_num [Matrix.add_apply, Matrix.one_apply_ne hik]
      have hdet12 : (B.det)^2 = 12 := by
        have hJdet : ((1 : Matrix (Fin 11) (Fin 11) ℤ) + Matrix.of (fun _ _ => (1 : ℤ))).det = 12 := by
          have hJ : (Matrix.of (fun _ _ => (1 : ℤ)) : Matrix (Fin 11) (Fin 11) ℤ) =
              Matrix.replicateCol Unit (fun _ : Fin 11 => (1 : ℤ)) *
                Matrix.replicateRow Unit (fun _ : Fin 11 => (1 : ℤ)) := by
            ext i k
            simp [Matrix.mul_apply, Matrix.of_apply, Matrix.replicateCol_apply,
              Matrix.replicateRow_apply]
          rw [hJ, Matrix.det_one_add_replicateCol_mul_replicateRow]
          norm_num [dotProduct, Finset.sum_const]
        have h := congrArg Matrix.det hBB
        rw [Matrix.det_mul, Matrix.det_transpose, hJdet] at h
        calc (B.det)^2 = B.det * B.det := by ring
          _ = 12 := h
      have h3dvd : (3 : ℤ) ∣ B.det := by
        have hp : Prime (3 : ℤ) := by norm_num
        apply hp.dvd_of_dvd_pow
        rw [hdet12]
        norm_num
      obtain ⟨t, ht⟩ := h3dvd
      rw [ht] at hdet12
      ring_nf at hdet12
      omega

end Sub.S2234
