import Mathlib
import Audit.A7285

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8349

open Audit.A7285

open Classical

lemma not_ramseyUniversal_of_pos {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin 0)) :
    ¬ RamseyUniversal G n := by
  intro h
  obtain ⟨b, hb⟩ := h (fun _ => false)
  obtain ⟨f, -⟩ := hb (⊥ : SimpleGraph (Fin n))
  exact Fin.elim0 (f ⟨0, hn⟩)

lemma pseudoRandom_fin0 (lam : ℝ) :
    PseudoRandom (⊥ : SimpleGraph (Fin 0)) (1 / 2) lam := by
  intro A B hA _
  obtain ⟨x, -⟩ := hA
  exact Fin.elim0 x

lemma biDenseSubset_univ_eps_one {N : ℕ} (G : SimpleGraph (Fin N)) (rho : ℝ) :
    BiDenseSubset G Finset.univ 1 rho := by
  intro A B _ _ hdisj hAne hBne hAcard hBcard
  have hAeq : A = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← Finset.card_univ (α := Fin N)]
    apply le_antisymm (Finset.card_le_univ A)
    have h := hAcard
    simp only [one_mul] at h
    exact_mod_cast h
  have hBeq : B = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← Finset.card_univ (α := Fin N)]
    apply le_antisymm (Finset.card_le_univ B)
    have h := hBcard
    simp only [one_mul] at h
    exact_mod_cast h
  obtain ⟨a, ha⟩ := hAne
  have hb : a ∈ B := by rw [hBeq]; exact Finset.mem_univ a
  exact absurd hb (Finset.disjoint_left.mp hdisj ha)

lemma denseGraph_zero {N : ℕ} (G : SimpleGraph (Fin N)) (beta rho : ℝ) :
    DenseGraph G 1 beta rho 0 := by
  refine ⟨1, fun _ => Finset.univ, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp
  · intro i j hij
    exfalso
    apply hij
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  · simp
  · intro i
    simpa using biDenseSubset_univ_eps_one G rho
  · intro i j hij
    exfalso
    have hv : i.val < j.val := hij
    have hi := i.isLt
    have hj := j.isLt
    omega

lemma denseGraph_size_absurd {N : ℕ} {G : SimpleGraph (Fin N)} {alpha beta rho : ℝ}
    {Delta : ℕ} (h : DenseGraph G alpha beta rho Delta)
    (hbig : (N : ℝ) < alpha * (N : ℝ)) : False := by
  obtain ⟨t, S, d, hsize, -, hsum, -, -⟩ := h
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      have hs : (∑ i : Fin 0, d i) = 0 := by simp
      rw [hs, zero_add] at hsum
      omega
    · exact hpos
  have h0 := hsize ⟨0, ht⟩
  have hcard : ((S ⟨0, ht⟩).card : ℝ) ≤ (N : ℝ) := by
    have hc := Finset.card_le_univ (S ⟨0, ht⟩)
    simp only [Fintype.card_fin] at hc
    exact_mod_cast hc
  linarith

lemma denseColoringF_size_absurd {N : ℕ} {G : SimpleGraph (Fin N)} {col : Coloring N}
    {alpha beta rho : ℝ} {f : ℝ → ℕ → ℝ} {D1 D2 : ℕ}
    (h : DenseColoringF G col alpha beta rho f D1 D2)
    (hbig : (N : ℝ) < alpha * (N : ℝ)) : False := by
  obtain ⟨q, t, S, d, hsize, -, hsum, -, -⟩ := h
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      have hs : (∑ i : Fin 0, d i) = 0 := by simp
      rw [hs, zero_add] at hsum
      split at hsum <;> omega
    · exact hpos
  have h0 := hsize ⟨0, ht⟩
  have hcard : ((S ⟨0, ht⟩).card : ℝ) ≤ (N : ℝ) := by
    have hc := Finset.card_le_univ (S ⟨0, ht⟩)
    simp only [Fintype.card_fin] at hc
    exact_mod_cast hc
  linarith

theorem refute_claim_2 : ¬ claim_2 := by
  rintro ⟨c, hc⟩
  have hpr := hc 1 0 (⊥ : SimpleGraph (Fin 0)) 0 (pseudoRandom_fin0 0) (by simp [log2])
  exact not_ramseyUniversal_of_pos (by norm_num) _ hpr

theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  have hpr := h 1 0 (⊥ : SimpleGraph (Fin 0)) 0 (pseudoRandom_fin0 0) (by simp)
  exact not_ramseyUniversal_of_pos (by norm_num) _ hpr

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have hU : Universal (1 : ℝ) (-40) (-10) 1 0 := by
    intro N col
    exact Or.inr (denseGraph_zero _ _ _)
  have hC := h (1 : ℝ) (-40) (-10) 1 0 (by norm_num) hU
  have hD := hC 1 (fun _ => true)
  rcases hD with hred | hblue
  · exact denseGraph_size_absurd hred (by norm_num)
  · exact denseGraph_size_absurd hblue (by norm_num)

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  have hDh : Dh 1 = 1 := rfl
  have hD := h 1 (-10) 1 (fun _ => true)
  rcases hD with hred | hblue
  · exact denseGraph_size_absurd hred (by norm_num [hDh])
  · exact denseGraph_size_absurd hblue (by norm_num [hDh])

theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  have hU : UniversalF (1 : ℝ) (-40) (-10) (fun rho d => rho ^ (2 * d)) 1 0 := by
    intro N G col
    refine ⟨false, 1, fun _ => Finset.univ, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      simp
    · intro i j hij
      exfalso
      apply hij
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      omega
    · simp
    · intro i
      simpa using biDenseSubset_univ_eps_one (colorGraph G col false) (-10)
    · intro i j hij
      exfalso
      have hv : i.val < j.val := hij
      have hi := i.isLt
      have hj := j.isLt
      omega
  have hC := h (1 : ℝ) (-40) (-10) (fun rho d => rho ^ (2 * d)) 1 0 (by norm_num) hU
  exact denseColoringF_size_absurd
    (hC 1 (SimpleGraph.completeGraph (Fin 1)) (fun _ => true)) (by norm_num)

end Sub.S8349
