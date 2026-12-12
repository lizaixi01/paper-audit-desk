import Mathlib
import Audit.A1633
import Audit.A1633s12

set_option autoImplicit false

namespace Sub.S1633s12

theorem solution : Audit.A1633.claim_12 ↔ Audit.A1633s12.claim_1 := by
  classical

  have hsum_counts {K : Type} [Field K] [Fintype K] (F : K → K) :
      (∑ i ∈ Finset.range (Audit.A1633.diffUniformity F + 1),
        Audit.A1633.diffSpecCount F i) =
      (Fintype.card K - 1) * Fintype.card K := by
    let S : Finset (K × K) :=
      (Finset.univ.filter fun a : K => a ≠ 0) ×ˢ Finset.univ

    have hle (p : K × K) (hp : p ∈ S) :
        Audit.A1633.diffCount F p.1 p.2 ≤ Audit.A1633.diffUniformity F := by
      change Audit.A1633.diffCount F p.1 p.2 ≤
        (((Finset.univ.filter fun a : K => a ≠ 0) ×ˢ
          (Finset.univ : Finset K)).sup
          fun q : K × K => Audit.A1633.diffCount F q.1 q.2)
      exact Finset.le_sup
        (f := fun q : K × K => Audit.A1633.diffCount F q.1 q.2) hp

    calc
      (∑ i ∈ Finset.range (Audit.A1633.diffUniformity F + 1),
          Audit.A1633.diffSpecCount F i) =
        ∑ i ∈ Finset.range (Audit.A1633.diffUniformity F + 1),
          ∑ p ∈ S, if Audit.A1633.diffCount F p.1 p.2 = i then 1 else 0 := by
        simp only [Audit.A1633.diffSpecCount, S, Finset.card_eq_sum_ones,
          Finset.sum_filter]
      _ = ∑ p ∈ S,
          ∑ i ∈ Finset.range (Audit.A1633.diffUniformity F + 1),
            if Audit.A1633.diffCount F p.1 p.2 = i then 1 else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ p ∈ S, 1 := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_eq_single (Audit.A1633.diffCount F p.1 p.2)]
        · simp
        · intro i hi hne
          simp [Ne.symm hne]
        · intro hnot
          exact (hnot (Finset.mem_range.mpr
            (Nat.lt_succ_of_le (hle p hp)))).elim
      _ = S.card := by simp
      _ = (Fintype.card K - 1) * Fintype.card K := by
        have hfilter :
            (Finset.univ.filter fun a : K => a ≠ 0) =
              Finset.univ.erase (0 : K) := by
          ext a
          simp
        simp [S, Finset.card_product, hfilter]

  have h1false : ¬ Audit.A1633s12.claim_1 := by
    intro h
    letI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    have hh := h 11 1 (ZMod 11)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [ZMod.card])
    rcases hh with ⟨_, _, _, _, _, _, _, h3, _, hlast⟩
    norm_num at h3 hlast
    omega

  have h12false : ¬ Audit.A1633.claim_12 := by
    intro h
    letI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    have hh := h (ZMod 11) 11 1
      (by norm_num) (by norm_num) (by norm_num [ZMod.card])
      (by norm_num) (by norm_num)
    rcases hh with ⟨_, _, hunifQ, h0, h1, h2, _, hlast⟩

    let F : ZMod 11 → ZMod 11 :=
      Audit.A1633.genNessHelleseth (1 : ZMod 11)

    have hdelta : Audit.A1633.diffUniformity F = 3 := by
      norm_num at hunifQ
      exact_mod_cast hunifQ

    have hs := hsum_counts F
    rw [hdelta] at hs

    have hs' :
        Audit.A1633.diffSpecCount F 0 +
        Audit.A1633.diffSpecCount F 1 +
        Audit.A1633.diffSpecCount F 2 +
        Audit.A1633.diffSpecCount F 3 = 110 := by
      simpa [Finset.sum_range_succ, Nat.add_assoc] using hs

    norm_num at h0 h1 h2 hlast

    have hsQ :
        (Audit.A1633.diffSpecCount F 0 : ℚ) +
        (Audit.A1633.diffSpecCount F 1 : ℚ) +
        (Audit.A1633.diffSpecCount F 2 : ℚ) +
        (Audit.A1633.diffSpecCount F 3 : ℚ) = 110 := by
      exact_mod_cast hs'

    rw [h0, h1, h2, hlast] at hsQ
    nlinarith

  exact ⟨fun h => (h12false h).elim, fun h => (h1false h).elim⟩

end Sub.S1633s12
