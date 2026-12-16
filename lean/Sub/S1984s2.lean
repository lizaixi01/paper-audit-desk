import Mathlib
import Audit.A1984
import Audit.A1984s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1984s2

theorem solution : Audit.A1984.claim_2 ↔ Audit.A1984s2.claim_1 := by
  constructor
  · intro hA n hn
    have hspec := hA n hn
    unfold Audit.A1984.printedEdgeTotal at hspec
    have hcontra : False := by omega
    exact hcontra.elim
  · intro hB n hn
    obtain ⟨deg, E, _hdegBound, hloop, _hdegEq, _hconn, _hn1, _hn2, _hn3, hn4,
      _hm12, _hm13, _hm14, _hm23, _hm24, _hm33, _hm34, hm44, _hm22, _hSomb,
      _hRed⟩ := hB n hn
    have hcard4 : (Finset.univ.filter (fun v => deg v = 4)).card = 1 := hn4
    obtain ⟨v4, hv4⟩ := Finset.card_eq_one.mp hcard4
    have hpos : 0 < Audit.A1984s2.mCount deg E 4 4 := by
      rw [hm44]
      exact Nat.zero_lt_one
    have hpos' : 0 < (E.filter
        (fun e => (deg e.1 = 4 ∧ deg e.2 = 4) ∨ (deg e.1 = 4 ∧ deg e.2 = 4))).card :=
      hpos
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos'
    obtain ⟨heE, hedeg⟩ := Finset.mem_filter.mp he
    have hdeg1 : deg e.1 = 4 := by
      rcases hedeg with h | h
      · exact h.1
      · exact h.1
    have hdeg2 : deg e.2 = 4 := by
      rcases hedeg with h | h
      · exact h.2
      · exact h.2
    have hmem1 : e.1 ∈ Finset.univ.filter (fun v => deg v = 4) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg1⟩
    have hmem2 : e.2 ∈ Finset.univ.filter (fun v => deg v = 4) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg2⟩
    rw [hv4] at hmem1 hmem2
    have hu1 : e.1 = v4 := Finset.mem_singleton.mp hmem1
    have hu2 : e.2 = v4 := Finset.mem_singleton.mp hmem2
    have hcontra : False := hloop e heE (by rw [hu1, hu2])
    exact hcontra.elim

end Sub.S1984s2
