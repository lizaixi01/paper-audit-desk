import Mathlib
import Audit.A5277
import Audit.A5277s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5744

theorem solution : Audit.A5277.claim_2 ↔ Audit.A5277s2.claim_1 := by
  constructor
  · intro h m n hm hn A b x1 x2 x hA hb hx1 hx2 hx htot1 htot2 hle
    let P : Audit.A5277.DataA :=
      ⟨m, n, hm, hn, A, b, fun i j => ⟨(hA i j).1, (hA i j).2⟩, hb⟩
    have hy : P.sol x1 := ⟨hx1, htot1⟩
    have hz : P.sol x2 := ⟨hx2, htot2⟩
    have hyx : x1 ≤ x := fun j => (hle j).1
    have hxz : x ≤ x2 := fun j => (hle j).2
    have hx' := h P x1 x x2 hy hz hyx hxz
    exact hx'.2
  · intro h P y x z hy hz hyx hxz
    have hbox : ∀ j, 0 ≤ x j ∧ x j ≤ 1 := fun j =>
      ⟨le_trans (hy.1 j).1 (hyx j), le_trans (hxz j) (hz.1 j).2⟩
    have htot : ∀ i, ∑ j, min (P.a i j) (x j) = P.b i := by
      apply h P.m P.n P.hm P.hn P.a P.b y z x
      · intro i j
        exact ⟨(P.ha i j).1, (P.ha i j).2⟩
      · exact P.hb
      · exact hy.1
      · exact hz.1
      · exact hbox
      · exact hy.2
      · exact hz.2
      · intro j
        exact ⟨hyx j, hxz j⟩
    exact ⟨hbox, htot⟩

end Sub.S5744
