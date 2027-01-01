import Mathlib
import Audit.A2694
import Audit.A2694s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2694s3

theorem solution : Audit.A2694.claim_3 ↔ Audit.A2694s3.claim_1 := by
  unfold Audit.A2694.claim_3 Audit.A2694s3.claim_1
  have hpoint : ∀ d : ℕ,
      Audit.A2694.kellerIn d ↔
        ¬ ∃ T : Set (Fin d → ℝ),
          Audit.A2694s3.cubeTiling d T ∧ Audit.A2694s3.faceshareFree d T := by
    intro d
    have hT (T : Set (Fin d → ℝ)) :
        (Audit.A2694.tiles T ∧ Audit.A2694.freeT T) ↔
          (Audit.A2694s3.cubeTiling d T ∧ Audit.A2694s3.faceshareFree d T) := by
      constructor
      · intro h
        rcases h with ⟨htiles, hfree⟩
        constructor
        · constructor
          · intro a ha b hb hne z hz
            rcases htiles z with ⟨c, hc, huniq⟩
            rcases hz with ⟨hza, hzb⟩
            have h1 : a = c := huniq a ⟨ha, hza⟩
            have h2 : b = c := huniq b ⟨hb, hzb⟩
            exact hne (h1.trans h2.symm)
          · intro z
            rcases htiles z with ⟨c, hc, huniq⟩
            exact ⟨c, hc.1, hc.2⟩
        · intro a ha b hb hne hface
          exact hfree a ha b hb hface.2
      · intro h
        rcases h with ⟨hct, hff⟩
        rcases hct with ⟨hdisj, hcover⟩
        constructor
        · intro x
          rcases hcover x with ⟨a, haT, hax⟩
          refine ⟨a, ⟨haT, ?_⟩, ?_⟩
          · exact hax
          · intro y hy
            rcases hy with ⟨hyT, hyx⟩
            by_contra hyne
            exact hdisj y hyT a haT hyne x ⟨hyx, hax⟩
        · intro a ha b hb hs
          rcases hs with ⟨i, hdiff, heq⟩
          have hne : a ≠ b := by
            intro hab
            have hi : a i = b i := congrFun hab i
            rw [hi, sub_self, abs_zero] at hdiff
            exact zero_ne_one hdiff
          exact hff a ha b hb hne ⟨hdisj a ha b hb hne, ⟨i, hdiff, heq⟩⟩
    unfold Audit.A2694.kellerIn
    constructor
    · intro hk hex
      rcases hex with ⟨T, hB⟩
      exact hk ⟨T, (hT T).mpr hB⟩
    · intro hq hex
      rcases hex with ⟨T, hA⟩
      exact hq ⟨T, (hT T).mp hA⟩
  constructor
  · intro h d hd
    exact (hpoint d).mp (h d hd)
  · intro h d hd
    exact (hpoint d).mpr (h d hd)

end Sub.S2694s3
