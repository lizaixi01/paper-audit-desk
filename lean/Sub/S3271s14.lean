import Audit.A3271
import Audit.A3271s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3271s14

private theorem arcAgreement {n m : ℕ} (X : Audit.A3271.LX n m) (y : Audit.A3271.LV n)
    (b : ℝ → Audit.A3271.LV m) (I : Finset (Fin m)) (L R : ℝ) :
    Audit.A3271.lrFace X y b I L R ↔ Audit.A3271s14.activeArc X y b I L R := by
  constructor
  · intro h
    exact ⟨h.design,h.cy,h.start,h.span,h.effective,h.feasible,h.support⟩
  · rintro ⟨hX,hy,hL,hR,he,hf,hs⟩
    exact ⟨hX,hy,hL,hR,he,hf,hs⟩

private theorem knotAgreement {n m : ℕ} (X : Audit.A3271.LX n m) (y : Audit.A3271.LV n)
    (b : ℝ → Audit.A3271.LV m) (I : Finset (Fin m)) (L R : ℝ) :
    Audit.A3271.lrKnot X y b I L R ↔ Audit.A3271s14.leftKnot X y b I L R := by
  constructor
  · rintro ⟨hface,h⟩
    refine ⟨(arcAgreement X y b I L R).mp hface,?_⟩
    rcases h with h0|hn
    · exact Or.inl h0
    · refine Or.inr ?_
      rintro ⟨r,hr,v,hv⟩
      exact hn ⟨r,hr,v,(arcAgreement X y v I r R).mpr hv⟩
  · rintro ⟨hface,h⟩
    refine ⟨(arcAgreement X y b I L R).mpr hface,?_⟩
    rcases h with h0|hn
    · exact Or.inl h0
    · refine Or.inr ?_
      rintro ⟨r,hr,v,hv⟩
      exact hn ⟨r,hr,v,(arcAgreement X y v I r R).mp hv⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3271.claim_14 ↔ Audit.A3271s14.claim_1 := by
  unfold Audit.A3271.claim_14 Audit.A3271s14.claim_1
  constructor
  · intro h n m X y b I L R C d hk hC
    exact h n m X y b I L R C d ((knotAgreement X y b I L R).mpr hk) hC
  · intro h n m X y b I L R C d hk hC
    exact h n m X y b I L R C d ((knotAgreement X y b I L R).mp hk) hC

end Sub.S3271s14
