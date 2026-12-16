import Mathlib
import Audit.A2720
import Audit.A2720s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2720s9

theorem solution : Audit.A2720.claim_9 ↔ Audit.A2720s9.claim_1 := by
  constructor
  · intro h9
    haveI : Fintype (GaloisField 2 3) := Fintype.ofFinite _
    have hfr : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 := by
      have hcard := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 3)
      rw [GaloisField.card 2 3 (by norm_num)] at hcard
      have h2 : Nat.card (ZMod 2) = 2 := by simp
      rw [h2] at hcard
      exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hcard).symm
    have hb2 : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3) :=
      (Module.finBasis (ZMod 2) (GaloisField 2 3)).reindex (finCongr hfr)
    have hv : LinearIndependent (ZMod 2) ⇑hb2 := hb2.linearIndependent
    have hle := h9 (GaloisField 2 3) 3 ⇑hb2 hv 3 (by norm_num) 2 (by norm_num)
      (fun m => if m = 4 then (1 : GaloisField 2 3) else 0) 0
    have hdelta : Audit.A2720.deltaAt 3 (Audit.A2720.wPoly (Audit.A2720.omegaOf ⇑hb2))
          (Audit.A2720.omegaOf ⇑hb2)
          (fun m => if m = 4 then (1 : GaloisField 2 3) else 0) 2 0
        = Audit.A2720.factorW (Audit.A2720.omegaOf ⇑hb2)
          (Audit.A2720.wPoly (Audit.A2720.omegaOf ⇑hb2)) 2 := by
      simp [Audit.A2720.deltaAt, Audit.A2720.deltaAux, Audit.A2720.deltaAux_succ,
        Audit.A2720.factorW]
    have hdeg : (Audit.A2720.deltaAt 3 (Audit.A2720.wPoly (Audit.A2720.omegaOf ⇑hb2))
          (Audit.A2720.omegaOf ⇑hb2)
          (fun m => if m = 4 then (1 : GaloisField 2 3) else 0) 2 0).natDegree = 4 := by
      rw [hdelta]
      unfold Audit.A2720.factorW
      rw [Polynomial.natDegree_C_mul
        (inv_ne_zero (Audit.A2720.eval_wPoly_two_pow_ne_zero hv (show 2 < 3 by norm_num))),
        Audit.A2720.natDegree_wPoly]
      norm_num
    have hrhs : (2 : ℕ) ^ 3 / 2 ^ 2 - 1 = 1 := by norm_num
    rw [hdeg, hrhs] at hle
    have hbot : ∀ m, (4 : ℕ) ≤ m → m = 1 → Audit.A2720s9.claim_1 := by
      intro m hm
      cases hm with
      | refl => intro heq; exact Nat.noConfusion heq (fun heq1 => Nat.noConfusion heq1)
      | step hm1 =>
        intro heq
        cases hm1 with
        | refl => exact Nat.noConfusion heq (fun heq1 => Nat.noConfusion heq1)
        | step hm2 => exact Nat.noConfusion heq (fun heq1 => Nat.noConfusion heq1)
    exact hbot 1 hle rfl
  · intro h9s K _ _ _ r v hv L hLr i hi d m
    have hshift : ∀ (f k : ℕ),
        Audit.A2720.deltaAux L (Audit.A2720.wPoly (Audit.A2720.omegaOf v))
          (Audit.A2720.omegaOf v) d f (m + k)
        = Audit.A2720.deltaAux L (Audit.A2720.wPoly (Audit.A2720.omegaOf v))
          (Audit.A2720.omegaOf v) (fun j => d (m + j)) f k := by
      intro f
      induction f with
      | zero =>
        intro k
        rfl
      | succ f ih =>
        intro k
        rw [Audit.A2720.deltaAux_succ, Audit.A2720.deltaAux_succ, ih k, Nat.add_assoc,
          ih (k + 2 ^ (L - f - 1))]
    have hsteps : ∀ (s j k : ℕ), j + s = L →
        Audit.A2720.deltaAt L (Audit.A2720.wPoly (Audit.A2720.omegaOf v))
          (Audit.A2720.omegaOf v) (fun t => d (m + t)) j k
        = Audit.A2720s9.DeltaSteps K (Audit.A2720.wPoly (Audit.A2720.omegaOf v))
          (Audit.A2720.omegaOf v) (fun t => d (m + t)) s j k := by
      intro s
      induction s with
      | zero =>
        intro j k hjk
        have hsub : L - j = 0 := by omega
        rw [Audit.A2720.deltaAt, hsub]
        rfl
      | succ s ih =>
        intro j k hjk
        have hjlt : j < L := by omega
        rw [Audit.A2720.deltaAt_succ L _ _ _ hjlt k]
        rw [ih (j + 1) k (by omega), ih (j + 1) (k + 2 ^ j) (by omega)]
        rfl
    have hbd := h9s K L (2 ^ L) rfl
      (Audit.A2720.wPoly (Audit.A2720.omegaOf v)) (Audit.A2720.omegaOf v)
      (fun t => d (m + t)) i 0 hi (by simp [Nat.log_pow]) (by positivity)
    have hdeq : Audit.A2720.deltaAt L (Audit.A2720.wPoly (Audit.A2720.omegaOf v))
          (Audit.A2720.omegaOf v) d i m
        = Audit.A2720s9.DeltaSteps K (Audit.A2720.wPoly (Audit.A2720.omegaOf v))
          (Audit.A2720.omegaOf v) (fun t => d (m + t)) (L - i) i 0 := by
      calc Audit.A2720.deltaAt L (Audit.A2720.wPoly (Audit.A2720.omegaOf v))
            (Audit.A2720.omegaOf v) d i m
          = Audit.A2720.deltaAux L (Audit.A2720.wPoly (Audit.A2720.omegaOf v))
            (Audit.A2720.omegaOf v) d (L - i) (m + 0) := by rfl
        _ = Audit.A2720.deltaAux L (Audit.A2720.wPoly (Audit.A2720.omegaOf v))
            (Audit.A2720.omegaOf v) (fun t => d (m + t)) (L - i) 0 := hshift (L - i) 0
        _ = Audit.A2720.deltaAt L (Audit.A2720.wPoly (Audit.A2720.omegaOf v))
            (Audit.A2720.omegaOf v) (fun t => d (m + t)) i 0 := rfl
        _ = Audit.A2720s9.DeltaSteps K (Audit.A2720.wPoly (Audit.A2720.omegaOf v))
            (Audit.A2720.omegaOf v) (fun t => d (m + t)) (L - i) i 0 :=
          hsteps (L - i) i 0 (by omega)
    rw [hdeq]
    exact hbd

end Sub.S2720s9
