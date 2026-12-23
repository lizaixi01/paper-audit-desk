import Mathlib
import Audit.A4038

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9409

open Audit.A4038
open Finset Filter

lemma w586_dup {N M : ℕ} (hN : 2 ≤ N) (hM : 0 < M) :
    ∃ (X : lsrX N M) (y : lsrV N) (P : lsrTrack N M),
      lsrWide X ∧ lsrCen y ∧ rqRun lsrMode.ordinary X y P ∧
      ((Finset.range P.L).biUnion P.A).card = M := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have hN' : 1 ≤ N' := by omega
  set s : ℝ := Real.sqrt ((N' + 1 : ℝ) * N') with hs_def
  have hs2 : s ^ 2 = (N' + 1 : ℝ) * N' := by
    rw [hs_def]
    apply Real.sq_sqrt
    positivity
  have hs0 : s ≠ 0 := by
    rw [hs_def]
    apply Real.sqrt_ne_zero'.mpr
    positivity
  set x : lsrV (N' + 1) := Fin.cons ((N' : ℝ) / s) (fun _ => -1 / s) with hx_def
  have hcen : lsrCen x := by
    unfold lsrCen
    rw [hx_def, Fin.sum_univ_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hloss : lsrLoss x = 1 := by
    unfold lsrLoss lsrDot
    rw [hx_def, Fin.sum_univ_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN'R : (N' : ℝ) ≠ 0 := by exact_mod_cast (by omega : N' ≠ 0)
    field_simp
    nlinarith [hs2]
  set X : lsrX (N' + 1) M := fun _ => x with hX_def
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  set P : lsrTrack (N' + 1) M :=
    ⟨1, fun k => if k = 0 then 0 else fun _ => 1 / (M : ℝ),
     fun _ => univ, fun _ => univ, fun _ => 1,
     fun _ _ => 1 / (M : ℝ), fun _ => 1⟩ with hP_def
  have hb0 : P.b 0 = 0 := by simp [hP_def]
  have hb1 : P.b 1 = fun _ => 1 / (M : ℝ) := by simp [hP_def]
  have hA0 : P.A 0 = univ := rfl
  have hA1 : P.A 1 = univ := rfl
  have hB0 : P.B 0 = univ := rfl
  have hC0 : P.C 0 = 1 := rfl
  have hg0 : P.g 0 = fun _ => 1 / (M : ℝ) := rfl
  have ht0 : P.t 0 = 1 := rfl
  have hfit0 : lsrFit X (P.b 0) = 0 := by
    ext i
    simp [lsrFit, lsrMix, hb0]
  have hcc0 : ∀ j, lsrCC X x P 0 j = 1 := by
    intro j
    unfold lsrCC lsrCorr
    rw [hfit0]
    simp only [hX_def, sub_zero]
    exact hloss
  have hmix : lsrMix X univ (fun _ => 1 / (M : ℝ)) = x := by
    ext i
    unfold lsrMix
    simp [hX_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have hfit1 : lsrFit X (P.b 1) = x := by
    unfold lsrFit
    rw [hb1]
    exact hmix
  have hcc1 : ∀ j, lsrCC X x P 1 j = 0 := by
    intro j
    unfold lsrCC lsrCorr lsrDot
    rw [hfit1]
    simp
  have hgauge : lsrGauge (univ : Finset (Fin M)) (fun _ : Fin M => 1 / (M : ℝ)) = 1 := by
    unfold lsrGauge
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hMne]
  have hdrift : lsrDrift X x P 0 = fun _ => 1 / (M : ℝ) := by
    ext j
    unfold lsrDrift lsrD
    rw [hB0, hg0]
    simp only [Finset.mem_univ, if_true]
    have hsign : lsrSigns (lsrCC X x P 0) j = 1 := by
      simp [lsrSigns, hcc0, lsrSign]
    rw [hsign]
    unfold lsrW lsrScale
    rw [hgauge]
    simp
  have hflip : lsrFlip X (lsrSigns (lsrCC X x P 0)) = X := by
    ext j i
    simp [lsrFlip, lsrScale, lsrSigns, hcc0, lsrSign]
  have hface : lsrFace (lsrFlip X (lsrSigns (lsrCC X x P 0))) univ
      (fun _ => 1 / (M : ℝ)) := by
    rw [hflip]
    constructor
    · exact ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    · intro j _
      rw [hmix]
      exact hloss
  have hsup0 : lsrSup (lsrCC X x P 0) 1 := by
    constructor
    · intro j
      rw [hcc0]
      norm_num
    · exact ⟨⟨0, hM⟩, by rw [hcc0]; norm_num⟩
  have hactive0 : lsrActive (lsrCC X x P 0) 1 = univ := by
    ext j
    simp [lsrActive, hcc0]
  have hsup1 : lsrSup (lsrCC X x P 1) 0 := by
    constructor
    · intro j
      rw [hcc1]
      norm_num
    · exact ⟨⟨0, hM⟩, by rw [hcc1]; norm_num⟩
  have hactive1 : lsrActive (lsrCC X x P 1) 0 = univ := by
    ext j
    simp [lsrActive, hcc1]
  have hchoose : lsrChoose lsrMode.ordinary X x P 0 := by
    unfold lsrChoose
    refine ⟨by rw [hC0]; norm_num, by rw [hC0]; exact hsup0, ?_, ?_, ?_⟩
    · rw [hA0, hC0, hactive0]
    · rw [hB0, hg0]; exact hface
    · rw [if_neg (by simp), hB0, hA0]
  have htrans : lsrTransition lsrMode.ordinary X x P 0 := by
    unfold lsrTransition
    refine ⟨by rw [ht0]; norm_num, ?_, 1, ?_,
      Or.inl ⟨by rw [ht0], ?_, 0, hsup1, ?_⟩⟩
    · ext j
      rw [hb1, hb0, ht0, hdrift]
      simp [lsrRay, lsrScale]
    · rw [hB0, hC0, hg0]
      unfold lsrNext
      refine Or.inr ⟨fun i z hi => absurd (Finset.mem_univ i) hi.1, ?_⟩
      rw [hgauge]
      norm_num
    · intro hmode
      simp at hmode
    · rw [hA1, hactive1]
  have hrun : lsrRun lsrMode.ordinary X x P := by
    constructor
    · refine ⟨hb0, ⟨1, hsup0, by rw [hA0, hactive0]⟩, fun k hk => ?_⟩
      have hk0 : k = 0 := by
        have : P.L = 1 := rfl
        omega
      subst hk0
      exact ⟨hchoose, htrans⟩
    · intro j
      have h1 : P.b P.L = P.b 1 := rfl
      rw [h1]
      have := hcc1 j
      unfold lsrCC at this
      exact this
  have hwide : lsrWide X := fun j => ⟨hcen, hloss⟩
  have hrq : rqRun lsrMode.ordinary X x P := by
    refine ⟨hrun, fun k hk => ?_⟩
    have hk0 : k = 0 := by
      have : P.L = 1 := rfl
      omega
    subst hk0
    refine ⟨fun _ => by rw [hA0, hC0, hactive0], fun hstage => by simp at hstage, ?_⟩
    rw [ht0, hB0, hg0, hgauge, hC0]
    norm_num
  refine ⟨X, x, P, hwide, hcen, hrq, ?_⟩
  have hL : P.L = 1 := rfl
  rw [hL]
  simp [hA0]

theorem refute_claim_94 : ¬ Audit.A4038.claim_94 := by
  intro h
  have hn : Tendsto (fun j : ℕ => j + 2) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun j hj => by omega
  have hm : Tendsto (fun j : ℕ => (((j + 2) ^ 2 : ℕ) : ℝ) / (((j + 2) : ℕ) : ℝ))
      atTop atTop := by
    have heq : (fun j : ℕ => (((j + 2) ^ 2 : ℕ) : ℝ) / (((j + 2) : ℕ) : ℝ))
        = fun j : ℕ => (j : ℝ) + 2 := by
      funext j
      have hj2 : ((j : ℝ) + 2) ≠ 0 := by positivity
      push_cast
      field_simp
    rw [heq]
    exact tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  obtain ⟨j, hj⟩ := (h (fun j => j + 2) (fun j => (j + 2) ^ 2) hn hm).exists
  obtain ⟨X, y, P, hwide, hcen, hrq, hcard⟩ :=
    w586_dup (N := j + 2) (M := (j + 2) ^ 2) (by omega) (by positivity)
  obtain ⟨-, hall⟩ := hj X y lsrMode.ordinary hwide hcen
  obtain ⟨-, hle⟩ := hall P hrq
  rw [hcard] at hle
  have h2 : j + 2 ≤ (j + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  omega

end Sub.S9409
