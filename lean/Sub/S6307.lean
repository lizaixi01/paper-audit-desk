import Audit.A4067
import Audit.A4067s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6307

open scoped Classical

private lemma sum_shift_eq {L : ℕ} (u : ℤ) (f : ℕ → ℕ → ℂ) :
    (if 0 ≤ u ∧ u < (L : ℤ) then
      ∑ i ∈ Finset.range (L - u.toNat), f (i + u.toNat) i
     else if -(L : ℤ) < u ∧ u < 0 then
      ∑ i ∈ Finset.range (L - (-u).toNat), f i (i + (-u).toNat)
     else 0) =
    ∑ i : Fin L,
      if 0 ≤ (i.val : ℤ) + u ∧ (i.val : ℤ) + u < (L : ℤ) then
        f ((i.val : ℤ) + u).toNat i.val
      else 0 := by
  by_cases hpos : 0 ≤ u ∧ u < (L : ℤ)
  · simp only [hpos, and_self, ↓reduceIte]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij'
      (fun i => if hi : i < L then (⟨i, hi⟩ : Fin L) else ⟨0, by omega⟩)
      (fun j => j.val) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range] at hi
      have hiL : i < L := by omega
      simp only [hiL, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_range]
      omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      have hiL : i < L := by omega
      simp only [hiL, ↓reduceDIte]
    · intro j _
      simp only [j.isLt, ↓reduceDIte, Fin.eta]
    · intro i hi
      simp only [Finset.mem_range] at hi
      have hiL : i < L := by omega
      simp only [hiL, ↓reduceDIte]
      have heq : ((i : ℤ) + u).toNat = i + u.toNat := by omega
      rw [heq]
  · simp only [hpos, ↓reduceIte]
    by_cases hneg : -(L : ℤ) < u ∧ u < 0
    · simp only [hneg, and_self, ↓reduceIte]
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij'
        (fun i => if hi : i + (-u).toNat < L then (⟨i + (-u).toNat, hi⟩ : Fin L) else ⟨0, by omega⟩)
        (fun j => ((j.val : ℤ) + u).toNat) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_range] at hi
        have hiL : i + (-u).toNat < L := by omega
        simp only [hiL, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_range]
        omega
      · intro i hi
        simp only [Finset.mem_range] at hi
        have hiL : i + (-u).toNat < L := by omega
        simp only [hiL, ↓reduceDIte]
        omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hlt : ((j.val : ℤ) + u).toNat + (-u).toNat < L := by omega
        simp only [hlt, ↓reduceDIte]
        ext
        dsimp only
        omega
      · intro i hi
        simp only [Finset.mem_range] at hi
        have hiL : i + (-u).toNat < L := by omega
        simp only [hiL, ↓reduceDIte]
        have heq : (((i + (-u).toNat : ℕ) : ℤ) + u).toNat = i := by omega
        rw [heq]
    · simp only [hneg, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have hno : ¬ (0 ≤ (j.val : ℤ) + u ∧ (j.val : ℤ) + u < (L : ℤ)) := by omega
      simp only [hno, ↓reduceIte]

private lemma rho1_eq_aacf1D {L : ℕ} (A : ℕ → ℂ) (u : ℤ) :
    Audit.A4067.rho1 L A A u = Audit.A4067s6.aacf1D (fun i : Fin L => A i.val) u := by
  unfold Audit.A4067.rho1 Audit.A4067s6.aacf1D
  simpa only [dite_eq_ite, Complex.star_def] using sum_shift_eq (L := L) u (fun a b => A a * star (A b))

private lemma rho2_eq_aacf2D {L1 L2 : ℕ} (C : ℕ → ℕ → ℂ) (u1 u2 : ℤ) :
    Audit.A4067.rho2 L1 L2 C u1 u2 =
      Audit.A4067s6.aacf2D (fun (i : Fin L1) (g : Fin L2) => C i.val g.val) u1 u2 := by
  have houter := sum_shift_eq (L := L1) u1 (fun a b =>
    ∑ g : Fin L2,
      if 0 ≤ (g.val : ℤ) + u2 ∧ (g.val : ℤ) + u2 < (L2 : ℤ) then
        C a ((g.val : ℤ) + u2).toNat * star (C b g.val)
      else 0)
  have hinner : ∀ a b : ℕ,
      (if 0 ≤ u2 ∧ u2 < (L2 : ℤ) then
        ∑ g ∈ Finset.range (L2 - u2.toNat), C a (g + u2.toNat) * star (C b g)
       else if -(L2 : ℤ) < u2 ∧ u2 < 0 then
        ∑ g ∈ Finset.range (L2 - (-u2).toNat), C a g * star (C b (g + (-u2).toNat))
       else 0) =
      ∑ g : Fin L2,
        if 0 ≤ (g.val : ℤ) + u2 ∧ (g.val : ℤ) + u2 < (L2 : ℤ) then
          C a ((g.val : ℤ) + u2).toNat * star (C b g.val)
        else 0 := fun a b => sum_shift_eq (L := L2) u2 (fun x y => C a x * star (C b y))
  have hrhs :
      Audit.A4067s6.aacf2D (fun (i : Fin L1) (g : Fin L2) => C i.val g.val) u1 u2 =
      ∑ i : Fin L1,
        if 0 ≤ (i.val : ℤ) + u1 ∧ (i.val : ℤ) + u1 < (L1 : ℤ) then
          ∑ g : Fin L2,
            if 0 ≤ (g.val : ℤ) + u2 ∧ (g.val : ℤ) + u2 < (L2 : ℤ) then
              C ((i.val : ℤ) + u1).toNat ((g.val : ℤ) + u2).toNat * star (C i.val g.val)
            else 0
        else 0 := by
    unfold Audit.A4067s6.aacf2D
    apply Finset.sum_congr rfl
    intro i _
    by_cases h1 : 0 ≤ (i.val : ℤ) + u1 ∧ (i.val : ℤ) + u1 < (L1 : ℤ)
    · simp only [h1, ↓reduceDIte, ↓reduceIte, and_self]
      apply Finset.sum_congr rfl
      intro g _
      by_cases h2 : 0 ≤ (g.val : ℤ) + u2 ∧ (g.val : ℤ) + u2 < (L2 : ℤ)
      · simp [h2]
      · simp [h2]
    · simp [h1]
  rw [hrhs, ← houter]
  unfold Audit.A4067.rho2
  simp_rw [← hinner]
  by_cases h1p : 0 ≤ u1 ∧ u1 < (L1 : ℤ)
  · by_cases h2p : 0 ≤ u2 ∧ u2 < (L2 : ℤ)
    · simp [h1p, h2p]
    · by_cases h2n : -(L2 : ℤ) < u2 ∧ u2 < 0
      · simp [h1p, h2p, h2n]
      · simp [h1p, h2p, h2n]
  · by_cases h1n : -(L1 : ℤ) < u1 ∧ u1 < 0
    · by_cases h2p : 0 ≤ u2 ∧ u2 < (L2 : ℤ)
      · simp [h1p, h1n, h2p, show ¬ (0 ≤ u1 ∧ u1 < (L1 : ℤ) ∧ -(L2 : ℤ) < u2 ∧ u2 < 0) by omega]
      · by_cases h2n : -(L2 : ℤ) < u2 ∧ u2 < 0
        · simp [h1p, h1n, h2p, h2n]
        · simp [h1p, h1n, h2p, h2n]
    · simp [h1p, h1n, show ¬ (0 ≤ u1 ∧ u1 < (L1 : ℤ) ∧ 0 ≤ u2 ∧ u2 < (L2 : ℤ)) by omega,
        show ¬ (0 ≤ u1 ∧ u1 < (L1 : ℤ) ∧ -(L2 : ℤ) < u2 ∧ u2 < 0) by omega,
        show ¬ (-(L1 : ℤ) < u1 ∧ u1 < 0 ∧ 0 ≤ u2 ∧ u2 < (L2 : ℤ)) by omega,
        show ¬ (-(L1 : ℤ) < u1 ∧ u1 < 0 ∧ -(L2 : ℤ) < u2 ∧ u2 < 0) by omega]

private def extZMod {q L : ℕ} (f : Fin L → ZMod q) : ℕ → ZMod q :=
  fun i => if h : i < L then f ⟨i, h⟩ else 0

theorem solution : Audit.A4067.claim_6 ↔ Audit.A4067s6.claim_1 := by
  constructor
  · intro h q L1 Z1 L2 Z2 hq heven a b hab c d hcd
    have hab' : Audit.A4067.IsZCP L1 Z1
        (fun i => Audit.A4067.xi 2 ^ (extZMod a i).val)
        (fun i => Audit.A4067.xi 2 ^ (extZMod b i).val) := by
      refine ⟨hab.1, ?_, ?_⟩
      · rw [rho1_eq_aacf1D, rho1_eq_aacf1D]
        have ha : (fun i : Fin L1 => Audit.A4067.xi 2 ^ (extZMod a i.val).val) = Audit.A4067s6.seqOfZMod a := by
          funext i
          simp only [extZMod, i.isLt, ↓reduceDIte, Audit.A4067s6.seqOfZMod, Audit.A4067.xi, Audit.A4067s6.xi]
        have hb : (fun i : Fin L1 => Audit.A4067.xi 2 ^ (extZMod b i.val).val) = Audit.A4067s6.seqOfZMod b := by
          funext i
          simp only [extZMod, i.isLt, ↓reduceDIte, Audit.A4067s6.seqOfZMod, Audit.A4067.xi, Audit.A4067s6.xi]
        rw [ha, hb]
        exact hab.2.1
      · intro u hu1 hu2 hne
        rw [rho1_eq_aacf1D, rho1_eq_aacf1D]
        have ha : (fun i : Fin L1 => Audit.A4067.xi 2 ^ (extZMod a i.val).val) = Audit.A4067s6.seqOfZMod a := by
          funext i
          simp only [extZMod, i.isLt, ↓reduceDIte, Audit.A4067s6.seqOfZMod, Audit.A4067.xi, Audit.A4067s6.xi]
        have hb : (fun i : Fin L1 => Audit.A4067.xi 2 ^ (extZMod b i.val).val) = Audit.A4067s6.seqOfZMod b := by
          funext i
          simp only [extZMod, i.isLt, ↓reduceDIte, Audit.A4067s6.seqOfZMod, Audit.A4067.xi, Audit.A4067s6.xi]
        rw [ha, hb]
        exact hab.2.2 u hu1 hu2 hne
    have hcd' : Audit.A4067.IsZCP L2 Z2
        (fun g => Audit.A4067.xi q ^ (extZMod c g).val)
        (fun g => Audit.A4067.xi q ^ (extZMod d g).val) := by
      refine ⟨hcd.1, ?_, ?_⟩
      · rw [rho1_eq_aacf1D, rho1_eq_aacf1D]
        have hc : (fun g : Fin L2 => Audit.A4067.xi q ^ (extZMod c g.val).val) = Audit.A4067s6.seqOfZMod c := by
          funext g
          simp only [extZMod, g.isLt, ↓reduceDIte, Audit.A4067s6.seqOfZMod, Audit.A4067.xi, Audit.A4067s6.xi]
        have hd : (fun g : Fin L2 => Audit.A4067.xi q ^ (extZMod d g.val).val) = Audit.A4067s6.seqOfZMod d := by
          funext g
          simp only [extZMod, g.isLt, ↓reduceDIte, Audit.A4067s6.seqOfZMod, Audit.A4067.xi, Audit.A4067s6.xi]
        rw [hc, hd]
        exact hcd.2.1
      · intro u hu1 hu2 hne
        rw [rho1_eq_aacf1D, rho1_eq_aacf1D]
        have hc : (fun g : Fin L2 => Audit.A4067.xi q ^ (extZMod c g.val).val) = Audit.A4067s6.seqOfZMod c := by
          funext g
          simp only [extZMod, g.isLt, ↓reduceDIte, Audit.A4067s6.seqOfZMod, Audit.A4067.xi, Audit.A4067s6.xi]
        have hd : (fun g : Fin L2 => Audit.A4067.xi q ^ (extZMod d g.val).val) = Audit.A4067s6.seqOfZMod d := by
          funext g
          simp only [extZMod, g.isLt, ↓reduceDIte, Audit.A4067s6.seqOfZMod, Audit.A4067.xi, Audit.A4067s6.xi]
        rw [hc, hd]
        exact hcd.2.2 u hu1 hu2 hne
    obtain ⟨hzcap, _⟩ := h q L1 Z1 L2 Z2 hq heven (extZMod a) (extZMod b) (extZMod c) (extZMod d) hab' hcd'
    have hs_eq : (fun (i : Fin L1) (g : Fin L2) =>
        Audit.A4067.xi q ^ (Audit.A4067.sCor1 q L2 (extZMod a) (extZMod b) (extZMod c) (extZMod d) i.val g.val).val) =
        Audit.A4067s6.arrOfZMod (fun i g =>
          c g - (d (Audit.A4067s6.revIdx g) + c g) * ((a i + b i).val : ZMod q) +
            ((q / 2 : ℕ) : ZMod q) * ((a i).val : ZMod q)) := by
      funext i g
      have hrev : L2 - 1 - g.val < L2 := by omega
      simp only [Audit.A4067.sCor1, extZMod, i.isLt, g.isLt, hrev, ↓reduceDIte,
        Audit.A4067s6.arrOfZMod, Audit.A4067s6.revIdx, Audit.A4067.xi, Audit.A4067s6.xi]
    have ht_eq : (fun (i : Fin L1) (g : Fin L2) =>
        Audit.A4067.xi q ^ (Audit.A4067.tCor1 q L2 (extZMod a) (extZMod b) (extZMod c) (extZMod d) i.val g.val).val) =
        Audit.A4067s6.arrOfZMod (fun i g =>
          d g - (d (Audit.A4067s6.revIdx g) + c g) * ((a i + b i).val : ZMod q) +
            ((q / 2 : ℕ) : ZMod q) * ((a i).val : ZMod q)) := by
      funext i g
      have hrev : L2 - 1 - g.val < L2 := by omega
      simp only [Audit.A4067.tCor1, extZMod, i.isLt, g.isLt, hrev, ↓reduceDIte,
        Audit.A4067s6.arrOfZMod, Audit.A4067s6.revIdx, Audit.A4067.xi, Audit.A4067s6.xi]
    refine ⟨hab.1, hcd.1, ?_, ?_⟩
    · have h0 := hzcap.1
      rw [rho2_eq_aacf2D, rho2_eq_aacf2D, hs_eq, ht_eq] at h0
      exact h0
    · intro u1 u2 hu1 hu2 hne
      have hne' : ¬ (u1 = 0 ∧ u2 = 0) := by
        intro hp
        exact hne (Prod.ext hp.1 hp.2)
      have hu := hzcap.2 u1 u2 hu1 hu2 hne'
      rw [rho2_eq_aacf2D, rho2_eq_aacf2D, hs_eq, ht_eq] at hu
      exact hu
  · intro h q L1 Z1 L2 Z2 hq heven a b c d hab hcd
    let aF : Fin L1 → ZMod 2 := fun i => a i.val
    let bF : Fin L1 → ZMod 2 := fun i => b i.val
    let cF : Fin L2 → ZMod q := fun g => c g.val
    let dF : Fin L2 → ZMod q := fun g => d g.val
    have hab' : Audit.A4067s6.IsZCP 2 L1 Z1 aF bF := by
      refine ⟨hab.1, ?_, ?_⟩
      · have h0 := hab.2.1
        rw [rho1_eq_aacf1D, rho1_eq_aacf1D] at h0
        exact h0
      · intro u hu1 hu2 hne
        have hu := hab.2.2 u hu1 hu2 hne
        rw [rho1_eq_aacf1D, rho1_eq_aacf1D] at hu
        exact hu
    have hcd' : Audit.A4067s6.IsZCP q L2 Z2 cF dF := by
      refine ⟨hcd.1, ?_, ?_⟩
      · have h0 := hcd.2.1
        rw [rho1_eq_aacf1D, rho1_eq_aacf1D] at h0
        exact h0
      · intro u hu1 hu2 hne
        have hu := hcd.2.2 u hu1 hu2 hne
        rw [rho1_eq_aacf1D, rho1_eq_aacf1D] at hu
        exact hu
    have hzcap := h q L1 Z1 L2 Z2 hq heven aF bF hab' cF dF hcd'
    have hmain : Audit.A4067.IsZCAP L1 L2 Z1 Z2
        (fun i g => Audit.A4067.xi q ^ (Audit.A4067.sCor1 q L2 a b c d i g).val)
        (fun i g => Audit.A4067.xi q ^ (Audit.A4067.tCor1 q L2 a b c d i g).val) := by
      refine ⟨?_, ?_⟩
      · rw [rho2_eq_aacf2D, rho2_eq_aacf2D]
        exact hzcap.2.2.1
      · intro u1 u2 hu1 hu2 hne
        rw [rho2_eq_aacf2D, rho2_eq_aacf2D]
        exact hzcap.2.2.2 u1 u2 hu1 hu2 (fun heq => hne ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩)
    refine ⟨hmain, ?_⟩
    rintro rfl rfl
    exact hmain

end Sub.S6307
