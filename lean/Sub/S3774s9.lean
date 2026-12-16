import Mathlib
import Audit.A3774
import Audit.A3774s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3774s9

open Audit.A3774 Audit.A3774s9

private lemma set_ncard_filter {K : Type} [Fintype K] (p : K → Prop) [DecidablePred p] :
    Set.ncard {x : K | p x} = (Finset.univ.filter p).card := by
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext x
  simp

private lemma cOmega_eq_cSpectrumCount {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (c : K) (d i : ℕ) :
    cOmega (fun x : K => x ^ d) c i = cSpectrumCount K c d i := by
  unfold cOmega cDDT cSpectrumCount
  have h_inner : ∀ b : K,
      (Finset.univ.filter (fun x : K => (x + 1) ^ d - c * x ^ d = b)).card =
      Set.ncard {x : K | (x + 1) ^ d - c * x ^ d = b} := by
    intro b
    exact (set_ncard_filter (fun x : K => (x + 1) ^ d - c * x ^ d = b)).symm
  simp_rw [← h_inner]
  exact (set_ncard_filter (fun b : K =>
    (Finset.univ.filter (fun x : K => (x + 1) ^ d - c * x ^ d = b)).card = i)).symm

private lemma gaussianInt_toComplex_pow (a b : ℤ) (n : ℕ) :
    ((((⟨a, b⟩ : GaussianInt) ^ n).re : ℂ) +
     (((⟨a, b⟩ : GaussianInt) ^ n).im : ℂ) * Complex.I) =
    ((a : ℂ) + (b : ℂ) * Complex.I) ^ n := by
  induction n with
  | zero =>
    have h0 : ((⟨a, b⟩ : GaussianInt) ^ 0) = 1 := pow_zero _
    rw [h0, pow_zero]
    simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    set z : GaussianInt := ⟨a, b⟩ ^ k
    have hre : (z * ⟨a, b⟩).re = z.re * a + (-1) * z.im * b := rfl
    have him : (z * ⟨a, b⟩).im = z.re * b + z.im * a := rfl
    rw [hre, him]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring

private lemma gaussianInt_toComplex_re (a b : ℤ) (n : ℕ) :
    ((((⟨a, b⟩ : GaussianInt) ^ n).re : ℤ) : ℝ) =
      (((a : ℂ) + (b : ℂ) * Complex.I) ^ n).re := by
  have hre := congr_arg Complex.re (gaussianInt_toComplex_pow a b n)
  simpa using hre

private lemma abSum_eq (a b : ℤ) (n : ℕ) :
    ((((⟨a, b⟩ : GaussianInt) ^ n + (⟨a, -b⟩ : GaussianInt) ^ n).re : ℤ) : ℝ) =
      abSum a b n := by
  unfold abSum
  have hadd : ((⟨a, b⟩ : GaussianInt) ^ n + (⟨a, -b⟩ : GaussianInt) ^ n).re =
      ((⟨a, b⟩ : GaussianInt) ^ n).re + ((⟨a, -b⟩ : GaussianInt) ^ n).re := rfl
  rw [hadd]
  push_cast
  rw [gaussianInt_toComplex_re a b n, gaussianInt_toComplex_re a (-b) n]
  simp only [Int.cast_neg, neg_mul, ← sub_eq_add_neg, Complex.add_re]

private lemma cOmega_gt_four_eq_zero {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (c : F) (hsum : cOmega f c 0 + cOmega f c 1 + cOmega f c 2 + cOmega f c 3 + cOmega f c 4 = Fintype.card F) :
    ∀ i : ℕ, 4 < i → cOmega f c i = 0 := by
  intro i hi
  by_contra hne
  have hpos : 0 < cOmega f c i := Nat.pos_of_ne_zero hne
  have hdisj : ∀ j k : ℕ, j ≠ k → Disjoint
      (Finset.univ.filter (fun b : F => cDDT f c 1 b = j))
      (Finset.univ.filter (fun b : F => cDDT f c 1 b = k)) := by
    intro j k hjk
    rw [Finset.disjoint_filter]
    intro b _ h1 h2
    exact hjk (h1.symm.trans h2)
  let s : Finset ℕ := {0, 1, 2, 3, 4, i}
  have hle : (∑ j ∈ s, cOmega f c j) ≤ Fintype.card F := by
    have hsub : (s.biUnion (fun j => Finset.univ.filter (fun b : F => cDDT f c 1 b = j))).card ≤
        (Finset.univ : Finset F).card := Finset.card_le_univ _
    rw [Finset.card_biUnion (fun j _ k _ hjk => hdisj j k hjk)] at hsub
    simpa [cOmega] using hsub
  have hi_not_mem : i ∉ ({0, 1, 2, 3, 4} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hs : s = insert i {0, 1, 2, 3, 4} := by
    ext x
    simp [s]
    tauto
  rw [hs, Finset.sum_insert hi_not_mem] at hle
  have h5 : (∑ j ∈ ({0, 1, 2, 3, 4} : Finset ℕ), cOmega f c j) =
      cOmega f c 0 + cOmega f c 1 + cOmega f c 2 + cOmega f c 3 + cOmega f c 4 := by
    simp [Finset.sum_insert, add_assoc]
  rw [h5, hsum] at hle
  omega

theorem solution : Audit.A3774.claim_9 ↔ Audit.A3774s9.claim_1 := by
  constructor
  · intro h p n a b K _ _ c hp hn1 hnodd hp4 hp8 hab hbeven hab4 hcard hc2
    classical
    have h9 := h p n hp hn1 (Or.inl hp4) K hcard c hc2 hp4 a b hab hbeven
      (by rw [Int.ModEq, hab4]; rfl) hp8 hnodd
    rcases h9 with ⟨h0, h1, h2, h3, h4, _⟩
    dsimp only
    rw [← cOmega_eq_cSpectrumCount c ((p ^ n + 1) / 2) 0,
        ← cOmega_eq_cSpectrumCount c ((p ^ n + 1) / 2) 1,
        ← cOmega_eq_cSpectrumCount c ((p ^ n + 1) / 2) 2,
        ← cOmega_eq_cSpectrumCount c ((p ^ n + 1) / 2) 3,
        ← cOmega_eq_cSpectrumCount c ((p ^ n + 1) / 2) 4]
    refine ⟨?_, ?_, ?_, h3, ?_⟩
    · have := congr_arg (Rat.cast : ℚ → ℝ) h0
      push_cast at this
      rwa [abSum_eq] at this
    · have := congr_arg (Rat.cast : ℚ → ℝ) h1
      push_cast at this
      rwa [abSum_eq] at this
    · have := congr_arg (Rat.cast : ℚ → ℝ) h2
      push_cast at this
      rwa [abSum_eq] at this
    · have := congr_arg (Rat.cast : ℚ → ℝ) h4
      push_cast at this
      rwa [abSum_eq] at this
  · intro h p n hp hn1 _ F _ _ _ hcard c hc2 hp4 a b hab hbeven hab4 hp8 hnodd
    have hab4' : (a + b) % 4 = 1 := by
      have : (a + b) % 4 = 1 % 4 := hab4
      simpa using this
    have h1 := h p n a b F c hp hn1 hnodd hp4 hp8 hab hbeven hab4' hcard hc2
    dsimp only at h1
    rcases h1 with ⟨hc0, hc1, hc2', hc3, hc4⟩
    rw [← cOmega_eq_cSpectrumCount c ((p ^ n + 1) / 2) 0] at hc0
    rw [← cOmega_eq_cSpectrumCount c ((p ^ n + 1) / 2) 1] at hc1
    rw [← cOmega_eq_cSpectrumCount c ((p ^ n + 1) / 2) 2] at hc2'
    rw [← cOmega_eq_cSpectrumCount c ((p ^ n + 1) / 2) 3] at hc3
    rw [← cOmega_eq_cSpectrumCount c ((p ^ n + 1) / 2) 4] at hc4
    have h0q : (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 : ℚ) =
        (7 * (p : ℚ) ^ n - ((((⟨a, b⟩ : GaussianInt) ^ n + (⟨a, -b⟩ : GaussianInt) ^ n).re : ℤ) : ℚ) - 5) / 16 := by
      rw [← @Rat.cast_inj ℝ]
      push_cast
      rw [abSum_eq]
      exact hc0
    have h1q : (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) =
        ((p : ℚ) ^ n + ((((⟨a, b⟩ : GaussianInt) ^ n + (⟨a, -b⟩ : GaussianInt) ^ n).re : ℤ) : ℚ) + 5) / 4 := by
      rw [← @Rat.cast_inj ℝ]
      push_cast
      rw [abSum_eq]
      exact hc1
    have h2q : (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) =
        ((p : ℚ) ^ n - ((((⟨a, b⟩ : GaussianInt) ^ n + (⟨a, -b⟩ : GaussianInt) ^ n).re : ℤ) : ℚ) - 7) / 4 := by
      rw [← @Rat.cast_inj ℝ]
      push_cast
      rw [abSum_eq]
      exact hc2'
    have h4q : (cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 4 : ℚ) =
        ((p : ℚ) ^ n + ((((⟨a, b⟩ : GaussianInt) ^ n + (⟨a, -b⟩ : GaussianInt) ^ n).re : ℤ) : ℚ) - 3) / 16 := by
      rw [← @Rat.cast_inj ℝ]
      push_cast
      rw [abSum_eq]
      exact hc4
    refine ⟨h0q, h1q, h2q, hc3, h4q, ?_⟩
    apply cOmega_gt_four_eq_zero
    have hsum_q : ((cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 +
        cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 +
        cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 +
        cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 3 +
        cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 4 : ℕ) : ℚ) = (Fintype.card F : ℚ) := by
      push_cast
      rw [h0q, h1q, h2q, hc3, h4q, hcard]
      push_cast
      ring
    exact_mod_cast hsum_q

end Sub.S3774s9
