import Mathlib
import Audit.A9044
import Audit.A9044s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9128

private lemma xi_eq_rootOfUnity (q : ℕ) :
    Audit.A9044.xi q = Audit.A9044s1.rootOfUnity q := by
  unfold Audit.A9044.xi Audit.A9044s1.rootOfUnity
  congr 1
  ring

private lemma xi_pow_q {q : ℕ} (hq : 0 < q) : (Audit.A9044.xi q) ^ q = 1 := by
  unfold Audit.A9044.xi
  rw [← Complex.exp_nat_mul]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have harg : (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I := by
    field_simp [hq0]
  rw [harg]
  exact Complex.exp_two_pi_mul_I

private lemma xi_pow_zmod_sub {q : ℕ} (hq : 0 < q) (x y : ZMod q) :
    (Audit.A9044.xi q) ^ (x - y).val =
    (Audit.A9044s1.rootOfUnity q) ^ ((x.val : ℤ) - (y.val : ℤ)) := by
  haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  rw [← xi_eq_rootOfUnity]
  have hzero : ((((x.val : ℤ) - (y.val : ℤ) - ((x - y).val : ℤ)) : ℤ) : ZMod q) = 0 := by
    push_cast
    simp [ZMod.natCast_zmod_val]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hzero
  have heq : (x.val : ℤ) - (y.val : ℤ) = ((x - y).val : ℤ) + (q : ℤ) * k := by omega
  rw [heq, zpow_add₀ (by unfold Audit.A9044.xi; exact Complex.exp_ne_zero _),
      zpow_natCast, zpow_mul, zpow_natCast, xi_pow_q hq, one_zpow, mul_one]

private lemma corr_eq_accf {q L : ℕ} (hq : 0 < q)
    (a b : ℕ → ZMod q) (a' b' : Fin L → ZMod q)
    (ha : ∀ i : Fin L, a i.1 = a' i) (hb : ∀ i : Fin L, b i.1 = b' i) (tau : ℤ) :
    Audit.A9044.corr a b L tau = Audit.A9044s1.accf q L a' b' tau := by
  unfold Audit.A9044.corr Audit.A9044.corrPos Audit.A9044s1.accf
  by_cases h1 : 0 ≤ tau ∧ tau < (L : ℤ)
  · rw [if_pos h1.1, dif_pos h1]
    refine Finset.sum_bij (fun i hi => (⟨i, Finset.mem_range.mp hi⟩ : Fin (L - tau.toNat)))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun j _ => ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩)
      (fun i hi => ?_)
    have hi' : i < L - tau.toNat := Finset.mem_range.mp hi
    have h1a : i < L := by omega
    have h1b : i + tau.toNat < L := by omega
    have hea : a i = a' ⟨i, h1a⟩ := ha ⟨i, h1a⟩
    have heb : b (i + tau.toNat) = b' ⟨i + tau.toNat, h1b⟩ := hb ⟨i + tau.toNat, h1b⟩
    rw [hea, heb]
    exact xi_pow_zmod_sub hq _ _
  · rw [dif_neg h1]
    by_cases h2 : -(L : ℤ) < tau ∧ tau < 0
    · rw [if_neg (by omega), dif_pos h2]
      refine Finset.sum_bij (fun i hi => (⟨i, Finset.mem_range.mp hi⟩ : Fin (L - (-tau).toNat)))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Fin.val h)
        (fun j _ => ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩)
        (fun i hi => ?_)
      have hi' : i < L - (-tau).toNat := Finset.mem_range.mp hi
      have h2a : i + (-tau).toNat < L := by omega
      have h2b : i < L := by omega
      have hea : a (i + (-tau).toNat) = a' ⟨i + (-tau).toNat, h2a⟩ := ha ⟨i + (-tau).toNat, h2a⟩
      have heb : b i = b' ⟨i, h2b⟩ := hb ⟨i, h2b⟩
      rw [hea, heb]
      exact xi_pow_zmod_sub hq _ _
    · rw [dif_neg h2]
      by_cases h0 : 0 ≤ tau
      · rw [if_pos h0]
        have hz : L - tau.toNat = 0 := by omega
        rw [hz]
        simp
      · rw [if_neg h0]
        have hz : L - (-tau).toNat = 0 := by omega
        rw [hz]
        simp

private lemma corrSet_eq_ssAccf {q N L : ℕ} (hq : 0 < q)
    (A B : Fin N → ℕ → ZMod q) (A' B' : Fin N → Fin L → ZMod q)
    (hA : ∀ n : Fin N, ∀ i : Fin L, A n i.1 = A' n i)
    (hB : ∀ n : Fin N, ∀ i : Fin L, B n i.1 = B' n i) (tau : ℤ) :
    Audit.A9044.corrSet A B L tau = Audit.A9044s1.ssAccf q N L A' B' tau := by
  unfold Audit.A9044.corrSet Audit.A9044s1.ssAccf
  refine Finset.sum_congr rfl (fun n _ => ?_)
  exact corr_eq_accf hq (A n) (B n) (A' n) (B' n) (hA n) (hB n) tau

private lemma isMOCSS_iff {q M N L : ℕ} (hq : 0 < q)
    (fam : Fin M → Fin N → ℕ → ZMod q) (A : Fin M → Fin N → Fin L → ZMod q)
    (h : ∀ i : Fin M, ∀ n : Fin N, ∀ k : Fin L, fam i n k.1 = A i n k) :
    Audit.A9044.IsMOCSS fam L ↔ Audit.A9044s1.IsMOCSS q M N L A := by
  unfold Audit.A9044.IsMOCSS Audit.A9044.IsZCCS Audit.A9044s1.IsMOCSS Audit.A9044s1.IsZCCS
  have hcorr : ∀ i j : Fin M, ∀ tau : ℤ,
      Audit.A9044.corrSet (fam i) (fam j) L tau = Audit.A9044s1.ssAccf q N L (A i) (A j) tau :=
    fun i j tau => corrSet_eq_ssAccf hq (fam i) (fam j) (A i) (A j) (h i) (h j) tau
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun i => by rw [← hcorr]; exact h0 i,
      fun i tau hge hlt => by
        rw [← hcorr]
        rw [Int.abs_eq_natAbs] at hge hlt
        exact h1 i tau (by omega) (by omega),
      fun i j hij tau hlt => by
        rw [← hcorr]
        rw [Int.abs_eq_natAbs] at hlt
        exact h2 i j hij tau (by omega)⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun i => by rw [hcorr]; exact h0 i,
      fun i tau hne hlt => by
        rw [hcorr]
        exact h1 i tau (by rw [Int.abs_eq_natAbs]; omega) (by rw [Int.abs_eq_natAbs]; omega),
      fun i j hij tau hlt => by
        rw [hcorr]
        exact h2 i j hij tau (by rw [Int.abs_eq_natAbs]; omega)⟩

theorem solution : Audit.A9044.claim_1 ↔ Audit.A9044s1.claim_1 := by
  unfold Audit.A9044.claim_1 Audit.A9044s1.claim_1
  constructor
  · intro h q M N L hq hN hL A hA
    let fam : Fin M → Fin N → ℕ → ZMod q :=
      fun i n k => if hk : k < L then A i n ⟨k, hk⟩ else 0
    have hfam : Audit.A9044.IsMOCSS fam L :=
      (isMOCSS_iff hq fam A (fun i n k => dif_pos k.2)).mpr hA
    exact h q M N L hq hN hL fam hfam
  · intro h q M N L hq hN hL fam hfam
    let A : Fin M → Fin N → Fin L → ZMod q :=
      fun i n k => fam i n k.1
    have hA : Audit.A9044s1.IsMOCSS q M N L A :=
      (isMOCSS_iff hq fam A (fun _ _ _ => rfl)).mp hfam
    exact h q M N L hq hN hL A hA

end Sub.S9128
