import Mathlib
import Audit.A4454

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4794

open Audit.A4454

noncomputable def fIter (μ : ℕ) (n : ℕ) (x : ℤ) : ℤ := (intLogistic μ)^[n] x

@[simp] lemma fIter_succ (μ n : ℕ) (x : ℤ) :
    fIter μ (n + 1) x = intLogistic μ (fIter μ n x) := by
  simp [fIter, Function.iterate_succ_apply']

noncomputable def dIter (μ : ℕ) : ℕ → ℤ → ℤ
  | 0, _ => 1
  | n + 1, x => (μ : ℤ) * (2 * fIter μ n x + 1) * dIter μ n x

lemma modEq_of_emod {a b : ℤ} (h : a % 3 = b % 3) : a ≡ b [ZMOD 3] := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at h
  rw [Int.modEq_iff_dvd]
  convert dvd_neg.mpr (Int.dvd_of_emod_eq_zero h) using 1 <;> linarith

lemma fIter_mod_three (μ n : ℕ) {x : ℤ} (hx : x % 3 = 0) :
    fIter μ n x % 3 = 0 := by
  induction n generalizing x with
  | zero => simpa [fIter] using hx
  | succ n ih =>
    rw [fIter_succ]
    have hiter : fIter μ n x ≡ 0 [ZMOD 3] := modEq_of_emod (ih hx)
    have h1 : (μ : ℤ) * fIter μ n x ≡ 0 [ZMOD 3] := by
      simpa using Int.ModEq.mul_left (μ : ℤ) hiter
    have h2 : fIter μ n x + 1 ≡ 1 [ZMOD 3] := by
      simpa using Int.ModEq.add_right 1 hiter
    have h3 := Int.ModEq.mul h1 h2
    simpa [intLogistic] using h3.eq

lemma dIter_mod_three (μ n : ℕ) {x : ℤ} (hx : x % 3 = 0) :
    dIter μ n x % 3 = (μ : ℤ) ^ n % 3 := by
  induction n generalizing x with
  | zero => simp [dIter]
  | succ n ih =>
    rw [dIter]
    have hiter : fIter μ n x ≡ 0 [ZMOD 3] :=
      modEq_of_emod (fIter_mod_three μ n hx)
    have hfactor : 2 * fIter μ n x + 1 ≡ 1 [ZMOD 3] := by
      simpa using Int.ModEq.add_right 1 (Int.ModEq.mul_left 2 hiter)
    have hd : dIter μ n x ≡ (μ : ℤ) ^ n [ZMOD 3] := modEq_of_emod (ih hx)
    have hprod := Int.ModEq.mul (Int.ModEq.mul (Int.ModEq.refl (μ : ℤ)) hfactor) hd
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hprod.eq

lemma dIter_mul_pow_three_mod (μ s : ℕ) {x : ℤ} (hx : x % 3 = 0)
    (hr : μ % 3 = 1 ∨ μ % 3 = 2) :
    dIter μ (μ % 3 * 3 ^ s) x % 3 = 1 := by
  rw [dIter_mod_three μ _ hx]
  rcases hr with hr | hr
  · have hμ : (μ : ℤ) ≡ 1 [ZMOD 3] :=
      modEq_of_emod (by simpa using (show (μ : ℤ) % 3 = 1 by exact_mod_cast hr))
    have hp := (hμ.pow (μ % 3 * 3 ^ s)).eq
    simpa using hp
  · rw [hr]
    have hμ : (μ : ℤ) ≡ 2 [ZMOD 3] :=
      modEq_of_emod (by simpa using (show (μ : ℤ) % 3 = 2 by exact_mod_cast hr))
    let e : ℕ := 2 * (3 ^ s)
    change (μ : ℤ) ^ e % 3 = 1
    have hp : (μ : ℤ) ^ e ≡ (2 : ℤ) ^ e [ZMOD 3] := hμ.pow e
    have htwo : (2 : ℤ) ^ e ≡ 1 [ZMOD 3] := by
      dsimp [e]
      rw [pow_mul]
      have h4 : (2 : ℤ) ^ 2 ≡ 1 [ZMOD 3] := by norm_num [Int.modEq_iff_dvd]
      simpa using h4.pow (3 ^ s)
    exact (hp.trans htwo).eq

lemma iter_add_decomp (μ n : ℕ) (x d : ℤ) :
    ∃ R : ℤ, fIter μ n (x + d) = fIter μ n x + d * dIter μ n x + d ^ 2 * R := by
  induction n generalizing x with
  | zero =>
    refine ⟨0, ?_⟩
    simp [fIter, dIter]
  | succ n ih =>
    obtain ⟨R, hR⟩ := ih x
    simp only [fIter_succ]
    rw [hR]
    refine ⟨(μ : ℤ) * ((2 * fIter μ n x + 1) * R +
      (dIter μ n x + d * R) ^ 2), ?_⟩
    simp only [dIter, intLogistic]
    ring

lemma iter_three_decomp (μ n : ℕ) (x : ℤ) :
    ∃ E : ℤ, fIter μ n (fIter μ n (fIter μ n x)) - x =
      (fIter μ n x - x) * (1 + dIter μ n x + dIter μ n x ^ 2) +
      (fIter μ n x - x) ^ 2 * E := by
  let H := fIter μ n
  let δ := H x - x
  let D := dIter μ n x
  obtain ⟨R1, h1⟩ := iter_add_decomp μ n x δ
  change H (x + δ) = H x + δ * D + δ ^ 2 * R1 at h1
  have hxδ : x + δ = H x := by dsimp [δ]; ring
  have hH2 : H (H x) = x + δ * (1 + D + δ * R1) := by
    calc
      H (H x) = H (x + δ) := by rw [hxδ]
      _ = H x + δ * D + δ ^ 2 * R1 := h1
      _ = x + δ * (1 + D + δ * R1) := by dsimp [δ]; ring
  obtain ⟨R2, h2⟩ := iter_add_decomp μ n x (δ * (1 + D + δ * R1))
  change H (x + δ * (1 + D + δ * R1)) =
    H x + (δ * (1 + D + δ * R1)) * D + (δ * (1 + D + δ * R1)) ^ 2 * R2 at h2
  have hH3 : H (H (H x)) =
      H x + (δ * (1 + D + δ * R1)) * D +
        (δ * (1 + D + δ * R1)) ^ 2 * R2 := by
    calc
      H (H (H x)) = H (x + δ * (1 + D + δ * R1)) := by rw [← hH2]
      _ = _ := h2
  refine ⟨R1 * D + (1 + D + δ * R1) ^ 2 * R2, ?_⟩
  change H (H (H x)) - x = δ * (1 + D + D ^ 2) +
    δ ^ 2 * (R1 * D + (1 + D + δ * R1) ^ 2 * R2)
  rw [hH3]
  dsimp [δ]
  ring

lemma coeff_val {D : ℤ} (hD : D % 3 = 1) : padicValInt 3 (1 + D + D ^ 2) = 1 := by
  have hsub : (D - 1) % 3 = 0 := by
    have h : D % 3 = 1 % 3 := by simpa using hD
    rwa [Int.emod_eq_emod_iff_emod_sub_eq_zero] at h
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hsub
  have hDexpr : D = 1 + 3 * k := by linarith
  let u : ℤ := 1 + 3 * k + 3 * k ^ 2
  have hc : 1 + D + D ^ 2 = 3 * u := by
    rw [hDexpr]
    dsimp [u]
    ring
  have hu_mod : u % 3 = 1 := by
    norm_num [u, Int.add_emod, Int.mul_emod]
  have hnot : ¬ (3 : ℤ) ∣ u := by
    intro hd
    have hz := Int.emod_eq_zero_of_dvd hd
    omega
  have hu : u ≠ 0 := by
    intro hz
    apply hnot
    rw [hz]
    simp
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h3val : padicValInt 3 (3 : ℤ) = 1 := by
    simpa using (padicValInt.self (p := 3) (by norm_num))
  rw [hc, padicValInt.mul (by norm_num : (3 : ℤ) ≠ 0) hu, h3val,
    padicValInt.eq_zero_of_not_dvd hnot]

lemma valuation_step (μ n : ℕ) (x : ℤ) (q : ℕ) (hq : 2 ≤ q)
    (hdiv : (3 : ℤ) ^ q ∣ fIter μ n x - x)
    (hnot : ¬ (3 : ℤ) ^ (q + 1) ∣ fIter μ n x - x)
    (hD : dIter μ n x % 3 = 1) :
    (3 : ℤ) ^ (q + 1) ∣ fIter μ (n * 3) x - x ∧
      ¬ (3 : ℤ) ^ (q + 2) ∣ fIter μ (n * 3) x - x := by
  let H := fIter μ n
  let δ := H x - x
  let D := dIter μ n x
  let c := 1 + D + D ^ 2
  change (3 : ℤ) ^ q ∣ δ at hdiv
  change ¬ (3 : ℤ) ^ (q + 1) ∣ δ at hnot
  change D % 3 = 1 at hD
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hδne : δ ≠ 0 := by
    intro hz
    apply hnot
    rw [hz]
    simp
  have hδval : padicValInt 3 δ = q := by
    have hle : q ≤ padicValInt 3 δ := by
      rcases (padicValInt_dvd_iff_of_ne_one (p := 3) (by norm_num) q δ).mp hdiv with hz | hle
      · exact False.elim (hδne hz)
      · exact hle
    have hnle : ¬ q + 1 ≤ padicValInt 3 δ := by
      intro hle
      apply hnot
      exact (padicValInt_dvd_iff_of_ne_one (p := 3) (by norm_num) (q + 1) δ).mpr (Or.inr hle)
    omega
  have hcval : padicValInt 3 c = 1 := coeff_val hD
  have hcne : c ≠ 0 := by
    intro hz
    simp [hz] at hcval
  have hmainval : padicValInt 3 (δ * c) = q + 1 := by
    rw [padicValInt.mul hδne hcne, hδval, hcval]
  obtain ⟨E, hE⟩ := iter_three_decomp μ n x
  change H (H (H x)) - x = δ * c + δ ^ 2 * E at hE
  have hiter : fIter μ (n * 3) x = H (H (H x)) := by
    dsimp [H]
    unfold fIter
    rw [show n * 3 = n + n + n by omega]
    simp only [Function.iterate_add_apply]
  have hδsq : (3 : ℤ) ^ (q + 2) ∣ δ ^ 2 := by
    have hsq : (3 : ℤ) ^ (2 * q) ∣ δ ^ 2 := by
      simpa [pow_mul, Nat.mul_comm] using pow_dvd_pow_of_dvd hdiv 2
    have hle : q + 2 ≤ 2 * q := by omega
    exact (pow_dvd_pow (3 : ℤ) hle).trans hsq
  have hrem : (3 : ℤ) ^ (q + 2) ∣ δ ^ 2 * E := dvd_mul_of_dvd_left hδsq E
  have hmain : (3 : ℤ) ^ (q + 1) ∣ δ * c := by
    rw [← hmainval]
    exact padicValInt_dvd (p := 3) (δ * c)
  have hsum : (3 : ℤ) ^ (q + 1) ∣ δ * c + δ ^ 2 * E := by
    apply dvd_add hmain
    exact (pow_dvd_pow (3 : ℤ) (by omega : q + 1 ≤ q + 2)).trans hrem
  have hsum' : (3 : ℤ) ^ (q + 1) ∣ fIter μ (n * 3) x - x := by
    rw [hiter, hE]
    exact hsum
  have hmainnot : ¬ (3 : ℤ) ^ (q + 2) ∣ δ * c := by
    intro hd
    rcases (padicValInt_dvd_iff_of_ne_one (p := 3) (by norm_num) (q + 2) (δ * c)).mp hd with hz | hle
    · exact mul_ne_zero hδne hcne hz
    · rw [hmainval] at hle
      omega
  refine ⟨hsum', ?_⟩
  intro hd
  have hdiff := dvd_sub hd hrem
  rw [hiter, hE] at hdiff
  exact hmainnot (by simpa using hdiff)

lemma valuationCondition_iff (μ : ℕ) (x : ℤ) (i t : ℕ) :
    valuationCondition μ x i t ↔ (3 : ℤ) ^ t ∣ fIter μ i x - x := by
  unfold valuationCondition fIter
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · intro h
    apply dvd_neg.mp
    norm_cast; simpa only [Int.natCast_pow, neg_sub] using h
  · intro h
    have h' : (↑(3 ^ t) : ℤ) ∣ (intLogistic μ)^[i] x - x := by
      simpa only [Int.natCast_pow] using h
    have h'' := dvd_neg.mpr h'
    push_cast; simpa only [neg_sub] using h''

theorem prove_claim_1 : claim_1 := by
  intro μ x w t hw ht hr hx hbase hbase_not
  let r := μ % 3
  have hmain : ∀ s : ℕ,
      (3 : ℤ) ^ (w + s) ∣ fIter μ (r * 3 ^ s) x - x ∧
      ¬ (3 : ℤ) ^ (w + s + 1) ∣ fIter μ (r * 3 ^ s) x - x := by
    intro s
    induction s with
    | zero =>
      have hb : valuationCondition μ x r w := by simpa [r] using hbase
      have hbn : ¬ valuationCondition μ x r (w + 1) := by simpa [r] using hbase_not
      have hb' := (valuationCondition_iff μ x r w).mp hb
      have hbn' : ¬ (3 : ℤ) ^ (w + 1) ∣ fIter μ r x - x :=
        mt (valuationCondition_iff μ x r (w + 1)).mpr hbn
      simpa using And.intro hb' hbn'
    | succ s ih =>
      have hq : 2 ≤ w + s := by omega
      have hD : dIter μ (r * 3 ^ s) x % 3 = 1 := by
        apply dIter_mul_pow_three_mod μ s hx
        simpa [r] using hr
      have hs := valuation_step μ (r * 3 ^ s) x (w + s) hq ih.1 ih.2 hD
      simpa [pow_succ, Nat.mul_assoc, Nat.add_assoc] using hs
  have hfinal := hmain t
  constructor
  · apply (valuationCondition_iff μ x ((μ % 3) * 3 ^ t) (w + t)).mpr
    simpa [r] using hfinal.1
  · intro hc
    apply hfinal.2
    have hc' := (valuationCondition_iff μ x ((μ % 3) * 3 ^ t) (w + t + 1)).mp hc
    simpa [r] using hc'

end Sub.S4794
