import Mathlib
import Audit.A3774
import Audit.A3774s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3774s4

private lemma quadEta_eq_quadraticChar {K : Type} [Field K] [Fintype K] [DecidableEq K] (x : K) :
    Audit.A3774s4.quadEta x = quadraticChar K x := by
  by_cases hx : x = 0
  · subst hx
    simp [Audit.A3774s4.quadEta]
  · simp only [Audit.A3774s4.quadEta, hx, ↓reduceIte]
    by_cases hsq : IsSquare x
    · have hpos : 0 < (Finset.univ.filter (fun y : K => y ^ 2 = x)).card := by
        rw [Finset.card_pos]
        rcases hsq with ⟨y, rfl⟩
        exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by ring⟩⟩
      rw [if_pos hpos, (quadraticChar_one_iff_isSquare hx).mpr hsq]
    · have hempty : ¬ 0 < (Finset.univ.filter (fun y : K => y ^ 2 = x)).card := by
        rw [Finset.card_pos, Finset.not_nonempty_iff_eq_empty]
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy
        exact hsq ⟨y, by rw [← hy, sq]⟩
      rw [if_neg hempty, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]

private lemma ecTrace_eq_ellipticTraceA {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} (hcard : Fintype.card F = p ^ n) (c : F) :
    Audit.A3774.ecTrace c = Audit.A3774s4.ellipticTraceA c (p ^ n) := by
  simp only [Audit.A3774.ecTrace, Audit.A3774s4.ellipticTraceA, hcard]

private lemma four_dvd_card_sub_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hp2 : (2 : F) ≠ 0) (hqc : quadraticChar F (-1) = 1) :
    4 ∣ Fintype.card F - 1 := by
  have hne : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rcases (quadraticChar_one_iff_isSquare hne).mp hqc with ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hr
    exact hne hr
  let u : Fˣ := Units.mk0 r hr0
  have hu2_val : (u : F) ^ 2 = -1 := by
    simp only [u, Units.val_mk0, sq, ← hr]
  have hu4 : u ^ 4 = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one]
    calc (u : F) ^ 4 = ((u : F) ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hu2_val]
      _ = 1 := by ring
  have hu2_ne : u ^ 2 ≠ 1 := by
    intro h
    have hval : (u : F) ^ 2 = 1 := by
      have := congrArg Units.val h
      simpa using this
    rw [hu2_val] at hval
    apply hp2
    calc (2 : F) = 1 - (-1) := by ring
      _ = 1 - 1 := by rw [hval]
      _ = 0 := by ring
  have hord : orderOf u = 4 := by
    have hdvd : orderOf u ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hu4
    have hpos : 0 < orderOf u := orderOf_pos u
    have hle : orderOf u ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    rcases (by omega : orderOf u = 1 ∨ orderOf u = 2 ∨ orderOf u = 3 ∨ orderOf u = 4) with
      h | h | h | h
    · exfalso
      have : u = 1 := orderOf_eq_one_iff.mp h
      exact hu2_ne (by rw [this, one_pow])
    · exfalso
      exact hu2_ne (by rw [← h]; exact pow_orderOf_eq_one u)
    · exfalso
      rw [h] at hdvd
      exact absurd hdvd (by decide)
    · exact h
  rw [← hord, ← Fintype.card_units]
  exact orderOf_dvd_card

private lemma pow_inj_of_quadChar_neg_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) (hqc : quadraticChar F (-1) = 1) :
    Function.Injective (fun x : F => x ^ ((p ^ n + 1) / 2)) := by
  have hchar : (2 : F) ≠ 0 := by
    intro h2
    have hnsm : (2 : ℕ) • (1 : F) = 0 := by simpa using h2
    have hdvd : addOrderOf (1 : F) ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hnsm
    have hne0 : addOrderOf (1 : F) ≠ 0 := by
      intro h0
      rw [h0] at hdvd
      exact absurd hdvd (by decide)
    have hne1 : addOrderOf (1 : F) ≠ 1 := by
      intro h1
      have h := addOrderOf_nsmul_eq_zero (x := (1 : F))
      rw [h1, one_nsmul] at h
      exact one_ne_zero h
    have hle : addOrderOf (1 : F) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have haord : addOrderOf (1 : F) = 2 := by omega
    have h2card : 2 ∣ Fintype.card F := by
      rw [← haord]
      exact addOrderOf_dvd_card
    rw [hcard] at h2card
    have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2card
    rcases (Nat.dvd_prime hp).mp h2p with h | h
    · exact absurd h (by decide)
    · exact hp2 h.symm
  have hdvd4 : 4 ∣ p ^ n - 1 := by
    rw [← hcard]
    exact four_dvd_card_sub_one hchar hqc
  rcases hdvd4 with ⟨k, hk⟩
  have hpn_pos : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    simp only [not_le, Nat.lt_one_iff] at hk0
    rw [hk0, mul_zero] at hk
    have : p ^ n = 1 := by omega
    have : p ^ n ≥ p := Nat.le_self_pow (by omega) p
    have : p ≥ 3 := by
      have := hp.two_le
      omega
    omega
  have hpn : p ^ n = 4 * k + 1 := by omega
  have hd : (p ^ n + 1) / 2 = 2 * k + 1 := by
    rw [hpn]
    omega
  rw [hd]
  intro x y hxy
  by_cases hx : x = 0
  · subst hx
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow] at hxy
    exact (eq_zero_of_pow_eq_zero hxy.symm).symm
  · by_cases hy : y = 0
    · subst hy
      simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
        zero_pow] at hxy
      exact eq_zero_of_pow_eq_zero hxy
    · let u : F := x * y⁻¹
      have hu0 : u ≠ 0 := mul_ne_zero hx (inv_ne_zero hy)
      have hud : u ^ (2 * k + 1) = 1 := by
        simp only [u, mul_pow, inv_pow, hxy, mul_inv_cancel₀ (pow_ne_zero _ hy)]
      have hucard : u ^ (4 * k) = 1 := by
        have h := FiniteField.pow_card_sub_one_eq_one u hu0
        rw [hcard, hpn] at h
        simpa using h
      have hu2 : u ^ 2 = 1 := by
        calc u ^ 2 = u ^ (4 * k) * u ^ 2 := by rw [hucard, one_mul]
          _ = u ^ (4 * k + 2) := by ring
          _ = (u ^ (2 * k + 1)) ^ 2 := by ring
          _ = 1 ^ 2 := by rw [hud]
          _ = 1 := by ring
      have hu1 : u = 1 := by
        calc u = (u ^ 2) ^ k * u := by rw [hu2, one_pow, one_mul]
          _ = u ^ (2 * k + 1) := by ring
          _ = 1 := hud
      exact eq_of_mul_inv_eq_one hu1

theorem solution : Audit.A3774.claim_4 ↔ Audit.A3774s4.claim_1 := by
  constructor
  · intro h p n hp hodd hn K _ _ _ hcard c hc0 hc1 hcn1 heta1 heta2
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact absurd hodd (by decide)
    have h4 := h p n hp hp2 (by omega) K hcard c hc0 hc1 hcn1
      (by rwa [← quadEta_eq_quadraticChar])
      (by rwa [← quadEta_eq_quadraticChar])
    rcases h4 with ⟨h0, h1, h2, _, _⟩
    have htr := ecTrace_eq_ellipticTraceA hcard c
    refine ⟨?_, ?_, ?_⟩
    · change (Audit.A3774.cOmega (fun x : K => x ^ ((p ^ n + 1) / 2)) c 0 : ℚ) = _
      rw [h0, htr]; ring
    · change (Audit.A3774.cOmega (fun x : K => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) = _
      rw [h1, htr]; ring
    · change (Audit.A3774.cOmega (fun x : K => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) = _
      rw [h2, htr]; ring
  · intro h p n hp hp2 hn F _ _ _ hcard c hc0 hc1 hcn1 hqc1 hqc2
    have hodd : Odd p := hp.odd_of_ne_two hp2
    have hs := h p n hp hodd (by omega) F hcard c hc0 hc1 hcn1
      (by rwa [quadEta_eq_quadraticChar])
      (by rwa [quadEta_eq_quadraticChar])
    rcases hs with ⟨h0, h1, h2⟩
    have htr := ecTrace_eq_ellipticTraceA hcard c
    have h0' : (Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 0 : ℚ) =
        ((p : ℚ) ^ n + (Audit.A3774.ecTrace c : ℚ) + 5) / 8 := by
      change (Audit.A3774s4.cOmega c ((p ^ n + 1) / 2) 0 : ℚ) = _
      rw [h0, htr]; ring
    have h1' : (Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 1 : ℚ) =
        (3 * (p : ℚ) ^ n - (Audit.A3774.ecTrace c : ℚ) - 5) / 4 := by
      change (Audit.A3774s4.cOmega c ((p ^ n + 1) / 2) 1 : ℚ) = _
      rw [h1, htr]; ring
    have h2' : (Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) c 2 : ℚ) =
        ((p : ℚ) ^ n + (Audit.A3774.ecTrace c : ℚ) + 5) / 8 := by
      change (Audit.A3774s4.cOmega c ((p ^ n + 1) / 2) 2 : ℚ) = _
      rw [h2, htr]; ring
    let f : F → F := fun x => x ^ ((p ^ n + 1) / 2)
    have hsum_q : ((Audit.A3774.cOmega f c 0 + Audit.A3774.cOmega f c 1 +
        Audit.A3774.cOmega f c 2 : ℕ) : ℚ) = (p : ℚ) ^ n := by
      push_cast
      rw [h0', h1', h2']
      ring
    have hsum_nat : Audit.A3774.cOmega f c 0 + Audit.A3774.cOmega f c 1 +
        Audit.A3774.cOmega f c 2 = p ^ n := by
      exact_mod_cast hsum_q
    let S0 := Finset.univ.filter (fun b : F => Audit.A3774.cDDT f c 1 b = 0)
    let S1 := Finset.univ.filter (fun b : F => Audit.A3774.cDDT f c 1 b = 1)
    let S2 := Finset.univ.filter (fun b : F => Audit.A3774.cDDT f c 1 b = 2)
    let S012 := Finset.univ.filter (fun b : F =>
      Audit.A3774.cDDT f c 1 b = 0 ∨ Audit.A3774.cDDT f c 1 b = 1 ∨ Audit.A3774.cDDT f c 1 b = 2)
    have hS012_eq : S012 = S0 ∪ (S1 ∪ S2) := by
      ext b
      simp only [S012, S0, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have hdisj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      simp only [S1, S2, Finset.mem_filter] at hb1 hb2
      omega
    have hdisj012 : Disjoint S0 (S1 ∪ S2) := by
      rw [Finset.disjoint_left]
      intro b hb0 hb12
      simp only [S0, S1, S2, Finset.mem_filter, Finset.mem_union] at hb0 hb12
      omega
    have hS012_card : S012.card = Fintype.card F := by
      rw [hS012_eq, Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj12]
      rw [← add_assoc]
      change Audit.A3774.cOmega f c 0 + Audit.A3774.cOmega f c 1 + Audit.A3774.cOmega f c 2 = _
      rw [hsum_nat, hcard]
    have hS012_univ : S012 = Finset.univ := Finset.eq_univ_of_card S012 hS012_card
    have hddt_1 : ∀ b : F, Audit.A3774.cDDT f c 1 b = 0 ∨
        Audit.A3774.cDDT f c 1 b = 1 ∨ Audit.A3774.cDDT f c 1 b = 2 := by
      intro b
      have hb : b ∈ S012 := by rw [hS012_univ]; exact Finset.mem_univ b
      simpa [S012] using hb
    have hi_zero : ∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ 2 → Audit.A3774.cOmega f c i = 0 := by
      intro i hi0 hi1 hi2
      rw [Audit.A3774.cOmega, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ hbi
      rcases hddt_1 b with hb | hb | hb
      · exact hi0 (hbi.symm.trans hb)
      · exact hi1 (hbi.symm.trans hb)
      · exact hi2 (hbi.symm.trans hb)
    refine ⟨h0', h1', h2', hi_zero, ?_⟩
    apply le_antisymm
    · rw [Audit.A3774.cDiffUniformity]
      apply Finset.sup_le
      rintro ⟨a, b⟩ _
      by_cases ha : a = 0
      · subst ha
        rw [Audit.A3774.cDDT]
        have hinj : Function.Injective f := pow_inj_of_quadChar_neg_one hp hp2 hn hcard hqc1
        have hc1' : (1 - c : F) ≠ 0 := sub_ne_zero.mpr hc1.symm
        have hcard1 : (Finset.univ.filter (fun x : F => f (x + 0) - c * f x = b)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro x hx y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero] at hx hy
          apply hinj
          have hxy : (1 - c) * f x = (1 - c) * f y := by linear_combination hx - hy
          exact mul_left_cancel₀ hc1' hxy
        exact le_trans hcard1 (by decide)
      · have heq : Audit.A3774.cDDT f c a b =
            Audit.A3774.cDDT f c 1 (b / a ^ ((p ^ n + 1) / 2)) := by
          rw [Audit.A3774.cDDT, Audit.A3774.cDDT]
          refine Finset.card_bij (fun x _ => a⁻¹ * x) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            dsimp only [f] at hx ⊢
            have hxa : a⁻¹ * x + 1 = a⁻¹ * (x + a) := by
              rw [mul_add, inv_mul_cancel₀ ha]
            rw [hxa, mul_pow, mul_pow]
            calc (a⁻¹) ^ ((p ^ n + 1) / 2) * (x + a) ^ ((p ^ n + 1) / 2) -
                  c * ((a⁻¹) ^ ((p ^ n + 1) / 2) * x ^ ((p ^ n + 1) / 2))
                = (a⁻¹) ^ ((p ^ n + 1) / 2) * ((x + a) ^ ((p ^ n + 1) / 2) - c * x ^ ((p ^ n + 1) / 2)) := by ring
              _ = (a⁻¹) ^ ((p ^ n + 1) / 2) * b := by rw [hx]
              _ = b / a ^ ((p ^ n + 1) / 2) := by rw [inv_pow, div_eq_mul_inv, mul_comm]
          · intro x _ y _ hxy
            exact mul_left_cancel₀ (inv_ne_zero ha) hxy
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            refine ⟨a * y, ?_, inv_mul_cancel_left₀ ha y⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [f] at hy ⊢
            have hya : a * y + a = a * (y + 1) := by ring
            rw [hya, mul_pow, mul_pow]
            calc a ^ ((p ^ n + 1) / 2) * (y + 1) ^ ((p ^ n + 1) / 2) -
                  c * (a ^ ((p ^ n + 1) / 2) * y ^ ((p ^ n + 1) / 2))
                = a ^ ((p ^ n + 1) / 2) * ((y + 1) ^ ((p ^ n + 1) / 2) - c * y ^ ((p ^ n + 1) / 2)) := by ring
              _ = a ^ ((p ^ n + 1) / 2) * (b / a ^ ((p ^ n + 1) / 2)) := by rw [hy]
              _ = b := mul_div_cancel₀ b (pow_ne_zero _ ha)
        rw [heq]
        rcases hddt_1 (b / a ^ ((p ^ n + 1) / 2)) with h | h | h <;> omega
    · let E := Finset.univ.filter (fun xy : F × F => xy.2 ^ 2 = xy.1 * (xy.1 - 1) * (xy.1 - c ^ 2))
      have h00 : ((0 : F), (0 : F)) ∈ E := by simp [E]
      have h10 : ((1 : F), (0 : F)) ∈ E := by simp [E]
      have hc0' : ((c ^ 2 : F), (0 : F)) ∈ E := by simp [E]
      have hne01 : ((0 : F), (0 : F)) ≠ (1, 0) := by simp
      have hne0c : ((0 : F), (0 : F)) ≠ (c ^ 2, 0) := by
        intro h
        exact hc0 (eq_zero_of_pow_eq_zero (Prod.ext_iff.mp h).1.symm)
      have hne1c : ((1 : F), (0 : F)) ≠ (c ^ 2, 0) := by
        intro h
        have h1 : (1 : F) = c ^ 2 := (Prod.ext_iff.mp h).1
        rcases sq_eq_one_iff.mp h1.symm with h' | h'
        · exact hc1 h'
        · exact hcn1 h'
      have hE3 : 3 ≤ E.card := by
        calc 3 = ({((0 : F), (0 : F)), (1, 0), (c ^ 2, 0)} : Finset (F × F)).card := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp only [Finset.mem_singleton]
                exact hne1c
              · simp only [Finset.mem_insert, Finset.mem_singleton]
                rintro (h | h)
                · exact hne01 h
                · exact hne0c h
          _ ≤ E.card := Finset.card_le_card (by
              intro p hp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | rfl <;> assumption)
      have hpos2 : 0 < Audit.A3774.cOmega f c 2 := by
        have hq : (1 : ℚ) ≤ (Audit.A3774.cOmega f c 2 : ℚ) := by
          rw [h2', Audit.A3774.ecTrace, hcard]
          have hE3q : (3 : ℚ) ≤ (E.card : ℚ) := by exact_mod_cast hE3
          change (1 : ℚ) ≤ ((p : ℚ) ^ n + ((((E.card + 1 : ℤ) - ((p ^ n : ℤ) + 1)) : ℤ) : ℚ) + 5) / 8
          push_cast
          linarith
        exact_mod_cast (by linarith : (0 : ℚ) < (Audit.A3774.cOmega f c 2 : ℚ))
      rw [Audit.A3774.cOmega, Finset.card_pos] at hpos2
      rcases hpos2 with ⟨b, hb⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have hmem : ((1 : F), b) ∈ Finset.univ.filter (fun p : F × F => c ≠ 1 ∨ p.1 ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hc1⟩
      rw [Audit.A3774.cDiffUniformity]
      calc 2 = Audit.A3774.cDDT f c 1 b := hb.symm
        _ ≤ (Finset.univ.filter (fun p : F × F => c ≠ 1 ∨ p.1 ≠ 0)).sup
              (fun p : F × F => Audit.A3774.cDDT f c p.1 p.2) :=
          Finset.le_sup (f := fun p : F × F => Audit.A3774.cDDT f c p.1 p.2) hmem

end Sub.S3774s4
