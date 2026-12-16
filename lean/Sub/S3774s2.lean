import Mathlib
import Audit.A3774
import Audit.A3774s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3774s2

private lemma equiv_field (K : Type*) [Field K] [Fintype K] :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      Nonempty (F ≃+* K) := by
  let e := (Fintype.equivFin K).symm
  let : Field (Fin (Fintype.card K)) := e.field
  exact ⟨Fin (Fintype.card K), inferInstance, inferInstance, inferInstance, ⟨e.ringEquiv⟩⟩

private lemma cDDT_eq_paperCDelta {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (p n : ℕ) (c a b : K) :
    Audit.A3774.cDDT (fun x : K => x ^ ((p ^ n + 1) / 2)) c a b =
      Audit.A3774s2.paperCDelta p n c a b := by
  unfold Audit.A3774.cDDT Audit.A3774s2.paperCDelta Audit.A3774s2.paperF Audit.A3774s2.paperD
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

private lemma cOmega_eq_paperCOmega {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (p n : ℕ) (c : K) (i : ℕ) :
    Audit.A3774.cOmega (fun x : K => x ^ ((p ^ n + 1) / 2)) c i =
      Audit.A3774s2.paperCOmega p n c i := by
  unfold Audit.A3774.cOmega Audit.A3774s2.paperCOmega
  rw [← Set.ncard_coe_finset]
  congr 1
  ext b
  rw [Finset.mem_coe, Finset.mem_filter, Set.mem_setOf_eq, cDDT_eq_paperCDelta]
  exact and_iff_right (Finset.mem_univ b)

private lemma quadraticChar_neg_one_eq_paperEta {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    quadraticChar K (-1) = Audit.A3774s2.paperEta (-1 : K) := by
  by_cases hsq : IsSquare (-1 : K)
  · have h1 : quadraticChar K (-1) = 1 :=
      (quadraticChar_one_iff_isSquare (by norm_num : (-1 : K) ≠ 0)).mpr hsq
    have h2 : Audit.A3774s2.paperEta (-1 : K) = 1 := by
      unfold Audit.A3774s2.paperEta
      simp [hsq]
    rw [h1, h2]
  · have h1 : quadraticChar K (-1) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr hsq
    have h2 : Audit.A3774s2.paperEta (-1 : K) = -1 := by
      unfold Audit.A3774s2.paperEta
      simp [hsq]
    rw [h1, h2]

private lemma cDDT_ringEquiv {F : Type} {K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] (e : F ≃+* K) (p n : ℕ) (a b : F) :
    Audit.A3774.cDDT (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) a b =
      Audit.A3774s2.paperCDelta p n (-1 : K) (e a) (e b) := by
  classical
  unfold Audit.A3774.cDDT Audit.A3774s2.paperCDelta Audit.A3774s2.paperF Audit.A3774s2.paperD
  have hset : {x : K | (x + e a) ^ ((p ^ n + 1) / 2) - (-1 : K) * x ^ ((p ^ n + 1) / 2) = e b} =
      ((Finset.univ.filter (fun x : K =>
        (x + e a) ^ ((p ^ n + 1) / 2) - (-1 : K) * x ^ ((p ^ n + 1) / 2) = e b) : Finset K) : Set K) := by
    ext x; simp
  rw [hset, Set.ncard_coe_finset]
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    calc
      (e x + e a) ^ ((p ^ n + 1) / 2) - (-1) * (e x) ^ ((p ^ n + 1) / 2)
          = e ((x + a) ^ ((p ^ n + 1) / 2) - (-1) * x ^ ((p ^ n + 1) / 2)) := by
              simp [map_add, map_pow]
      _ = e b := by rw [hx]
  · intro x₁ _ x₂ _ h
    exact e.injective h
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    apply e.injective
    calc
      e ((e.symm y + a) ^ ((p ^ n + 1) / 2) - (-1) * (e.symm y) ^ ((p ^ n + 1) / 2))
          = (y + e a) ^ ((p ^ n + 1) / 2) - (-1) * y ^ ((p ^ n + 1) / 2) := by
              simp [map_add, map_pow]
      _ = e b := hy

private lemma cOmega_ringEquiv {F : Type} {K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] (e : F ≃+* K) (p n : ℕ) (i : ℕ) :
    Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) i =
      Audit.A3774s2.paperCOmega p n (-1 : K) i := by
  classical
  unfold Audit.A3774.cOmega Audit.A3774s2.paperCOmega
  have hset : {b : K | Audit.A3774s2.paperCDelta p n (-1 : K) 1 b = i} =
      ((Finset.univ.filter (fun b : K => Audit.A3774s2.paperCDelta p n (-1 : K) 1 b = i) : Finset K) : Set K) := by
    ext b; simp
  rw [hset, Set.ncard_coe_finset]
  refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    have hc := cDDT_ringEquiv e p n 1 b
    simp only [map_one] at hc
    rw [← hc]
    exact hb
  · intro b₁ _ b₂ _ h
    exact e.injective h
  · intro b' hb'
    refine ⟨e.symm b', ?_, e.apply_symm_apply b'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb' ⊢
    have hc := cDDT_ringEquiv e p n 1 (e.symm b')
    simp only [map_one, e.apply_symm_apply] at hc
    rw [hc]
    exact hb'

private lemma paperEta_ringEquiv {F : Type} {K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] (e : F ≃+* K) :
    quadraticChar F (-1) = Audit.A3774s2.paperEta (-1 : K) := by
  rw [quadraticChar_neg_one_eq_paperEta]
  by_cases hsq : IsSquare (-1 : F)
  · have hsqK : IsSquare (-1 : K) := by
      rcases hsq with ⟨r, hr⟩
      refine ⟨e r, ?_⟩
      calc (-1 : K) = e (-1) := by simp
        _ = e (r * r) := by rw [hr]
        _ = e r * e r := map_mul e r r
    unfold Audit.A3774s2.paperEta
    simp [hsq, hsqK]
  · have hnsqK : ¬ IsSquare (-1 : K) := by
      intro ⟨r, hr⟩
      apply hsq
      refine ⟨e.symm r, ?_⟩
      apply e.injective
      calc e (-1) = (-1 : K) := by simp
        _ = r * r := hr
        _ = e (e.symm r) * e (e.symm r) := by simp
        _ = e (e.symm r * e.symm r) := (map_mul e _ _).symm
    unfold Audit.A3774s2.paperEta
    simp [hsq, hnsqK]

private lemma cOmega_eq_zero_of_sum_eq_card {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (c : F) (s : Finset ℕ)
    (hsum : ∑ i ∈ s, Audit.A3774.cOmega f c i = Fintype.card F) :
    ∀ j, j ∉ s → Audit.A3774.cOmega f c j = 0 := by
  let g : F → ℕ := fun b => Audit.A3774.cDDT f c 1 b
  let T : Finset ℕ := Finset.univ.image g
  have hcard : Fintype.card F = ∑ i ∈ T, Audit.A3774.cOmega f c i := by
    rw [← Finset.card_univ]
    refine Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := T) ?_
    intro b _
    exact Finset.mem_image_of_mem g (Finset.mem_univ b)
  have hzero_not_T : ∀ i, i ∉ T → Audit.A3774.cOmega f c i = 0 := by
    intro i hi
    rw [Audit.A3774.cOmega, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b _ hb
    exact hi (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩)
  have hs_inter : ∑ i ∈ s, Audit.A3774.cOmega f c i = ∑ i ∈ s ∩ T, Audit.A3774.cOmega f c i := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := s) (s₂ := T))]
    have hsdiff : ∑ i ∈ s \ (s ∩ T), Audit.A3774.cOmega f c i = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      apply hzero_not_T
      intro hiT
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hi
      exact hi.2 ⟨hi.1, hiT⟩
    omega
  have hT_split : ∑ i ∈ T, Audit.A3774.cOmega f c i =
      ∑ i ∈ s ∩ T, Audit.A3774.cOmega f c i + ∑ i ∈ T \ s, Audit.A3774.cOmega f c i := by
    have hsub : T \ (s ∩ T) = T \ s := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := s) (s₂ := T)), hsub]
    omega
  have hrem : ∑ i ∈ T \ s, Audit.A3774.cOmega f c i = 0 := by
    omega
  intro j hj
  by_cases hjT : j ∈ T
  · have hj_mem : j ∈ T \ s := Finset.mem_sdiff.mpr ⟨hjT, hj⟩
    exact Finset.sum_eq_zero_iff.mp hrem j hj_mem
  · exact hzero_not_T j hjT

private lemma q_rat_to_nat_div2 {a : ℕ} {q : ℚ} (hq : (a : ℚ) = (q - 1) / 2)
    (m : ℕ) (hm : q = m) : a = (m - 1) / 2 ∧ 1 ≤ m := by
  subst hm
  have h1 : (2 * a + 1 : ℚ) = m := by linarith
  have h2 : 2 * a + 1 = m := by exact_mod_cast h1
  omega

private lemma q_rat_to_nat_div2_sub3 {a : ℕ} {m : ℕ} (hm : 3 ≤ m)
    (hq : (a : ℚ) = ((m : ℚ) - 3) / 2) : a = (m - 3) / 2 := by
  have h1 : (2 * a + 3 : ℚ) = m := by linarith
  have h2 : 2 * a + 3 = m := by exact_mod_cast h1
  omega

private lemma q_rat_to_nat_3m_sub5 {a : ℕ} {m : ℕ} (hm : 3 ≤ m)
    (hq : (a : ℚ) = (3 * (m : ℚ) - 5) / 4) : a = (3 * m - 5) / 4 := by
  have h1 : (4 * a + 5 : ℚ) = 3 * m := by linarith
  have h2 : 4 * a + 5 = 3 * m := by exact_mod_cast h1
  omega

private lemma q_rat_to_nat_m_sub3_div4 {a : ℕ} {m : ℕ} (hm : 3 ≤ m)
    (hq : (a : ℚ) = ((m : ℚ) - 3) / 4) : a = (m - 3) / 4 := by
  have h1 : (4 * a + 3 : ℚ) = m := by linarith
  have h2 : 4 * a + 3 = m := by exact_mod_cast h1
  omega


private instance fact_prime_7_eq : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private lemma zmod7_not_sq_neg_one : ¬ IsSquare (-1 : ZMod 7) := by
  rintro ⟨r, hr⟩
  revert r
  decide

private lemma zmod7_cDDT_3 :
    Audit.A3774.cDDT (fun x : ZMod 7 => x ^ ((7 ^ 1 + 1) / 2)) (-1 : ZMod 7) 1 3 = 2 := by
  have hexp : (7 ^ 1 + 1) / 2 = 4 := rfl
  unfold Audit.A3774.cDDT
  rw [hexp]
  have hset : Finset.univ.filter (fun x : ZMod 7 => (x + 1) ^ 4 - (-1 : ZMod 7) * x ^ 4 = 3) = {1, 5} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    revert x
    decide
  rw [hset]
  decide

private lemma zmod7_cDDT_6 :
    Audit.A3774.cDDT (fun x : ZMod 7 => x ^ ((7 ^ 1 + 1) / 2)) (-1 : ZMod 7) 1 6 = 2 := by
  have hexp : (7 ^ 1 + 1) / 2 = 4 := rfl
  unfold Audit.A3774.cDDT
  rw [hexp]
  have hset : Finset.univ.filter (fun x : ZMod 7 => (x + 1) ^ 4 - (-1 : ZMod 7) * x ^ 4 = 6) = {2, 4} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    revert x
    decide
  rw [hset]
  decide

private lemma zmod7_cOmega_2_ge :
    2 ≤ Audit.A3774.cOmega (fun x : ZMod 7 => x ^ ((7 ^ 1 + 1) / 2)) (-1 : ZMod 7) 2 := by
  unfold Audit.A3774.cOmega
  have hsub : ({3, 6} : Finset (ZMod 7)) ⊆
      Finset.univ.filter (fun b : ZMod 7 =>
        Audit.A3774.cDDT (fun x : ZMod 7 => x ^ ((7 ^ 1 + 1) / 2)) (-1 : ZMod 7) 1 b = 2) := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hb with rfl | rfl
    · exact zmod7_cDDT_3
    · exact zmod7_cDDT_6
  calc 2 = ({3, 6} : Finset (ZMod 7)).card := by decide
    _ ≤ (Finset.univ.filter (fun b : ZMod 7 =>
        Audit.A3774.cDDT (fun x : ZMod 7 => x ^ ((7 ^ 1 + 1) / 2)) (-1 : ZMod 7) 1 b = 2)).card :=
      Finset.card_le_card hsub

private lemma sol_forward : Audit.A3774.claim_2 → Audit.A3774s2.claim_1 := by
  intro h p n hp hodd hn K _ _ hcard

  rcases equiv_field K with ⟨F, _, _, _, ⟨e⟩⟩
  have hcardF : Fintype.card F = p ^ n := by
    rw [Fintype.card_congr e.toEquiv, hcard]
  have hp2 : p ≠ 2 := by
    intro hp2
    subst hp2
    exact (by decide : ¬ Odd 2) hodd
  have hF := h p n hp hp2 hn F hcardF
  have hpn_ge3 : 3 ≤ p ^ n := by
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  have heta : quadraticChar F (-1) = Audit.A3774s2.paperEta (-1 : K) :=
    paperEta_ringEquiv e
  have homega_eq (i : ℕ) :
      Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) i =
        Audit.A3774s2.paperCOmega p n (-1 : K) i :=
    cOmega_ringEquiv e p n i
  constructor
  · intro heta1
    rw [← heta] at heta1
    rcases hF.1 heta1 with ⟨h0, h1, h2, _⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← homega_eq 0]
      exact (q_rat_to_nat_div2 (by simpa using h0) (p ^ n) rfl).1
    · rw [← homega_eq 1]
      exact q_rat_to_nat_div2_sub3 hpn_ge3 (by simpa using h1)
    · rw [← homega_eq ((p ^ n + 3) / 4)]
      exact h2
  · intro heta_neg1
    rw [← heta] at heta_neg1
    rcases hF.2 heta_neg1 with ⟨h0, h2, h14, h54, _⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← homega_eq 0]
      exact q_rat_to_nat_3m_sub5 hpn_ge3 (by simpa using h0)
    · rw [← homega_eq 2]
      exact q_rat_to_nat_m_sub3_div4 hpn_ge3 (by simpa using h2)
    · rw [← homega_eq ((p ^ n + 1) / 4)]
      exact h14
    · rw [← homega_eq ((p ^ n + 5) / 4)]
      exact h54

private lemma sol_backward : Audit.A3774s2.claim_1 → Audit.A3774.claim_2 := by
  intro h p n hp hp2 hn F _ _ _ hcard

  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hodd_pn : Odd (p ^ n) := hodd.pow
  have hpn_ge3 : 3 ≤ p ^ n := by
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  let eF : F ≃+* ULift F := ULift.ringEquiv.symm
  have hcard_ulift : Fintype.card (ULift F) = p ^ n := by
    rw [Fintype.card_ulift, hcard]
  have hK := h p n hp hodd hn (ULift F) hcard_ulift
  have heta : quadraticChar F (-1) = Audit.A3774s2.paperEta (-1 : ULift F) :=
    paperEta_ringEquiv eF
  have homega_eq (i : ℕ) :
      Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) i =
        Audit.A3774s2.paperCOmega p n (-1 : ULift F) i :=
    cOmega_ringEquiv eF p n i
  constructor
  · intro hqc1
  
    rw [heta] at hqc1
    rcases hK.1 hqc1 with ⟨h0, h1, h2⟩
    have hsq : IsSquare (-1 : F) :=
      (quadraticChar_one_iff_isSquare (by norm_num : (-1 : F) ≠ 0)).mp (by rw [heta]; exact hqc1)
    have hmod4 : p ^ n % 4 ≠ 3 := by
      rw [← hcard]
      exact FiniteField.isSquare_neg_one_iff.mp hsq
    have hmod2 : p ^ n % 2 = 1 := Nat.odd_iff.mp hodd_pn
    have hpn_mod4 : p ^ n % 4 = 1 := by omega
    have hpn_ge5 : 5 ≤ p ^ n := by omega
    have h0' : (Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) 0 : ℚ) =
        ((p : ℚ) ^ n - 1) / 2 := by
      rw [homega_eq 0, h0]
      have hcast : ((p ^ n - 1) / 2 : ℕ) * 2 + 1 = p ^ n := by omega
      have hq : (((p ^ n - 1) / 2 : ℕ) : ℚ) * 2 + 1 = (p : ℚ) ^ n := by exact_mod_cast hcast
      linarith
    have h1' : (Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) 1 : ℚ) =
        ((p : ℚ) ^ n - 3) / 2 := by
      rw [homega_eq 1, h1]
      have hcast : ((p ^ n - 3) / 2 : ℕ) * 2 + 3 = p ^ n := by omega
      have hq : (((p ^ n - 3) / 2 : ℕ) : ℚ) * 2 + 3 = (p : ℚ) ^ n := by exact_mod_cast hcast
      linarith
    have h2' : Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) ((p ^ n + 3) / 4) = 2 := by
      rw [homega_eq, h2]
    refine ⟨h0', h1', h2', ?_⟩
    intro i hi0 hi1 hi2
    let s : Finset ℕ := {0, 1, (p ^ n + 3) / 4}
    have hne01 : (0 : ℕ) ≠ 1 := by omega
    have hne02 : (0 : ℕ) ≠ (p ^ n + 3) / 4 := by omega
    have hne12 : (1 : ℕ) ≠ (p ^ n + 3) / 4 := by omega
    have hsum : ∑ j ∈ s, Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) j =
        Fintype.card F := by
      simp only [s]
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;> omega),
          Finset.sum_insert (by simp only [Finset.mem_singleton]; exact hne12),
          Finset.sum_singleton]
      rw [homega_eq 0, homega_eq 1, homega_eq ((p ^ n + 3) / 4), h0, h1, h2, hcard]
      omega
    have hi_not_s : i ∉ s := by
      simp only [s, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl) <;> contradiction
    exact cOmega_eq_zero_of_sum_eq_card _ (-1) s hsum i hi_not_s
  · intro hqc_neg1
  
    rw [heta] at hqc_neg1
    rcases hK.2 hqc_neg1 with ⟨h0, h2, h14, h54⟩
    have hnsq : ¬ IsSquare (-1 : F) :=
      quadraticChar_neg_one_iff_not_isSquare.mp (by rw [heta]; exact hqc_neg1)
    have hmod4 : p ^ n % 4 = 3 := by
      by_contra hne
      exact hnsq ((FiniteField.isSquare_neg_one_iff).mpr (by rw [hcard]; exact hne))
    have h0' : (Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) 0 : ℚ) =
        (3 * (p : ℚ) ^ n - 5) / 4 := by
      rw [homega_eq 0, h0]
      have hcast : ((3 * p ^ n - 5) / 4 : ℕ) * 4 + 5 = 3 * p ^ n := by omega
      have hq : (((3 * p ^ n - 5) / 4 : ℕ) : ℚ) * 4 + 5 = 3 * (p : ℚ) ^ n := by exact_mod_cast hcast
      linarith
    have h2' : (Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) 2 : ℚ) =
        ((p : ℚ) ^ n - 3) / 4 := by
      rw [homega_eq 2, h2]
      have hcast : ((p ^ n - 3) / 4 : ℕ) * 4 + 3 = p ^ n := by omega
      have hq : (((p ^ n - 3) / 4 : ℕ) : ℚ) * 4 + 3 = (p : ℚ) ^ n := by exact_mod_cast hcast
      linarith
    have h14' : Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) ((p ^ n + 1) / 4) = 1 := by
      rw [homega_eq, h14]
    have h54' : Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) ((p ^ n + 5) / 4) = 1 := by
      rw [homega_eq, h54]
    refine ⟨h0', h2', h14', h54', ?_⟩
    intro i hi0 hi2 hi14 hi54
    by_cases hpn3 : p ^ n = 3
    · have hcontra : (0 : ℕ) = 1 := by
        have hA : Audit.A3774s2.paperCOmega p n (-1 : ULift F) 2 = 0 := by
          rw [h2, hpn3]
        have hB : Audit.A3774s2.paperCOmega p n (-1 : ULift F) 2 = 1 := by
          have heq : (p ^ n + 5) / 4 = 2 := by omega
          rw [← heq, h54]
        omega
      omega
    · by_cases hpn7 : p ^ n = 7
      · let eZ7 : ZMod 7 ≃+* ULift (ZMod 7) := ULift.ringEquiv.symm
        have hcardZ7 : Fintype.card (ULift (ZMod 7)) = 7 ^ 1 := by
          rw [Fintype.card_ulift, ZMod.card]; norm_num
        have hZ7 := (h 7 1 (by norm_num) (by decide) le_rfl (ULift (ZMod 7)) hcardZ7).2
        have hetaZ7 : Audit.A3774s2.paperEta (-1 : ULift (ZMod 7)) = -1 := by
          rw [← paperEta_ringEquiv eZ7]
          exact quadraticChar_neg_one_iff_not_isSquare.mpr zmod7_not_sq_neg_one
        have hZ7_2 : Audit.A3774s2.paperCOmega 7 1 (-1 : ULift (ZMod 7)) 2 = 1 := by
          have := (hZ7 hetaZ7).2.1
          norm_num at this
          exact this
        have hw := zmod7_cOmega_2_ge
        rw [cOmega_ringEquiv eZ7 7 1 2, hZ7_2] at hw
        omega
      · have hpn_ge11 : 11 ≤ p ^ n := by omega
        let s : Finset ℕ := {0, 2, (p ^ n + 1) / 4, (p ^ n + 5) / 4}
        have h02 : (0 : ℕ) ≠ 2 := by omega
        have h014 : (0 : ℕ) ≠ (p ^ n + 1) / 4 := by omega
        have h054 : (0 : ℕ) ≠ (p ^ n + 5) / 4 := by omega
        have h214 : (2 : ℕ) ≠ (p ^ n + 1) / 4 := by omega
        have h254 : (2 : ℕ) ≠ (p ^ n + 5) / 4 := by omega
        have h1454 : (p ^ n + 1) / 4 ≠ (p ^ n + 5) / 4 := by omega
        have hsum : ∑ j ∈ s, Audit.A3774.cOmega (fun x : F => x ^ ((p ^ n + 1) / 2)) (-1) j =
            Fintype.card F := by
          simp only [s]
          rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h) <;> omega),
              Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;> omega),
              Finset.sum_insert (by simp only [Finset.mem_singleton]; exact h1454),
              Finset.sum_singleton]
          rw [homega_eq 0, homega_eq 2, homega_eq ((p ^ n + 1) / 4), homega_eq ((p ^ n + 5) / 4),
              h0, h2, h14, h54, hcard]
          omega
        have hi_not_s : i ∉ s := by
          simp only [s, Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl | rfl) <;> contradiction
        exact cOmega_eq_zero_of_sum_eq_card _ (-1) s hsum i hi_not_s

theorem solution : Audit.A3774.claim_2 ↔ Audit.A3774s2.claim_1 :=
  ⟨sol_forward, sol_backward⟩

end Sub.S3774s2
