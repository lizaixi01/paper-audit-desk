import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6161

def hermSigma {K : Type*} [Field K] (e : ℕ) (x y : Fin 3 → K) : K :=
  ∑ i, x i * (y i) ^ e

def unitalRep {K : Type} [Field K] (q : ℕ) (a : Fin 3 → K) : Prop :=
  a ≠ 0 ∧ hermSigma q a a = 0

def secantTriple {K : Type} [Field K] (a b d : Fin 3 → K) : Prop :=
  ∃ u v : Kˣ, d = (u : K) • a + (v : K) • b

def containsONan (K : Type) [Field K] (q : ℕ) : Prop :=
  ∃ a b c d e f : Fin 3 → K,
    unitalRep q a ∧ unitalRep q b ∧ unitalRep q c ∧
    unitalRep q d ∧ unitalRep q e ∧ unitalRep q f ∧
    LinearIndependent K ![a,b,c] ∧ secantTriple a b d ∧ secantTriple a c e ∧
    secantTriple d c f ∧ secantTriple e b f

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 0 < k →
    ∀ (K : Type) [Field K] [CharP K p] [Fintype K],
      Fintype.card K = (p ^ k) ^ 2 → ¬ containsONan K (p ^ k)

theorem normalizedImpossible :
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Fintype K] (k : ℕ)
    (a b c : Fin 3 → K), LinearIndependent K ![a, b, c] →
    hermSigma (p ^ k) a a = 0 → hermSigma (p ^ k) b b = 0 → hermSigma (p ^ k) c c = 0 →
    hermSigma (p ^ k) (a + b) (a + b) = 0 → hermSigma (p ^ k) (a + c) (a + c) = 0 →
    hermSigma (p ^ k) (a + b + c) (a + b + c) = 0 → False := by
  intro p hp K _ _ _ k a b c hli h_aa h_bb h_cc h_ab h_ac h_abc
  have hσL : ∀ x y z : Fin 3 → K, hermSigma (p ^ k) (x + y) z
      = hermSigma (p ^ k) x z + hermSigma (p ^ k) y z := by
    intro x y z
    simp [hermSigma, Finset.sum_add_distrib, add_mul]
  have hσR : ∀ x y z : Fin 3 → K, hermSigma (p ^ k) x (y + z)
      = hermSigma (p ^ k) x y + hermSigma (p ^ k) x z := by
    intro x y z
    simp [hermSigma, Finset.sum_add_distrib, mul_add, add_pow_char_pow]
  have hab : hermSigma (p ^ k) a b + hermSigma (p ^ k) b a = 0 := by
    have h := h_ab
    simp only [hσL, hσR, h_aa, h_bb] at h
    linear_combination h
  have hac : hermSigma (p ^ k) a c + hermSigma (p ^ k) c a = 0 := by
    have h := h_ac
    simp only [hσL, hσR, h_aa, h_cc] at h
    linear_combination h
  have hbc : hermSigma (p ^ k) b c + hermSigma (p ^ k) c b = 0 := by
    have h := h_abc
    simp only [hσL, hσR, h_aa, h_bb, h_cc] at h
    linear_combination h - hab - hac
  have hφinj : Function.Injective (⇑(iterateFrobenius K p k)) := RingHom.injective _
  set φe : K ≃+* K := RingEquiv.ofBijective (iterateFrobenius K p k)
    ⟨hφinj, Finite.surjective_of_injective hφinj⟩ with hφe
  have hφe_apply : ∀ x : K, φe x = x ^ (p ^ k) := fun x => iterateFrobenius_def p k x
  have hli_pow : LinearIndependent K (fun i => fun j => (![a, b, c] i j) ^ (p ^ k)) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg j
    have hg2 : ∑ i, (φe.symm (g i)) • ![a, b, c] i = 0 := by
      funext t
      have ht0 : ∑ i, g i * ((![a, b, c] i t) ^ (p ^ k)) = 0 := by
        have ht := congrFun hg t
        simpa [Finset.sum_apply] using ht
      have hψsum := congrArg (fun z : K => φe.symm z) ht0
      rw [map_sum] at hψsum
      simp only [map_mul, map_zero] at hψsum
      have hrow : ∀ i, φe.symm ((![a, b, c] i t) ^ (p ^ k)) = ![a, b, c] i t := by
        intro i
        rw [← hφe_apply, RingEquiv.symm_apply_apply]
      simp only [hrow] at hψsum
      simpa [Finset.sum_apply] using hψsum
    have hψj := hli (fun i => φe.symm (g i)) hg2 j
    have h := congrArg (fun z : K => φe z) hψj
    simpa using h
  have det_ne_of_li : ∀ M : Matrix (Fin 3) (Fin 3) K,
      LinearIndependent K (fun i => M i) → M.det ≠ 0 := by
    intro M hM hd
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M.transpose)).mpr (by
      rw [Matrix.det_transpose]; exact hd)
    have hsum : ∑ j, v j • (fun i => M j i) = 0 := by
      funext i
      have hi := congrFun hv i
      have h1 : (∑ j, v j • (fun i => M j i)) i = ∑ j, M j i * v j := by
        simp [Finset.sum_apply, mul_comm]
      rw [h1]
      exact hi
    apply hv0
    funext i
    exact (Fintype.linearIndependent_iff.mp hM) v hsum i
  set A : Matrix (Fin 3) (Fin 3) K := Matrix.of ![a, b, c] with hAdef
  set B : Matrix (Fin 3) (Fin 3) K := Matrix.of (fun i j => (![a, b, c] j i) ^ (p ^ k)) with hBdef
  have hdetA : A.det ≠ 0 := det_ne_of_li A hli
  have hdetB : B.det ≠ 0 := by
    have h := det_ne_of_li B.transpose hli_pow
    rwa [Matrix.det_transpose] at h
  have hentry : ∀ i j, (A * B) i j = hermSigma (p ^ k) (![a, b, c] i) (![a, b, c] j) := by
    intro i j
    show (∑ t, (![a, b, c] i t) * ((![a, b, c] j t) ^ (p ^ k)))
      = hermSigma (p ^ k) (![a, b, c] i) (![a, b, c] j)
    rfl
  have e00 : (A * B) 0 0 = 0 := by rw [hentry]; simp [h_aa]
  have e11 : (A * B) 1 1 = 0 := by rw [hentry]; simp [h_bb]
  have e22 : (A * B) 2 2 = 0 := by rw [hentry]; simp [h_cc]
  have e01 : (A * B) 0 1 = hermSigma (p ^ k) a b := by rw [hentry]; simp
  have e02 : (A * B) 0 2 = hermSigma (p ^ k) a c := by rw [hentry]; simp
  have e10 : (A * B) 1 0 = hermSigma (p ^ k) b a := by rw [hentry]; simp
  have e12 : (A * B) 1 2 = hermSigma (p ^ k) b c := by rw [hentry]; simp
  have e20 : (A * B) 2 0 = hermSigma (p ^ k) c a := by rw [hentry]; simp
  have e21 : (A * B) 2 1 = hermSigma (p ^ k) c b := by rw [hentry]; simp
  have hba : hermSigma (p ^ k) b a = -hermSigma (p ^ k) a b := by linear_combination hab
  have hca : hermSigma (p ^ k) c a = -hermSigma (p ^ k) a c := by linear_combination hac
  have hcb : hermSigma (p ^ k) c b = -hermSigma (p ^ k) b c := by linear_combination hbc
  have hdet0 : (A * B).det = 0 := by
    rw [Matrix.det_fin_three, e00, e11, e22, e01, e02, e10, e12, e20, e21, hba, hca, hcb]
    ring
  have hdetne : (A * B).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hdetA hdetB
  exact hdetne hdet0

theorem isoScale {K : Type} [Field K] {q : ℕ} {a : Fin 3 → K}
    (ha : unitalRep q a) (u : K) : hermSigma q (u • a) (u • a) = 0 := by
  have h : hermSigma q (u • a) (u • a) = (u * u ^ q) * hermSigma q a a := by
    simp only [hermSigma, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [h, ha.2, mul_zero]

theorem prove_claim_1 : claim_1 := by
  intro p hp k _ K _ _ _ _ h
  obtain ⟨a,b,c,d,e,f,ha,hb,hc,hd,he,hf,hl,⟨x,y,rd⟩,⟨z,w,re⟩,⟨u,v,rf⟩,⟨s,t,rg⟩⟩ := h
  have hcoord : ((u*x : Kˣ) : K) • a + ((u*y : Kˣ) : K) • b + (v : K) • c =
      ((s*z : Kˣ) : K) • a + ((s*w : Kˣ) : K) • c + (t : K) • b := by
    simpa only [rd, re, smul_add, smul_smul, Units.val_mul] using rf.symm.trans rg
  let r : Fin 3 → K := ![↑(u*x) - ↑(s*z), ↑(u*y) - (t : K), (v : K) - ↑(s*w)]
  have hr : ∑ i, r i • ![a,b,c] i = 0 := by
    rw [Fin.sum_univ_three]
    change (↑(u*x) - ↑(s*z) : K) • a + (↑(u*y) - (t : K)) • b + ((v : K) - ↑(s*w)) • c = 0
    simp only [sub_smul]
    linear_combination (norm := abel) hcoord
  have haeq : (↑(u*x) : K) = ↑(s*z) := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hl r hr 0)
  have hceq : (v : K) = ↑(s*w) := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hl r hr 2)
  have hli : LinearIndependent K ![((u*x : Kˣ) : K) • a, ((u*y : Kˣ) : K) • b, (v : K) • c] := by
    convert hl.units_smul ![u*x,u*y,v] using 1
    funext i
    fin_cases i <;> rfl
  refine normalizedImpossible p K k _ _ _ hli (isoScale ha _) (isoScale hb _) (isoScale hc _) ?_ ?_ ?_
  · simpa only [rd, smul_add, smul_smul, Units.val_mul] using isoScale hd (u : K)
  · rw [haeq, hceq]
    simpa only [re, smul_add, smul_smul, Units.val_mul] using isoScale he (s : K)
  · have hff := hf.2
    rw [rf, rd, smul_add, smul_smul, smul_smul] at hff
    exact hff

def vertexSum {V : Type} (M : Finset (Finset V)) : ℝ :=
  ∑ T ∈ M, (T.card : ℝ)

def claim_2 : Prop :=
  ∀ (V : Type) (M : Finset (Finset V)) (q m : ℕ), 2 ≤ q → 2 ^ 24 * q ^ 2 ≤ m →
    (∀ T ∈ M, (T.card : ℝ) ≤ Real.sqrt (2 * m)) →
    (((q : ℝ) - 1) * m - ((q : ℝ) ^ 3 + 1)) / 2 ≤ vertexSum M →
    vertexSum M ≤ (M.card : ℝ) * Real.sqrt (2 * m) ∧
    ((q : ℝ) - 1) * m / Real.sqrt 8 ≤ (((q : ℝ) - 1) * m - ((q : ℝ) ^ 3 + 1)) / 2 ∧
    (q : ℝ) * Real.sqrt m / 8 ≤ (M.card : ℝ)

theorem countLower (q m : ℝ) (hq : 2 ≤ q) (hm : 2 ^ 24 * q ^ 2 ≤ m) :
    (q - 1) * m / Real.sqrt 8 ≤ ((q - 1) * m - (q ^ 3 + 1)) / 2 := by
  have hm0 : 0 ≤ m := by nlinarith [sq_nonneg q]
  have h8 : 8 / 3 ≤ Real.sqrt 8 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hpos : 0 ≤ (q - 1) * m := mul_nonneg (by linarith) hm0
  calc
    _ ≤ (q - 1) * m / (8 / 3) := div_le_div_of_nonneg_left hpos (by norm_num) h8
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ q - 1 by linarith)
      nlinarith [mul_nonneg (sq_nonneg q) (show 0 ≤ q - 2 by linarith), sq_nonneg (q - 2)]

theorem prove_claim_2 : claim_2 := by
  intro V M q m hq hm ht hv
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hm2 : (2 : ℝ) ^ 24 * (q : ℝ) ^ 2 ≤ m := by exact_mod_cast hm
  have hq0 : (0 : ℝ) < q := by linarith
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm2
  have hs : vertexSum M ≤ (M.card : ℝ) * Real.sqrt (2 * m) := by
    simpa [vertexSum] using Finset.sum_le_sum ht
  have hlow := countLower q m hq2 hm2
  refine ⟨hs, hlow, ?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < Real.sqrt (2 * (m : ℝ)) by positivity)
  refine le_trans ?_ (hlow.trans (hv.trans hs))
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num : (0:ℝ) < 8) (by positivity : 0 < Real.sqrt 8)]
  have he : Real.sqrt m * Real.sqrt (2 * m) * Real.sqrt 8 = 4 * m := by
    rw [← Real.sqrt_mul hm0.le, ← Real.sqrt_mul (by positivity),
      show (m : ℝ) * (2 * m) * 8 = (4 * (m : ℝ)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  calc
    _ = (q : ℝ) * (Real.sqrt m * Real.sqrt (2 * m) * Real.sqrt 8) := by ring
    _ ≤ _ := by rw [he]; nlinarith [mul_le_mul_of_nonneg_right hq2 hm0.le]

def claim_3 : Prop :=
  ∀ q : ℕ, IsPrimePow q → 2 ^ 40 ≤ q →
    let x : ℝ := q
    let n := x ^ 2 * (x ^ 2 - x + 1)
    let R := 2 ^ 24 * x ^ 2
    let r := 1024 * x * Real.log x
    let α := 1 / (256 * x)
    Real.exp (-α * r) * n = Real.exp (-(4 * Real.log x)) * n ∧
    Real.exp (-(4 * Real.log x)) * n ≤ (x ^ 4)⁻¹ * n ∧ (x ^ 4)⁻¹ * n ≤ R

theorem prove_claim_3 : claim_3 := by
  intro q _ hq
  dsimp only
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq0 : (0 : ℝ) < q := by linarith
  refine ⟨?_, ?_, ?_⟩
  · congr 2
    field_simp
    ring
  · have he : Real.exp (4 * Real.log q) = (q : ℝ) ^ 4 := by
      simpa [Real.exp_log hq0] using Real.exp_nat_mul (Real.log q) 4
    rw [Real.exp_neg, he]
  · rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ 4)]
    have h2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    have h4 : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 4 := by nlinarith [sq_nonneg ((q : ℝ) ^ 2 - 1)]
    have hl : (q : ℝ) ^ 2 - q + 1 ≤ (q : ℝ) ^ 4 * 2 ^ 24 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (q : ℝ))]

def claim_4 : Prop :=
  (∀ (ι : Type) (X : Finset ι) (d : ι → ℝ), 0 < X.card → (∀ i ∈ X, 0 ≤ d i) →
    let avg := (∑ i ∈ X, d i) / X.card
    (X.card : ℝ) * avg * (avg - 1) / 2 ≤ ∑ i ∈ X, d i * (d i - 1) / 2) ∧
  (∀ (ι : Type) (X : Finset ι) (d : ι → ℕ) (L : ℕ), 0 < X.card →
    (∑ i ∈ X, (d i).choose 2) ≤ L.choose 2 →
    let v := ∑ i ∈ X, (d i : ℝ)
    (L : ℝ) ^ 2 ≥ v * (v / X.card - 1))

theorem prove_claim_4 : claim_4 := by
  constructor
  · intro ι X d hX _
    have hk : (0 : ℝ) < X.card := by exact_mod_cast hX
    have h : (∑ i ∈ X, d i) ^ 2 / X.card ≤ ∑ i ∈ X, d i ^ 2 := by
      rw [div_le_iff₀ hk, mul_comm]
      exact sq_sum_le_card_mul_sum_sq
    dsimp only
    rw [← Finset.sum_div, mul_div_cancel₀ _ hk.ne']
    simp_rw [mul_sub, mul_one, ← sq, Finset.sum_sub_distrib]
    rw [← mul_div_assoc, ← sq]
    linarith
  · intro ι s d L hk hle
    dsimp only
    have hcast2 : ∀ n : ℕ, ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Nat.choose_succ_succ, Nat.cast_add, ih]
        simp [Nat.choose_one_right]
        ring
    have hkpos : (0:ℝ) < (s.card : ℝ) := by exact_mod_cast hk
    have hsum : ((∑ x ∈ s, (d x).choose 2 : ℕ) : ℝ)
        = (∑ x ∈ s, ((d x : ℝ)) ^ 2 - ∑ x ∈ s, (d x : ℝ)) / 2 := by
      push_cast [Finset.sum_congr rfl (g := fun x => (d x : ℝ) * ((d x : ℝ) - 1) / 2)]
      rw [Finset.sum_congr rfl (fun x _ => hcast2 (d x))]
      rw [← Finset.sum_div]
      congr 1
      have hterm : ∀ x ∈ s, (d x : ℝ) * ((d x : ℝ) - 1) = ((d x : ℝ)) ^ 2 - (d x : ℝ) :=
        fun x _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hhyp : ((∑ x ∈ s, (d x).choose 2 : ℕ) : ℝ) ≤ (L : ℝ) * ((L : ℝ) - 1) / 2 := by
      have h1 : ((∑ x ∈ s, (d x).choose 2 : ℕ) : ℝ) ≤ ((L.choose 2 : ℕ) : ℝ) := by
        exact_mod_cast hle
      rwa [hcast2 L] at h1
    have hcauchy : (∑ x ∈ s, (d x : ℝ)) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, ((d x : ℝ)) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hv2k : (∑ x ∈ s, (d x : ℝ)) ^ 2 / (s.card : ℝ) ≤ ∑ x ∈ s, ((d x : ℝ)) ^ 2 := by
      rw [div_le_iff₀ hkpos]
      linarith [hcauchy]
    have heq : (∑ x ∈ s, (d x : ℝ)) * ((∑ x ∈ s, (d x : ℝ)) / (s.card : ℝ) - 1)
        = (∑ x ∈ s, (d x : ℝ)) ^ 2 / (s.card : ℝ) - (∑ x ∈ s, (d x : ℝ)) := by
      field_simp
    rw [heq]
    have hL : (L : ℝ) * ((L : ℝ) - 1) / 2 ≤ (L : ℝ) ^ 2 / 2 := by
      have hnn : (0:ℝ) ≤ (L : ℝ) := by positivity
      nlinarith [hnn]
    linarith [hsum ▸ hhyp, hv2k, hL]

end Audit.A6161
