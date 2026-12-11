import Mathlib

set_option autoImplicit false

namespace Audit.A2185

noncomputable def monomOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Type) [Field K] (u : ι → ℕ) : MvPolynomial ι K :=
  ∏ i : ι, (MvPolynomial.X i : MvPolynomial ι K) ^ (u i)

noncomputable def monomPrimeOn {ι : Type*} [DecidableEq ι]
    (K : Type) [Field K] (A : Finset ι) : Ideal (MvPolynomial ι K) :=
  Ideal.span ((fun i => (MvPolynomial.X i : MvPolynomial ι K)) '' (A : Set ι))

noncomputable def monomPrime {n : ℕ} (K : Type) [Field K]
    (A : Finset (Fin n)) : Ideal (MvPolynomial (Fin n) K) :=
  monomPrimeOn K A

noncomputable def assSet {ι : Type*} [DecidableEq ι] {K : Type} [Field K]
    (I : Ideal (MvPolynomial ι K)) : Set (Ideal (MvPolynomial ι K)) :=
  associatedPrimes (MvPolynomial ι K) (MvPolynomial ι K ⧸ I)

def isPolymatroidalOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Type} [Field K] (I : Ideal (MvPolynomial ι K)) : Prop :=
  ∃ (d : ℕ) (B : Set (ι → ℕ)),
    B.Nonempty ∧
    (∀ u ∈ B, ∑ i : ι, u i = d) ∧
    (∀ u ∈ B, ∀ v ∈ B, ∀ i : ι, v i < u i →
      ∃ j : ι, u j < v j ∧
        (fun k => u k + (if k = j then 1 else 0) - (if k = i then 1 else 0)) ∈ B) ∧
    I = Ideal.span ((fun u => monomOf K u) '' B)

noncomputable def substHom {n : ℕ} (K : Type) [Field K] (L : Finset (Fin n)) :
    MvPolynomial (Fin n) K →+* MvPolynomial {i : Fin n // i ∉ L} K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => if h : i ∈ L then 1 else MvPolynomial.X ⟨i, h⟩)

noncomputable def substSet {n : ℕ} (K : Type) [Field K] (L : Finset (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) :
    Ideal (MvPolynomial {i : Fin n // i ∉ L} K) :=
  Ideal.map (substHom K L) I

def VStar {n : ℕ} {K : Type} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : Set (Ideal (MvPolynomial (Fin n) K)) :=
  {P | (∃ A : Finset (Fin n), P = monomPrime K A) ∧ I ≤ P}

def assInf {n : ℕ} {K : Type} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : Set (Ideal (MvPolynomial (Fin n) K)) :=
  {P | ∃ k₁ : ℕ, 1 ≤ k₁ ∧
    (∀ m : ℕ, k₁ ≤ m → assSet (I ^ m) = assSet (I ^ k₁)) ∧
    P ∈ assSet (I ^ k₁)}

def isAstab {n : ℕ} {K : Type} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (k₁ : ℕ) : Prop :=
  IsLeast {k : ℕ | 1 ≤ k ∧ ∀ m : ℕ, k ≤ m → assSet (I ^ m) = assSet (I ^ k)} k₁

def isTransversal {n : ℕ} {K : Type} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∃ (r : ℕ) (F : Fin r → Finset (Fin n)),
    1 ≤ r ∧ (∀ i : Fin r, (F i).Nonempty) ∧
    I = ∏ i : Fin r, monomPrime K (F i)

def interGraph {n r : ℕ} (F : Fin r → Finset (Fin n)) : SimpleGraph (Fin r) :=
  SimpleGraph.fromRel (fun i j => ¬ Disjoint (F i) (F j))

def isTreeIn {n r : ℕ} (F : Fin r → Finset (Fin n))
    (V : Finset (Fin r)) (T : SimpleGraph V) : Prop :=
  V.Nonempty ∧
  (∀ u v : V, T.Adj u v → (interGraph F).Adj u.val v.val) ∧
  T.IsTree

noncomputable def treePrime {n r : ℕ} (K : Type) [Field K]
    (F : Fin r → Finset (Fin n)) (V : Finset (Fin r)) :
    Ideal (MvPolynomial (Fin n) K) :=
  monomPrime K (V.biUnion F)

noncomputable def veroneseIdealOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Type) [Field K] (d : ℕ) (a : ι → ℕ) : Ideal (MvPolynomial ι K) :=
  Ideal.span {f | ∃ u : ι → ℕ, (∀ i : ι, u i ≤ a i) ∧ (∑ i : ι, u i = d) ∧ f = monomOf K u}

noncomputable def veroneseIdeal {n : ℕ} (K : Type) [Field K]
    (d : ℕ) (a : Fin n → ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  veroneseIdealOn K d a

def cond8 {n : ℕ} (d : ℕ) (a : Fin n → ℕ) : Prop :=
  d < ∑ i : Fin n, a i ∧ 1 < d ∧ ∀ i : Fin n, 1 ≤ a i

def claim_1 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (I : Ideal (MvPolynomial (Fin n) K)) (i : Fin n),
    isPolymatroidalOn I →
    isPolymatroidalOn (substSet K ({i} : Finset (Fin n)) I)

def claim_2 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (I : Ideal (MvPolynomial (Fin n) K))
    (A : Finset (Fin n)),
    isPolymatroidalOn I →
    monomPrime K A ∈ VStar I →
    isPolymatroidalOn (substSet K (Finset.univ \ A) I)

def claim_3 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (I : Ideal (MvPolynomial (Fin n) K)),
    isPolymatroidalOn I →
    ∀ (P : Ideal (MvPolynomial (Fin n) K)) (k : ℕ),
      1 ≤ k → P ∈ assSet (I ^ k) → P ∈ assSet (I ^ (k + 1))

def claim_4 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (K : Type) [Field K] (I : Ideal (MvPolynomial (Fin n) K)),
    isTransversal I →
    ∃! (e : Finset (Fin n) → ℕ),
      (∀ G : Finset (Fin n), 0 < e G → G.Nonempty) ∧
      (∃ G : Finset (Fin n), 0 < e G) ∧
      I = ∏ G : Finset (Fin n), (monomPrime K G) ^ (e G)

def claim_5 : Prop :=
  ∀ (n r : ℕ), 1 ≤ n → 1 ≤ r →
  ∀ (K : Type) [Field K] (F : Fin r → Finset (Fin n)),
    (∀ i : Fin r, (F i).Nonempty) →
    (monomPrime K Finset.univ ∈ assSet (∏ i : Fin r, monomPrime K (F i)) ↔
      Finset.univ.biUnion F = Finset.univ ∧ (interGraph F).Connected)

def claim_6 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (K : Type) [Field K] (I : Ideal (MvPolynomial (Fin n) K)),
    isTransversal I →
    (monomPrime K Finset.univ ∈ assSet I ↔ monomPrime K Finset.univ ∈ assInf I)

def claim_7 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (K : Type) [Field K] (I : Ideal (MvPolynomial (Fin n) K)),
    isTransversal I →
    isAstab I 1 ∧ assSet I = assInf I

def claim_8 : Prop :=
  ∀ (n r : ℕ), 1 ≤ n → 1 ≤ r →
  ∀ (K : Type) [Field K] (F : Fin r → Finset (Fin n)),
    (∀ i : Fin r, (F i).Nonempty) →
    assSet (∏ i : Fin r, monomPrime K (F i)) =
      {P | ∃ (V : Finset (Fin r)) (T : SimpleGraph V),
        isTreeIn F V T ∧ P = treePrime K F V}

def claim_9 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
  ∀ (K : Type) [Field K],
    (∀ (MF : Set (Finset (Fin n))),
      ∅ ∉ MF →
      (∀ A ∈ MF, ∀ B ∈ MF, ¬ Disjoint A B → A ∪ B ∈ MF) →
      ∃ I : Ideal (MvPolynomial (Fin n) K),
        isTransversal I ∧ assSet I = (fun A => monomPrime K A) '' MF) ∧
    (∀ (I : Ideal (MvPolynomial (Fin n) K)),
      isTransversal I →
      ∀ A B : Finset (Fin n),
        monomPrime K A ∈ assSet I →
        monomPrime K B ∈ assSet I →
        ¬ Disjoint A B →
        monomPrime K (A ∪ B) ∈ assSet I)

def claim_10 : Prop :=
  ∀ (n r l : ℕ), 1 ≤ n → 1 ≤ r →
  ∀ (K : Type) [Field K] (F : Fin r → Finset (Fin n))
    (P : Fin l → Ideal (MvPolynomial (Fin n) K))
    (V : Fin l → Finset (Fin r)) (T : ∀ j : Fin l, SimpleGraph (V j)),
    (∀ i : Fin r, (F i).Nonempty) →
    Function.Injective P →
    Set.range P = assSet (∏ i : Fin r, monomPrime K (F i)) →
    (∀ j : Fin l,
      isTreeIn F (V j) (T j) ∧
      treePrime K F (V j) = P j ∧
      (∀ (V' : Finset (Fin r)) (T' : SimpleGraph V'),
        isTreeIn F V' T' → treePrime K F V' = P j → V j ⊆ V' → V' = V j)) →
    ∀ k : ℕ, 1 ≤ k →
      (∏ i : Fin r, monomPrime K (F i)) ^ k = ⨅ j : Fin l, (P j) ^ (k * (V j).card) ∧
      (∀ j : Fin l,
        ((P j) ^ (k * (V j).card)).IsPrimary ∧
        ((P j) ^ (k * (V j).card)).radical = P j) ∧
      (∀ j : Fin l,
        (∏ i : Fin r, monomPrime K (F i)) ^ k <
          ⨅ (i : Fin l) (_ : i ≠ j), (P i) ^ (k * (V i).card))

def claim_11 : Prop :=
  ∀ (n d : ℕ) (K : Type) [Field K] (a : Fin n → ℕ),
    1 ≤ n → 1 ≤ d → d ≤ ∑ i : Fin n, a i →
    (∀ k : ℕ, 1 ≤ k →
      (veroneseIdeal K d a) ^ k = veroneseIdeal K (k * d) (fun i => k * a i)) ∧
    (∀ (i : Fin n) (b_i : ℕ),
      IsGreatest {m : ℕ | ∃ u : Fin n → ℕ,
        (∀ j : Fin n, u j ≤ a j) ∧ ∑ j : Fin n, u j = d ∧ u i = m} b_i →
      substSet K ({i} : Finset (Fin n)) (veroneseIdeal K d a) =
        veroneseIdealOn K (d - b_i) (fun j : {j : Fin n // j ∉ ({i} : Finset (Fin n))} => a j.val))

def claim_12 : Prop :=
  ∀ (n d : ℕ) (K : Type) [Field K] (a : Fin n → ℕ) (A : Finset (Fin n)),
    1 ≤ n → cond8 d a →
    (monomPrime K A ∈ assSet (veroneseIdeal K d a) ↔
      d - 1 + A.card ≤ ∑ i : Fin n, a i ∧
      ∑ i ∈ Finset.univ \ A, a i ≤ d - 1)

def claim_13 : Prop :=
  ∀ (n d : ℕ) (K : Type) [Field K] (a : Fin n → ℕ),
    1 ≤ n → cond8 d a →
    assInf (veroneseIdeal K d a) = VStar (veroneseIdeal K d a)

/-- Proposition 4.4：照印刷版补上原文第 20 页开头声明的全节假设（式 (8)）cond8：
d < ∑ a_i、1 < d、每个 a_i ≥ 1。 -/
def claim_14 : Prop :=
  ∀ (n d : ℕ) (K : Type) [Field K] (a : Fin n → ℕ),
    1 ≤ n → cond8 d a →
    (∀ i j : Fin n, i ≤ j → a j ≤ a i) →
    ∀ (F : Finset (Fin n)) (i j : Fin n),
      monomPrime K F ∈ VStar (veroneseIdeal K d a) →
      i < j → j ∈ F → i ∉ F →
      monomPrime K ((F.erase j) ∪ {i}) ∈ VStar (veroneseIdeal K d a)

def claim_15 : Prop :=
  ∀ (n d : ℕ) (K : Type) [Field K] (a : Fin n → ℕ),
    1 ≤ n → cond8 d a →
    ((monomPrime K Finset.univ ∈ assSet (veroneseIdeal K d a) ↔
      assSet (veroneseIdeal K d a) = assInf (veroneseIdeal K d a)) ∧
     (assSet (veroneseIdeal K d a) = assInf (veroneseIdeal K d a) ↔
      d - 1 + n ≤ ∑ i : Fin n, a i))

def claim_16 : Prop :=
  ∀ (n d : ℕ) (K : Type) [Field K] (a : Fin n → ℕ) (A : Finset (Fin n)),
    1 ≤ n → cond8 d a →
    monomPrime K A ∈ assInf (veroneseIdeal K d a) →
    IsLeast
      {k : ℕ | 1 ≤ k ∧ monomPrime K A ∈ assSet ((veroneseIdeal K d a) ^ k)}
      (Nat.ceil (((A.card : ℚ) - 1) / ((∑ i : Fin n, (a i : ℚ)) - (d : ℚ)))) ∧
    isAstab (veroneseIdeal K d a)
      (Nat.ceil (((n : ℚ) - 1) / ((∑ i : Fin n, (a i : ℚ)) - (d : ℚ)))) ∧
    (∃ k₁ : ℕ, isAstab (veroneseIdeal K d a) k₁ ∧ k₁ ≤ n - 1)

/-- Corollary 4.6 的印刷版反例：n = 1、d = 2、a = (3)、A = univ。
    此时 |A| = 1，印刷给出的重数 ceil((|A|-1)/(∑ a_i - d)) = 0，
    而集合 {k | 1 ≤ k ∧ monomPrime A ∈ assSet (I ^ k)} 的最小元是 1，IsLeast 不成立。 -/
theorem refute_claim_16 : ¬ claim_16 := by
  classical
  let P : Ideal (MvPolynomial (Fin 1) ℚ) := MvPolynomial.idealOfVars (Fin 1) ℚ
  have hprime : P.IsPrime := MvPolynomial.isPrime_idealOfVars _ _
  have hker : P = RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 1) ℚ →+* ℚ) := by
    ext f
    change f ∈ MvPolynomial.idealOfVars (Fin 1) ℚ ↔ _
    rw [← pow_one (MvPolynomial.idealOfVars (Fin 1) ℚ), MvPolynomial.mem_pow_idealOfVars_iff']
    simp [Finsupp.degree_eq_zero_iff, MvPolynomial.constantCoeff]
  have hmax : P.IsMaximal := by
    rw [hker]
    exact RingHom.ker_isMaximal_of_surjective _ (fun q => ⟨MvPolynomial.C q, by simp⟩)
  have hP : monomPrime ℚ (Finset.univ : Finset (Fin 1)) = P := by
    change Ideal.span (MvPolynomial.X '' (↑(Finset.univ : Finset (Fin 1)) : Set (Fin 1))) =
      Ideal.span (Set.range MvPolynomial.X)
    rw [Finset.coe_univ, Set.image_univ]
  have hI : veroneseIdeal ℚ 2 (fun _ : Fin 1 => 3) = P ^ 2 := by
    have hp : P = Ideal.span ({MvPolynomial.X (0 : Fin 1)} : Set (MvPolynomial (Fin 1) ℚ)) := by
      change Ideal.span (Set.range MvPolynomial.X) = _
      congr 1
      ext f
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        congr 1
        exact Subsingleton.elim _ _
      · intro hf
        exact ⟨0, hf.symm⟩
    rw [hp, Ideal.span_singleton_pow]
    apply congrArg Ideal.span
    ext f
    change (∃ u : Fin 1 → ℕ, (∀ i, u i ≤ 3) ∧ (∑ i, u i = 2) ∧
      f = monomOf ℚ u) ↔ f = MvPolynomial.X (0 : Fin 1) ^ 2
    simp only [Fin.sum_univ_one, monomOf, Fin.prod_univ_one]
    constructor
    · rintro ⟨u, hu, hd, rfl⟩
      rw [hd]
    · intro hf
      exact ⟨fun _ => 2, by decide, rfl, hf⟩
  have hass (k : ℕ) (hk : 1 ≤ k) :
      assSet ((veroneseIdeal ℚ 2 (fun _ : Fin 1 => 3)) ^ k) = {P} := by
    have hn : 2 * k ≠ 0 := by omega
    have hr : (P ^ (2 * k)).radical = P := by
      rw [Ideal.radical_pow P hn, hprime.radical]
    have hm : (P ^ (2 * k)).radical.IsMaximal := hr.symm ▸ hmax
    have hp := Ideal.isPrimary_of_isMaximal_radical hm
    rw [hI, ← pow_mul]
    exact (associatedPrimes.eq_singleton_of_isPrimary hp).trans (congrArg Singleton.singleton hr)
  have hinf : monomPrime ℚ (Finset.univ : Finset (Fin 1)) ∈
      assInf (veroneseIdeal ℚ 2 (fun _ : Fin 1 => 3)) := by
    refine ⟨1, by omega, ?_, ?_⟩
    · intro m hm
      rw [hass m hm, hass 1 (by omega)]
    · rw [hass 1 (by omega), hP]
      exact Set.mem_singleton P
  intro h
  have hc : cond8 2 (fun _ : Fin 1 => 3) := by
    norm_num [cond8, Fin.sum_univ_one]
  have ht := (h 1 2 ℚ (fun _ => 3) Finset.univ (by omega) hc hinf).1.1.1
  norm_num [Fin.sum_univ_one] at ht

end Audit.A2185
