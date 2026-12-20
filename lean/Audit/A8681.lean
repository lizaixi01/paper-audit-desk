import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8681

open Classical

-- Auxiliary definitions for the LCD code paper audit.
-- Codes are submodules of Fin n to F. The weight is Hamming weight.
noncomputable def lcdWt {F : Type*} [Zero F] {n : ℕ} (c : Fin n → F) : ℕ :=
  (Finset.univ.filter fun i => c i ≠ 0).card

def lcdDiag {F : Type*} [Field F] {n : ℕ} (a : Fin n → F) :
    (Fin n → F) →ₗ[F] (Fin n → F) where
  toFun c i := a i * c i
  map_add' c d := by
    funext i
    simp [mul_add]
  map_smul' r c := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← mul_assoc, mul_comm (a i) r, mul_assoc]

def lcdScaled {F : Type*} [Field F] {n : ℕ} (C : Submodule F (Fin n → F))
    (a : Fin n → F) : Submodule F (Fin n → F) :=
  C.map (lcdDiag a)

def lcdIsLCD {F : Type*} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) : Prop :=
  ∀ c ∈ C, (∀ d ∈ C, ∑ i, c i * d i = 0) → c = 0

def lcdIsHermLCD {K : Type*} [Field K] (conj : K → K) {n : ℕ}
    (C : Submodule K (Fin n → K)) : Prop :=
  ∀ c ∈ C, (∀ d ∈ C, ∑ i, c i * conj (d i) = 0) → c = 0

def lcdDualE {F : Type*} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) where
  carrier := {b | ∀ c ∈ C, ∑ i, b i * c i = 0}
  add_mem' hb hd c hc := by
    have h1 := hb c hc
    have h2 := hd c hc
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1, h2, add_zero]
  zero_mem' := by
    intro c _
    simp
  smul_mem' r b hb c hc := by
    have h1 := hb c hc
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h1,
      mul_zero]

def lcdHullE {F : Type*} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) :=
  C ⊓ lcdDualE C

def lcdDualH {K : Type*} [Field K] (conj : K → K) {n : ℕ}
    (C : Submodule K (Fin n → K)) : Submodule K (Fin n → K) where
  carrier := {b | ∀ c ∈ C, ∑ i, b i * conj (c i) = 0}
  add_mem' hb hd c hc := by
    have h1 := hb c hc
    have h2 := hd c hc
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1, h2, add_zero]
  zero_mem' := by
    intro c _
    simp
  smul_mem' r b hb c hc := by
    have h1 := hb c hc
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h1,
      mul_zero]

def lcdHullH {K : Type*} [Field K] (conj : K → K) {n : ℕ}
    (C : Submodule K (Fin n → K)) : Submodule K (Fin n → K) :=
  C ⊓ lcdDualH conj C

-- Parameters of an [n, k, d] code: dimension k, minimum distance d.
-- The k = 0 case allows any d, since the zero code has no minimum distance.
def lcdParams {F : Type*} [Field F] {n : ℕ} (C : Submodule F (Fin n → F))
    (k d : ℕ) : Prop :=
  Module.finrank F C = k ∧ (∀ c ∈ C, c ≠ 0 → d ≤ lcdWt c) ∧
    (k = 0 ∨ ∃ c ∈ C, lcdWt c = d)

-- Generator matrix in systematic form: rows span C and the first k
-- columns form the identity matrix.
def lcdGenSys {F : Type*} [Field F] {k n : ℕ} (hk : k ≤ n)
    (G : Matrix (Fin k) (Fin n) F) (C : Submodule F (Fin n → F)) : Prop :=
  C = Submodule.span F (Set.range fun i => G i) ∧
    ∀ i j, G i (Fin.castLE hk j) = if i = j then 1 else 0

-- Principal minor deleting the rows and columns indexed by I.
-- The empty deletion convention of the paper is the determinant of the
-- empty matrix, which is 1.
def lcdMinor {F : Type*} [Field F] {l : ℕ} (M : Matrix (Fin l) (Fin l) F)
    (I : Finset (Fin l)) : F :=
  (M.submatrix (fun x : {x // x ∉ I} => x.1) (fun x : {x // x ∉ I} => x.1)).det

-- The extended code obtained by appending L c to each codeword c.
def lcdExtendMap {F : Type*} [Field F] {n t : ℕ} (C : Submodule F (Fin n → F))
    (L : C →ₗ[F] (Fin t → F)) : C →ₗ[F] (Fin (n + t) → F) where
  toFun c := Fin.append c.1 (L c)
  map_add' c d := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> simp [Fin.append]
  map_smul' r c := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> simp [Fin.append]

def lcdExtend {F : Type*} [Field F] {n t : ℕ} (C : Submodule F (Fin n → F))
    (L : C →ₗ[F] (Fin t → F)) : Submodule F (Fin (n + t) → F) :=
  LinearMap.range (lcdExtendMap C L)

def lcdGoodLin {F : Type*} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) : Prop :=
  True

def lcdGoodE {F : Type*} [Field F] {n : ℕ} (C : Submodule F (Fin n → F)) : Prop :=
  lcdIsLCD C

def lcdGoodH {K : Type*} [Field K] (conj : K → K) {n : ℕ}
    (C : Submodule K (Fin n → K)) : Prop :=
  lcdIsHermLCD conj C

-- Achievable asymptotic pairs and the alpha function of Section II.
def lcdAchievable {F : Type*} [Field F]
    (good : ∀ {n : ℕ}, Submodule F (Fin n → F) → Prop) (δ R : ℝ) : Prop :=
  ∃ n k d : ℕ → ℕ, ∃ C : ∀ i, Submodule F (Fin (n i) → F),
    (∀ i, lcdParams (C i) (k i) (d i) ∧ good (C i)) ∧
    Filter.Tendsto n Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun i => (d i : ℝ) / (n i : ℝ)) Filter.atTop (nhds δ) ∧
    Filter.Tendsto (fun i => (k i : ℝ) / (n i : ℝ)) Filter.atTop (nhds R)

noncomputable def lcdAlpha {F : Type*} [Field F]
    (good : ∀ {n : ℕ}, Submodule F (Fin n → F) → Prop) (δ : ℝ) : ℝ :=
  sSup {R | R ∈ Set.Icc 0 1 ∧ lcdAchievable good δ R}

-- Lemma 3.1
def claim_1 : Prop :=
  ∀ {F : Type*} [Field F] {l : ℕ} (M : Matrix (Fin l) (Fin l) F) (t : ℕ),
    t < l →
    (∀ I : Finset (Fin l), I.card ≤ t → lcdMinor M I = 0) →
    ∀ (u : Fin l → F) (j : ℕ), 1 ≤ j → j ≤ t + 1 →
      (Finset.univ.filter fun i => u i ≠ 0).card = j →
      (M + Matrix.diagonal u).det =
        (∏ i ∈ Finset.univ.filter (fun i => u i ≠ 0), u i) *
          lcdMinor M (Finset.univ.filter fun i => u i ≠ 0)

-- Lemma 3.2
def claim_2 : Prop :=
  ∀ {F : Type*} [Field F] {k n : ℕ} (G : Matrix (Fin k) (Fin n) F),
    (G * G.transpose).rank ≤ G.rank

-- Theorem 4.1
def claim_3 : Prop :=
  ∀ {F : Type*} [Field F] {k n d : ℕ} (hk : k ≤ n)
    (C : Submodule F (Fin n → F)) (G : Matrix (Fin k) (Fin n) F),
    lcdGenSys hk G C → lcdParams C k d →
    ∀ (t : ℕ), t < k →
      (∀ I : Finset (Fin k), I.card ≤ t → lcdMinor (G * G.transpose) I = 0) →
      ∀ J : Finset (Fin k), J.card = t + 1 → lcdMinor (G * G.transpose) J ≠ 0 →
      ∀ a : Fin n → F,
        (∀ j ∈ J, a (Fin.castLE hk j) ≠ 1 ∧ a (Fin.castLE hk j) ≠ -1) →
        (∀ j : Fin n, (∀ i ∈ J, j ≠ Fin.castLE hk i) → a j = 1 ∨ a j = -1) →
        lcdIsLCD (lcdScaled C a) ∧
          Module.finrank F (lcdScaled C a) = k ∧
          ((∀ j, a j ≠ 0) → lcdParams (lcdScaled C a) k d)

-- Proposition 4.2
def claim_4 : Prop :=
  ∀ {F : Type*} [Field F] {k n d : ℕ} (hk : k ≤ n)
    (C : Submodule F (Fin n → F)) (G : Matrix (Fin k) (Fin n) F),
    lcdGenSys hk G C → lcdParams C k d →
    ∀ (t : ℕ), t < k →
      (∀ I : Finset (Fin k), I.card ≤ t → lcdMinor (G * G.transpose) I = 0) →
      ∀ J : Finset (Fin k), J.card = t + 1 → lcdMinor (G * G.transpose) J ≠ 0 →
      Module.finrank F (lcdHullE C) ≤ t + 1

-- Corollary 4.3
def claim_5 : Prop :=
  ∀ {F : Type*} [Field F] [Fintype F], 3 < Fintype.card F →
    ∀ {k n d : ℕ} (C : Submodule F (Fin n → F)), lcdParams C k d →
      ∃ a : Fin n → F, (∀ j, a j ≠ 0) ∧ lcdIsLCD (lcdScaled C a)

-- Corollary 4.4
def claim_6 : Prop :=
  ∀ {F : Type*} [Field F] [Fintype F], 3 < Fintype.card F →
    ∀ {k n d : ℕ} (C : Submodule F (Fin n → F)), lcdParams C k d →
      ∃ C' : Submodule F (Fin n → F), lcdIsLCD C' ∧ lcdParams C' k d

-- Corollary 4.5, equality of the alpha functions
def claim_7 : Prop :=
  ∀ {F : Type*} [Field F] [Fintype F], 3 < Fintype.card F →
    ∀ δ : ℝ, lcdAlpha (F := F) lcdGoodE δ = lcdAlpha (F := F) lcdGoodLin δ

-- Theorem 4.6, as printed, with M = G G transpose
def claim_8 : Prop :=
  ∀ {K : Type*} [Field K] [Fintype K] {q : ℕ}, Fintype.card K = q ^ 2 →
    ∀ {k n d : ℕ} (hk : k ≤ n)
    (C : Submodule K (Fin n → K)) (G : Matrix (Fin k) (Fin n) K),
    lcdGenSys hk G C → lcdParams C k d →
    ∀ (t : ℕ), t < k →
      (∀ I : Finset (Fin k), I.card ≤ t → lcdMinor (G * G.transpose) I = 0) →
      ∀ J : Finset (Fin k), J.card = t + 1 → lcdMinor (G * G.transpose) J ≠ 0 →
      ∀ a : Fin n → K,
        (∀ j ∈ J, ¬ ∃ b : K, b ≠ 0 ∧ a (Fin.castLE hk j) = b ^ (q - 1)) →
        (∀ j : Fin n, (∀ i ∈ J, j ≠ Fin.castLE hk i) →
          ∃ b : K, b ≠ 0 ∧ a j = b ^ (q - 1)) →
        lcdIsHermLCD (fun x => x ^ q) (lcdScaled C a) ∧
          Module.finrank K (lcdScaled C a) = k ∧
          ((∀ j, a j ≠ 0) → lcdParams (lcdScaled C a) k d)

-- Proposition 4.7, Hermitian form
def claim_9 : Prop :=
  ∀ {K : Type*} [Field K] (conj : K → K) {k n d : ℕ} (hk : k ≤ n)
    (C : Submodule K (Fin n → K)) (G : Matrix (Fin k) (Fin n) K),
    lcdGenSys hk G C → lcdParams C k d →
    ∀ (t : ℕ), t < k →
      (∀ I : Finset (Fin k), I.card ≤ t →
        lcdMinor (G * (Matrix.of fun i j => conj (G i j)).transpose) I = 0) →
      ∀ J : Finset (Fin k), J.card = t + 1 →
        lcdMinor (G * (Matrix.of fun i j => conj (G i j)).transpose) J ≠ 0 →
        Module.finrank K (lcdHullH conj C) ≤ t + 1

-- Corollary 4.8
def claim_10 : Prop :=
  ∀ {K : Type*} [Field K] [Fintype K] {q : ℕ}, Fintype.card K = q ^ 2 → 2 < q →
    ∀ {k n d : ℕ} (C : Submodule K (Fin n → K)), lcdParams C k d →
      ∃ a : Fin n → K, (∀ j, a j ≠ 0) ∧
        lcdIsHermLCD (fun x => x ^ q) (lcdScaled C a)

-- Corollary 4.9
def claim_11 : Prop :=
  ∀ {K : Type*} [Field K] [Fintype K] {q : ℕ}, Fintype.card K = q ^ 2 → 2 < q →
    ∀ {k n d : ℕ} (C : Submodule K (Fin n → K)), lcdParams C k d →
      ∃ C' : Submodule K (Fin n → K),
        lcdIsHermLCD (fun x => x ^ q) C' ∧ lcdParams C' k d

-- Corollary 4.10, equality of the alpha functions
def claim_12 : Prop :=
  ∀ {K : Type*} [Field K] [Fintype K] {q : ℕ}, Fintype.card K = q ^ 2 → 2 < q →
    ∀ δ : ℝ, lcdAlpha (F := K) (lcdGoodH fun x => x ^ q) δ = lcdAlpha (F := K) lcdGoodLin δ

-- Lemma 4.11
def claim_13 : Prop :=
  ∀ {F : Type*} [Field F] {k n : ℕ} (C : Submodule F (Fin n → F))
    (b : Fin k → (Fin n → F)) (h : ℕ),
    0 < Module.finrank F (lcdHullE C) →
    h = Module.finrank F (lcdHullE C) →
    LinearIndependent F b →
    Submodule.span F (Set.range b) = C →
    Submodule.span F (b '' {i | (i : ℕ) < h}) = lcdHullE C →
    lcdIsLCD (Submodule.span F (b '' {i | h ≤ (i : ℕ)}))

-- Theorem 4.12
def claim_14 : Prop :=
  ∀ {F : Type*} [Field F] {n t : ℕ} (C : Submodule F (Fin n → F))
    (L : C →ₗ[F] (Fin t → F)),
    0 < Module.finrank F (lcdHullE C) →
    (∀ c ∈ C, ∃ u ∈ C, ∃ hu : u ∈ C, L ⟨u, hu⟩ = 0 ∧
      ∃ v ∈ lcdHullE C, c = u + v) →
    Module.finrank F (LinearMap.range L) < Module.finrank F (lcdHullE C) →
    ¬ lcdIsLCD (lcdExtend C L)

-- Theorem 4.13
def claim_15 : Prop :=
  ∀ {F : Type*} [Field F] {n h : ℕ} (C : Submodule F (Fin n → F))
    (L : C →ₗ[F] (Fin h → F)),
    0 < Module.finrank F (lcdHullE C) →
    h = Module.finrank F (lcdHullE C) →
    (∀ c ∈ C, ∃ u ∈ C, ∃ hu : u ∈ C, L ⟨u, hu⟩ = 0 ∧
      ∃ v ∈ lcdHullE C, c = u + v) →
    Function.Surjective L →
    lcdIsLCD (lcdExtend C L)

-- Corollary 4.14
def claim_16 : Prop :=
  ∀ {F : Type*} [Field F] {k n d : ℕ} (C : Submodule F (Fin n → F)),
    lcdParams C k d →
    0 < Module.finrank F (lcdHullE C) →
    ∃ C' : Submodule F (Fin (n + Module.finrank F (lcdHullE C)) → F),
      lcdIsLCD C' ∧ Module.finrank F C' = k ∧
        ∀ c ∈ C', c ≠ 0 → d ≤ lcdWt c

end Audit.A8681
