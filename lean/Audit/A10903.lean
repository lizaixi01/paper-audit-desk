import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10903

open Matrix Real Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator

abbrev GridV (n : ℕ) := Fin n → ℝ
abbrev RMat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
abbrev Obs (m n : ℕ) := Finset (Fin m × Fin n)
variable {m n r : ℕ}

def dimOK (m n : ℕ) := 0 < n ∧ n ≤ m
def sizeOK (m n r : ℕ) := dimOK m n ∧ 0 < r ∧ r ≤ n
noncomputable def asp (m n : ℕ) : ℝ := (m:ℝ)/n
noncomputable def density (m n k : ℕ) : ℝ := (k:ℝ)/√((m:ℝ)*n)
noncomputable def vSq (x : GridV n) : ℝ := ∑ i, (x i)^2
noncomputable def lOne (x : GridV n) : ℝ := ∑ i, |x i|
noncomputable def fSq (M : RMat m n) : ℝ := ∑ i, vSq (M i)
noncomputable def fLen (M : RMat m n) := √(fSq M)
noncomputable def fDot (A B : RMat m n) : ℝ := ∑ i, ∑ j, A i j * B i j
noncomputable def op (A : RMat m n) : ℝ := ‖A‖
def capped (X : RMat m n) (b : ℝ) : Prop := ∀ i j, |X i j| ≤ b
def frame (X : RMat n r) := Xᵀ * X = (n : ℝ) • (1 : RMat r r)
def rotM (Q : RMat r r) := Qᵀ * Q = 1 ∧ Q * Qᵀ = 1
def tube (X : RMat m r) (μ : ℝ) := ∀ i, vSq (X i) ≤ μ * r
noncomputable def makeM (U : RMat m r) (s : GridV r) (V : RMat n r) : RMat m n :=
  U * diagonal s * Vᵀ
def sourceFactors (U : RMat m r) (s : GridV r) (V : RMat n r) :=
  sizeOK m n r ∧ frame U ∧ frame V ∧ Antitone s ∧ ∀ i, 0 < s i
def incoherent (U : RMat m r) (s : GridV r) (V : RMat n r) (μ ν : ℝ) : Prop :=
  tube U μ ∧ tube V μ ∧
    ∀ (i : Fin m) (j : Fin n) (a : 0 < r),
      |∑ k, U i k * (s k / s ⟨0,a⟩) * V j k| ≤ ν * √(r:ℝ)
def spectrumIn (s : GridV r) (lo hi : ℝ) :=
  0 < lo ∧ lo ≤ hi ∧ ∀ i, lo ≤ s i ∧ s i ≤ hi
noncomputable def yVal (M : RMat m n) (e : Fin m × Fin n) : ℝ := M e.1 e.2
noncomputable def sample (E : Obs m n) (M : RMat m n) : RMat m n :=
  Matrix.of fun i j => if (i,j) ∈ E then M i j else 0
noncomputable def pFixed (m n k : ℕ) (P : Obs m n → Prop) : ℝ :=
  let sets := (Finset.univ : Obs m n).powersetCard k
  ((sets.filter P).card : ℝ) / sets.card
noncomputable def bernW (p : ℝ) (E : Obs m n) : ℝ :=
  p^E.card * (1-p)^(m*n-E.card)
noncomputable def pInd (m n : ℕ) (p : ℝ) (P : Obs m n → Prop) : ℝ :=
  ∑ E : Obs m n, if P E then bernW p E else 0
noncomputable def avgInd (m n : ℕ) (p : ℝ) (f : Obs m n → ℝ) : ℝ :=
  ∑ E : Obs m n, bernW p E * f E

noncomputable def dRow (E : Obs m n) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun j : Fin n => (i,j) ∈ E).card
noncomputable def dCol (E : Obs m n) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin m => (i,j) ∈ E).card
noncomputable def leftSet (E : Obs m n) : Finset (Fin m) :=
  Finset.univ.filter fun i => m * dRow E i ≤ 2 * E.card
noncomputable def rightSet (E : Obs m n) : Finset (Fin n) :=
  Finset.univ.filter fun j => n * dCol E j ≤ 2 * E.card
noncomputable def masked (L : Finset (Fin m)) (R : Finset (Fin n)) (M : RMat m n) : RMat m n :=
  Matrix.of fun i j => if i ∈ L ∧ j ∈ R then M i j else 0
noncomputable def kept (E : Obs m n) : Obs m n :=
  E.filter fun ij => ij.1 ∈ leftSet E ∧ ij.2 ∈ rightSet E
noncomputable def trimmed (E : Obs m n) (M : RMat m n) := sample (kept E) M
noncomputable def textQ (E : Obs m n) : Obs m n :=
  E.filter fun ij => ij.1.val ∉ (rightSet E).image Fin.val ∧ ij.2.val ∉ (leftSet E).image Fin.val

def svData (M : RMat m n) (X : RMat m n) (σ : GridV n) (Y : RMat n n) : Prop :=
  Xᵀ * X = 1 ∧ Yᵀ * Y = 1 ∧ Antitone σ ∧ (∀ i, 0 ≤ σ i) ∧ M = makeM X σ Y
noncomputable def lowPart (r : ℕ) (X : RMat m n) (σ : GridV n) (Y : RMat n n) :=
  makeM X (fun i => if i.val < r then σ i else 0) Y
noncomputable def spectral (r k : ℕ) (X : RMat m n) (σ : GridV n) (Y : RMat n n) :=
  (((m:ℝ)*n)/k) • lowPart r X σ Y
noncomputable def extendedS (s : GridV r) (k : ℕ) :=
  if h : k < r then s ⟨k,h⟩ else 0

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m n r k : ℕ) (U : RMat m r) (s : GridV r)
    (V : RMat n r) (b : ℝ),
    sourceFactors U s V → 0 < b → capped (makeM U s V) b → 0 < k → k ≤ m*n →
    let M := makeM U s V
    1 - 1 / (n:ℝ)^3 < pFixed m n k (fun E =>
      ∀ X σ Y, svData (trimmed E M) X σ Y →
        fSq (M - spectral r k X σ Y) / (m*n*b^2) ≤ C * (√(asp m n))^3 * r * n / k)

def claim_3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m n r k : ℕ) (U : RMat m r) (s : GridV r)
    (V : RMat n r) (b : ℝ),
    sourceFactors U s V → 0 ≤ b → capped (makeM U s V) b → 0 < k → k ≤ m*n →
    let ε := density m n k
    1 - 1 / (n:ℝ)^3 < pFixed m n k (fun E =>
      ∀ X σ Y, svData (trimmed E (makeM U s V)) X σ Y →
      ∀ q, |σ q / ε - extendedS s q.val| ≤ C*b*√(asp m n / ε))

def claim_4 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m n r k : ℕ) (U : RMat m r) (s : GridV r)
    (V : RMat n r) (b : ℝ),
    sourceFactors U s V → 0 ≤ b → capped (makeM U s V) b → k ≤ m*n →
    let ε := density m n k
    let M := makeM U s V
    1 - 1 / (n:ℝ)^3 < pFixed m n k (fun E =>
      op ((ε / √((m:ℝ)*n)) • M - trimmed E M) ≤ C*b*√(asp m n * ε))

def claim_20 : Prop :=
  ∀ (m n r : ℕ) (U : RMat m r) (s : GridV r) (V : RMat n r)
    (E : Obs m n) (X : RMat m n) (σ : GridV n) (Y : RMat n n),
    sourceFactors U s V → 0 < E.card → svData (sample E (makeM U s V)) X σ Y →
    let M := sample E (makeM U s V)
    let B := lowPart r X σ Y
    B.rank ≤ r ∧ ∀ A : RMat m n, A.rank ≤ r → fSq (M - B) ≤ fSq (M - A)

def claim_21 : Prop :=
  ∀ (m n k : ℕ) (M : RMat m n), dimOK m n → 0 < k → k ≤ m*n →
    ∀ i j, (((m:ℝ)*n)/k) * ((∑ E ∈ (Finset.univ : Obs m n).powersetCard k, sample E M i j) /
      (((Finset.univ : Obs m n).powersetCard k).card : ℝ)) = M i j

def claim_24 : Prop :=
  ∀ (m n r k : ℕ) (U : RMat m r) (s : GridV r) (V : RMat n r) (b : ℝ),
    sourceFactors U s V → 0 < b → capped (makeM U s V) b → 0 < k → k ≤ m*n →
    ∀ (a : 0 < r) (c : r < n),
    1 - 1 / (n:ℝ)^3 < pFixed m n k (fun E =>
      ∀ X σ Y, svData (trimmed E (makeM U s V)) X σ Y →
        σ ⟨r,c⟩ < σ ⟨r-1,by omega⟩ / 2)

def claim_27 : Prop :=
  ∀ (m n r : ℕ) (U : RMat m r) (s : GridV r) (V : RMat n r) (μ ν : ℝ),
    sourceFactors U s V → 0 < μ → 0 < ν → incoherent U s V μ ν →
      capped (makeM U s V) (ν * √(r : ℝ))

def claim_28 : Prop :=
  ∀ (n : ℕ) (E : Obs n n), 0 < n →
    density n n E.card = (∑ i, (dRow E i : ℝ)) / n ∧
    density n n E.card = (∑ j, (dCol E j : ℝ)) / n

def claim_30 : Prop :=
  ∀ (m n r : ℕ) (M : RMat m n), M.rank ≤ 2*r → fLen M ≤ √(2*(r:ℝ)) * op M

def claim_32 : Prop :=
  ∀ (m n : ℕ) (M : RMat m n) (E : Obs m n),
    trimmed E M = masked (leftSet E) (rightSet E) (sample E M)

def degreeTest (E Q : Obs m n) :=
  let ε := density m n E.card
  (∀ i, (dRow Q i : ℝ) ≤ 2*ε/√(asp m n)) ∧ (∀ j, (dCol Q j : ℝ) ≤ 2*ε*√(asp m n))

def claim_39 : Prop :=
  ∀ (m n : ℕ) (E : Obs m n), dimOK m n → degreeTest E (textQ E)

private def onesF (n : ℕ) : RMat n 1 := of fun _ _ => 1
private theorem gramOne (n : ℕ) : frame (onesF n) := by
  unfold frame
  ext i j
  have e : i = j := Subsingleton.elim _ _
  subst j
  simp [onesF,Matrix.mul_apply]
private theorem oneEntry (m n : ℕ) (s : ℝ) (i : Fin m) (j : Fin n) :
    makeM (onesF m) (fun _ => s) (onesF n) i j = s := by
  simp [makeM, Matrix.mul_apply, onesF,diagonal_apply]
private theorem allOnesSource (n : ℕ) (h : 0 < n) (s : ℝ) (q : 0 < s) :
    sourceFactors (onesF n) (fun _ => s) (onesF n) :=
  ⟨⟨⟨h,le_rfl⟩,Nat.zero_lt_succ _,h⟩,gramOne _,gramOne _,fun _ _ _ => le_rfl,fun _ => q⟩

theorem refute_claim_27 : ¬ claim_27 := by
  intro ok
  have t : tube (onesF 4) 1 := by intro i; norm_num [vSq,onesF]
  have z := ok 4 4 1 (onesF 4) (fun _ => 2) (onesF 4) 1 1
    (allOnesSource _ (by decide) 2 (by norm_num)) one_pos one_pos
    ⟨t,t,by intro i j a; norm_num [onesF]⟩ 0 0
  rw [oneEntry] at z
  norm_num at z

theorem prove_claim_32 : claim_32 := by
  intro m n M E
  ext i j
  by_cases a : (i,j) ∈ E <;> by_cases b : i ∈ leftSet E <;> by_cases c : j ∈ rightSet E <;>
    simp [masked,sample,trimmed,kept,a,b,c]

private theorem filtScale (p : Obs 4 4 → Prop)
    (h : ∀ a : Fin 4 × Fin 4, ¬p {a}) : pFixed 4 4 1 p = 0 := by
  have u : (((Finset.univ : Obs 4 4).powersetCard 1).filter p) = ∅ := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_powersetCard,Finset.notMem_empty,iff_false]
    rintro ⟨⟨_,e⟩,v⟩
    obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp e
    exact h a v
  simp [pFixed,u]

private theorem keepSingle4 (j : Fin 4) : Finset.univ.filter (fun x => x = j) = {j} := by
  ext i
  simp

private theorem firstRow4 (i j : Fin 4) : i ∉ leftSet ({(i,j)} : Obs 4 4) := by
  simp [leftSet,dRow,keepSingle4]
private theorem firstCol4 (i j : Fin 4) : j ∉ rightSet ({(i,j)} : Obs 4 4) := by
  simp [rightSet,dCol,keepSingle4]
private theorem emptyTrim4 (M : RMat 4 4) (i j : Fin 4) :
    trimmed {(i,j)} M = 0 := by
  have a : kept ({(i,j)} : Obs 4 4) = ∅ := by
    simp [kept, firstRow4]
  ext r t
  simp [trimmed,a,sample]

theorem refute_claim_24 : ¬ claim_24 := by
  intro ok
  have z := ok 4 4 1 1 (onesF 4) (fun _ => 1) (onesF 4) 1
    (allOnesSource _ (by decide) 1 one_pos) one_pos
    (by intro i j; rw [oneEntry,abs_one]) (by decide) (by decide) (by decide) (by decide)
  rw [filtScale] at z
  · norm_num at z
  · rintro ⟨i,j⟩ h
    have a := h 1 (fun _ => 0) 1 (by
      rw [emptyTrim4]
      exact ⟨by simp,by simp,fun _ _ _ => le_rfl,fun _ => le_rfl,by simp [makeM]⟩)
    norm_num at a

theorem refute_claim_39 : ¬ claim_39 := by
  intro ok
  let E : Obs 4 4 := {(0,0)}
  have eq : textQ E = E := by
    have a := firstRow4 0 0
    have b := firstCol4 0 0
    have z (S : Finset (Fin 4)) (h : (0 : Fin 4) ∉ S) : (0 : Fin 4).val ∉ S.image Fin.val := by
      intro hx
      obtain ⟨q,s,v⟩ := Finset.mem_image.mp hx
      exact h ((Fin.ext v : q = 0) ▸ s)
    simp [textQ,E,a,b]
  have p := (ok 4 4 E ⟨by decide,le_rfl⟩).1 0
  rw [eq] at p
  have t : Real.sqrt 16 = 4 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  norm_num [dRow,E,density,asp,t,keepSingle4] at p

private theorem edgeSplit (E : Obs m n) (f : Fin m → Fin n → ℝ) :
    ∑ e ∈ E, f e.1 e.2 = ∑ i, ∑ j, if (i,j) ∈ E then f i j else 0 := by
  have s : E = (Finset.univ : Obs m n).filter (fun p => p ∈ E) := by ext; simp
  calc
    _ = ∑ p ∈ (Finset.univ : Obs m n).filter (fun p => p ∈ E), f p.1 p.2 := by rw [← s]
    _ = _ := by rw [Finset.sum_filter, Fintype.sum_prod_type]

private theorem weightedColumns (E : Obs m n) (y : GridV n) :
    (∑ e ∈ E, y e.2) = ∑ j, (dCol E j:ℝ) * y j := by
  rw [edgeSplit E (fun _ j => y j),Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

theorem prove_claim_28 : claim_28 := by
  intro n E _
  have a := edgeSplit E (fun _ _ => 1)
  have b : (E.card:ℝ) = ∑ i, (dRow E i:ℝ) := by
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.sum_filter,dRow] using a
  have c : (E.card:ℝ) = ∑ j, (dCol E j:ℝ) := by simpa using weightedColumns E (fun _ => 1)
  rw [density,Real.sqrt_mul_self (Nat.cast_nonneg _),← b,← c]
  exact ⟨rfl,rfl⟩

def claim_47 : Prop :=
  ∀ (m n : ℕ) (E : Obs m n) (x x' : GridV m) (y : GridV n) (a : ℝ),
    dimOK m n → (∀ i, x i = a + x' i) → (∑ i, x' i) = 0 →
    (∑ e ∈ E, x e.1 * y e.2) =
      a * (∑ j, (dCol E j:ℝ) * y j) + (∑ e ∈ E, x' e.1 * y e.2) ∧
    |a| = |(∑ i, x i)/(m:ℝ)| ∧ |(∑ i, x i)/(m:ℝ)| ≤ lOne x / m

def claim_48 : Prop :=
  ∀ (m n : ℕ) (E : Obs m n) (x x' : GridV m) (y : GridV n) (a : ℝ),
    dimOK m n → (∀ i, x i = a + x' i) → (∑ i, x' i) = 0 →
    let d := ((Finset.univ.sup (dCol E) : ℕ):ℝ)
    a * (∑ j, (dCol E j:ℝ) * y j) ≤ a*d*lOne y ∧
    a*d*lOne y ≤ d*lOne x*lOne y / m

def claim_50 : Prop :=
  ∀ (m : ℕ) (x x' : GridV m) (a : ℝ), 0 < m →
    (∀ i, x i = a + x' i) → (∑ i, x' i) = 0 → √(vSq x') ≤ √(vSq x)

theorem prove_claim_47 : claim_47 := by
  intro m n E x z y a d hx sz
  have mp : 0 < (m:ℝ) := by exact_mod_cast lt_of_lt_of_le d.1 d.2
  refine ⟨?_,?_,?_⟩
  · rw [← weightedColumns,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun e _ => by rw [hx,add_mul])
  · have e : ∑ i, x i = m*a := by simp [hx, Finset.sum_add_distrib,sz]
    rw [e,mul_comm, mul_div_cancel_right₀ _ mp.ne']
  · rw [abs_div,abs_of_pos mp]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) mp.le

theorem refute_claim_48 : ¬ claim_48 := by
  intro ok
  have z := (ok 1 1 {(0,0)} (fun _ => -1) (fun _ => 0) (fun _ => -1) (-1)
    ⟨by decide,le_rfl⟩ (by simp) (by simp)).1
  norm_num [dCol,lOne] at z

theorem prove_claim_50 : claim_50 := by
  intro m x z a _ e u
  refine sqrt_le_sqrt ?_
  have h : vSq x = (m:ℝ)*a^2 + vSq z := by
    simp only [vSq,e,add_sq,Finset.sum_add_distrib,← Finset.mul_sum,u,Finset.sum_const,
      nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,mul_zero,add_zero]
  rw [h]
  exact le_add_of_nonneg_left (by positivity)

def claim_52 : Prop :=
  ∀ α a b : ℝ, 1 ≤ α → 0 ≤ a → 0 ≤ b →
    2*a*b ≤ α*(a/α+b)^2 ∧ 2*a*b ≤ √α*(a^2/α+b^2)

theorem prove_claim_52 : claim_52 := by
  intro α a b h _ _
  have p : 0 < α := by linarith
  constructor
  · field_simp
    nlinarith [sq_nonneg (α*b)]
  · have s : 0 < √α := sqrt_pos_of_pos p
    have w : α = (√α)^2 := (sq_sqrt p.le).symm
    conv_rhs => arg 2; arg 1; arg 2; rw [w]
    field_simp
    nlinarith [sq_nonneg (a-√α*b)]

def claim_75 : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ π/2 →
    (1/π)*x ≤ √2 * sin (x/2) ∧ √2 * sin (x/2) ≤ sin x ∧ sin x ≤ 2*sin (x/2)

theorem prove_claim_75 : claim_75 := by
  intro x hx h
  have q := pi_pos
  have a : 0 ≤ x/2 := by linarith
  have t := Real.mul_le_sin a (by linarith)
  have v := Real.sin_nonneg_of_nonneg_of_le_pi a (by linarith)
  have k := Real.cos_le_cos_of_nonneg_of_le_pi a (show π/4 ≤ π by linarith) (by linarith)
  rw [Real.cos_pi_div_four] at k
  have si : sin x = 2*sin (x/2)*cos (x/2) := by
    have w := Real.sin_two_mul (x/2)
    rw [show (2:ℝ)*(x/2) = x by ring] at w
    exact w
  refine ⟨?_,?_,?_⟩
  · calc
      _ = 2/π*(x/2) := by ring
      _ ≤ _ := t.trans (le_mul_of_one_le_left v (Real.one_le_sqrt.mpr (by norm_num)))
  · rw [si]
    linarith only [mul_le_mul_of_nonneg_left k v]
  · rw [si]
    exact mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)

private theorem avgSample (m n k : ℕ) (M : RMat m n) (i : Fin m) (j : Fin n) (h : 0 < k) :
    ∑ E ∈ (Finset.univ : Obs m n).powersetCard k, sample E M i j =
      ((m*n - 1).choose (k-1):ℝ)*M i j := by
  have u := Finset.card_filter_powersetCard_subset ({(i,j)} : Obs m n)
    Finset.univ k (Finset.subset_univ _) (by simp only [Finset.card_singleton]; exact h)
  simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Finset.singleton_subset_iff] at u
  simp only [sample, of_apply, ← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,u]

theorem prove_claim_21 : claim_21 := by
  intro m n k M d h hn i j
  have a : 0 < m*n := lt_of_lt_of_le h hn
  have b := Nat.add_one_mul_choose_eq (m*n-1) (k-1)
  rw [Nat.sub_add_cancel a, Nat.sub_add_cancel h] at b
  have be : (m:ℝ)*n*((m*n-1).choose (k-1):ℝ) =
      ((m*n).choose k : ℝ) * k := by exact_mod_cast b
  have kp : 0 < (k:ℝ) := by exact_mod_cast h
  have cp : 0 < ((m*n).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hn
  rw [avgSample m n k M i j h, Finset.card_powersetCard,Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  field_simp
  nlinarith only [congrArg (fun z => z * M i j) be]

noncomputable def lossF (M : RMat m n) (E : Obs m n) (X : RMat m r) (Y : RMat n r)
    (S : RMat r r) : ℝ :=
  (∑ e ∈ E, (M e.1 e.2 - (X*S*Yᵀ) e.1 e.2)^2) / 2
noncomputable def costF (M : RMat m n) (E : Obs m n) (X : RMat m r) (Y : RMat n r) :=
  sInf (Set.range (lossF M E X Y))
def optF (M : RMat m n) (E : Obs m n) (X : RMat m r) (Y : RMat n r) (S : RMat r r) :=
  ∀ T, lossF M E X Y S ≤ lossF M E X Y T
noncomputable def edgeG (z : ℝ) := if z ≤ 1 then 0 else Real.exp ((z-1)^2) - 1
noncomputable def costG (μ : ℝ) (X : RMat m r) (Y : RMat n r) :=
  (∑ i, edgeG (vSq (X i)/(3*μ*r))) + ∑ j, edgeG (vSq (Y j)/(3*μ*r))
noncomputable def dProj (X Y : RMat n r) := fLen (X*Xᵀ-Y*Yᵀ)/(√2*n)
noncomputable def chords (X Y : RMat n r) : Set ℝ :=
  {c | ∃ P Q : RMat r r, rotM P ∧ rotM Q ∧ fLen (X*P - Y*Q) = c}
noncomputable def dChord (X Y : RMat n r) := sInf (chords X Y) / √(n:ℝ)

def claim_23 : Prop :=
  ∀ (m n r : ℕ) (M : RMat m n) (E : Obs m n) (X : RMat m r) (Y : RMat n r)
    (P Q : RMat r r), sizeOK m n r → frame X → frame Y → rotM P → rotM Q →
    costF M E (X*P) (Y*Q) = costF M E X Y

theorem prove_claim_23 : claim_23 := by
  intro m n r M E X Y P Q _ _ _ hp hq
  unfold costF
  apply congrArg
  ext a
  constructor
  · rintro ⟨S,rfl⟩
    refine ⟨P*S*Qᵀ, ?_⟩
    simp only [lossF,transpose_mul,Matrix.mul_assoc]
  · rintro ⟨S,rfl⟩
    refine ⟨Pᵀ*S*Q, ?_⟩
    have w : X * P * (Pᵀ * S * Q) * (Y * Q)ᵀ = X*S*Yᵀ := by
      simp only [transpose_mul, ← Matrix.mul_assoc]
      rw [Matrix.mul_assoc X P Pᵀ, hp.2, Matrix.mul_one,
        Matrix.mul_assoc (X*S) Q Qᵀ, hq.2, Matrix.mul_one]
    simp only [lossF,w]

private theorem rotProd {P Q : RMat r r} (p : rotM P) (q : rotM Q) : rotM (P*Q) := by
  unfold rotM
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ P Q,
    p.1, Matrix.one_mul,q.1,Matrix.mul_assoc P Q, ← Matrix.mul_assoc Q Qᵀ,
    q.2,Matrix.one_mul,p.2]
  exact ⟨rfl,rfl⟩

private theorem rotateProj (X : RMat n r) {Q : RMat r r} (q : rotM Q) :
    X*Q*(X*Q)ᵀ=X*Xᵀ := by
  rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc X Q,q.2,Matrix.mul_one]

private theorem rotateTrans {Q : RMat r r} (q : rotM Q) : rotM Qᵀ := by
  unfold rotM
  rw [transpose_transpose]
  exact ⟨q.2,q.1⟩

def claim_41 : Prop :=
  ∀ (n r : ℕ) (X Y : RMat n r) (P Q : RMat r r), 0 < n → r ≤ n →
    frame X → frame Y → rotM P → rotM Q →
    dChord (X*P) (Y*Q) = dChord X Y ∧ dProj (X*P) (Y*Q) = dProj X Y

theorem prove_claim_41 : claim_41 := by
  intro n r X Y P Q _ _ _ _ p q
  constructor
  · suffices h : chords (X*P) (Y*Q) = chords X Y by rw [dChord,dChord,h]
    ext a
    constructor
    · rintro ⟨A,B,u,v,rfl⟩
      exact ⟨P*A,Q*B,rotProd p u,rotProd q v, by simp only [Matrix.mul_assoc]⟩
    · rintro ⟨A,B,u,v,rfl⟩
      refine ⟨Pᵀ*A,Qᵀ*B,rotProd (rotateTrans p) u,rotProd (rotateTrans q) v,?_⟩
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc (Y*Q), Matrix.mul_assoc X P Pᵀ,
        Matrix.mul_assoc Y Q Qᵀ, p.2,q.2,Matrix.mul_one,Matrix.mul_one]
  · rw [dProj,dProj,rotateProj X p,rotateProj Y q]

private theorem vSelf (X : RMat n r) (i : Fin n) : vSq (X i) = (X*Xᵀ) i i := by
  simp [vSq, Matrix.mul_apply,pow_two]

def claim_44 : Prop :=
  ∀ (m n r : ℕ) (X : RMat m r) (Y : RMat n r) (P Q : RMat r r) (μ : ℝ),
    sizeOK m n r → frame X → frame Y → rotM P → rotM Q → 0 < μ →
      costG μ X Y = costG μ (X*P) (Y*Q)

theorem prove_claim_44 : claim_44 := by
  intro m n r X Y P Q μ _ _ _ p q _
  simp only [costG,vSelf,rotateProj X p,rotateProj Y q]

def claim_45 : Prop :=
  ∀ (m n r : ℕ) (U : RMat m r) (s : GridV r) (V : RMat n r)
    (μ ν : ℝ), sourceFactors U s V → 0 < μ → 0 < ν → incoherent U s V μ ν →
     (tube U μ ∧ tube V μ) ∧ ∀ (X : RMat m r) (Y : RMat n r),
       frame X → frame Y → tube X (3*μ) → tube Y (3*μ) → costG μ X Y = 0

theorem prove_claim_45 : claim_45 := by
  intro m n r U s V μ ν g h _ inc
  refine ⟨⟨inc.1,inc.2.1⟩, ?_⟩
  intro X Y _ _ a b
  have pr := g.1.2.1
  have t : 0 < 3*μ*(r:ℝ) := by positivity
  have f : ∀ z, z ≤ 3*μ*(r:ℝ) → edgeG (z/(3*μ*r)) = 0 := by
    intro z hz
    exact if_pos ((div_le_iff₀ t).mpr (by rwa [one_mul]))
  unfold costG
  rw [Finset.sum_eq_zero (fun i _ => f _ (a i)), Finset.sum_eq_zero (fun j _ => f _ (b j)), zero_add]

def claim_12 : Prop :=
  ∀ (m n r : ℕ) (U X : RMat m r) (V Y : RMat n r) (s : GridV r) (S : RMat r r)
    (b : ℝ), sourceFactors U s V → frame X → frame Y → 0 < b → (∀ i, b ≤ s i) →
    let d := fLen (makeM U s V - X*S*Yᵀ) / (√(2*asp m n)*n*b)
    dProj U X ≤ d ∧ dProj V Y ≤ d

private def cross7 : RMat 2 1 := of fun i _ => if i = 0 then 1 else (-1)
private theorem f2 (A : RMat 2 2) :
    fSq A = A 0 0 ^ 2 + A 0 1 ^ 2 + (A 1 0 ^ 2 + A 1 1 ^ 2) := by
  simp only [fSq, vSq,Fin.sum_univ_two]

theorem refute_claim_12 : ¬ claim_12 := by
  intro ok
  let U := onesF 2
  let s : GridV 1 := fun _ => 1
  have g : frame cross7 := by
    unfold frame
    ext i j
    have e : i = j := Subsingleton.elim _ _
    subst j
    norm_num [Matrix.mul_apply, cross7, Fin.sum_univ_two,Function.swap]
  have h : fSq (U*Uᵀ-cross7*cross7ᵀ) = 8 := by
    rw [f2]
    norm_num [Matrix.mul_apply,U,onesF,cross7]
  have a : fSq (makeM U s U) = 4 := by
    rw [f2]
    norm_num [s,U,oneEntry]
  have b := (ok 2 2 1 U cross7 U U s 0 1
    (allOnesSource 2 (by decide) 1 one_pos) g (gramOne 2) one_pos (fun _ => le_rfl)).1
  change dProj U cross7 ≤ fLen (makeM U s U - cross7*0*Uᵀ) / (√(2*asp 2 2)*2*1) at b
  rw [Matrix.mul_zero, Matrix.zero_mul, sub_zero, dProj,fLen,fLen,h,a,show asp 2 2 = 1 by norm_num [asp], mul_one,mul_one] at b
  have e : (0:ℝ) < √2*2 := by positivity
  norm_num only [Nat.cast_ofNat] at b
  exact (not_le_of_gt (Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (4:ℝ)<8)))
    ((div_le_div_iff_of_pos_right e).mp b)

def claim_68 : Prop :=
  ∀ w : ℝ, 0 ≤ w → w ≤ π/2 → sin w - w*cos w ≤ w^2*sin w

theorem prove_claim_68 : claim_68 := by
  intro w h k
  have s := Real.sin_le h
  have t : 1-w^2/2 ≤ cos w := Real.one_sub_sq_div_two_le_cos
  have v : w/2 ≤ sin w := by
    have hp := Real.pi_pos
    have le : (1:ℝ)/2 ≤ 2/π := (le_div_iff₀ hp).mpr (by linarith [Real.pi_le_four])
    calc
      _ = (1/2)*w := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right le h).trans (Real.mul_le_sin h k)
  linarith only [s, mul_le_mul_of_nonneg_left t h, mul_le_mul_of_nonneg_left v (sq_nonneg w)]

def angleBand (w : GridV r) := ∀ j, 0 ≤ w j ∧ w j ≤ π/2
def principal (X Y : RMat n r) (w : GridV r) : Prop :=
  (∀ j, -(π/2) ≤ w j ∧ w j ≤ π/2) ∧ ∃ P Q : RMat r r, rotM P ∧ rotM Q ∧
    Xᵀ*Y = (n:ℝ) • makeM P (fun i => cos (w i)) Q
noncomputable def dArc (X Y : RMat n r) : ℝ :=
  sInf {a | ∃ w, principal X Y w ∧ a=√(vSq w)}
noncomputable def dPair (U X : RMat m r) (V Y : RMat n r) : ℝ :=
  √(dArc U X ^ 2 + dArc V Y ^ 2)

def claim_10 : Prop :=
  ∀ (n r : ℕ) (X Y : RMat n r) (w : GridV r), 0 < n → 0 < r → r ≤ n →
    frame X → frame Y → principal X Y w →
    let d := √(vSq w)
    (1/π)*d ≤ (1/√2)*dChord X Y ∧ (1/√2)*dChord X Y ≤ dProj X Y ∧
      dProj X Y ≤ dChord X Y ∧ dChord X Y ≤ d

structure Arc (n r : ℕ) where
  U : RMat n r
  L : RMat n r
  R : RMat r r
  θ : GridV r


def Arc.valid (g : Arc n r) : Prop :=
  0 < n ∧ 0 < r ∧ r ≤ n ∧ frame g.U ∧ frame g.L ∧ rotM g.R ∧
    angleBand g.θ ∧ ∀ j, g.θ j ≠ 0 → ∀ i, (g.Uᵀ * g.L) i j = 0
noncomputable def Arc.A (g : Arc n r) := g.U*g.R
noncomputable def Arc.axes (g : Arc n r) (a b : GridV r) := g.A * diagonal a + g.L * diagonal b
noncomputable def Arc.mix (g : Arc n r) (a b : GridV r) := g.axes a b * g.Rᵀ
noncomputable def Arc.X (g : Arc n r) (t : ℝ) := g.mix (fun j => cos (g.θ j*t)) (fun j => sin (g.θ j*t))
noncomputable def Arc.W (g : Arc n r) := makeM g.L g.θ g.R
noncomputable def Arc.D (g : Arc n r) := g.X 1 - g.U
noncomputable def Arc.H (g : Arc n r) := g.mix (fun j => -g.θ j*sin (g.θ j)) (fun j => g.θ j*cos (g.θ j))
noncomputable def Arc.E (g : Arc n r) := g.mix (fun j => cos (g.θ j)-1) (fun j => sin (g.θ j))

theorem Arc.rot (g : Arc n r) (h : g.valid) : rotM g.R := h.2.2.2.2.2.1
theorem Arc.angles (g : Arc n r) (h : g.valid) : angleBand g.θ := h.2.2.2.2.2.2.1
theorem Arc.baseFrame (g : Arc n r) (h : g.valid) : frame g.U := h.2.2.2.1
theorem Arc.leftFrame (g : Arc n r) (h : g.valid) : frame g.L := h.2.2.2.2.1

theorem Arc.axesij (g : Arc n r) (a b : GridV r) (i j) : g.axes a b i j = g.A i j*a j + g.L i j*b j := by
  simp only [axes,Matrix.add_apply,Matrix.mul_diagonal]
theorem Arc.atOne (g : Arc n r) : g.X 1 = g.mix (fun j => cos (g.θ j)) (fun j => sin (g.θ j)) := by
  simp only [X,mul_one]

theorem Arc.baseCoord (g : Arc n r) (h : g.valid) : g.mix (fun _ => 1) (fun _ => 0) = g.U := by
  have eq : g.axes (fun _ => 1) (fun _ => 0) = g.A := by
    ext i j
    simp [axesij]
  rw [mix,eq,A, Matrix.mul_assoc, (g.rot h).2,Matrix.mul_one]

theorem Arc.disp (g : Arc n r) (h : g.valid) : g.D = g.E := by
  have eq : g.axes (fun j => cos (g.θ j)-1) (fun j => sin (g.θ j)) =
      g.axes (fun j => cos (g.θ j)) (fun j => sin (g.θ j)) - g.A := by
    ext i j
    rw [Matrix.sub_apply,axesij,axesij]
    ring
  rw [D, atOne,E,mix,mix,eq,Matrix.sub_mul,A,Matrix.mul_assoc g.U,(g.rot h).2,Matrix.mul_one]

theorem Arc.startSpeed (g : Arc n r) : g.W = g.mix (fun _ => 0) g.θ := by
  have eq : g.axes (fun _ => 0) g.θ = g.L * diagonal g.θ := by
    ext i j
    simp [axesij,Matrix.mul_diagonal]
  rw [W,makeM,mix,eq]

theorem Arc.axesSq (g : Arc n r) (h : g.valid) (a b : GridV r) (i : Fin n) :
    vSq (g.mix a b i) = ∑ j, (g.A i j*a j + g.L i j*b j)^2 := by
  rw [mix,vSelf,rotateProj _ (rotateTrans (g.rot h)), ← vSelf]
  simp only [vSq,axesij]
theorem Arc.aSq (g : Arc n r) (h : g.valid) (i : Fin n) :
    vSq (g.A i) = vSq (g.U i) := by
  rw [A,vSelf,rotateProj _ (g.rot h),← vSelf]


def claim_67 : Prop :=
  ∀ (n r : ℕ) (g : Arc n r), g.valid → ∀ (i : Fin n) (j : Fin r),
    g.X 1 i j =
     (∑ k, g.R j k * (cos (g.θ k) * (∑ a, g.R a k * g.U i a) + sin (g.θ k)*g.L i k)) ∧
    g.H i j =
     (∑ k, g.R j k * (g.θ k*cos (g.θ k)*g.L i k -
       g.θ k*sin (g.θ k)*(∑ a, g.R a k * g.U i a)))

theorem prove_claim_67 : claim_67 := by
  intro n r g _ i j
  have q (k : Fin r) : g.A i k = ∑ a, g.R a k * g.U i a := by
    rw [Arc.A, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    exact mul_comm _ _
  rw [g.atOne,Arc.mix,Arc.H,Arc.mix,Matrix.mul_apply, Matrix.mul_apply]
  constructor <;> apply Finset.sum_congr rfl <;> intro k _ <;>
    rw [g.axesij,q,transpose_apply] <;> ring

def claim_58 : Prop :=
  ∀ (n r : ℕ) (g : Arc n r), g.valid →
    ∀ (i : Fin n) (j : Fin r), HasDerivAt (fun t => g.X t i j) (g.H i j) 1

private theorem turnScalar (a b w d : ℝ) :
    HasDerivAt (fun t => (a * cos (w*t)+b * sin (w*t))*d)
      ((a*(-w*sin w)+b*(w*cos w))*d) 1 := by
  have f : HasDerivAt (fun t : ℝ => w*t) w 1 := by
    simpa only [mul_one] using ((hasDerivAt_id' (1:ℝ)).const_mul w)
  have c : HasDerivAt (fun t => cos (w*t)) (-w*sin w) 1 := by
    simpa only [mul_one,neg_mul,mul_neg,mul_comm] using f.cos
  have s : HasDerivAt (fun t => sin (w*t)) (w*cos w) 1 := by
    simpa only [mul_one,mul_comm] using f.sin
  exact ((c.const_mul a).add (s.const_mul b)).mul_const d

theorem prove_claim_58 : claim_58 := by
  intro n r g _ i j
  simp only [Arc.X,Arc.H,Arc.mix,Matrix.mul_apply,g.axesij,transpose_apply]
  apply HasDerivAt.fun_sum (A:=fun k t => (g.A i k*cos (g.θ k*t)+g.L i k*sin (g.θ k*t))*g.R j k)
  intro k _
  exact turnScalar _ _ _ _

private theorem twoSqG (x y : ℝ) : (x-y)^2 ≤ 2*x^2+2*y^2 := by
  nlinarith only [sq_nonneg (x+y)]

private theorem scaledSinSq (x : ℝ) (q : 0 ≤ x) (k : x ≤ π/2) :
    x^2 ≤ π^2/4*(sin x)^2 := by
  have p : 0 < π := Real.pi_pos
  have h := Real.mul_le_sin q k
  have e : 2*x ≤ sin x*π := by
    rw [div_mul_eq_mul_div] at h
    exact (div_le_iff₀ p).mp h
  have le := pow_le_pow_left₀ (by positivity) e 2
  linarith only [le]

private theorem angleFirst (u l w : ℝ) (t : 0 ≤ w) (h : w ≤ π/2) :
    (l*w)^2 ≤ π^2 / 2 * ((u*cos w+l*sin w)^2 + u^2) := by
  calc
    _ ≤ l^2 * (π^2 / 4*(sin w)^2) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (scaledSinSq w t h) (sq_nonneg _)
    _ = π^2 / 4 * ((u*cos w+l*sin w)-u*cos w)^2 := by ring
    _ ≤ π^2 / 4 * (2*(u*cos w+l*sin w)^2+2*(u*cos w)^2) :=
      mul_le_mul_of_nonneg_left (twoSqG _ _) (by positivity)
    _ ≤ _ := by
      have a : (u*cos w)^2 ≤ u^2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one w)
      linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg π)]

private theorem arcRowStart {g : Arc n r} {μ : ℝ} (h : g.valid) (u : tube g.U μ)
    (x : tube (g.X 1) (4*μ)) :
    tube g.D (10*μ) ∧ tube g.W (5*π^2*μ/2) := by
  constructor
  · intro i
    calc
      _ ≤ ∑ j, (2*(g.X 1 i j)^2+2*(g.U i j)^2) :=
        Finset.sum_le_sum fun j _ => twoSqG (g.X 1 i j) (g.U i j)
      _ = 2*vSq (g.X 1 i) + 2*vSq (g.U i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
      _ ≤ _ := by linarith only [u i,x i]
  · intro i
    have z := x i
    rw [g.atOne,g.axesSq h] at z
    have v := u i
    rw [← g.aSq h,vSq] at v
    rw [g.startSpeed,g.axesSq h]
    simp only [mul_zero,zero_add]
    have le := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
      angleFirst (g.A i j) (g.L i j) (g.θ j) (g.angles h j).1 (g.angles h j).2)
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at le
    exact le.trans (by linarith only [mul_le_mul_of_nonneg_left (add_le_add z v) (sq_nonneg π)])

def claim_16 : Prop :=
  ∀ (m n r : ℕ) (g : Arc m r) (f : Arc n r) (μ : ℝ), n ≤ m →
    g.valid → f.valid → 0 < μ → tube g.U μ → tube f.U μ →
    tube (g.X 1) (4*μ) → tube (f.X 1) (4*μ) →
    (tube g.D (10*μ) ∧ tube f.D (10*μ)) ∧
    (tube g.W (5*π^2*μ/2) ∧ tube f.W (5*π^2*μ/2))

theorem prove_claim_16 : claim_16 := by
  intro m n r g f μ _ h k _ u v x y
  obtain ⟨a,b⟩ := arcRowStart h u x
  obtain ⟨c,d⟩ := arcRowStart k v y
  exact ⟨⟨a,c⟩,b,d⟩

private theorem angleLast (u l w : ℝ) (t : 0 ≤ w) (h : w ≤ π/2) :
    (u*(-w*sin w)+l*(w*cos w))^2 ≤ π^2/2*u^2 + 2*(l*w)^2 := by
  have a : (u*w*sin w)^2 ≤ u^2*(π/2)^2 := by
    rw [mul_pow, mul_pow]
    exact (mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one w)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t h 2) (sq_nonneg _))
  have b : (l*w*cos w)^2 ≤ (l*w)^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one w)
  linarith only [a,b,twoSqG (l*w*cos w) (u*w*sin w)]

private theorem arcRowEnd {g : Arc n r} {μ : ℝ} (h : g.valid)
    (u : tube g.U μ) (x : tube (g.X 1) (4*μ)) :
    tube g.H ((11/2)*π^2*μ) := by
  intro i
  have v := u i
  rw [← g.aSq h,vSq] at v
  have w := (arcRowStart h u x).2 i
  rw [g.startSpeed,g.axesSq h] at w
  simp only [mul_zero,zero_add] at w
  rw [Arc.H,g.axesSq h]
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    angleLast (g.A i j) (g.L i j) (g.θ j) (g.angles h j).1 (g.angles h j).2)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at le
  exact le.trans (by linarith only [mul_le_mul_of_nonneg_left v (sq_nonneg π),w])

def claim_18 : Prop :=
  ∀ (m n r : ℕ) (g : Arc m r) (f : Arc n r) (μ : ℝ), n ≤ m →
    g.valid → f.valid → 0 < μ → tube g.U μ → tube f.U μ →
    tube (g.X 1) (4*μ) → tube (f.X 1) (4*μ) →
    tube g.H ((11/2)*π^2*μ) ∧ tube f.H ((11/2)*π^2*μ)

theorem prove_claim_18 : claim_18 := by
  intro m n r g f μ _ h k _ u v x y
  exact ⟨arcRowEnd h u x,arcRowEnd k v y⟩

private theorem rowGain (u l w : ℝ) (t : 0 ≤ w) (h : w ≤ 1/2) :
    (u*cos w+l*sin w)^2/2 - 3*u^2/2 ≤
      (u*cos w+l*sin w)*(u*(-w*sin w)+l*(w*cos w)) := by
  rcases t.eq_or_lt with e|e
  · subst w
    simp only [Real.cos_zero,Real.sin_zero]
    nlinarith only [sq_nonneg u]
  have w2 : w^2 ≤ 1/4 := by nlinarith
  have w3 := mul_le_mul_of_nonneg_left w2 t
  have a : 7/8 ≤ cos w := by
    linarith only [w2, (Real.one_sub_sq_div_two_le_cos : 1-w^2/2 ≤ cos w)]
  have b : 2/3*w ≤ sin w := by linarith only [w3,Real.sin_ge_sub_cube t,t]
  have s : 0 < sin w := by linarith only [b,e]
  let x := u*cos w+l*sin w
  have eq : sin w * (x*(u*(-w*sin w)+l*(w*cos w))) = w*(cos w*x^2 - u*x) := by
    have r : sin w*(u*(-w*sin w)+l*(w*cos w)) = w*(cos w*x-u) := by
      unfold x
      linarith only [congrArg (fun q => w*u*q) (Real.sin_sq_add_cos_sq w)]
    rw [← mul_assoc,mul_comm (sin w),mul_assoc,r]
    ring
  apply le_of_mul_le_mul_left _ s
  rw [eq]
  have f : 5/8*x^2-u^2 ≤ cos w*x^2 - u*x := by
    linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg x),sq_nonneg (x/2-u)]
  exact (show sin w*(x^2/2-3*u^2/2) ≤ w*(5/8*x^2-u^2) by
    linarith only [mul_le_mul_of_nonneg_right (Real.sin_le t) (sq_nonneg x),
      mul_le_mul_of_nonneg_right b (sq_nonneg u),mul_nonneg t (sq_nonneg x)]).trans
      (mul_le_mul_of_nonneg_left f t)

noncomputable def rowIP (X Y : RMat n r) (i : Fin n) := ∑ j, X i j * Y i j
private theorem rowIP_change (X Y : RMat n r) {R : RMat r r} (p : rotM R) (i : Fin n) :
    rowIP (X*R) (Y*R) i = rowIP X Y i := by
  have s (A B : RMat n r) : rowIP A B i = (A*Bᵀ) i i := by
    simp only [rowIP, Matrix.mul_apply, transpose_apply]
  rw [s,s,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc X R,p.2,Matrix.mul_one]

def acSign (g : Arc n r) (μ : ℝ) : Prop :=
  ∀ i, 3*μ*r < vSq (g.X 1 i) → 0 < rowIP (g.X 1) g.H i

private theorem rowUpward (g : Arc n r) (μ : ℝ) (h : g.valid) (u : tube g.U μ)
    (d : vSq g.θ ≤ (1/2:ℝ)^2) : acSign g μ := by
  intro i xi
  have c (j : Fin r) : g.θ j ≤ 1/2 := by
    have a : (g.θ j)^2 ≤ vSq g.θ :=
      Finset.single_le_sum (f:=fun k => (g.θ k)^2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith
  have w := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    rowGain (g.A i j) (g.L i j) (g.θ j) (g.angles h j).1 (c j))
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum] at w
  have b := u i
  rw [← g.aSq h, vSq] at b
  rw [g.atOne,g.axesSq h] at xi
  rw [g.atOne, Arc.H,Arc.mix, Arc.mix,rowIP_change _ _ (rotateTrans (g.rot h))]
  simp only [rowIP,g.axesij]
  exact lt_of_lt_of_le (by linarith only [xi,b]) w

def claim_86 : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (m n r : ℕ) (g : Arc m r) (f : Arc n r) (μ δ : ℝ),
    n ≤ m → g.valid → f.valid → 0 < μ → 0 ≤ δ → δ ≤ δ₀ →
    vSq g.θ + vSq f.θ ≤ δ^2 → tube g.U μ → tube f.U μ →
    tube (g.X 1) (4*μ) → tube (f.X 1) (4*μ) → acSign g μ ∧ acSign f μ

theorem prove_claim_86 : claim_86 := by
  refine ⟨1/2, by norm_num, ?_⟩
  intro m n r g f μ δ _ a b _ hd e h u v _ _
  have v0 (w : GridV r) : 0 ≤ vSq w := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have q := h.trans (pow_le_pow_left₀ hd e 2)
  exact ⟨rowUpward g μ a u (by linarith only [q,v0 f.θ]),
    rowUpward f μ b v (by linarith only [q,v0 g.θ])⟩

private noncomputable def spikeL (k : ℕ) : RMat (k+1) 1 :=
  of fun i _ => if i=0 then -√(k:ℝ) else 1/√(k:ℝ)
private noncomputable def spike (k : ℕ) (w : ℝ) : Arc (k+1) 1 :=
  ⟨onesF _,spikeL k,1,fun _ => w⟩

private theorem spikeValid (k : ℕ) (w : ℝ) (hk : 0 < k) (hw : 0 ≤ w) (hp : w ≤ π/2) :
    (spike k w).valid := by
  have p : 0 < (k:ℝ) := by exact_mod_cast hk
  have z := Real.sq_sqrt p.le
  have s := Real.sqrt_pos_of_pos p
  refine ⟨by omega, by decide, by omega,gramOne _,?_,by simp [spike,rotM],fun _ => ⟨hw,hp⟩,?_⟩
  · change frame (spikeL k)
    unfold frame
    ext i j
    have e : i = j := Subsingleton.elim _ _
    subst j
    simp [Matrix.mul_apply, Fin.sum_univ_succ,spikeL,Function.swap]
    field_simp
    nlinarith only [z,congrArg (fun t : ℝ => t*(k:ℝ)) z,congrArg (fun t : ℝ => t^2) z]
  · intro j _ i
    change ((onesF (k+1))ᵀ * spikeL k) i j = 0
    simp [Matrix.mul_apply, Fin.sum_univ_succ,onesF,spikeL,Function.swap]
    field_simp
    nlinarith only [z]

private theorem spikeX (k : ℕ) (w : ℝ) (i : Fin (k+1)) :
    (spike k w).X 1 i 0 = cos w+(if i=0 then -√(k:ℝ) else 1/√(k:ℝ))*sin w := by
  rw [Arc.atOne,Arc.mix]
  simp [spike,Arc.axesij,Arc.A,onesF,spikeL]

private theorem smallSpike (d : ℝ) (pos : 0 < d) :
    ∃ (k : ℕ) (w : ℝ), 4 < k ∧ 0 < w ∧ w < π/2 ∧ w ≤ d ∧ cos w-√(k:ℝ)*sin w = -2 := by
  let x := min d (π/4)
  have a : 0 < x := lt_min pos (by positivity)
  have b : x < π/2 := (min_le_right _ _).trans_lt (by linarith [pi_pos])
  have y := Real.sin_pos_of_pos_of_lt_pi a (show x < π by linarith)
  obtain ⟨k,h⟩ := exists_nat_gt (max (4:ℝ) ((3/sin x)^2))
  have g : (4:ℝ) < k := (le_max_left _ _).trans_lt h
  have kk : 4 < k := by exact_mod_cast g
  have f : 3/sin x ≤ √(k:ℝ) := by
    have le := Real.sqrt_le_sqrt ((le_max_right _ _).trans h.le)
    rwa [Real.sqrt_sq (by positivity : 0 ≤ 3/sin x)] at le
  have r := (div_le_iff₀ y).mp f
  let fn := fun t => cos t-√(k:ℝ)*sin t
  have c : Continuous fn := Real.continuous_cos.sub (continuous_const.mul Real.continuous_sin)
  have q : fn 0 = 1 := by simp [fn]
  have l : fn x ≤ -2 := by unfold fn; linarith only [r,Real.cos_le_one x]
  obtain ⟨w,⟨m,n⟩,hw⟩ := intermediate_value_Icc' a.le c.continuousOn
    (show (-2:ℝ) ∈ Set.Icc (fn x) (fn 0) from ⟨l,by linarith⟩)
  have p : 0 < w := m.lt_of_ne (by intro he; rw [← he,q] at hw; norm_num at hw)
  exact ⟨k,w,kk,p,n.trans_lt b,n.trans (min_le_left _ _),hw⟩

private theorem spikeB (k : ℕ) (w : ℝ) (hk : 0 < k) (p : 0 < w) (q : w < π/2)
    (e : cos w-√(k:ℝ)*sin w = -2) :
    tube (spike k w).U 1 ∧ tube ((spike k w).X 1) 4 := by
  constructor
  · intro i; norm_num [spike,onesF,vSq]
  · intro i
    simp only [vSq, Fin.sum_univ_one,spikeX, Nat.cast_one,mul_one]
    split
    · rw [neg_mul, ← sub_eq_add_neg,e]; norm_num
    · have t : 1 ≤ √(k:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ k from hk))
      have u : 0 ≤ cos w := Real.cos_nonneg_of_mem_Icc ⟨by linarith, q.le⟩
      have v : 0 ≤ sin w := Real.sin_nonneg_of_nonneg_of_le_pi p.le (by linarith)
      have a := div_le_self (by norm_num : (0:ℝ) ≤ 1) t
      have b := mul_le_mul a (Real.sin_le_one w) v (by norm_num)
      have c := add_le_add (Real.cos_le_one w) b
      have d := pow_le_pow_left₀ (by positivity) c 2
      norm_num at d
      simpa only [one_div] using d

def claim_87 : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ (n r : ℕ) (g : Arc n r) (μ : ℝ), g.valid →
    0 < μ → vSq g.θ ≤ d^2 → tube g.U μ → tube (g.X 1) (4*μ) →
    ∀ i : Fin n,
      (∑ j, (sin (g.θ j) * g.L i j)^2) ≤
        vSq (g.X 1 i) + (∑ j, (cos (g.θ j) * g.A i j)^2) ∧
      vSq (g.X 1 i) + (∑ j, (cos (g.θ j) * g.A i j)^2) ≤ 5*μ*r

theorem refute_claim_87 : ¬ claim_87 := by
  rintro ⟨d,p,h⟩
  obtain ⟨k,w,kk,q,u,b,e⟩ := smallSpike d p
  obtain ⟨f,y⟩ := spikeB k w (by omega) q u e
  have z := (h (k+1) 1 (spike k w) 1 (spikeValid _ _ (by omega) q.le u.le) one_pos
    (by simpa only [spike,vSq, Fin.sum_univ_one] using pow_le_pow_left₀ q.le b 2)
    f (by rw [mul_one];exact y) 0).1
  have X : (spike k w).X 1 0 0 = -2 := by
    rw [spikeX,if_pos rfl,neg_mul,← sub_eq_add_neg,e]
  have a : (spike k w).A 0 0 = 1 := by simp [spike,Arc.A,onesF]
  simp only [vSq,Fin.sum_univ_one,X,a,mul_one] at z
  change (sin w * (-√(k:ℝ)))^2 ≤ (-2:ℝ)^2+(cos w)^2 at z
  have s : sin w * (-√(k:ℝ)) = -2-cos w := by linarith only [e]
  rw [s] at z
  have t := Real.cos_pos_of_mem_Ioo (show w ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith,u⟩)
  linarith only [t,z]

def arcZone (g : Arc m r) (f : Arc n r) (μ d : ℝ) :=
  n ≤ m ∧ g.valid ∧ f.valid ∧ 0 < μ ∧ vSq g.θ+vSq f.θ ≤ d^2 ∧
  tube g.U μ ∧ tube f.U μ ∧ tube (g.X 1) (4*μ) ∧ tube (f.X 1) (4*μ)

def claim_61 : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ (m n r : ℕ) (g : Arc m r) (f : Arc n r) (μ : ℝ),
    arcZone g f μ d →
    let b := (m:ℝ)*∑ j, ((2*sin (g.θ j/2))^2+(g.θ j)^2-2*g.θ j*sin (g.θ j))
    let c := (m:ℝ)*∑ j, (g.θ j-2*sin (g.θ j/2))^2
    fSq (g.H-g.D) = b ∧ b ≤ c ∧ c ≤ (m:ℝ)/24^2*(vSq g.θ)^2 ∧
      (m:ℝ)/24^2*(vSq g.θ)^2 ≤ (m:ℝ)/24^2*(vSq g.θ+vSq f.θ)^2

def claim_62 : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ (m n r : ℕ) (g : Arc m r) (f : Arc n r) (μ : ℝ),
    arcZone g f μ d →
    let b := (n:ℝ)*∑ j, (2*(g.θ j)^2-2*(g.θ j)^2*cos (g.θ j))
    fSq (g.H-g.W) = b ∧ b ≤ (m:ℝ)*(vSq g.θ)^2 ∧
      (m:ℝ)*(vSq g.θ)^2 ≤ (m:ℝ)*(vSq g.θ+vSq f.θ)^2

private theorem zoneSpike (d w : ℝ) (k : ℕ) (j : ℕ)
    (hk : 4 < k) (hj : 0 < j) (jp : j ≤ k)
    (p : 0 < w) (q : w < π/2) (b : w ≤ d) (e : cos w-√(k:ℝ)*sin w = -2) :
    arcZone (spike k w) (spike j 0) 1 d := by
  obtain ⟨f,y⟩ := spikeB k w (by omega) p q e
  refine ⟨by omega,spikeValid k w (by omega) p.le q.le,
    spikeValid j 0 hj le_rfl (by positivity), one_pos,?_,f,?_,by rw [mul_one]; exact y,?_⟩
  · simpa [vSq,spike] using pow_le_pow_left₀ p.le b 2
  · intro i; norm_num [spike,vSq,onesF]
  · intro i; norm_num [vSq,spikeX]

private theorem cosStrict {w : ℝ} (p : 0 < w) (q : w < π) : cos w < 1 := by
  have s := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi p q)
  nlinarith only [s,Real.sin_sq_add_cos_sq w,sq_nonneg (cos w-1)]

theorem refute_claim_61 : ¬ claim_61 := by
  rintro ⟨d,a,h⟩
  obtain ⟨k,w,kk,p,q,b,e⟩ := smallSpike d a
  have z := (h _ _ _ _ _ _ (zoneSpike d w k 1 kk (by omega) (by omega) p q b e)).2.1
  have t : (0:ℝ) < ((k+1:ℕ):ℝ) := by positivity
  have u := (mul_le_mul_iff_right₀ t).mp z
  simp only [Fin.sum_univ_one,spike] at u
  have g := cosStrict (show 0 < w/2 by linarith) (show w/2 < π by linarith)
  have f := Real.sin_pos_of_pos_of_lt_pi (show 0 < w/2 by linarith) (show w/2 < π by linarith)
  have w2 := Real.sin_two_mul (w/2)
  rw [show (2:ℝ)*(w/2)=w by ring] at w2
  rw [w2] at u
  linarith only [u,mul_pos (mul_pos p f) (sub_pos.mpr g)]

theorem refute_claim_62 : ¬ claim_62 := by
  rintro ⟨d,a,h⟩
  obtain ⟨k,w,kk,p,q,b,e⟩ := smallSpike d a
  have z := (h _ _ _ _ _ _ (zoneSpike d w k 1 kk (by omega) (by omega) p q b e)).1
  have y := (h _ _ _ _ _ _ (zoneSpike d w k 3 kk (by omega) (by omega) p q b e)).1
  have u := z.symm.trans y
  norm_num [spike,Fin.sum_univ_one] at u
  have g := cosStrict p (show w < π by linarith)
  linarith only [u,mul_pos (sq_pos_of_pos p) (sub_pos.mpr g)]

private theorem fSelf (X : RMat n r) : fSq X = fDot X X := by
  simp only [fSq,fDot,vSq,pow_two]

private theorem dotRight (X Y : RMat n r) {R : RMat r r} (p : rotM R) :
    fDot (X*R) (Y*R) = fDot X Y :=
  Finset.sum_congr rfl (fun i _ => rowIP_change X Y p i)

private theorem diagColumn {X : RMat n r} (g : frame X) (j : Fin r) :
    ∑ i, X i j * X i j = (n:ℝ) := by
  calc
    _ = (Xᵀ*X) j j := by simp only [transpose_apply, Matrix.mul_apply]
    _ = _ := by rw [g]; simp

theorem Arc.aFrame (g : Arc n r) (h : g.valid) : frame g.A := by
  unfold frame
  rw [Arc.A,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc g.Uᵀ,
    g.baseFrame h,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,(g.rot h).1]

theorem Arc.ortho (g : Arc n r) (h : g.valid) (i j : Fin r) (q : g.θ j ≠ 0) :
    (g.Aᵀ * g.L) i j = 0 := by
  rw [Arc.A,transpose_mul,Matrix.mul_assoc,Matrix.mul_apply]
  exact Finset.sum_eq_zero (by intro k _; rw [h.2.2.2.2.2.2.2 j q k,mul_zero])

theorem Arc.innerAxes (g : Arc n r) (h : g.valid) (a b c d : GridV r)
    (hb : ∀ j, g.θ j = 0 → b j = 0) (hd : ∀ j, g.θ j = 0 → d j = 0) :
    fDot (g.mix a b) (g.mix c d) = n * ∑ j, (a j * c j + b j * d j) := by
  rw [Arc.mix,Arc.mix,dotRight _ _ (rotateTrans (g.rot h)),fDot,
    Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have t : (∑ i, g.A i j*g.L i j) * (a j*d j+b j*c j) = 0 := by
    by_cases q : g.θ j = 0
    · rw [hb j q,hd j q];ring
    · have z := g.ortho h j j q
      simp only [Matrix.mul_apply,transpose_apply] at z
      rw [z,zero_mul]
  calc
    _ = ∑ i, (g.A i j*g.A i j * (a j*c j) + g.L i j*g.L i j * (b j*d j)
              + g.A i j*g.L i j * (a j*d j + b j*c j)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [g.axesij,g.axesij];ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [diagColumn (g.aFrame h),diagColumn (g.leftFrame h),t]
      ring

private theorem halfSq (w : ℝ) : (cos w-1)^2+sin w^2=(2*sin (w/2))^2 := by
  have h := Real.cos_two_mul' (w/2)
  rw [show (2:ℝ)*(w/2)=w by ring] at h
  linarith only [h,Real.sin_sq_add_cos_sq (w/2),Real.sin_sq_add_cos_sq w]

theorem Arc.sqH (g : Arc n r) (h : g.valid) :
    fSq g.H = (n:ℝ) * vSq g.θ := by
  rw [fSelf, Arc.H, g.innerAxes h _ _ _ _ (by intro j hj; simp [hj]) (by intro j hj; simp [hj])]
  apply congrArg
  apply Finset.sum_congr rfl
  intro j _
  linarith only [congrArg (fun x => (g.θ j)^2*x) (Real.sin_sq_add_cos_sq (g.θ j))]

theorem Arc.sqW (g : Arc n r) (h : g.valid) :
    fSq g.W = (n:ℝ) * vSq g.θ := by
  rw [fSelf,g.startSpeed,g.innerAxes h _ _ _ _ (by simp) (by simp)]
  simp only [zero_mul,zero_add,vSq,pow_two]

theorem Arc.sqD (g : Arc n r) (h : g.valid) :
    fSq g.D = (n:ℝ)*∑ j, (2*sin (g.θ j/2))^2 := by
  rw [fSelf,g.disp h,Arc.E, g.innerAxes h _ _ _ _ (by intro j hj; simp [hj]) (by intro j hj; simp [hj])]
  simp only [← sq,halfSq]

def claim_60 : Prop :=
  ∀ (m r : ℕ) (g : Arc m r), g.valid →
    fSq g.H = fSq g.W ∧ fSq g.W = (m:ℝ)*vSq g.θ ∧
    fSq g.D = (m:ℝ)*∑ j, (2*sin (g.θ j/2))^2 ∧
    fDot g.H g.D = (m:ℝ)*∑ j, g.θ j*sin (g.θ j) ∧
    fDot g.H g.W = (m:ℝ)*∑ j, (g.θ j)^2*cos (g.θ j)

theorem prove_claim_60 : claim_60 := by
  intro m r g h
  refine ⟨(g.sqH h).trans (g.sqW h).symm,g.sqW h,g.sqD h,?_,?_⟩
  · rw [g.disp h,Arc.E,Arc.H,g.innerAxes h _ _ _ _
        (by intro j hj; simp [hj]) (by intro j hj; simp [hj])]
    apply congrArg
    apply Finset.sum_congr rfl
    intro j _
    ring
  · rw [g.startSpeed,Arc.H,g.innerAxes h _ _ _ _ (by intro j hj; simp [hj]) (by simp)]
    apply congrArg
    apply Finset.sum_congr rfl
    intro j _
    ring

def claim_59 : Prop :=
  ∀ (m n r : ℕ) (g : Arc m r) (f : Arc n r), n ≤ m → g.valid → f.valid →
    fSq g.H = m*((∑ j,(g.θ j*sin (g.θ j))^2) + (∑ j,(g.θ j*cos (g.θ j))^2)) ∧
    fSq g.H = m*vSq g.θ ∧
    fSq g.H/m + fSq f.H/n = vSq g.θ + vSq f.θ

theorem prove_claim_59 : claim_59 := by
  intro m n r g f _ a b
  have mp : (m:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt a.1)
  have np : (n:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt b.1)
  rw [g.sqH a,f.sqH b,mul_div_cancel_left₀ _ mp,mul_div_cancel_left₀ _ np]
  refine ⟨?_,rfl,rfl⟩
  rw [← Finset.sum_add_distrib]
  apply congrArg
  apply Finset.sum_congr rfl
  intro j _
  linarith only [congrArg (fun x => (g.θ j)^2*x) (Real.sin_sq_add_cos_sq (g.θ j))]

private theorem vSqNN (w : GridV n) : 0 ≤ vSq w := Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem dispSq (g : Arc n r) (a : g.valid) :
    fSq g.D/n ≤ vSq g.θ := by
  have np : (n:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt a.1)
  rw [g.sqD a,mul_div_cancel_left₀ _ np]
  apply Finset.sum_le_sum
  intro j _
  have p := (g.angles a j).1
  have k := (g.angles a j).2
  have s := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ g.θ j/2 by linarith) (by linarith)
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.sin_le (show 0 ≤ g.θ j/2 by linarith)]) 2

def claim_51 : Prop :=
  ∀ (m n r : ℕ) (g : Arc m r) (f : Arc n r), n ≤ m → g.valid → f.valid →
    (g.X 1 = g.U + g.E ∧ f.X 1 = f.U + f.E) ∧
    fSq g.D /m + fSq f.D/n ≤ 2*(vSq g.θ + vSq f.θ)

theorem prove_claim_51 : claim_51 := by
  intro m n r g f _ a b
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [← g.disp a,Arc.D, add_sub_cancel]
  · rw [← f.disp b,Arc.D, add_sub_cancel]
  · linarith only [dispSq g a,dispSq f b,vSqNN g.θ,vSqNN f.θ]

private theorem fSqNN (X : RMat n r) : 0 ≤ fSq X :=
  Finset.sum_nonneg fun i _ => vSqNN (X i)
private theorem fLenSq (X : RMat n r) : (fLen X)^2 = fSq X :=
  Real.sq_sqrt (fSqNN X)
private theorem fLenNN (X : RMat n r) : 0 ≤ fLen X := Real.sqrt_nonneg _
private theorem dotTranspose (X Y : RMat n r) : fDot Xᵀ Yᵀ = fDot X Y := by
  simp only [fDot,transpose_apply]
  rw [Finset.sum_comm]
private theorem sqTranspose (X : RMat n r) : fSq Xᵀ = fSq X := by
  rw [fSelf,dotTranspose,← fSelf]
private theorem dotSumSq (X Y : RMat n r) :
    fSq (X-Y) = fSq X - 2*fDot X Y + fSq Y := by
  simp only [fSq,vSq,fDot,Matrix.sub_apply,sub_sq,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
private theorem sqDiag (x : GridV r) : fSq (diagonal x) = vSq x := by
  simp [fSq,vSq,diagonal_apply]
private theorem sqScale (X : RMat n r) (a : ℝ) : fSq (a • X) = a^2*fSq X := by
  simp only [fSq,vSq,Matrix.smul_apply,smul_eq_mul,mul_pow, ← Finset.mul_sum]

private theorem dotLeft (X Y : RMat r n) {R : RMat r r} (p : rotM R) :
    fDot (R*X) (R*Y) = fDot X Y := by
  rw [← dotTranspose,transpose_mul,transpose_mul,dotRight _ _ (rotateTrans p),dotTranspose]

private theorem diagRotate (x : GridV r) {R : RMat r r} (p : rotM R) :
    fSq (makeM R x R) = vSq x := by
  rw [makeM,fSelf,dotRight _ _ (rotateTrans p),dotLeft _ _ p,← fSelf,sqDiag]

theorem Arc.crossMix (g : Arc n r) (h : g.valid) (a b : GridV r)
    (z : ∀ j, g.θ j = 0 → b j = 0) :
    g.Uᵀ * g.mix a b = (n:ℝ) • makeM g.R a g.R := by
  have s : g.Uᵀ * g.L * diagonal b = 0 := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.zero_apply]
    by_cases t : g.θ j = 0
    · rw [z j t,mul_zero]
    · rw [h.2.2.2.2.2.2.2 j t i,zero_mul]
  rw [Arc.mix,Arc.axes,Arc.A,← Matrix.mul_assoc,Matrix.mul_add,← Matrix.mul_assoc,
    ← Matrix.mul_assoc g.Uᵀ g.U,g.baseFrame h, ← Matrix.mul_assoc g.Uᵀ g.L,s,
    add_zero, Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.smul_mul,makeM]

private theorem sumSqVsSq (x : GridV r) (p : ∀ j,0 ≤ x j) :
    vSq x ≤ (∑ j, x j)^2 := by
  rw [pow_two, Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f:=x)
    (fun i _ => p i) (Finset.mem_univ j)) (p j)

private theorem sqNeg (X : RMat n r) : fSq (-X) = fSq X := by
  simp only [fSq,vSq,Matrix.neg_apply,neg_sq]

private theorem projectedH (g : Arc n r) (h : g.valid) :
    fLen (g.Uᵀ*g.H) = fLen (g.Uᵀ*(g.W-g.H)) ∧
    fLen (g.Uᵀ*g.H) ≤ n*vSq g.θ := by
  have z : g.Uᵀ*g.W = 0 := by
    rw [g.startSpeed,g.crossMix h _ _ (by simp)]
    simp [makeM,← Pi.zero_def]
  constructor
  · rw [Matrix.mul_sub,z,zero_sub,fLen,fLen,sqNeg]
  · have side : (0:ℝ) ≤ (n:ℝ)*vSq g.θ := mul_nonneg (Nat.cast_nonneg _) (vSqNN _)
    apply (Real.sqrt_le_iff.mpr ⟨side,?_⟩ : √(fSq (g.Uᵀ*g.H)) ≤ _)
    rw [Arc.H,g.crossMix h _ _ (by intro j hj; simp [hj]),sqScale,
      diagRotate _ (g.rot h),mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine le_trans ?_ (sumSqVsSq (fun j => (g.θ j)^2) (fun _ => sq_nonneg _))
    apply Finset.sum_le_sum
    intro j _
    rw [mul_pow,neg_sq,pow_two ((g.θ j)^2)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi
      (g.angles h j).1 (by linarith [(g.angles h j).2,pi_pos])) (Real.sin_le (g.angles h j).1) 2

def claim_63 : Prop :=
  ∀ (m n r : ℕ) (g : Arc m r) (f : Arc n r), n ≤ m → g.valid → f.valid →
    fLen (g.Uᵀ*g.H) = fLen (g.Uᵀ*(g.W-g.H)) ∧
    fLen (g.Uᵀ*g.H) ≤ m*(vSq g.θ + vSq f.θ) ∧
    fLen (f.Uᵀ*f.H) = fLen (f.Uᵀ*(f.W-f.H)) ∧
    fLen (f.Uᵀ*f.H) ≤ n*(vSq g.θ + vSq f.θ)

theorem prove_claim_63 : claim_63 := by
  intro m n r g f _ h k
  obtain ⟨a,x⟩ := projectedH g h
  obtain ⟨b,y⟩ := projectedH f k
  exact ⟨a,x.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (vSqNN _)) (Nat.cast_nonneg _)),
    b,y.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (vSqNN _)) (Nat.cast_nonneg _))⟩

noncomputable def halfWeights (g : Arc n r) : GridV r := fun j => 4*sin (g.θ j/2)^2

def dispEstimate (g : Arc n r) (δ C : ℝ) : Prop :=
  let w := fun j => cos (g.θ j)-1
  g.Uᵀ*g.D = (n:ℝ) • makeM g.R w g.R ∧
  fLen (g.Uᵀ*g.D) = n*√(vSq w) ∧
  n*√(vSq w) = (n:ℝ)/2*√(vSq (halfWeights g)) ∧
  (n:ℝ)/2*√(vSq (halfWeights g)) ≤ (n:ℝ)/2*∑ j,(2*sin (g.θ j/2))^2 ∧
  fSq g.D = (n:ℝ)*∑ j,(2*sin (g.θ j/2))^2 ∧
  fSq (g.Uᵀ*g.D) ≤ (fSq g.D)^2/4 ∧ (fSq g.D)^2/4 ≤ C*n*δ^2*fSq g.D

private theorem halfDiff (t : ℝ) : cos t-1 = -1/2*(4*sin (t/2)^2) := by
  have q := Real.cos_two_mul' (t/2)
  rw [show (2:ℝ)*(t/2)=t by ring] at q
  linarith only [q,Real.sin_sq_add_cos_sq (t/2)]

private theorem dispOne {g : Arc n r} {δ : ℝ} (p : g.valid) (h : vSq g.θ ≤ δ^2) :
    dispEstimate g δ (1/4) := by
  let w : GridV r := fun j => cos (g.θ j)-1
  have a : g.Uᵀ*g.D=(n:ℝ) • makeM g.R w g.R := by
    rw [g.disp p, Arc.E,g.crossMix p _ _ (by intro j hj; simp [hj])]
  have b : fLen (g.Uᵀ*g.D)=n*√(vSq w) := by
    rw [fLen,a,sqScale,diagRotate _ (g.rot p),Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg _)]
  have c : (n:ℝ)*√(vSq w)=(n:ℝ)/2*√(vSq (halfWeights g)) := by
    have eq : vSq w = (1/2:ℝ)^2*vSq (halfWeights g) := by
      rw [vSq,vSq,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [w,halfDiff,halfWeights]
      ring
    rw [eq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)]
    ring
  have s : (n:ℝ)/2 * √(vSq (halfWeights g)) ≤ (n:ℝ)/2*∑ j,(2*sin (g.θ j/2))^2 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have e : (∑ j,(2*sin (g.θ j/2))^2) = ∑ j,halfWeights g j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [halfWeights]; ring
    rw [e]
    have t (j) : 0 ≤ halfWeights g j := by unfold halfWeights;positivity
    exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg (fun j _ => t j),sumSqVsSq _ t⟩
  refine ⟨a,b,c,s,g.sqD p,?_,?_⟩
  · have j : fLen (g.Uᵀ*g.D) ≤ fSq g.D / 2 := by
      rw [b,c,g.sqD p]
      linarith only [s]
    have r := pow_le_pow_left₀ (fLenNN _) j 2
    rw [fLenSq] at r
    linarith only [r]
  · have np : (0:ℝ)<n := by exact_mod_cast p.1
    have k := (div_le_iff₀ np).mp ((dispSq g p).trans h)
    linarith only [mul_le_mul_of_nonneg_right k (fSqNN g.D)]

def claim_55 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m n r : ℕ) (g : Arc m r) (f : Arc n r) (δ : ℝ),
    n ≤ m → g.valid → f.valid → 0 ≤ δ → vSq g.θ + vSq f.θ ≤ δ^2 →
    dispEstimate g δ C ∧ dispEstimate f δ C

theorem prove_claim_55 : claim_55 := by
  refine ⟨1/4, by norm_num, ?_⟩
  intro m n r g f δ _ a b _ h
  exact ⟨dispOne a ((le_add_of_nonneg_right (vSqNN _)).trans h),
    dispOne b ((le_add_of_nonneg_left (vSqNN _)).trans h)⟩

private theorem dotTrace (X Y : RMat n r) : fDot X Y = (Xᵀ * Y).trace := by
  rw [fDot,Finset.sum_comm]
  simp only [Matrix.trace,Matrix.diag_apply, Matrix.mul_apply,transpose_apply]

private theorem dotFlip (X Y : RMat n r) : fDot X Y = fDot Y X := by
  simp only [fDot, mul_comm]

private theorem dotL (X : RMat m r) (A : RMat r n) (Y : RMat m n) :
    fDot (X*A) Y = fDot A (Xᵀ*Y) := by
  rw [dotTrace,dotTrace,transpose_mul,Matrix.mul_assoc]

private theorem dotR (X : RMat m r) (A : RMat r n) (Y : RMat m n) :
    fDot (X*A) Y = fDot X (Y*Aᵀ) := by
  rw [← dotTranspose,transpose_mul,dotL,← transpose_mul,dotTranspose]

private theorem dotWeight (X Y : RMat n r) (t : ℝ) :
    fDot (t • X) Y = t * fDot X Y := by
  simp only [fDot,Matrix.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]

private theorem dotMinus (X Y Z : RMat n r) :
    fDot X (Y-Z) = fDot X Y - fDot X Z := by
  simp only [fDot,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]

private theorem frameSq {X : RMat n r} (h : frame X) : fSq X = (n:ℝ)*r := by
  rw [fSelf,dotTrace,h]
  simp

private theorem frameMult {X : RMat m r} (h : frame X) (A : RMat r n) :
    fSq (X*A) = m*fSq A := by
  rw [fSelf,dotL,← Matrix.mul_assoc,h,Matrix.smul_mul,Matrix.one_mul,dotFlip,
    dotWeight,← fSelf]

private theorem projectionGram (X Y : RMat n r) :
    fDot (X*Xᵀ) (Y*Yᵀ) = fSq (Xᵀ*Y) := by
  rw [dotL,← Matrix.mul_assoc,dotFlip,dotR,transpose_transpose,← fSelf]

private theorem projectionDiff (X Y : RMat n r) (h : frame X) (k : frame Y) :
    fSq (X*Xᵀ-Y*Yᵀ) = 2*((n:ℝ)^2*r-fSq (Xᵀ*Y)) := by
  rw [dotSumSq,projectionGram,frameMult h,frameMult k,
    sqTranspose,sqTranspose,frameSq h,frameSq k]
  ring

noncomputable def bestA (V Y : RMat n r) := (1/(n:ℝ)) • (Yᵀ * V)

private theorem projectMin {V Y : RMat n r} (a : 0 < n) (y : frame Y) (B : RMat r r) :
    fSq (V-Y*bestA V Y) ≤ fSq (V-Y*B) := by
  let A := bestA V Y
  have p : (n:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt a)
  have e : Yᵀ*(V-Y*A) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, y, Matrix.smul_mul, Matrix.one_mul]
    unfold A bestA
    rw [smul_smul, mul_one_div_cancel p, one_smul,sub_self]
  have s : fDot (V-Y*A) (Y*(B-A)) = 0 := by
    rw [dotFlip,dotL,e];simp [fDot]
  have t : V-Y*B = V-Y*A-Y*(B-A) := by rw [Matrix.mul_sub];abel
  rw [t,dotSumSq (V-Y*A) _,s,mul_zero,sub_zero]
  exact le_add_of_nonneg_right (fSqNN _)

private theorem projectSq {V Y : RMat n r} (a : 0 < n) (v : frame V) (y : frame Y) :
    fSq (V*Vᵀ-Y*Yᵀ) = 2*n*fSq (V-Y*bestA V Y) := by
  have p : (n:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt a)
  rw [projectionDiff V Y v y, dotSumSq,frameSq v,frameMult y,dotFlip V,dotL,bestA,
    dotWeight,← fSelf,sqScale, ← sqTranspose (Yᵀ*V),transpose_mul,transpose_transpose]
  field_simp
  ring

def claim_78 : Prop :=
  ∀ (n r : ℕ) (V Y : RMat n r), 0 < n → 0 < r → r ≤ n → frame V → frame Y →
    dProj V Y = fLen (V-Y*bestA V Y) / √(n:ℝ) ∧
    ∀ A : RMat r r, fLen (V-Y*bestA V Y) ≤ fLen (V-Y*A)

theorem prove_claim_78 : claim_78 := by
  intro n r V Y a _ _ v y
  constructor
  · have p : (0:ℝ) < n := by exact_mod_cast a
    rw [dProj,fLen,projectSq a v y,Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),fLen]
    field_simp
    rw [Real.sq_sqrt p.le,mul_comm]
  · intro B
    exact Real.sqrt_le_sqrt (projectMin a y B)

noncomputable def dInv (x : GridV r) := diagonal fun j => (x j)⁻¹
private theorem invSelfT (x : GridV r) : (dInv x)ᵀ = dInv x := by simp [dInv]
private theorem invProd (x : GridV r) (p : ∀ i, 0 < x i) :
    dInv x * diagonal x = 1 := by
  ext i j
  rw [dInv, Matrix.mul_diagonal,diagonal_apply,Matrix.one_apply]
  split
  · subst j;exact inv_mul_cancel₀ (p i).ne'
  · exact zero_mul _

def claim_80 : Prop :=
  ∀ (m n r : ℕ) (U : RMat m r) (s : GridV r) (B : RMat n r) (b : ℝ),
    sizeOK m n r → frame U → 0 < b → (∀ j, b ≤ s j) →
    let D := dInv s
    let q := trace (B*D*Uᵀ*U*D*Bᵀ)
    let p := (m:ℝ)*trace (Bᵀ*B*(D*D))
    fSq (U*D*Bᵀ) = q ∧ q = p ∧ p ≤ m*(b⁻¹)^2*fSq B

theorem prove_claim_80 : claim_80 := by
  intro m n r U s B b _ h hp hb
  let D := dInv s
  have t : fSq (U*D*Bᵀ) = trace (B*D*Uᵀ*U*D*Bᵀ) := by
    rw [fSelf,dotTrace]
    simp only [transpose_mul,transpose_transpose,D,invSelfT, Matrix.mul_assoc]
  have q : trace (B*D*Uᵀ*U*D*Bᵀ) = m*trace (Bᵀ*B*(D*D)) := by
    rw [Matrix.mul_assoc (B*D) Uᵀ,h,Matrix.mul_smul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,
      Matrix.trace_mul_comm (B*D*D) Bᵀ]
    simp only [Matrix.mul_assoc]
  refine ⟨t,q,?_⟩
  change (m:ℝ)*trace (Bᵀ*B*(D*D)) ≤ _
  rw [← q,← t,Matrix.mul_assoc,frameMult h, ← sqTranspose (D*Bᵀ),
    transpose_mul, transpose_transpose,invSelfT,mul_assoc (m:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold fSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [vSq,vSq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [dInv,Matrix.mul_diagonal,mul_pow,mul_comm ((B i j)^2)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr
    (hp.le.trans (hb j))) (by simpa only [one_div] using one_div_le_one_div_of_le hp (hb j)) 2) (sq_nonneg _)

private theorem dotCs (X Y : RMat m n) : fDot X Y ≤ fLen X*fLen Y := by
  let v : Fin m × Fin n → ℝ := fun t => X t.1 t.2
  let w : Fin m × Fin n → ℝ := fun t => Y t.1 t.2
  have z := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  simp only [Fintype.sum_prod_type,v,w] at z
  have s : (fDot X Y)^2 ≤ (fLen X*fLen Y)^2 := by
    rw [mul_pow,fLenSq,fLenSq]
    exact z
  exact le_of_sq_le_sq s (mul_nonneg (fLenNN _) (fLenNN _))

noncomputable def frobRange (m n : ℕ) (f : RMat m n → ℝ) : Set ℝ :=
  {a | ∃ B : RMat m n, fLen B ≤ 1 ∧ a=f B}

private theorem greatestF (X : RMat m n) :
    IsGreatest (frobRange m n fun B => fDot B X) (fLen X) := by
  constructor
  · by_cases q : fLen X = 0
    · exact ⟨0,by norm_num [fLen,fSq,vSq],by simp [q,fDot]⟩
    · have p := lt_of_le_of_ne (fLenNN X) (Ne.symm q)
      refine ⟨(fLen X)⁻¹ • X,?_,?_⟩
      · have e : fSq ((fLen X)⁻¹ • X)=1 := by
          rw [sqScale,← fLenSq,← mul_pow,inv_mul_cancel₀ q,one_pow]
        rw [fLen,e,Real.sqrt_one]
      · change fLen X = fDot ((fLen X)⁻¹ • X) X
        rw [dotWeight,← fSelf,← fLenSq]
        field_simp
  · rintro a ⟨B,b,rfl⟩
    exact (dotCs B X).trans (mul_le_of_le_one_left (fLenNN _) b)

noncomputable def trialA (s : GridV r) (U X : RMat m r) (S : RMat r r) :=
  (1/(m:ℝ)) • (Sᵀ*Xᵀ*U*dInv s)
noncomputable def remF (U : RMat m r) (s : GridV r) (V : RMat n r)
    (X : RMat m r) (S : RMat r r) (Y : RMat n r) := makeM U s V-X*S*Yᵀ

private theorem transResidual {U : RMat m r} {s : GridV r} {V : RMat n r}
    (p : sourceFactors U s V) (X : RMat m r) (S : RMat r r) (Y : RMat n r) :
    (V-Y*trialA s U X S)ᵀ =
      (1/(m:ℝ)) • (dInv s * Uᵀ * remF U s V X S Y) := by
  have mp : (m:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (p.1.1.1.trans_le p.1.1.2))
  have a : dInv s * Uᵀ * (U*diagonal s*Vᵀ) = (m:ℝ) • Vᵀ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (dInv s) Uᵀ,
      p.2.1,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,invProd s p.2.2.2.2,Matrix.smul_mul,Matrix.one_mul]
  rw [remF,makeM,Matrix.mul_sub,a,smul_sub,smul_smul,one_div,
    inv_mul_cancel₀ mp,one_smul,trialA,transpose_sub,transpose_mul,transpose_smul]
  simp only [transpose_mul,transpose_transpose,invSelfT,Matrix.smul_mul,Matrix.mul_assoc,one_div]

def claim_79 : Prop :=
  ∀ (m n r : ℕ) (U : RMat m r) (s : GridV r) (V : RMat n r)
    (X : RMat m r) (S : RMat r r) (Y : RMat n r),
    sourceFactors U s V → frame X → frame Y →
    let R := remF U s V X S Y
    let D := dInv s
    let T := V-Y*trialA s U X S
    let b := (1/(m:ℝ)) • (D*Uᵀ*R)
    let h := sSup (frobRange n r fun B => fDot B T)
    let j := sSup (frobRange n r fun B => fDot Bᵀ b)
    let q := (1/(m:ℝ))*sSup (frobRange n r fun B => fDot (U*D*Bᵀ) R)
    let z := (1/(m:ℝ))*sSup (frobRange n r fun B => fLen (U*D*Bᵀ)*fLen R)
    fLen T=h ∧ h=j ∧ j=q ∧ q ≤ z

theorem prove_claim_79 : claim_79 := by
  intro m n r U s V X S Y p _ _
  let T := V-Y*trialA s U X S
  let R := remF U s V X S Y
  let D := dInv s
  let g := fun B : RMat n r => fDot (U*D*Bᵀ) R
  let h := fun B : RMat n r => fLen (U*D*Bᵀ)*fLen R
  let a := 1/(m:ℝ)
  have mp : (0:ℝ) < m := by exact_mod_cast p.1.1.1.trans_le p.1.1.2
  have ap : 0 < a := by unfold a; positivity
  have b : a • (D*Uᵀ*R) = Tᵀ := (transResidual p X S Y).symm
  have e : (fun B : RMat n r => fDot Bᵀ (a • (D*Uᵀ*R))) = (fun B => fDot B T) := by
    funext B
    rw [b,dotTranspose]
  have u (B : RMat n r) : fDot B T = a * g B := by
    rw [← dotTranspose,← b,dotFlip,dotWeight,dotFlip]
    unfold g D
    rw [dotL,transpose_mul,invSelfT]
  obtain ⟨⟨B,t,bx⟩,r0⟩ := greatestF T
  change fLen T = fDot B T at bx
  have gt : IsGreatest (frobRange n r g) (g B) := by
    refine ⟨⟨B,t,rfl⟩,?_⟩
    rintro x ⟨A,k,rfl⟩
    apply le_of_mul_le_mul_left _ ap
    rw [← u,← u,← bx]
    exact r0 ⟨A,k,rfl⟩
  have bb : BddAbove (frobRange n r h) := by
    let j : Fin r := ⟨r-1,by have := p.1.2.1;omega⟩
    let l := s j
    have hp : 0 < l := p.2.2.2.2 j
    have lo : ∀ i, l ≤ s i := by
      intro i
      exact p.2.2.2.1 (show i ≤ j by change i.val ≤ r-1;omega)
    refine ⟨√(m*(l⁻¹)^2)*fLen R,?_⟩
    rintro x ⟨A,k,rfl⟩
    apply mul_le_mul_of_nonneg_right _ (fLenNN R)
    apply Real.sqrt_le_sqrt
    obtain ⟨a1,a2,a3⟩ := prove_claim_80 m n r U s A l p.1 p.2.1 hp lo
    have c : fSq A ≤ 1 := by
      simpa only [fLenSq,one_pow] using pow_le_pow_left₀ (fLenNN A) k 2
    exact a1.le.trans (a2.le.trans (a3.trans (mul_le_of_le_one_right (by positivity) c)))
  have z := le_csSup bb (show h B ∈ frobRange n r h from ⟨B,t,rfl⟩)
  refine ⟨(greatestF T).csSup_eq.symm,?_,?_,?_⟩
  · exact congrArg (fun v => sSup (frobRange n r v)) e.symm
  · change sSup (frobRange n r fun B => fDot Bᵀ (a • (D*Uᵀ*R))) = a*sSup (frobRange n r g)
    rw [e,(greatestF T).csSup_eq,gt.csSup_eq,bx,u]
  · change a*sSup (frobRange n r g) ≤ a*sSup (frobRange n r h)
    rw [gt.csSup_eq]
    exact mul_le_mul_of_nonneg_left ((dotCs _ _).trans z) ap.le

private theorem unitRows {Q : RMat r r} (p : rotM Q) (i : Fin r) :
    vSq (Q i) = 1 := by
  rw [vSelf,p.2,Matrix.one_apply_eq]

private theorem rowCrossLe {A B : RMat r r} (p : rotM A) (q : rotM B)
    (i : Fin r) : (∑ j,A i j * B i j) ≤ 1 := by
  have s := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (B i)
  change _ ≤ vSq (A i)*vSq (B i) at s
  rw [unitRows p,unitRows q] at s
  nlinarith only [s,sq_nonneg ((∑ j,A i j * B i j)-1)]

private theorem rotFrame {X : RMat n r} (h : frame X) {P : RMat r r} (p : rotM P) :
    frame (X*P) := by
  unfold frame
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᵀ,h,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_smul,p.1]

private theorem principalCross {X Y : RMat n r} {P Q : RMat r r} {w : GridV r}
    (e : Xᵀ*Y = (n:ℝ) • makeM P (fun j => cos (w j)) Q) (A B : RMat r r) :
    fDot (X*A) (Y*B) =
      n * ∑ i, cos (w i) * ∑ j, (Pᵀ*A) i j * (Qᵀ*B) i j := by
  rw [dotL,← Matrix.mul_assoc,e,makeM,Matrix.smul_mul,dotFlip,dotWeight,dotFlip,
    Matrix.mul_assoc P _ Qᵀ,Matrix.mul_assoc,Matrix.mul_assoc (diagonal _),
    dotFlip,dotL,dotFlip]
  apply congrArg
  rw [fDot]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.diagonal_mul]
  ring

private theorem chordShort {X Y : RMat n r} {P Q : RMat r r} {w : GridV r}
    (h : frame X) (k : frame Y) (p : rotM P) (q : rotM Q)
    (b : ∀ j, -(π/2) ≤ w j ∧ w j ≤ π/2)
    (e : Xᵀ*Y = (n:ℝ) • makeM P (fun j => cos (w j)) Q) :
    IsLeast (chords X Y) (fLen (X*P - Y*Q)) ∧
    fSq (X*P-Y*Q) = n * ∑ i,(2*sin (w i/2))^2 := by
  have same : fDot (X*P) (Y*Q)=n*∑ i,cos (w i) := by
    rw [principalCross e P Q,p.1,q.1]
    simp [Matrix.one_apply]
  have min : IsLeast (chords X Y) (fLen (X*P - Y*Q)) := by
    refine ⟨⟨P,Q,p,q,rfl⟩,?_⟩
    rintro z ⟨A,B,a,c,rfl⟩
    apply Real.sqrt_le_sqrt
    rw [dotSumSq,dotSumSq,frameSq (rotFrame h p),frameSq (rotFrame k q),
      frameSq (rotFrame h a),frameSq (rotFrame k c),same,principalCross e A B]
    have le : (∑ i, cos (w i) * ∑ j, (Pᵀ*A) i j * (Qᵀ*B) i j) ≤ ∑ i, cos (w i) := by
      refine Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right
        (Real.cos_nonneg_of_mem_Icc (b i)) ?_)
      exact rowCrossLe (rotProd (rotateTrans p) a) (rotProd (rotateTrans q) c) i
    linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  refine ⟨min,?_⟩
  have eq : (∑ i, (2*sin (w i/2))^2) = ∑ i, (2-2*cos (w i)) := by
    apply Finset.sum_congr rfl
    intro i _
    linarith only [halfDiff (w i)]
  rw [dotSumSq,frameSq (rotFrame h p),frameSq (rotFrame k q),same,eq,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum]
  ring

private theorem projAngle {X Y : RMat n r} {P Q : RMat r r} {w : GridV r}
    (a : 0<n) (h : frame X) (k : frame Y) (p : rotM P) (q : rotM Q)
    (e : Xᵀ*Y = (n:ℝ) • makeM P (fun j => cos (w j)) Q) :
    dProj X Y ^ 2 = ∑ i, (sin (w i))^2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast a
  have e1 : fSq (makeM P (fun j => cos (w j)) Q) = ∑ i, cos (w i)^2 := by
    rw [makeM,fSelf,dotRight _ _ (rotateTrans q),dotLeft _ _ p,← fSelf,sqDiag]; rfl
  have e2 : (∑ i, sin (w i)^2) + (∑ i, cos (w i)^2) = (r:ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp only [Real.sin_sq_add_cos_sq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [dProj,div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),fLenSq,
    projectionDiff X Y h k,e,sqScale,e1]
  field_simp
  linarith only [e2]

private theorem chordAngleOne (z : ℝ) (p : -(π/2) ≤ z ∧ z ≤ π/2) :
    (1/π)^2*z^2 ≤ (1/√2)^2*(2*sin (z/2))^2 ∧
    (1/√2)^2*(2*sin (z/2))^2 ≤ sin z^2 ∧
    sin z^2 ≤ (2*sin (z/2))^2 ∧ (2*sin (z/2))^2 ≤ z^2 := by
  have aux (x : ℝ) (h : 0 ≤ x) (k : x ≤ π/2) :
      (1/π)^2*x^2 ≤ (1/√2)^2*(2*sin (x/2))^2 ∧
      (1/√2)^2*(2*sin (x/2))^2 ≤ sin x^2 ∧
      sin x^2 ≤ (2*sin (x/2))^2 ∧ (2*sin (x/2))^2 ≤ x^2 := by
    obtain ⟨a,b,c⟩ := prove_claim_75 x h k
    have eq : (1/√2)^2 * (2*sin (x/2))^2 = (√2*sin (x/2))^2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      ring
    have v := Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤ x/2 by linarith) (by linarith)
    rw [eq,← mul_pow]
    exact ⟨pow_le_pow_left₀ (by positivity) a 2, pow_le_pow_left₀ (by positivity) b 2,
      pow_le_pow_left₀ (by linarith [mul_nonneg (Real.sqrt_nonneg 2) v]) c 2,
      pow_le_pow_left₀ (by positivity) (by linarith [Real.sin_le (show 0 ≤ x/2 by linarith)]) 2⟩
  rcases le_total 0 z with h|h
  · exact aux z h p.2
  · simpa only [neg_sq,neg_div,Real.sin_neg,mul_neg] using aux (-z) (by linarith) (by linarith [p.1])

theorem prove_claim_10 : claim_10 := by
  rintro n r X Y w a _ _ h k ⟨b,P,Q,p,q,e⟩
  obtain ⟨t,u⟩ := chordShort h k p q b e
  have eq : dChord X Y ^ 2 = ∑ i, (2*sin (w i/2))^2 := by
    have np : (n:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt a
    rw [dChord,t.csInf_eq,div_pow,fLenSq,u,Real.sq_sqrt (Nat.cast_nonneg _),
      mul_div_cancel_left₀ _ np]
  have ef := projAngle a h k p q e
  have c₀ : 0 ≤ dChord X Y := by
    rw [dChord,t.csInf_eq]
    exact div_nonneg (fLenNN _) (Real.sqrt_nonneg _)
  have p₀ : 0 ≤ dProj X Y := div_nonneg (fLenNN _) (by positivity)
  have w₀ := vSqNN w
  have le (i) := chordAngleOne (w i) (b i)
  refine ⟨le_of_sq_le_sq ?_ (by positivity),le_of_sq_le_sq ?_ p₀,le_of_sq_le_sq ?_ c₀,
    le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)⟩
  · rw [mul_pow,mul_pow,eq,Real.sq_sqrt w₀,vSq,Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => (le i).1)
  · rw [mul_pow,eq,ef,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => (le i).2.1)
  · rw [eq,ef]
    exact Finset.sum_le_sum (fun i _ => (le i).2.2.1)
  · rw [eq,Real.sq_sqrt w₀]
    exact Finset.sum_le_sum (fun i _ => (le i).2.2.2)

def vectorBall (x : GridV n) := vSq x ≤ 1
def mesh (Δ : ℝ) (x : GridV n) := vectorBall x ∧
  ∀ i, ∃ k : ℤ, x i = (Δ/√(n:ℝ))*(k:ℝ)
noncomputable def bip (x : GridV m) (M : RMat m n) (y : GridV n) :=
  ∑ i, ∑ j, x i * M i j * y j
noncomputable def meshIndex (n : ℕ) (Δ : ℝ) : Set (GridV n) := {x | mesh Δ x}

def claim_5 : Prop :=
  ∀ (m n : ℕ) (R : RMat m n) (B Δ : ℝ), dimOK m n → 0 < Δ → Δ < 1 →
    (∀ x y, mesh Δ x → mesh Δ y → |bip x R y| ≤ B) →
    ∀ x y, vectorBall x → vectorBall y → |bip x R y| ≤ ((1-Δ)^2)⁻¹*B

def claim_37 : Prop :=
  ∀ (m : ℕ) (Δ : ℝ), 0 < m → 0 < Δ → Δ < 1 →
    (meshIndex m Δ).Finite ∧ ((meshIndex m Δ).ncard : ℝ) ≤ (10/Δ)^m

private theorem roundOne (z d : ℝ) (p : 0 < d) :
    ∃ k : ℤ, |d*k| ≤ |z| ∧ |z-d*k| ≤ d := by
  have up (w : ℝ) (q : 0 ≤ w) : ∃ k : ℤ, 0 ≤ d*k ∧ d*k ≤ w ∧ w-d*k ≤ d := by
    let i := ⌊w/d⌋
    have a : 0 ≤ i := Int.floor_nonneg.mpr (div_nonneg q p.le)
    have b := (le_div_iff₀ p).mp (Int.floor_le (w/d))
    have c := (div_lt_iff₀ p).mp (Int.lt_floor_add_one (w/d))
    refine ⟨i,by positivity,?_,?_⟩
    · unfold i; linarith
    · unfold i; linarith
  rcases le_total 0 z with h|h
  · obtain ⟨k,a,b,c⟩ := up z h
    refine ⟨k,?_,?_⟩
    · rwa [abs_of_nonneg a,abs_of_nonneg h]
    · rwa [abs_of_nonneg (sub_nonneg.mpr b)]
  · obtain ⟨k,a,b,c⟩ := up (-z) (neg_nonneg.mpr h)
    refine ⟨-k,?_,?_⟩
    · rwa [Int.cast_neg,mul_neg,abs_neg,abs_of_nonneg a,abs_of_nonpos h]
    · rw [Int.cast_neg,mul_neg,abs_of_nonpos (by linarith)]
      linarith

private theorem meshRound {Δ : ℝ} (p : 0 < Δ) (a : 0 < n) (x : GridV n)
    (h : vectorBall x) :
    ∃ v z : GridV n, mesh Δ v ∧ vectorBall z ∧ ∀ i, x i = v i+Δ*z i := by
  have np : 0 < (n:ℝ) := by exact_mod_cast a
  let d := Δ/√(n:ℝ)
  have dp : 0 < d := by unfold d; positivity
  choose k u hk using fun i => roundOne (x i) d dp
  let v := fun i => d*(k i:ℝ)
  let z := fun i => (x i-v i)/Δ
  refine ⟨v,z,⟨?_,fun i => ⟨k i,rfl⟩⟩,?_,?_⟩
  · refine le_trans ?_ h
    exact Finset.sum_le_sum fun i _ => sq_le_sq.mpr (u i)
  · calc
      vSq z ≤ ∑ _i : Fin n, (1/√(n:ℝ))^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply sq_le_sq.mpr
        rw [abs_of_nonneg (by positivity : 0 ≤ 1/√(n:ℝ))]
        unfold z
        rw [abs_div, abs_of_pos p, div_le_iff₀ p]
        exact (hk i).trans (by unfold d; rw [one_div,mul_comm,div_eq_mul_inv])
      _ = 1 := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,one_pow,Real.sq_sqrt np.le]
        field_simp
  · intro i
    unfold z
    field_simp
    ring

private theorem formMesh {d : ℝ} (p : 0 < d) (q : d < 1) (a : 0 < n)
    (c : GridV n) (B : ℝ)
    (t : ∀ x, mesh d x → |∑ i, x i * c i| ≤ B)
    (x : GridV n) (h : vectorBall x) :
    |∑ i, x i * c i| ≤ B/(1-d) := by
  let T : Set ℝ := {v | ∃ y : GridV n, vectorBall y ∧ v=|∑ i, y i*c i|}
  have i : T.Nonempty := ⟨_,x,h,rfl⟩
  have j : BddAbove T := by
    refine ⟨lOne c,?_⟩
    rintro _ ⟨y,w,rfl⟩
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro k _
    have le : y k ^ 2 ≤ 1 :=
      (Finset.single_le_sum (f:=fun l => y l ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ k)).trans w
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (le_of_sq_le_sq (by simpa only [sq_abs,one_pow] using le) zero_le_one)
  have eq : sSup T ≤ B+d*sSup T := by
    apply csSup_le i
    rintro v ⟨y,w,rfl⟩
    obtain ⟨z,u,vz,vu,ew⟩ := meshRound p a y w
    have zu := le_csSup j (show |∑ i,u i * c i| ∈ T from ⟨u,vu,rfl⟩)
    simp only [ew,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
    refine (abs_add_le _ _).trans (add_le_add (t z vz) ?_)
    rw [abs_mul,abs_of_pos p]
    exact mul_le_mul_of_nonneg_left zu p.le
  exact (le_csSup j (show |∑ i,x i*c i| ∈ T from ⟨x,h,rfl⟩)).trans
    ((le_div_iff₀ (by linarith : 0 < 1-d)).mpr (by linarith only [eq]))

theorem prove_claim_5 : claim_5 := by
  intro m n R B d nd p q t x y hx hy
  have a (u : GridV m) (v : GridV n) :
      bip u R v = ∑ i,u i * ∑ j, R i j * v j := by
    simp only [bip,Finset.mul_sum,mul_assoc]
  have b (v : GridV n) : bip x R v = ∑ j,v j * ∑ i,x i * R i j := by
    rw [bip,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have z (v : GridV n) (h : mesh d v) : |∑ j,v j * ∑ i,x i * R i j| ≤ B/(1-d) := by
    rw [← b,a]
    exact formMesh p q (nd.1.trans_le nd.2) (fun i => ∑ j,R i j*v j) B
      (fun u f => by rw [← a]; exact t u v f h) x hx
  rw [b]
  have f := formMesh p q nd.1 (fun j => ∑ i,x i*R i j) _ z y hy
  exact f.trans_eq (by rw [← inv_pow]; simp only [div_eq_mul_inv]; ring)

private theorem bernTotal (m n : ℕ) (p : ℝ) : ∑ E : Obs m n, bernW p E = 1 := by
  have q := Fintype.prod_add (fun _ : Fin m × Fin n => p) (fun _ => 1-p)
  simpa [bernW,Finset.card_compl] using q.symm

private theorem bernMarginal (p : ℝ) (e : Fin m × Fin n) :
    (∑ E : Obs m n, if e ∈ E then bernW p E else 0) = p := by
  let f := fun _ : Fin m × Fin n => p
  let g := fun j : Fin m × Fin n => if j=e then (0:ℝ) else 1-p
  have q : (∏ j, (f j + g j)) = p := by
    rw [Finset.prod_eq_single e]
    · simp [f,g]
    · intro j _ h
      simp [f,g,h]
    · simp
  rw [Fintype.prod_add] at q
  refine Eq.trans ?_ q
  apply Finset.sum_congr rfl
  intro E _
  by_cases t : e ∈ E
  · have b : (∏ j ∈ Eᶜ,g j) = ∏ _j ∈ Eᶜ, (1-p) := by
      apply Finset.prod_congr rfl
      intro j h
      exact if_neg (show j ≠ e by intro e1;subst j;exact Finset.mem_compl.mp h t)
    rw [if_pos t,b]
    simp [f,bernW,Finset.card_compl]
  · rw [if_neg t,Finset.prod_eq_zero (Finset.mem_compl.mpr t) (show g e = 0 by simp [g]),mul_zero]

private theorem bernMass (p : ℝ) (x : Fin m × Fin n → ℝ) :
    avgInd m n p (fun E => ∑ e ∈ E,x e) = p*∑ e,x e := by
  have u (E : Obs m n) :
      (∑ e ∈ E,x e) = ∑ e, if e ∈ E then x e else 0 := by
    rw [← Finset.sum_filter];simp
  simp only [avgInd,u,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have a := congrArg (fun q => q*x e) (bernMarginal p e)
  simpa only [Finset.sum_mul,ite_mul,mul_ite,Finset.mem_univ,if_true,zero_mul,mul_zero] using a

abbrev EdgeM (m n : ℕ) := Fin m × Fin n
noncomputable def joint (x : GridV m) (M : RMat m n) (y : GridV n) (e : EdgeM m n) :=
  x e.1 * M e.1 e.2 * y e.2
noncomputable def cutLevel (m n : ℕ) (b ε : ℝ) := b * √(ε/((m:ℝ)*n))
def lightP (x : GridV m) (M : RMat m n) (y : GridV n) (b ε : ℝ) (e : EdgeM m n) :=
  |joint x M y e| ≤ cutLevel m n b ε
noncomputable def ltPart (x : GridV m) (M : RMat m n) (y : GridV n) (b ε : ℝ) (e : EdgeM m n) :=
  if lightP x M y b ε e then joint x M y e else 0
noncomputable def edgePr (m n : ℕ) (ε : ℝ) := ε / √((m:ℝ)*n)
noncomputable def zLight (x : GridV m) (M : RMat m n) (y : GridV n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) (b ε : ℝ) (E : Obs m n) :=
  (∑ e ∈ E, ltPart x (masked A B M) y b ε e) - edgePr m n ε * bip x M y
noncomputable def ltSum (x : GridV m) (M : RMat m n) (y : GridV n)
    (b ε : ℝ) (D : RMat m n) :=
  ∑ e, if lightP x M y b ε e then joint x D y e else 0
noncomputable def hvSum (x : GridV m) (M : RMat m n) (y : GridV n)
    (b ε : ℝ) (D : RMat m n) :=
  ∑ e, if lightP x M y b ε e then 0 else joint x D y e
def drawOK (m n : ℕ) (ε : ℝ) :=
  dimOK m n ∧ 0 < ε ∧ ε ≤ √((m:ℝ)*n)
def fewLost (A : Finset (Fin m)) (B : Finset (Fin n)) (δ : ℝ) :=
  0 ≤ δ ∧ (m:ℝ)*(1-δ) ≤ A.card ∧ (n:ℝ)*(1-δ) ≤ B.card
def ltData (x : GridV m) (M : RMat m n) (y : GridV n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) (b ε δ : ℝ) :=
  drawOK m n ε ∧ 0 < b ∧ capped M b ∧ vectorBall x ∧ vectorBall y ∧
    fewLost A B δ ∧ δ ≤ 1/(4*ε)

private theorem splitLT (x : GridV m) (M : RMat m n) (y : GridV n)
    (b ε : ℝ) (D : RMat m n) :
    bip x D y = ltSum x M y b ε D + hvSum x M y b ε D := by
  have a : bip x D y = ∑ e,joint x D y e := by rw [Fintype.sum_prod_type];rfl
  rw [ltSum,hvSum,← Finset.sum_add_distrib,a]
  apply Finset.sum_congr rfl
  intro i _
  simp only [joint]
  split <;> simp

private theorem bipSub (x : GridV m) (M : RMat m n) (y : GridV n)
    (t : ℝ) (D : RMat m n) :
    bip x (D-t • M) y = bip x D y - t*bip x M y := by
  simp only [bip,Matrix.sub_apply, Matrix.smul_apply,smul_eq_mul,mul_sub,sub_mul,
    Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def claim_31 : Prop :=
  ∀ (m n : ℕ) (x : GridV m) (M : RMat m n) (y : GridV n) (b ε : ℝ) (E : Obs m n),
    drawOK m n ε → 0<b → capped M b → vectorBall x → vectorBall y →
    let D := trimmed E M
    |bip x (D-edgePr m n ε • M) y| ≤
      |ltSum x M y b ε D - edgePr m n ε*bip x M y| + |hvSum x M y b ε D|

theorem prove_claim_31 : claim_31 := by
  intro m n x M y b ε E _ _ _ _ _
  dsimp only
  rw [bipSub,splitLT x M y b ε (trimmed E M),add_sub_right_comm]
  exact abs_add_le _ _

def claim_95 : Prop :=
  ∀ (m n : ℕ) (x : GridV m) (M : RMat m n) (y : GridV n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) (b ε : ℝ), drawOK m n ε → 0 < b →
    capped M b → vectorBall x → vectorBall y →
    avgInd m n (edgePr m n ε) (zLight x M y A B b ε) =
      edgePr m n ε*(ltSum x M y b ε (masked A B M)-bip x M y)

private theorem sameLT (x : GridV m) (M : RMat m n) (y : GridV n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) (b ε : ℝ) :
    ltSum x M y b ε (masked A B M) = ∑ e, ltPart x (masked A B M) y b ε e := by
  unfold ltSum
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  by_cases z : i ∈ A ∧ j ∈ B
  · simp [lightP,ltPart,joint,masked,z]
  · simp [ltPart,joint,masked,z]

theorem prove_claim_95 : claim_95 := by
  intro m n x M y A B b ε _ _ _ _ _
  let p := edgePr m n ε
  have a := bernMass p (ltPart x (masked A B M) y b ε)
  rw [sameLT, mul_sub]
  unfold avgInd zLight
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, bernTotal,one_mul]
  exact congrArg (fun t => t-p*bip x M y) a

private theorem productSq (x : GridV m) (y : GridV n) :
    (∑ e : EdgeM m n, (x e.1)^2 * (y e.2)^2) = vSq x*vSq y := by
  rw [Fintype.sum_prod_type,vSq,vSq,Finset.sum_mul]
  simp only [Finset.mul_sum]

private theorem jointBound (x : GridV m) (M : RMat m n) (y : GridV n) (b : ℝ)
    (u : vectorBall x) (v : vectorBall y) (h : capped M b) :
    (∑ e, (joint x M y e)^2) ≤ b^2 := by
  have q := mul_le_mul u v (show 0 ≤ vSq y from Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  calc
    _ ≤ ∑ e : EdgeM m n, b^2 * ((x e.1)^2 * (y e.2)^2) := by
      apply Finset.sum_le_sum
      intro e _
      have k : M e.1 e.2 ^2 ≤ b^2 := sq_le_sq.mpr ((h _ _).trans (le_abs_self _))
      rw [joint,mul_pow,mul_pow]
      linarith only [mul_le_mul_of_nonneg_right k (mul_nonneg (sq_nonneg (x e.1)) (sq_nonneg (y e.2)))]
    _ ≤ _ := by
      rw [← Finset.mul_sum, productSq]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left q (sq_nonneg b)

private theorem maskCap {M : RMat m n} {b : ℝ} (hp : 0 ≤ b)
    (A : Finset (Fin m)) (B : Finset (Fin n)) (h : capped M b) :
    capped (masked A B M) b := by
  intro i j
  simp only [masked,of_apply]
  split
  · exact h _ _
  · rwa [abs_zero]

def claim_33 : Prop :=
  ∀ (m n : ℕ) (x : GridV m) (M : RMat m n) (y : GridV n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) (b ε : ℝ), drawOK m n ε → 0 < b →
    capped M b → vectorBall x → vectorBall y →
    (∑ e, (ltPart x (masked A B M) y b ε e)^2) ≤ (∑ e, (joint x (masked A B M) y e)^2) ∧
      (∑ e, (joint x (masked A B M) y e)^2) ≤ b^2

theorem prove_claim_33 : claim_33 := by
  intro m n x M y A B b ε _ hb h u v
  refine ⟨?_,jointBound x _ y b u v (maskCap hb.le A B h)⟩
  apply Finset.sum_le_sum
  intro e _
  unfold ltPart
  split
  · exact le_rfl
  · simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (joint x (masked A B M) y e)

noncomputable def lambdaLight (m n : ℕ) (b ε : ℝ) := √((m:ℝ)*n)/(2*b*√ε)
private theorem sizeRoot {m n : ℕ} (h : dimOK m n) : 0 < √((m:ℝ)*n) := by
  have p := h.1
  have q := p.trans_le h.2
  positivity

def claim_34 : Prop :=
  ∀ (m n : ℕ) (x : GridV m) (M : RMat m n) (y : GridV n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) (b ε : ℝ), drawOK m n ε → 0 < b →
    capped M b → vectorBall x → vectorBall y → ∀ e,
    let t := lambdaLight m n b ε * ltPart x (masked A B M) y b ε e
    |t| ≤ 1/2 ∧ exp t - 1 ≤ t+2*t^2

theorem prove_claim_34 : claim_34 := by
  intro m n x M y A B b ε d p _ _ _ e
  have ep := d.2.1
  have np := sizeRoot d.1
  have l : 0 < lambdaLight m n b ε := by unfold lambdaLight; positivity
  have z : |lambdaLight m n b ε * ltPart x (masked A B M) y b ε e| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos l]
    unfold ltPart
    split
    · rename_i h
      unfold lightP at h
      have i := mul_le_mul_of_nonneg_left h l.le
      apply le_trans i
      rw [lambdaLight, cutLevel,Real.sqrt_div ep.le]
      field_simp
      exact le_rfl
    · norm_num
  refine ⟨z,?_⟩
  have y1 := Real.abs_exp_sub_one_sub_id_le (z.trans (by norm_num))
  linarith only [(le_abs_self _).trans y1,sq_nonneg
    (lambdaLight m n b ε * ltPart x (masked A B M) y b ε e)]

def claim_35 : Prop :=
  ∀ (m n : ℕ) (x : GridV m) (M : RMat m n) (y : GridV n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) (b ε δ : ℝ),
    ltData x M y A B b ε δ →
    let p := edgePr m n ε
    let l := lambdaLight m n b ε
    let a := ltPart x (masked A B M) y b ε
    let Z := zLight x M y A B b ε
    let u := exp (p * ((∑ e, l * a e) + 2*∑ e,(l * a e)^2) - l*p*bip x M y)
    avgInd m n p (fun E => exp (l*Z E)) = u ∧
    u ≤ exp (l * avgInd m n p Z + √((m:ℝ)*n) / 2)

private theorem oneObs :
    (Finset.univ : Finset (Obs 1 1)) = {∅,{(0,0)}} := by
  ext E
  simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
  rcases E.eq_empty_or_nonempty with h | ⟨e,he⟩
  · exact Or.inl h
  · right
    ext u
    have a : u=e := Subsingleton.elim _ _
    have b : u=(0,0) := Subsingleton.elim _ _
    exact iff_of_true (a.symm ▸ he) (Finset.mem_singleton.mpr b)

theorem refute_claim_35 : ¬ claim_35 := by
  intro h
  let v : GridV 1 := fun _ => 1
  let M : RMat 1 1 := of fun _ _ => 1
  have d : ltData v M v Finset.univ Finset.univ 1 1 0 := by
    norm_num [ltData,drawOK,dimOK,capped,vectorBall,vSq,M,v,fewLost]
  have u := (h 1 1 v M v _ _ 1 1 0 d).1
  have a : ∀ e : EdgeM 1 1, ltPart v (masked Finset.univ Finset.univ M) v 1 1 e = 1 := by
    intro e
    rw [show e=(0,0) by exact Subsingleton.elim _ _]
    norm_num [ltPart,lightP,joint,masked,v,M,cutLevel]
  have z : bip v M v = 1 := by simp [bip,v,M]
  unfold avgInd at u
  rw [oneObs] at u
  simp only [zLight,a,z,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at u
  norm_num [edgePr,lambdaLight,bernW] at u
  exact (ne_of_lt (Real.one_lt_exp_iff.mpr (show (0:ℝ) < 1/2 by norm_num))) u

noncomputable def heavyQ (x : GridV m) (y : GridV n) (Q : Obs m n) (P : EdgeM m n → Prop) :=
  ∑ e ∈ Q, if P e then |x e.1 * y e.2| else 0

def claim_38 : Prop :=
  ∀ (m n : ℕ) (x : GridV m) (M : RMat m n) (y : GridV n) (b Δ : ℝ) (E : Obs m n),
    dimOK m n → 0 < E.card → 0 < Δ → Δ < 1 → 0 < b → capped M b → mesh Δ x → mesh Δ y →
    let ε := density m n E.card
    let c := √(ε/((m:ℝ)*n))
    let P := fun e => ¬lightP x M y b ε e
    let Q := textQ E
    (∀ e, P e → c ≤ |x e.1*y e.2|) ∧
    |hvSum x M y b ε (trimmed E M)| ≤ b*heavyQ x y Q P ∧
    b*heavyQ x y Q P ≤ b*heavyQ x y (Q∩E) (fun e => c ≤ |x e.1*y e.2|)

theorem refute_claim_38 : ¬ claim_38 := by
  intro ok
  let E : Obs 4 4 := Finset.univ
  let M : RMat 4 4 := of fun _ _ => 1
  let x : GridV 4 := fun i => if i=0 then 1 else 0
  have c : E.card=16 := by simp [E]
  have a : leftSet E = Finset.univ := by ext i; simp [leftSet,dRow,E]
  have b : rightSet E = Finset.univ := by ext i; simp [rightSet,dCol,E]
  have ee : textQ E = ∅ := by
    ext e
    simp [textQ,b,a]
  have d : trimmed E M=M := by
    ext i j
    rw [trimmed,kept,a,b]
    simp [E,sample]
  have s2 : √(4:ℝ)=2 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have s4 : √(16:ℝ)=4 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have eps : density 4 4 E.card = 4 := by rw [density,c];norm_num [s4]
  have t : cutLevel 4 4 1 4 = 1/2 := by
    norm_num [cutLevel,Real.sqrt_div (by norm_num : (0:ℝ) ≤ 4),s4,s2]
  have f : mesh (1/2) x := by
    refine ⟨by simp [x,vectorBall,vSq,ite_pow],?_⟩
    intro i
    by_cases h : i=0
    · exact ⟨4,by norm_num [x,h,s2]⟩
    · exact ⟨0,by norm_num [x,h]⟩
  have l : hvSum x M x 1 4 M = 1 := by
    have u (e : EdgeM 4 4) :
        (if lightP x M x 1 4 e then 0 else joint x M x e) =
        if e=(0,0) then (1:ℝ) else 0 := by
      obtain ⟨i,j⟩ := e
      by_cases hi : i=0 <;> by_cases hj : j=0 <;> norm_num [lightP,t,joint,x,M,hi,hj]
    simp only [hvSum,u]
    simp
  have z := (ok 4 4 x M x 1 (1/2) E ⟨by decide,le_rfl⟩ (by omega)
    (by norm_num) (by norm_num) one_pos (by intro i j;simp [M]) f f).2.1
  rw [ee,d,eps,l] at z
  norm_num [heavyQ] at z

noncomputable def heavAmt (x : GridV m) (M : RMat m n) (y : GridV n)
    (b ε : ℝ) (D : RMat m n) (e : EdgeM m n) :=
  if lightP x M y b ε e then (0:ℝ) else joint x D y e
noncomputable def hvQuot (z : ℝ) := if z=0 then (0:ℝ) else |z|^2/|z|

def claim_97 : Prop :=
  ∀ (m n : ℕ) (x : GridV m) (M : RMat m n) (y : GridV n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) (b ε : ℝ),
    drawOK m n ε → 0 < b → capped M b → vectorBall x → vectorBall y →
    let D := masked A B M
    let h := heavAmt x M y b ε D
    let k := (1/b)*√((m:ℝ)*n/ε)
    |hvSum x M y b ε D| ≤ ∑ e, hvQuot (h e) ∧
    (∑ e, hvQuot (h e)) ≤ k * (∑ e, |h e|^2) ∧
    k * (∑ e, |h e|^2) ≤ k * (∑ e, |joint x D y e|^2) ∧
    k * (∑ e, |joint x D y e|^2) ≤ b*√((m:ℝ)*n/ε)

private theorem hvAbs (z : ℝ) : hvQuot z = |z| := by
  by_cases h : z=0
  · simp [hvQuot,h]
  · rw [hvQuot,if_neg h,pow_two,mul_div_cancel_right₀ _ (abs_ne_zero.mpr h)]

private theorem absWeight (z k c : ℝ) (t : c ≤ |z|) (p : 0 ≤ k) (q : k*c=1) :
    |z| ≤ k*|z|^2 := by
  have a : 1 ≤ k*|z| := q.ge.trans (mul_le_mul_of_nonneg_left t p)
  rw [pow_two, ← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) a

theorem prove_claim_97 : claim_97 := by
  intro m n x M y A B b ε d p h u v
  let D := masked A B M
  let k := (1/b)*√((m:ℝ)*n/ε)
  have ep := d.2.1
  have a : (0:ℝ) < m := by exact_mod_cast d.1.1.trans_le d.1.2
  have z : (0:ℝ) < n := by exact_mod_cast d.1.1
  have kn : 0 ≤ k := by unfold k;positivity
  have ck : k*cutLevel m n b ε=1 := by
    rw [cutLevel]
    unfold k
    rw [Real.sqrt_div (by positivity),Real.sqrt_div ep.le]
    field_simp
  simp only [hvAbs]
  refine ⟨Finset.abs_sum_le_sum_abs _ _,?_,?_,?_⟩
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    unfold heavAmt
    split
    · simp
    · rename_i w
      by_cases l : e.1 ∈ A ∧ e.2 ∈ B
      · have m1 : joint x (masked A B M) y e = joint x M y e := by
          simp only [joint,masked,of_apply,if_pos l]
        rw [m1]
        exact absWeight _ k _ (le_of_not_ge w) kn ck
      · simp [joint,masked,l]
  · apply mul_le_mul_of_nonneg_left _ kn
    apply Finset.sum_le_sum
    intro e _
    unfold heavAmt
    split
    · simp only [abs_zero,zero_pow (by decide : 2≠0)]
      exact sq_nonneg _
    · exact le_rfl
  · simp only [sq_abs]
    refine le_trans (mul_le_mul_of_nonneg_left (jointBound x D y b u v (maskCap p.le A B h)) kn) ?_
    field_simp
    exact le_rfl

noncomputable def outside (A : Finset (Fin n)) (i : Fin n) := if i ∈ A then (0:ℝ) else 1
noncomputable def lost (x : GridV n) (A : Finset (Fin n)) := ∑ i, |x i| * outside A i
noncomputable def tailCost (x : GridV m) (y : GridV n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) (b : ℝ) :=
  ∑ i,∑ j, |x i| * |y j| * (outside A i+outside B j)*b

private theorem partialL1 (x : GridV n) (A : Finset (Fin n)) (h : vectorBall x) :
    (∑ i ∈ A, |x i|) ≤ √(A.card:ℝ) := by
  have q := Finset.sum_mul_sq_le_sq_mul_sq A (fun i => |x i|) (fun _ => (1:ℝ))
  simp only [sq_abs,one_pow,mul_one,Finset.sum_const,nsmul_eq_mul] at q
  have a : (∑ i ∈ A, (x i)^2) ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg (x i))).trans h
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  exact q.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) a)

private theorem lostBound {x : GridV n} (A : Finset (Fin n)) (h : vectorBall x)
    {δ : ℝ} (q : (n:ℝ)*(1-δ) ≤ A.card) : lost x A ≤ √(δ*n) := by
  have u : lost x A = ∑ i ∈ Aᶜ, |x i| := by
    have z : (Finset.univ.filter fun i => i ∉ A) = Aᶜ := by ext; simp
    rw [← z,Finset.sum_filter,lost]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases t : i∈A <;> simp [outside,t]
  rw [u]
  refine (partialL1 x Aᶜ h).trans (Real.sqrt_le_sqrt ?_)
  have k : A.card ≤ n := by simpa using Finset.card_le_univ A
  rw [Finset.card_compl,Fintype.card_fin,Nat.cast_sub k]
  linarith only [q]

private theorem lOneBound {x : GridV n} (h : vectorBall x) : lOne x ≤ √(n:ℝ) := by
  simpa only [lOne,Finset.card_univ,Fintype.card_fin] using partialL1 x Finset.univ h

private theorem erasePoint {M : RMat m n} {b : ℝ} (hb : 0 < b)
    (x : GridV m) (y : GridV n) (A : Finset (Fin m)) (B : Finset (Fin n)) (h : capped M b) (i j) :
    |x i * (masked A B M-M) i j * y j| ≤ |x i| * |y j| * (outside A i+outside B j)*b := by
  have l := mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (abs_nonneg (x i)) (abs_nonneg (y j)))
  have u : 0 ≤ |x i| * |y j| * b := by positivity
  by_cases s : i ∈ A <;> by_cases t : j ∈ B <;>
    simp [outside,Matrix.sub_apply,masked,s,t,abs_mul] <;> linarith only [l,u]

private theorem rtCut {m n : ℕ} {δ ε : ℝ} (a : drawOK m n ε) (h : 0 ≤ δ)
    (k : δ ≤ 1/(4*ε)) :
    √(δ*m)*√(n:ℝ)+√(δ*n)*√(m:ℝ) ≤ √((m:ℝ)*n/ε) := by
  have p := a.2.1
  rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity),
    show δ*n*(m:ℝ)=δ*m*(n:ℝ) by ring,← two_mul]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    le_div_iff₀ p]
  have t := (le_div_iff₀ (by positivity : 0 < 4*ε)).mp k
  linarith only [mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (m:ℝ)*n)]

def claim_96 : Prop :=
  ∀ (m n : ℕ) (x : GridV m) (M : RMat m n) (y : GridV n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) (b ε δ : ℝ),
    ltData x M y A B b ε δ →
    let u := tailCost x y A B b
    let v := (lost x A*lOne y + lost y B*lOne x)*b
    let z := (√(δ*m)*√(n:ℝ)+√(δ*n)*√(m:ℝ))*b
    |bip x (masked A B M-M) y| ≤ u ∧ u=v ∧ v ≤ z ∧ z ≤ b*√((m:ℝ)*n/ε)

theorem prove_claim_96 : claim_96 := by
  rintro m n x M y A B b ε δ ⟨a,p,h,u,v,⟨d,t,s⟩,q⟩
  refine ⟨?_,?_,?_,?_⟩
  · unfold bip
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro i _
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ =>
      erasePoint p x y A B h i j))
  · dsimp only [lOne,lost,tailCost]
    rw [mul_comm (∑ j, |y j| * outside B j)]
    simp only [add_mul,Finset.sum_mul,Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · have ux := lostBound A u t
    have vy := lostBound B v s
    have ln (k : ℕ) (x : GridV k) : 0 ≤ lOne x := Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul ux (lOneBound v) (ln _ y) (Real.sqrt_nonneg _))
      (mul_le_mul vy (lOneBound u) (ln _ x) (Real.sqrt_nonneg _))) p.le
  · exact (mul_le_mul_of_nonneg_right (rtCut a d q) p.le).trans_eq (mul_comm _ _)

private theorem restoreScale {m n : ℕ} {ε : ℝ} (a : drawOK m n ε) :
    edgePr m n ε * √((m:ℝ)*n/ε) = √ε := by
  have p := a.2.1
  have t := sizeRoot a.1
  rw [edgePr,Real.sqrt_div (by positivity)]
  field_simp
  rw [Real.sq_sqrt p.le]

private theorem probRange {m n : ℕ} {ε : ℝ} (a : drawOK m n ε) :
    0 < edgePr m n ε ∧ edgePr m n ε ≤ 1 := by
  have p := sizeRoot a.1
  exact ⟨div_pos a.2.1 p, (div_le_one p).mpr a.2.2⟩

def claim_8 : Prop :=
  ∀ (m n : ℕ) (x : GridV m) (M : RMat m n) (y : GridV n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) (b ε δ : ℝ),
    ltData x M y A B b ε δ →
    |avgInd m n (edgePr m n ε) (zLight x M y A B b ε)| ≤ 2*b*√ε

theorem prove_claim_8 : claim_8 := by
  intro m n x M y A B b ε δ data
  obtain ⟨s,rfl1,w,z⟩ := prove_claim_96 _ _ _ _ _ _ _ _ _ _ data
  obtain ⟨a,p,h,u,v,_⟩ := data
  obtain ⟨d,e,f,g⟩ := prove_claim_97 _ _ x M y A B b ε a p h u v
  let D := masked A B M
  have k : ltSum x M y b ε D - bip x M y =
      bip x (D-M) y - hvSum x M y b ε D := by
    have q := bipSub x M y 1 D
    rw [one_smul,one_mul] at q
    rw [q,splitLT x M y b ε D]
    ring
  rw [prove_claim_95 _ _ x M y A B b ε a p h u v,abs_mul,abs_of_pos (probRange a).1,k]
  have j := (abs_sub _ _).trans (add_le_add
    (s.trans (rfl1.le.trans (w.trans z))) (d.trans (e.trans (f.trans g))))
  exact (mul_le_mul_of_nonneg_left j (probRange a).1.le).trans_eq (by
    rw [← restoreScale a]
    ring)

noncomputable def moment (m n : ℕ) (p : ℝ) (x : EdgeM m n → ℝ) :=
  ∑ E : Obs m n, bernW p E * exp (∑ e ∈ E, x e)

private theorem momentProd (m n : ℕ) (p : ℝ) (x : EdgeM m n → ℝ) :
    moment m n p x = ∏ e, (p * exp (x e) + (1-p)) := by
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro E _
  rw [Finset.prod_mul_distrib, Finset.prod_const,Finset.prod_const,Finset.card_compl,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,bernW, Real.exp_sum]
  ring

private theorem momentBound (m n : ℕ) (p : ℝ) (x : EdgeM m n → ℝ)
    (a : 0 ≤ p) (b : p ≤ 1) (u : ∀ e, exp (x e) - 1 ≤ x e + 2*(x e)^2) :
    moment m n p x ≤ exp (p*((∑ e,x e)+2*∑ e,(x e)^2)) := by
  rw [momentProd,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i _
    exact add_nonneg (mul_nonneg a (Real.exp_pos _).le) (sub_nonneg.mpr b)
  · intro i _
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_left (u i) a]

private theorem centeredMom (p l t : ℝ) (x : EdgeM m n → ℝ) :
    avgInd m n p (fun E => exp (l*((∑ e ∈ E,x e)-t))) =
      moment m n p (fun e => l*x e) / exp (l*t) := by
  rw [moment,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro E _
  dsimp only
  rw [mul_sub,Finset.mul_sum,Real.exp_sub,mul_div_assoc]

private theorem expTail (p l c : ℝ) (Z : Obs m n → ℝ)
    (a : 0 ≤ p) (b : p ≤ 1) (t : 0 ≤ l) :
    pInd m n p (fun E => c < Z E) * exp (l*c) ≤ avgInd m n p (fun E => exp (l*Z E)) := by
  rw [pInd,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro E _
  have u : 0 ≤ bernW p E := mul_nonneg (pow_nonneg a _) (pow_nonneg (sub_nonneg.mpr b) _)
  by_cases q : c < Z E
  · rw [if_pos q]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left q.le t)) u
  · rw [if_neg q,zero_mul]
    exact mul_nonneg u (Real.exp_pos _).le

private theorem aspRoot {m n : ℕ} (h : dimOK m n) :
    √(asp m n)*n = √((m:ℝ)*n) := by
  have p : (0:ℝ)<n := by exact_mod_cast h.1
  rw [asp,Real.sqrt_div (Nat.cast_nonneg _),Real.sqrt_mul (Nat.cast_nonneg _)]
  field_simp
  rw [Real.sq_sqrt p.le]

private theorem lightMoment {x : GridV m} {M : RMat m n} {y : GridV n}
    {A : Finset (Fin m)} {B : Finset (Fin n)} {b ε δ : ℝ}
    (data : ltData x M y A B b ε δ) :
    let p := edgePr m n ε
    let l := lambdaLight m n b ε
    let Z := zLight x M y A B b ε
    avgInd m n p (fun E => exp (l * Z E)) ≤ exp (3/2 * √((m:ℝ)*n)) := by
  have v := prove_claim_8 m n x M y A B b ε δ data
  obtain ⟨d,j,c,h,k,_⟩ := data
  obtain ⟨up,low⟩ := probRange d
  let p := edgePr m n ε
  let l := lambdaLight m n b ε
  let a := ltPart x (masked A B M) y b ε
  let Z := zLight x M y A B b ε
  let R := √((m:ℝ)*n)
  have np : 0 < R := sizeRoot d.1
  have ep := d.2.1
  have lp : 0 < l := div_pos np (by positivity)
  have m1 : p*((∑ i,l*a i)+2*∑ i,(l*a i)^2) - l*(p*bip x M y) =
      l*avgInd m n p Z + 2*p*l^2*∑ i,(a i)^2 := by
    have e := prove_claim_95 _ _ x M y A B b ε d j c h k
    rw [sameLT] at e
    change avgInd m n p Z = p*((∑ i,a i)-bip x M y) at e
    rw [e]
    simp only [mul_pow,← Finset.mul_sum]
    ring
  have m2 : 2*p*l^2*∑ i,(a i)^2 ≤ R/2 := by
    have bound := prove_claim_33 _ _ x M y A B b ε d j c h k
    have u : (∑ i,(a i)^2) ≤ b^2 := bound.1.trans bound.2
    have u1 : 0 < p := up
    have e : 2*p*l^2*b^2 = R/2 := by
      change 2*(ε/R)*(R/(2*b*√ε))^2*b^2 = R/2
      field_simp
      rw [Real.sq_sqrt ep.le]
    exact (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 2*p*l^2)).trans_eq e
  have m3 : l*avgInd m n p Z ≤ R := by
    have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans v) lp.le
    have e : l*(2*b*√ε) = R := div_mul_cancel₀ _ (by positivity)
    exact h1.trans_eq e
  have b1 := momentBound m n p (fun i => l*a i) up.le low
    (fun i => (prove_claim_34 _ _ x M y A B b ε d j c h k i).2)
  change avgInd m n p (fun E => exp (l * ((∑ e ∈ E,a e)-p*bip x M y))) ≤ exp (3/2*R)
  rw [centeredMom]
  refine (div_le_div_of_nonneg_right b1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_sub,m1,Real.exp_le_exp]
  linarith only [m2,m3]

def claim_7 : Prop :=
  ∀ (m n : ℕ) (x : GridV m) (M : RMat m n) (y : GridV n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) (b ε δ L : ℝ),
    ltData x M y A B b ε δ →
    pInd m n (edgePr m n ε) (fun E => L*b*√ε < zLight x M y A B b ε E) ≤
      exp (-(√(asp m n)*(L-3)*n)/2)

theorem prove_claim_7 : claim_7 := by
  intro m n x M y A B b ε δ L d
  have p := d.1.2.1
  have a := d.2.1
  have q := sizeRoot d.1.1
  have k : 0 ≤ lambdaLight m n b ε := by unfold lambdaLight;positivity
  obtain ⟨v,t⟩ := probRange d.1
  have e := (expTail _ _ (L*b*√ε) (zLight x M y A B b ε) v.le t k).trans (lightMoment d)
  have eq : lambdaLight m n b ε*(L*b*√ε) = √((m:ℝ)*n)*L/2 := by
    rw [lambdaLight]
    field_simp
  refine ((le_div_iff₀ (Real.exp_pos _)).mpr e).trans_eq ?_
  rw [← Real.exp_sub,eq,← aspRoot d.1.1]
  congr 1
  ring

def claim_36 : Prop :=
  ∀ (m n : ℕ) (x : GridV m) (M : RMat m n) (y : GridV n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) (b ε δ L : ℝ),
    ltData x M y A B b ε δ →
    pInd m n (edgePr m n ε) (fun E => L*b*√ε < -zLight x M y A B b ε E) ≤
      exp (-(√(asp m n)*(L-3)*n)/2)

theorem prove_claim_36 : claim_36 := by
  rintro m n x M y A B b ε δ L ⟨d,p,c,u,v,h,z⟩
  have neg : vectorBall (-x) := by simpa only [vectorBall,vSq,Pi.neg_apply,neg_sq] using u
  have e (E : Obs m n) : zLight (-x) M y A B b ε E = -zLight x M y A B b ε E := by
    have l (e : EdgeM m n) : ltPart (-x) (masked A B M) y b ε e =
        -ltPart x (masked A B M) y b ε e := by
      have a : lightP (-x) (masked A B M) y b ε e ↔ lightP x (masked A B M) y b ε e := by
        simp only [lightP,joint,Pi.neg_apply,neg_mul,abs_neg]
      by_cases t : lightP x (masked A B M) y b ε e
      · rw [ltPart,ltPart,if_pos t,if_pos (a.mpr t)]
        simp only [joint,Pi.neg_apply,neg_mul]
      · rw [ltPart,ltPart,if_neg t,if_neg (mt a.mp t),neg_zero]
    have a : bip (-x) M y = -bip x M y := by simp [bip, neg_mul,Finset.sum_neg_distrib]
    simp only [zLight,l,a,Finset.sum_neg_distrib,mul_neg]
    ring
  simpa only [e] using prove_claim_7 m n (-x) M y A B b ε δ L ⟨d,p,c,neg,v,h,z⟩

noncomputable def nCross (Q : Obs m n) (A : Finset (Fin m)) (B : Finset (Fin n)) : ℝ :=
  ((Q.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)).card : ℝ)
noncomputable def expCross (k : ℕ) (A : Finset (Fin m)) (B : Finset (Fin n)) : ℝ :=
  (A.card:ℝ)*B.card*k/((m:ℝ)*n)
noncomputable def crossMax (A : Finset (Fin m)) (B : Finset (Fin n)) :=
  max ((A.card:ℝ)/√(asp m n)) (B.card*√(asp m n))
def discrepancyQ (k : ℕ) (Q : Obs m n) (s t : ℝ) :=
  ∀ (A : Finset (Fin m)) (B : Finset (Fin n)),
   let z := nCross Q A B
   let u := expCross k A B
   let a := crossMax A B
   z ≤ s*u ∨ (0 < u ∧ 0 < z ∧ 0 < a ∧ z*log (z/u) ≤ t*a*log (√((m:ℝ)*n)/a))
noncomputable def discConst (m n : ℕ) (p : ℝ) :=
  (3*p+12)*(√(asp m n)+1/√(asp m n))

def claim_19 : Prop :=
  ∀ (m n k : ℕ), dimOK m n → 0<k → k≤m*n →
    1-1/(2*(n:ℝ)^3) ≤ pFixed m n k (fun E =>
       discrepancyQ k (kept E) (2*exp 1) (discConst m n (3/2)))

def claim_74 : Prop :=
  ∀ (m n k : ℕ) (p : ℝ), dimOK m n → 0<k → k≤m*n → 0 < p →
    1-1/(2*((m:ℝ)*n)^p) ≤ pFixed m n k (fun E =>
      discrepancyQ k E (2*exp 1) (discConst m n p))

private theorem oneFails (n : ℕ) (g : 2*exp 1 < n) (e : EdgeM n n) :
    ¬discrepancyQ 1 ({e} : Obs n n) (2*exp 1) (discConst n n 1) := by
  have ep := Real.exp_pos 1
  have np : (0:ℝ) < n := by linarith
  have big : (1:ℝ)<n := by linarith only [g,Real.add_one_le_exp (1:ℝ)]
  intro h
  let A := (Finset.univ : Finset (Fin n))
  let B := ({e.2} : Finset (Fin n))
  have z : nCross {e} A B = 1 := by
    unfold nCross
    rw [Finset.filter_singleton]
    simp [A,B]
  have u : expCross 1 A B = 1/(n:ℝ) := by simp [expCross,A,B]
  have a : crossMax A B = (n:ℝ) := by
    simp [crossMax,A,B,asp,div_self np.ne',max_eq_left big.le]
  have d := h A B
  rw [z,u,a] at d
  rcases d with d|⟨_,_,_,d⟩
  · rw [← mul_div_assoc,mul_one,le_div_iff₀ np,one_mul] at d
    exact (not_lt_of_ge d) g
  · rw [Real.sqrt_mul_self np.le,div_self np.ne',Real.log_one,mul_zero,
      one_div,one_div,inv_inv,one_mul] at d
    exact (not_le_of_gt (Real.log_pos big)) d

theorem refute_claim_74 : ¬ claim_74 := by
  intro h
  obtain ⟨n,b⟩ := exists_nat_gt (2 * exp 1)
  have big : (1:ℝ)<n := by linarith only [b,Real.add_one_le_exp (1:ℝ)]
  have a : 1<n := by exact_mod_cast big
  have p : 0<n := by omega
  have z := h n n 1 1 ⟨p,le_rfl⟩ (Nat.zero_lt_succ _) (by exact Nat.mul_pos p p) one_pos
  have eq : (((Finset.univ : Obs n n).powersetCard 1).filter
      (fun E => discrepancyQ 1 E (2*exp 1) (discConst n n 1))) = ∅ := by
    ext E
    simp only [Finset.mem_filter,Finset.mem_powersetCard,Finset.notMem_empty,iff_false]
    rintro ⟨⟨_,c⟩,w⟩
    obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp c
    exact oneFails _ b _ w
  rw [pFixed] at z
  rw [eq,Finset.card_empty,Nat.cast_zero,zero_div, Real.rpow_one] at z
  have t : 1/(2*((n:ℝ)*n)) < 1 := (div_lt_one (by positivity)).mpr
    (by nlinarith)
  linarith only [t,z]

private theorem crossAbove (m n : ℕ) (A : Finset (Fin m)) (B : Finset (Fin n))
    (h : dimOK m n) : crossMax A B ≤ √((m:ℝ)*n) := by
  have b : 0<(n:ℝ) := by exact_mod_cast h.1
  have a : 0<(m:ℝ) := by exact_mod_cast h.1.trans_le h.2
  have ap : 0<√(asp m n) := by unfold asp; positivity
  have na : A.card ≤ m := by simpa using Finset.card_le_univ A
  have nb : B.card ≤ n := by simpa using Finset.card_le_univ B
  rw [crossMax,← aspRoot h]
  apply max_le
  · rw [div_le_iff₀ ap,mul_right_comm, ← sq,Real.sq_sqrt (by unfold asp; positivity),
      asp,div_mul_cancel₀ _ b.ne']
    exact_mod_cast na
  · rw [mul_comm (√_)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast nb) ap.le

def claim_73 : Prop :=
  ∀ (m n : ℕ) (E Q : Obs m n) (s t : ℝ), dimOK m n → 0 < E.card →
    0 < s → 0 < t → Q ⊆ E → discrepancyQ E.card E s t →
    (∀ A B, nCross Q A B ≤ nCross E A B) ∧ discrepancyQ E.card Q s t

theorem prove_claim_73 : claim_73 := by
  intro m n E Q s t a _ hs ht sub d
  have b (A : Finset (Fin m)) (B : Finset (Fin n)) : nCross Q A B ≤ nCross E A B :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ sub))
  refine ⟨b,?_⟩
  intro A B
  have v := b A B
  rcases d A B with h|⟨hp,hq,hr,k⟩
  · exact Or.inl (v.trans h)
  by_cases e : nCross Q A B ≤ s * expCross E.card A B
  · exact Or.inl e
  have u : 0 < nCross Q A B := lt_trans (mul_pos hs hp) (lt_of_not_ge e)
  refine Or.inr ⟨hp,u,hr,?_⟩
  rcases le_total (log (nCross Q A B/expCross E.card A B)) 0 with i|i
  · refine (mul_nonpos_of_nonneg_of_nonpos u.le i).trans (mul_nonneg (mul_pos ht hr).le ?_)
    exact Real.log_nonneg ((one_le_div hr).mpr (crossAbove m n A B a))
  · have e1 := Real.log_le_log (div_pos u hp) (div_le_div_of_nonneg_right v hp.le)
    exact (mul_le_mul v e1 i hq.le).trans k

def trimOK (E : Obs m n) (c t : ℝ) :=
  let ε := density m n E.card
  (m:ℝ) - max (exp (-c*ε)*m) (t*asp m n) ≤ (leftSet E).card ∧
  (n:ℝ) - max (exp (-c*ε)*n) t ≤ (rightSet E).card

def claim_6 : Prop :=
  ∀ α : ℝ, 1 ≤ α → ∃ c t : ℝ, 0 < c ∧ 0 < t ∧
    ∀ (m n k : ℕ), dimOK m n → asp m n=α → 0<k → k≤m*n →
    1-1/(n:ℝ)^4 < pFixed m n k (fun E => trimOK E c t)

def claim_94 : Prop :=
  ∀ (m n k : ℕ), dimOK m n → 0<k → k≤m*n →
    let α := asp m n
    let ε := density m n k
    let q := 1/(2*(n:ℝ)^4)
    (3*√α*log n < ε → ∀ t : ℝ, max (exp 1) (26/α) ≤ t →
      pFixed m n k (fun E => t*α < (((leftSet E)ᶜ).card:ℝ)) ≤ q) ∧
    (3*√α ≤ ε → ε ≤ 3*√α*log n → ∀ c t : ℝ, 0<c → c ≤ 1/(600*√α) → 130 ≤ t →
      pFixed m n k (fun E => max (exp (-c*ε)*m) (t*α) < (((leftSet E)ᶜ).card:ℝ)) ≤ q) ∧
    (3*√α ≤ ε → ∀ c t : ℝ, 0<c → c ≤ 1/(600*√α) → 130 ≤ t →
      pFixed m n k (fun E => max (exp (-c*ε)*n) t < (((rightSet E)ᶜ).card:ℝ)) ≤ q)

def claim_9 : Prop :=
  ∀ Δ c : ℝ, 0 < Δ → Δ < 1 → 0 < c → ∃ t : ℝ, 0 < t ∧
    ∀ (m n k : ℕ), dimOK m n → 0<k → k≤m*n →
    let α := asp m n
    let ε := density m n k
    1-1/(2*(n:ℝ)^3) < pFixed m n k (fun E =>
      ∀ (x : GridV m) (y : GridV n), mesh Δ x → mesh Δ y →
      heavyQ x y (textQ E) (fun e => c*√(ε/((m:ℝ)*n)) ≤ |x e.1 * y e.2|) ≤
        t*(√α+1/√α)*√ε)

def claim_82 : Prop :=
  ∀ Δ : ℝ, 0 < Δ → Δ < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ (m n k : ℕ) (M : RMat m n) (b : ℝ), dimOK m n → 0<k → k≤m*n →
    0 < b → capped M b →
    let ε := density m n k
    1-1/(2*(n:ℝ)^3) < pFixed m n k (fun E =>
      ∀ (x : GridV m) (y : GridV n), mesh Δ x → mesh Δ y →
        |hvSum x M y b ε (trimmed E M)| ≤ C*b*√(asp m n * ε))

def claim_49 : Prop :=
  ∃ C₁ : ℝ, 0<C₁ ∧ ∀ (m n k : ℕ), dimOK m n → 0<k → k≤m*n →
    let ε := density m n k
    C₁*log n ≤ ε → 1-1/(2*(n:ℝ)^5) < pFixed m n k
      (fun E => ∀ j, (dCol E j:ℝ) ≤ (9/C₁)*√(asp m n)*ε)

def graphControl (E : Obs m n) (C : ℝ) :=
  let ε := density m n E.card
  let α := asp m n
  ∀ (x : GridV m) (y : GridV n),
    (∑ e ∈ E,x e.1*y e.2) ≤ C*ε/(n*√α)*lOne x*lOne y +
      C*√(α*ε)*√(vSq x)*√(vSq y)

def claim_15 : Prop :=
  ∃ c t : ℝ, 0<c ∧ 0<t ∧ ∀ (m n k : ℕ), dimOK m n → 0<k → k≤m*n →
    c*log n ≤ density m n k → 1-1/(n:ℝ)^5 < pFixed m n k (fun E => graphControl E t)

def edgeEnergy (E : Obs m n) (C : ℝ) :=
  let ε := density m n E.card
  let α := asp m n
  ∀ (r : ℕ) (μ : ℝ) (X : RMat m r) (Y : RMat n r) (S : RMat r r),
    0<r → r≤n → 0<μ → tube X μ → tube Y μ →
    let d := fSq X/m + fSq Y/n
    (∑ e ∈ E, ((X*S*Yᵀ) e.1 e.2)^2) ≤
      C * (op S)^2 * (√α*n*ε) * d * (d + μ*r*√α / √ε)

def claim_17 : Prop :=
  ∃ c t : ℝ, 0<c ∧ 0<t ∧ ∀ (m n k : ℕ), dimOK m n → 0<k → k≤m*n →
    c*log n ≤ density m n k → 1-1/(n:ℝ)^5 < pFixed m n k (fun E => edgeEnergy E t)

noncomputable def dyadic (n : ℕ) (Δ : ℝ) : Finset ℕ :=
  Finset.Icc 1 ⌈log (√(n:ℝ)/Δ)/log 2⌉₊
noncomputable def band (x : GridV n) (Δ : ℝ) (i : ℕ) :=
  Finset.univ.filter fun j =>
    Δ/√(n:ℝ)*2^(i-1) ≤ |x j| ∧ |x j| < Δ/√(n:ℝ)*2^i
noncomputable def bandWt (x : GridV n) (Δ : ℝ) (i : ℕ) : ℝ :=
  (band x Δ i).card * (2:ℝ)^(2*i) / n
noncomputable def bandRel (m n : ℕ) (a b e ε : ℝ) (i j : ℕ) :=
  if a=0 ∨ b=0 then (0:ℝ) else
    e * √ε / ((a*b*(ε/√((m:ℝ)*n)))*2^(i+j))
noncomputable def bandPairs (m n : ℕ) (Δ c ε : ℝ) : Finset (ℕ × ℕ) :=
  ((dyadic m Δ) ×ˢ (dyadic n Δ)).filter fun v => 4*c*√ε/Δ^2 ≤ 2^(v.1+v.2)
noncomputable def pairWt (x : GridV m) (y : GridV n) (Q : Obs m n)
    (Δ c ε : ℝ) :=
  ∑ v ∈ bandPairs m n Δ c ε, bandWt x Δ v.1 * bandWt y Δ v.2 *
    bandRel m n (band x Δ v.1).card (band y Δ v.2).card
      (nCross Q (band x Δ v.1) (band y Δ v.2)) ε v.1 v.2

def claim_69 : Prop :=
  ∀ (n : ℕ) (x : GridV n) (Δ : ℝ), 0<n → 0<Δ → Δ<1 → mesh Δ x →
    ∀ i, x i ≠ 0 →
      Δ/√(n:ℝ) ≤ |x i| ∧ ∃ j ∈ dyadic n Δ, i ∈ band x Δ j

def claim_70 : Prop :=
  ∀ (m n : ℕ) (x : GridV m) (y : GridV n) (E : Obs m n) (Δ c : ℝ),
    dimOK m n → 0<E.card → 0<Δ → Δ<1 → 0<c → mesh Δ x → mesh Δ y →
    let ε := density m n E.card
    let Q := kept E
    let v := ∑ z ∈ bandPairs m n Δ c ε,
      nCross Q (band x Δ z.1) (band y Δ z.2) *
        (Δ*2^z.1/√(m:ℝ))*(Δ*2^z.2/√(n:ℝ))
    let w := Δ^2 * ∑ z ∈ bandPairs m n Δ c ε,
      let A := band x Δ z.1
      let B := band y Δ z.2
      let u := expCross E.card A B
      (if u=0 then 0 else u * (nCross Q A B/u) * (2^z.1/√(m:ℝ))*(2^z.2/√(n:ℝ)))
    heavyQ x y Q (fun e => c*√ε/√((m:ℝ)*n) ≤ |x e.1 * y e.2|) ≤ v ∧
      v=w ∧ w=Δ^2*√ε*pairWt x y Q Δ c ε

private theorem halfGrid : mesh (n:=1) (1/2) (fun _ => 1) := by
  exact ⟨by simp [vectorBall,vSq],fun i => ⟨2,by norm_num⟩⟩

private theorem dyadicOne : dyadic 1 (1/2) = {1} := by
  have h : log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  norm_num [dyadic,div_self h]

theorem refute_claim_69 : ¬ claim_69 := by
  intro h
  obtain ⟨j,u,v⟩ := (h 1 _ _ (by decide) (by norm_num) (by norm_num) halfGrid 0 one_ne_zero).2
  rw [dyadicOne,Finset.mem_singleton] at u
  subst j
  norm_num [band] at v

theorem refute_claim_70 : ¬ claim_70 := by
  intro h
  let E : Obs 1 1 := {(0,0)}
  have c : E.card=1 := by simp [E]
  have a : kept E=E := by
    simp [kept,E,leftSet,rightSet,dRow,dCol,Finset.filter_singleton]
  have b : density 1 1 E.card=1 := by simp [c,density]
  have v : bandPairs 1 1 (1/2) 1 1=∅ := by
    norm_num [bandPairs,dyadicOne, Finset.filter_singleton]
  have t := (h 1 1 _ _ E _ 1 ⟨by decide,le_rfl⟩ (by omega)
    (by norm_num) (by norm_num) one_pos halfGrid halfGrid).1
  rw [a,b,v] at t
  norm_num [heavyQ,E] at t

def claim_71 : Prop :=
  ∀ (m n : ℕ) (x : GridV m) (y : GridV n) (Δ : ℝ), dimOK m n →
    0<Δ → Δ<1 → mesh Δ x → mesh Δ y →
    (∑ i ∈ dyadic m Δ, bandWt x Δ i) ≤ 4*vSq x/Δ^2 ∧
    (∑ i ∈ dyadic n Δ, bandWt y Δ i) ≤ 4*vSq y/Δ^2

private theorem oneBand (x : GridV n) (Δ : ℝ) (d : 0<Δ) (a : 0<n)
    (i : ℕ) (h : i ∈ dyadic n Δ) (k : Fin n) (r : k ∈ band x Δ i) :
    (2:ℝ)^(2*i)/n ≤ 4*(x k)^2/Δ^2 := by
  have p : (0:ℝ)<n := by exact_mod_cast a
  have h1 := (Finset.mem_Icc.mp h).1
  have f := (Finset.mem_filter.mp r).2.1
  have v := pow_le_pow_left₀ (by positivity) f 2
  rw [sq_abs,mul_pow,div_pow,Real.sq_sqrt p.le] at v
  have e : (2:ℝ)^(2*i) = 4*(2^(i-1))^2 := by
    rw [mul_comm, pow_mul,show (2:ℝ)^i = 2^(i-1)*2 by
      rw [← pow_succ, Nat.sub_add_cancel h1]]
    ring
  rw [e,div_le_div_iff₀ p (by positivity)]
  field_simp at v
  linarith only [v]

private theorem bandMass (x : GridV n) (Δ : ℝ) (d : 0<Δ) (a : 0<n) :
    (∑ i ∈ dyadic n Δ, bandWt x Δ i) ≤ 4*vSq x/Δ^2 := by
  have mon (i j : ℕ) (u : i<j) (k : Fin n) (v : k ∈ band x Δ i) (w : k ∈ band x Δ j) : False := by
    have l := (Finset.mem_filter.mp v).2.2
    have h := (Finset.mem_filter.mp w).2.1
    have x1 : (2:ℝ)^i ≤ 2^(j-1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left x1
      (by positivity : 0 ≤ Δ/√(n:ℝ))).trans h)) l
  calc
    _ ≤ ∑ i ∈ dyadic n Δ, ∑ k ∈ band x Δ i, 4*(x k)^2/Δ^2 := by
      apply Finset.sum_le_sum
      intro i h
      have v := Finset.sum_le_sum (s:=band x Δ i) (oneBand x Δ d a i h)
      rwa [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc] at v
    _ = ∑ k ∈ (dyadic n Δ).biUnion (band x Δ), 4*(x k)^2/Δ^2 := by
      symm
      refine Finset.sum_biUnion ?_
      intro i _ j _ t
      apply Finset.disjoint_left.mpr
      intro k hi hj
      rcases lt_or_gt_of_ne t with e|e
      · exact mon i j e k hi hj
      · exact mon j i e k hj hi
    _ ≤ ∑ k, 4*(x k)^2/Δ^2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
    _ = _ := by rw [← Finset.sum_div,← Finset.mul_sum,vSq]

theorem prove_claim_71 : claim_71 := by
  intro m n x y Δ h d _ _ _
  exact ⟨bandMass x Δ d (h.1.trans_le h.2),bandMass y Δ d h.1⟩

def claim_72 : Prop :=
  ∀ (Δ c s t : ℝ), 0<Δ → Δ<1 → 0<c → 0<s → 0<t →
    ∃ C : ℝ, 0<C ∧ C ≤ 32/Δ^4+4*s/(c*Δ^2)+32/Δ^2+128*t/Δ^2+4/c ∧
    ∀ (m n : ℕ) (x : GridV m) (y : GridV n) (E Q : Obs m n),
      dimOK m n → 0<E.card → Q ⊆ E → degreeTest E Q → discrepancyQ E.card Q s t →
      mesh Δ x → mesh Δ y → pairWt x y Q Δ c (density m n E.card) ≤ C

def claim_88 : Prop :=
  ∀ (m n i j : ℕ) (a b e ε t : ℝ), drawOK m n ε →
    0 < i → 0 < j → 0 < a → a ≤ m → 0 < b → b ≤ n → 0 < e → 0 < t →
    a ≤ asp m n * b →
    let R := √((m:ℝ)*n)
    let s := √(asp m n)
    let u := a*b*(ε/R)
    let w := max (a/s) (b*s)
    let β := b*2^(2*j)/n
    let γ := a*2^(2*i)/m
    let σ := bandRel m n a b e ε i j
    e*log (e/u) ≤ t*w*log (R/w) →
    e*a*b*ε/(u*R)*log (e/u) ≤ t*b*s*log (2^(2*j)/β) ∧
    σ*γ*log (e/u) ≤ t*2^i/(√ε*2^j)*(log (2^(2*j))-log β)

theorem prove_claim_88 : claim_88 := by
  intro m n i j a b e ε t h _ _ pa _ pb _ pe pt ab
  let R := √((m:ℝ)*n)
  let s := √(asp m n)
  let u := a*b*(ε/R)
  let β := b*2^(2*j)/n
  have pm : (0:ℝ)<m := by exact_mod_cast h.1.1.trans_le h.1.2
  have pn : (0:ℝ)<n := by exact_mod_cast h.1.1
  have ep := h.2.1
  have rp : 0<R := sizeRoot h.1
  have ap : 0<asp m n := div_pos pm pn
  have sp : 0<s := Real.sqrt_pos_of_pos ap
  have ss : s^2=asp m n := Real.sq_sqrt ap.le
  have up : 0<u := by unfold u; positivity
  have bp : 0<β := by unfold β;positivity
  have mt : s*R=(m:ℝ) := by
    have f : R = s*n := (aspRoot h.1).symm
    rw [f,← mul_assoc,← sq,ss,asp, div_mul_cancel₀ _ pn.ne']
  have mx : max (a/s) (b*s) = b*s := by
    rw [max_eq_right ((div_le_iff₀ sp).mpr (by rw [mul_assoc,← sq,ss,mul_comm b];exact ab))]
  have divEq : R/(b*s) = 2^(2*j)/β := by
    have f : R=s*n := (aspRoot h.1).symm
    rw [f]
    unfold β
    field_simp
  change e*log (e/u) ≤ t*max (a/s) (b*s)*log (R/max (a/s) (b*s)) →
    e*a*b*ε/(u*R)*log (e/u) ≤ t*b*s*log (2^(2*j)/β) ∧
    bandRel m n a b e ε i j*(a*2^(2*i)/m)*log (e/u) ≤
      t*2^i/(√ε*2^j)*(log (2^(2*j))-log β)
  rw [mx,divEq,← mul_assoc t b]
  intro k
  constructor
  · have x : e*a*b*ε/(u*R)=e := by unfold u;field_simp
    rw [x]
    exact k
  · have q : 0 < 2^i/(b*s*√ε*2^j) := by positivity
    have le := mul_le_mul_of_nonneg_right k q.le
    rw [Real.log_div (by positivity) bp.ne'] at le
    have eq1 : bandRel m n a b e ε i j*(a*2^(2*i)/m) =
        e * (2^i/(b*s*√ε*2^j)) := by
      rw [bandRel,if_neg (not_or.mpr ⟨pa.ne',pb.ne'⟩),pow_add,mul_comm 2 i, pow_mul]
      change e*√ε/(u*(2^i*2^j))*(a*(2^i)^2/m) = _
      unfold u
      field_simp
      rw [Real.sq_sqrt ep.le]
      linarith only [congrArg (fun x => ε*x) mt,mt]
    rw [eq1]
    convert le using 1
    · ring
    · field_simp

private theorem meshGeo (d : ℝ) (hd : 0 < d) (K : ℕ) :
    (∑ i ∈ Finset.range K, (Real.exp (-(d/2)))^i) ≤ 1+2/d := by
  have a := Real.add_one_le_exp (d/2)
  have b : Real.exp (-(d/2)) ≤ 1/(d/2+1) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) a
  have c : 0 < 1-Real.exp (-(d/2)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  apply le_of_mul_le_mul_right _ c
  rw [geom_sum_mul_neg]
  calc
    _ ≤ 1 := sub_le_self _ (by positivity)
    _ = (1+2/d)*(1-1/(d/2+1)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left b 1) (by positivity)

noncomputable def meshWeight (d : ℝ) (K : ℕ) (z : Bool × Fin K) : ℝ :=
  Real.exp (1/2 - d/2*(z.2.val:ℝ))

private theorem meshNorm (d : ℝ) (hd : 0 < d) (hu : d < 1) (K : ℕ) :
    (∑ z, meshWeight d K z) ≤ 10/d := by
  have a := Real.exp_bound (x:=1/2) (by norm_num) (n:=4) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at a
  have e : Real.exp (1/2) ≤ 5/3 := by linarith only [(abs_le.mp a).2]
  have o (b : Bool) : (∑ z : Fin K, meshWeight d K (b,z)) ≤ 5/3*(1+2/d) := by
    calc
      _ = Real.exp (1/2) * ∑ i ∈ Finset.range K, (Real.exp (-(d/2)))^i := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => Real.exp (-(d/2)) ^ i),Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [meshWeight]
        rw [← Real.exp_nat_mul,← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul e (meshGeo d hd K) (Finset.sum_nonneg fun _ _ => by positivity)
        (by norm_num)
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  apply (add_le_add (o true) (o false)).trans
  field_simp
  linarith

abbrev SignedCode (K : ℕ) := Bool × Fin K
noncomputable def meshCode (n K : ℕ) (d : ℝ) :=
  Finset.univ.filter (fun v : Fin n → SignedCode K => d * (∑ i, ((v i).2.val:ℝ)) ≤ n)

private theorem meshCount (d : ℝ) (hd : 0 < d) (hu : d < 1) (n K : ℕ) :
    ((meshCode n K d).card:ℝ) ≤ (10/d)^n := by
  let w (v : Fin n → SignedCode K) := ∏ i, meshWeight d K (v i)
  have w1 (v : Fin n → SignedCode K) (h : v ∈ meshCode n K d) : 1 ≤ w v := by
    have hs := (Finset.mem_filter.mp h).2
    dsimp only [w,meshWeight]
    rw [← Real.exp_sum,Real.one_le_exp_iff,Finset.sum_sub_distrib,Finset.sum_const,
       Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    linarith only [hs]
  calc
    _ = ∑ _v ∈ meshCode n K d, (1:ℝ) := by simp
    _ ≤ ∑ v ∈ meshCode n K d, w v := Finset.sum_le_sum w1
    _ ≤ ∑ v, w v := Finset.sum_le_univ_sum_of_nonneg fun v =>
      Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
    _ = ∏ _i : Fin n, ∑ z : SignedCode K, meshWeight d K z :=
      (Fintype.prod_sum (fun (_ : Fin n) (z : SignedCode K) => meshWeight d K z)).symm
    _ ≤ _ := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun z _ => (Real.exp_pos _).le) (meshNorm d hd hu K) n

private theorem intCode (k : ℤ) : (↑k.natAbs:ℝ) = |(k:ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs,Int.cast_abs]

theorem prove_claim_37 : claim_37 := by
  intro n d hn hd hu
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have rp : 0 < √(n:ℝ) := by positivity
  let K := ⌊(n:ℝ)/d⌋₊+1
  let decode := fun (v : Fin n → SignedCode K) (i : Fin n) =>
    d/√(n:ℝ) * (if (v i).1 then -((v i).2.val:ℝ) else ((v i).2.val:ℝ))
  let cells := (meshCode n K d).image decode
  have sub : meshIndex n d ⊆ (↑cells : Set (GridV n)) := by
    rintro x ⟨h,hx⟩
    choose k hk using hx
    have lim : d * (∑ i, ((k i).natAbs:ℝ)) ≤ n := by
      calc
        _ = √(n:ℝ)*lOne x := by
          unfold lOne
          rw [Finset.mul_sum,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hk,abs_mul,abs_of_pos (div_pos hd rp),intCode]
          field_simp
        _ ≤ √(n:ℝ)*√(n:ℝ) := mul_le_mul_of_nonneg_left (lOneBound h) rp.le
        _ = n := Real.mul_self_sqrt np.le
    have bound (i) : (k i).natAbs < K := by
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      rw [le_div_iff₀ hd,mul_comm]
      exact (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun j => ((k j).natAbs:ℝ))
          (fun _ _ => by positivity) (Finset.mem_univ i)) hd.le).trans lim
    let v : Fin n → SignedCode K := fun i => (decide (k i < 0), ⟨(k i).natAbs,bound i⟩)
    refine Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lim⟩,?_⟩
    funext i
    rw [hk]
    dsimp only [decode,v]
    rw [intCode]
    by_cases q : k i < 0
    · have r : (k i:ℝ) < 0 := by exact_mod_cast q
      simp [q,abs_of_neg r]
    · have r : 0 ≤ (k i:ℝ) := by exact_mod_cast le_of_not_gt q
      simp [q,abs_of_nonneg r]
  refine ⟨cells.finite_toSet.subset sub,?_⟩
  have h := Set.ncard_le_ncard sub cells.finite_toSet
  rw [Set.ncard_coe_finset] at h
  have hh : (meshIndex n d).ncard ≤ (meshCode n K d).card := h.trans Finset.card_image_le
  exact (Nat.cast_le.mpr hh).trans (meshCount d hd hu n K)

noncomputable def obsSq (E : Obs m n) (A : RMat m n) :=
  ∑ e ∈ E, (A e.1 e.2)^2

private theorem atOpt {M : RMat m n} {E : Obs m n} {X : RMat m r} {Y : RMat n r}
    {S : RMat r r} (ho : optF M E X Y S) :
    costF M E X Y = lossF M E X Y S := by
  have a : IsLeast (Set.range (lossF M E X Y)) (lossF M E X Y S) := by
    refine ⟨⟨S,rfl⟩,?_⟩
    rintro _ ⟨T,rfl⟩
    exact ho T
  exact a.csInf_eq

noncomputable def leadingTS (U : RMat m r) (V : RMat n r) (s : GridV r)
    (W : RMat m r) (Z : RMat n r) (S : RMat r r) :=
  U*(S-diagonal s)*Vᵀ + U*S*Zᵀ + W*S*Vᵀ

private theorem resExpand (U X : RMat m r) (V Y : RMat n r) (s : GridV r) (S : RMat r r) :
    X*S*Yᵀ-makeM U s V =
      leadingTS U V s (X-U) (Y-V) S + (X-U)*S*(Y-V)ᵀ := by
  simp only [leadingTS,makeM,transpose_sub,Matrix.mul_sub,Matrix.sub_mul]
  abel

def claim_53 : Prop :=
  ∀ (m n r : ℕ) (U X : RMat m r) (s : GridV r) (V Y : RMat n r)
    (E : Obs m n) (S : RMat r r), sourceFactors U s V → frame X → frame Y →
    optF (makeM U s V) E X Y S →
    let W := X-U
    let Z := Y-V
    let A := leadingTS U V s W Z S
    let B := W*S*Zᵀ
    costF (makeM U s V) E X Y = (1/2)*obsSq E (A+B) ∧
    (1/2)*obsSq E (A+B) ≥ (1/4)*obsSq E A - (1/2)*obsSq E B

theorem prove_claim_53 : claim_53 := by
  intro m n r U X s V Y E S _ _ _ ho
  dsimp only
  constructor
  · rw [atOpt ho,← resExpand,lossF,obsSq,one_div,inv_mul_eq_div]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    rw [Matrix.sub_apply]
    ring
  · rw [obsSq,obsSq,obsSq,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro e _
    rw [Matrix.add_apply]
    generalize leadingTS U V s (X-U) (Y-V) S e.1 e.2 = a
    generalize ((X-U)*S*(Y-V)ᵀ) e.1 e.2 = b
    linarith only [sq_nonneg (a+2*b)]

private theorem obsMean (p : ℝ) (A : RMat m n) :
    avgInd m n p (fun E => obsSq E A) = p*fSq A := by
  rw [show fSq A = ∑ e : Fin m × Fin n, (A e.1 e.2)^2 by
    rw [Fintype.sum_prod_type]; rfl]
  exact bernMass p (fun e => (A e.1 e.2)^2)

private theorem framePair {U : RMat m r} {V : RMat n r}
    (hu : frame U) (hv : frame V) (A : RMat r r) :
    fSq (U*A*Vᵀ) = (m:ℝ)*n*fSq A := by
  rw [Matrix.mul_assoc,frameMult hu,← sqTranspose (A*Vᵀ),transpose_mul,
    transpose_transpose,frameMult hv,sqTranspose]
  ring

def claim_54 : Prop :=
  ∀ (m n r : ℕ) (U : RMat m r) (s : GridV r) (V : RMat n r)
    (ε : ℝ) (S : RMat r r), sourceFactors U s V → drawOK m n ε →
    let D := S-diagonal s
    let K := U*D*Vᵀ
    let E₁ := |ε/√((m:ℝ)*n)*fSq K|
    |avgInd m n (edgePr m n ε) (fun E => obsSq E K)| = E₁ ∧
    E₁ = n*ε*√(asp m n)*fSq D

theorem prove_claim_54 : claim_54 := by
  intro m n r U s V ε S h a
  dsimp only
  refine ⟨by rw [obsMean];rfl,?_⟩
  have p := sizeRoot a.1
  rw [abs_of_nonneg (mul_nonneg (div_nonneg a.2.1.le p.le) (fSqNN _)),
    framePair h.2.1 h.2.2.1,show (n:ℝ)*ε*√(asp m n) =
      ε*√((m:ℝ)*n) by rw [← aspRoot a.1];ring]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  <;> ring

def errTwo (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ t : ℝ, |t| < d → |f t-a-b*t| ≤ C*t^2

def pathJet (P : ℝ → RMat m r) (X W : RMat m r) : Prop :=
  P 0 = X ∧ Wᵀ * X = 0 ∧
  (∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t| < d →
    frame (P t) ∧ ∀ i j, ∀ k : ℕ, ContDiffAt ℝ (k:WithTop ℕ∞) (fun u => P u i j) t) ∧
  (∀ i j, errTwo (fun t => P t i j) (X i j) (W i j))

def grassGrad (F : RMat m r → RMat n r → ℝ)
    (X : RMat m r) (Y : RMat n r) (G : RMat m r) (H : RMat n r) : Prop :=
  Gᵀ*X = 0 ∧ Hᵀ*Y = 0 ∧
  ∀ (P : ℝ → RMat m r) (Q : ℝ → RMat n r) (W : RMat m r) (Z : RMat n r),
    pathJet P X W → pathJet Q Y Z →
    errTwo (fun t => F (P t) (Q t)) (F X Y) (fDot G W + fDot H Z)

noncomputable def gradXpaper (M : RMat m n) (E : Obs m n)
    (X : RMat m r) (Y : RMat n r) (S : RMat r r) :=
  let Qx := (1/(m:ℝ)) • (Xᵀ * sample E (M-X*S*Yᵀ) * Y * Sᵀ)
  sample E (X*S*Yᵀ-M) * Y * Sᵀ - X*Qx

noncomputable def gradYpaper (M : RMat m n) (E : Obs m n)
    (X : RMat m r) (Y : RMat n r) (S : RMat r r) :=
  let Qy := (1/(n:ℝ)) • (Yᵀ * (sample E (M-X*S*Yᵀ))ᵀ * X * S)
  (sample E (X*S*Yᵀ-M))ᵀ * X * S - Y*Qy

def claim_43 : Prop :=
  ∀ (m n r : ℕ) (U X : RMat m r) (s : GridV r) (V Y : RMat n r)
    (E : Obs m n) (S : RMat r r), sourceFactors U s V → frame X → frame Y →
    optF (makeM U s V) E X Y S →
    let M := makeM U s V
    grassGrad (costF M E) X Y (gradXpaper M E X Y S) (gradYpaper M E X Y S)

private theorem stillJet (X : RMat m r) (h : frame X) :
    pathJet (fun _ => X) X 0 := by
  refine ⟨rfl,by simp,⟨1,one_pos,fun t _ => ⟨h,fun i j k => contDiff_const.contDiffAt⟩⟩,?_⟩
  intro i j
  refine ⟨1,1,one_pos,one_pos,fun t _ => ?_⟩
  simpa using sq_nonneg t

private noncomputable def chart46 (t : ℝ) : RMat 2 1 :=
  of fun i _ => if i=0 then 2*√2*t^2/(1+t^4) else √2*(1-t^4)/(1+t^4)

private theorem chartFrame (t : ℝ) : frame (chart46 t) := by
  unfold frame
  ext i j
  have e := Subsingleton.elim i j
  subst j
  norm_num [Matrix.mul_apply,chart46,Fin.sum_univ_two,Function.swap]
  have nn : 0 < 1+t^4 := by positivity
  field_simp
  nlinarith only [congrArg (fun z : ℝ => z*((1-t^4)^2+4*t^4))
    (Real.sq_sqrt (by norm_num : (0:ℝ)≤2))]

private theorem chartSmooth (t : ℝ) (i : Fin 2) (j : Fin 1) (k : ℕ) :
    ContDiffAt ℝ (k:WithTop ℕ∞) (fun u => chart46 u i j) t := by
  apply ContDiff.contDiffAt
  have e : ContDiff ℝ (k:WithTop ℕ∞) (fun u : ℝ => u) := contDiff_id
  have x : ∀ u : ℝ, 1+u^4 ≠ 0 := by intro u; positivity
  by_cases hi : i = 0
  · simp only [chart46,of_apply,hi,if_true]
    exact (contDiff_const.mul (e.pow 2)).div (contDiff_const.add (e.pow 4)) x
  · simp only [chart46,of_apply,if_neg hi]
    exact (contDiff_const.mul (contDiff_const.sub (e.pow 4))).div (contDiff_const.add (e.pow 4)) x

private theorem chartJet : pathJet chart46 (chart46 0) 0 := by
  refine ⟨rfl,by simp,⟨1,one_pos,fun t _ => ⟨chartFrame t,chartSmooth t⟩⟩,?_⟩
  intro i j
  refine ⟨2*√2,1,by positivity,one_pos,fun t h => ?_⟩
  have nn : 0 < 1+t^4 := by positivity
  have t2 : t^2 ≤ 1 := by nlinarith only [sq_abs t,abs_nonneg t,h]
  have t4 : t^4 ≤ t^2 := by nlinarith only [mul_le_mul_of_nonneg_right t2 (sq_nonneg t)]
  by_cases a : i = 0
  · simp [chart46,a]
    rw [abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by linarith [show 0 ≤ t^4 by positivity])
  · simp [chart46,a]
    rw [show √2*(1-t^4)/(1+t^4)-√2 = -(2*√2*t^4/(1+t^4)) by field_simp;ring,
      abs_neg,abs_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) (by linarith [show 0 ≤ t^4 by positivity])).trans
      (mul_le_mul_of_nonneg_left t4 (by positivity))

private noncomputable def target46 := makeM (onesF 2) (fun _ => 1) (onesF 1)
private def edge46 : Obs 2 1 := {(0,0)}

private theorem base46 (S : RMat 1 1) :
    lossF target46 edge46 (chart46 0) (onesF 1) S = 1/2 := by
  norm_num [lossF,edge46,target46,oneEntry,chart46,Matrix.mul_apply]

private theorem min46 : optF target46 edge46 (chart46 0) (onesF 1) 0 :=
  fun T => by rw [base46,base46]

private theorem away46 (t : ℝ) (h : 0 < t) :
    costF target46 edge46 (chart46 t) (onesF 1) = 0 := by
  have nt : chart46 t 0 0 ≠ 0 := by simp only [chart46,of_apply,if_true];positivity
  let S : RMat 1 1 := of fun _ _ => (chart46 t 0 0)⁻¹
  have a : lossF target46 edge46 (chart46 t) (onesF 1) S = 0 := by
    simp only [lossF,edge46,Finset.sum_singleton,target46,oneEntry]
    simp [Matrix.mul_apply,S,onesF,nt]
  have o : optF target46 edge46 (chart46 t) (onesF 1) S := by
    intro T
    rw [a,lossF]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  exact (atOpt o).trans a

theorem refute_claim_43 : ¬ claim_43 := by
  intro h
  have g : sourceFactors (onesF 2) (fun _ => 1) (onesF 1) :=
    ⟨⟨⟨by decide,by decide⟩,by decide,by decide⟩,gramOne 2,gramOne 1,fun _ _ _ => le_rfl,fun _ => one_pos⟩
  have q := h 2 1 1 _ (chart46 0) _ _ (onesF 1) edge46 0 g (chartFrame 0) (gramOne 1) min46
  obtain ⟨C,d,c,p,z⟩ := q.2.2 chart46 _ 0 0 chartJet (stillJet _ (gramOne 1))
  let t := min (d/2) (1/(2*(C+1)))
  have u : 0 < t := by unfold t; positivity
  have b : t < d := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have w := (le_div_iff₀ (by positivity : 0 < 2*(C+1))).mp (min_le_right (d/2) (1/(2*(C+1))))
  change t*(2*(C+1)) ≤ 1 at w
  have s := z t (by rwa [abs_of_pos u])
  change |costF target46 edge46 (chart46 t) (onesF 1) -
    costF target46 edge46 (chart46 0) (onesF 1) - _ * t| ≤ C*t^2 at s
  rw [away46 t u,atOpt min46,base46] at s
  norm_num [fDot] at s
  have h1 : t ≤ 1 := by nlinarith only [w,mul_pos c u]
  have h2 : t^2 ≤ t := by nlinarith
  nlinarith only [s,w,u,mul_le_mul_of_nonneg_left h2 c.le]

private theorem absDot (X Y : RMat m n) : |fDot X Y| ≤ fLen X*fLen Y := by
  have h := dotCs (-X) Y
  rw [fLen,sqNeg] at h
  have e : fDot (-X) Y = - fDot X Y := by
    simp [fDot,neg_mul,Finset.sum_neg_distrib]
  rw [e] at h
  exact abs_le.mpr ⟨neg_le.mp h,dotCs X Y⟩

private theorem dotAdd (X Y Z : RMat m n) : fDot X (Y+Z) = fDot X Y + fDot X Z := by
  simp [fDot,mul_add,Finset.sum_add_distrib]

private theorem dotAddL (X Y Z : RMat m n) : fDot (X+Y) Z = fDot X Z + fDot Y Z := by
  rw [dotFlip,dotAdd,dotFlip Z X,dotFlip Z Y]

private theorem obsFour (E : Obs m n) (A B C D : RMat m n) :
    fDot (sample E (A+B)) (C+D) =
    fDot (sample E A) C + fDot (sample E A) D +
    (fDot (sample E B) C + fDot (sample E B) D) := by
  have h : sample E (A+B) = sample E A + sample E B := by
    ext i j
    by_cases k : (i,j) ∈ E <;> simp [sample,k]
  rw [h,dotAddL,dotAdd,dotAdd]

private theorem obsDot (E : Obs m n) (X Y : RMat m n) :
    |fDot (sample E X) Y| ≤ fLen (sample E X)*fLen (sample E Y) := by
  have q : fDot (sample E X) Y = fDot (sample E X) (sample E Y) := by
    unfold fDot
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases k : (i,j) ∈ E <;> simp [sample,k]
  rw [q]
  exact absDot _ _

def claim_66 : Prop :=
  ∀ (m n r : ℕ) (g : Arc m r) (f : Arc n r) (s : GridV r)
    (E : Obs m n) (S : RMat r r),
    g.valid → f.valid → sourceFactors g.U s f.U →
    optF (makeM g.U s f.U) E (g.X 1) (f.X 1) S →
    let A := g.U * (S-diagonal s) * f.Uᵀ
    let B := g.D * S * f.Dᵀ
    let C := g.D * S * f.Hᵀ
    let D := g.H * S * f.Dᵀ
    |fDot (sample E (A+B)) (C+D)| ≤
      4 * (fLen (sample E C)+fLen (sample E D)) * (fLen (sample E A)+fLen (sample E B))

private theorem obsB3 (E : Obs m n) (A B C D : RMat m n) :
    |fDot (sample E (A+B)) (C+D)| ≤
      4 * (fLen (sample E C)+fLen (sample E D)) * (fLen (sample E A)+fLen (sample E B)) := by
  rw [obsFour]
  have l := abs_add_le (fDot (sample E A) C) (fDot (sample E A) D)
  have k := abs_add_le (fDot (sample E B) C) (fDot (sample E B) D)
  have t := mul_nonneg (add_nonneg (fLenNN (sample E C)) (fLenNN (sample E D)))
    (add_nonneg (fLenNN (sample E A)) (fLenNN (sample E B)))
  apply (abs_add_le _ _).trans
  linarith only [l,k,obsDot E A C,obsDot E A D,obsDot E B C,obsDot E B D,t]

theorem prove_claim_66 : claim_66 := by
  intro m n r g f s E S _ _ _ _
  exact obsB3 _ _ _ _ _

private theorem normalDrop (D : RMat m n) (S Q : RMat r r)
    (X W : RMat m r) (Y : RMat n r) (p : Wᵀ*X = 0) :
    fDot (D*Y*Sᵀ-X*Q) W = fDot D (W*S*Yᵀ) := by
  have hx := congrArg Matrix.transpose p
  rw [transpose_mul,transpose_transpose,transpose_zero] at hx
  rw [dotFlip,dotMinus,dotFlip W (X*Q),dotL,hx,dotFlip W (D*Y*Sᵀ),
    dotR,transpose_transpose,dotR]
  simp [fDot]

private theorem gradTangent (M : RMat m n) (E : Obs m n)
    (X W : RMat m r) (Y Z : RMat n r) (S : RMat r r)
    (p : Wᵀ*X = 0) (q : Zᵀ*Y = 0) :
    fDot (gradXpaper M E X Y S) W + fDot (gradYpaper M E X Y S) Z =
    fDot (sample E (X*S*Yᵀ-M)) (X*S*Zᵀ+W*S*Yᵀ) := by
  let D := sample E (X*S*Yᵀ-M)
  have h : fDot (gradYpaper M E X Y S) Z = fDot D (X*S*Zᵀ) := by
    have k := normalDrop Dᵀ Sᵀ ((1/(n:ℝ)) • (Yᵀ * (sample E (M-X*S*Yᵀ))ᵀ * X * S))
      Y Z X q
    rw [transpose_transpose] at k
    rw [← dotTranspose D,transpose_mul,transpose_mul,transpose_transpose,← Matrix.mul_assoc]
    exact k
  rw [h,gradXpaper,normalDrop _ _ _ _ _ _ p,dotAdd,add_comm]

def claim_64 : Prop :=
  ∀ (m n r : ℕ) (g : Arc m r) (f : Arc n r) (s : GridV r)
    (E : Obs m n) (S : RMat r r),
    g.valid → f.valid → sourceFactors g.U s f.U →
    optF (makeM g.U s f.U) E (g.X 1) (f.X 1) S →
    let X := g.X 1
    let Y := f.X 1
    let M := makeM g.U s f.U
    let P := g.U*S*f.Dᵀ+g.D*S*f.Uᵀ
    let Q := g.U*(S-diagonal s)*f.Uᵀ+g.D*S*f.Dᵀ
    let R := g.U*S*f.Hᵀ+g.H*S*f.Uᵀ
    let T := g.D*S*f.Hᵀ+g.H*S*f.Dᵀ
    let L := fDot (sample E (X*S*Yᵀ-M)) (X*S*f.Hᵀ+g.H*S*Yᵀ)
    let J := fDot (sample E (leadingTS g.U f.U s g.D f.D S+g.D*S*f.Dᵀ)) (R+T)
    fDot (gradXpaper M E X Y S) g.H + fDot (gradYpaper M E X Y S) f.H = L ∧
    L = J ∧
    J ≥ fDot (sample E P) R - |fDot (sample E P) T| -
        |fDot (sample E Q) R| - |fDot (sample E Q) T|

private theorem obsLower (E : Obs m n) (P Q R T : RMat m n) :
    fDot (sample E (P+Q)) (R+T) ≥ fDot (sample E P) R - |fDot (sample E P) T| -
        |fDot (sample E Q) R| - |fDot (sample E Q) T| := by
  rw [obsFour]
  linarith only [neg_le_abs (fDot (sample E P) T),neg_le_abs (fDot (sample E Q) R),
    neg_le_abs (fDot (sample E Q) T)]

private theorem mixGram (g : Arc n r) (h : g.valid) (a b c d : GridV r)
    (hb : ∀ j, g.θ j = 0 → b j = 0) (hd : ∀ j, g.θ j = 0 → d j = 0) :
    (g.mix a b)ᵀ * g.mix c d =
    g.R * ((n:ℝ) • diagonal (fun j => a j*c j+b j*d j)) * g.Rᵀ := by
  have zeroA (u v : GridV r) (hv : ∀ j, g.θ j = 0 → v j = 0) :
      (g.A*diagonal u)ᵀ * (g.L*diagonal v) = 0 := by
    have e : g.Aᵀ * g.L * diagonal v = 0 := by
      ext i j
      rw [Matrix.mul_diagonal,Matrix.zero_apply]
      by_cases l : g.θ j = 0
      · rw [hv j l,mul_zero]
      · rw [g.ortho h i j l,zero_mul]
    rw [transpose_mul, Matrix.mul_assoc,← Matrix.mul_assoc g.Aᵀ,e,Matrix.mul_zero]
  have t := congrArg Matrix.transpose (zeroA c b hb)
  rw [transpose_mul,transpose_transpose,transpose_zero] at t
  have gram (X : RMat n r) (k : frame X) (u v : GridV r) :
      (X*diagonal u)ᵀ * (X*diagonal v) = (n:ℝ) • diagonal (fun i => u i*v i) := by
    rw [transpose_mul, Matrix.mul_assoc,← Matrix.mul_assoc Xᵀ,k,
      Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,diagonal_transpose,diagonal_mul_diagonal]
  rw [Arc.mix,Arc.mix,transpose_mul,transpose_transpose,← Matrix.mul_assoc,
    Matrix.mul_assoc g.R,Arc.axes,Arc.axes,transpose_add,Matrix.add_mul,Matrix.mul_add (g.A*diagonal a)ᵀ,
    Matrix.mul_add (g.L*diagonal b)ᵀ,zeroA a d hd,t,zero_add,add_zero,gram g.A (g.aFrame h),gram g.L (g.leftFrame h),
    ← smul_add,← diagonal_add]

private theorem arcTangent (g : Arc n r) (h : g.valid) :
    g.Hᵀ * g.X 1 = 0 := by
  rw [Arc.H,g.atOne,mixGram g h _ _ _ _ (by intro j hj; simp [hj]) (by intro j hj; simp [hj])]
  have z : (fun j => -g.θ j*sin (g.θ j) * cos (g.θ j)+ g.θ j*cos (g.θ j)*sin (g.θ j)) =
      (fun _ => (0:ℝ)) := by funext j; ring
  rw [z,diagonal_zero,smul_zero,Matrix.mul_zero,Matrix.zero_mul]

theorem prove_claim_64 : claim_64 := by
  intro m n r g f s E S h k _ _
  dsimp only
  refine ⟨gradTangent _ _ _ _ _ _ _ (arcTangent g h) (arcTangent f k),?_,?_⟩
  · rw [resExpand]
    unfold Arc.D
    congr 1
    simp only [transpose_sub,Matrix.mul_sub,Matrix.sub_mul]
    abel
  · have e : leadingTS g.U f.U s g.D f.D S+g.D*S*f.Dᵀ =
        (g.U*S*f.Dᵀ+g.D*S*f.Uᵀ)+(g.U*(S-diagonal s)*f.Uᵀ+g.D*S*f.Dᵀ) := by
          unfold leadingTS
          abel
    rw [e]
    exact obsLower _ _ _ _ _

def claim_57 : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ (m n r : ℕ) (g : Arc m r) (f : Arc n r) (s : GridV r)
    (lo hi μ ε : ℝ), sourceFactors g.U s f.U → spectrumIn s lo hi →
    arcZone g f μ (d*lo/hi) → drawOK m n ε →
    let P := g.D * diagonal s * f.Uᵀ
    let Q := g.U * diagonal s * f.Dᵀ
    let k := ε/(n*√(asp m n))
    let z := 2*k*fSq P + 2*k*fSq Q
    let b := √(asp m n)*n*ε*hi^2
    let t := 2*b*(fSq g.D/m + fSq f.D/n)
    avgInd m n (edgePr m n ε) (fun E => obsSq E (Q+P)) = k*fSq (P+Q) ∧
    k*fSq (P+Q) = z ∧ z ≤ t ∧ t ≤ 4*b*(vSq g.θ+vSq f.θ)

private theorem motion60 (k : ℕ) (w : ℝ) (p : 0 < w) (q : w < π/2) (hk : 0 < k) :
    0 < fSq ((spike k w).D * (onesF (k+1))ᵀ) := by
  rw [← sqTranspose,transpose_mul,transpose_transpose,frameMult (gramOne _),
    sqTranspose,Arc.sqD _ (spikeValid k w hk p.le q.le)]
  simp only [spike,Fin.sum_univ_one]
  have t := Real.sin_pos_of_pos_of_lt_pi (show 0 < w/2 by linarith) (show w/2 < π by linarith)
  positivity

theorem refute_claim_57 : ¬ claim_57 := by
  rintro ⟨d,a,h⟩
  obtain ⟨k,w,kk,p,q,b,e⟩ := smallSpike d a
  have z := zoneSpike d w k k kk (by omega) le_rfl p q b e
  have u : 0 < (k+1:ℕ) := by omega
  have s : spectrumIn (fun _ : Fin 1 => (1:ℝ)) 1 1 :=
    ⟨one_pos,le_rfl,fun _ => ⟨le_rfl,le_rfl⟩⟩
  let l : ℝ := √(((k+1:ℕ):ℝ)*(k+1:ℕ))
  have t : 0 < l := by unfold l;positivity
  have v : drawOK (k+1) (k+1) l := ⟨⟨u,le_rfl⟩,t,le_rfl⟩
  have hh := (h _ _ _ _ _ _ _ _ _ l (allOnesSource _ u 1 one_pos) s
    (by simpa using z : arcZone (spike k w) (spike k 0) 1 (d*1/1)) v).2.1
  have r : (spike k 0).D = 0 := by
    ext i j
    have ij : j = 0 := Subsingleton.elim _ _
    subst j
    simp [Arc.D,spikeX]
    <;> simp [spike,onesF]
  have rt : ((k+1:ℕ):ℝ)*√(asp (k+1) (k+1)) = l :=
    (mul_comm _ _).trans (aspRoot v.1)
  simp only [r,transpose_zero,Matrix.mul_zero,add_zero,rt,div_self t.ne',diagonal_one,
    Matrix.mul_one] at hh
  have y : 0 < fSq ((spike k w).D * (spike k 0).Uᵀ) := motion60 k w p q (by omega)
  linarith only [hh,y,fSqNN (0:RMat (k+1) (k+1))]

theorem Arc.frameX (g : Arc n r) (h : g.valid) : frame (g.X 1) := by
  rw [frame,g.atOne,mixGram g h _ _ _ _ (by intro j hj; simp [hj]) (by intro j hj; simp [hj])]
  have e : (fun j => cos (g.θ j)*cos (g.θ j) + sin (g.θ j)*sin (g.θ j)) =
      (fun _ => (1:ℝ)) := by
    funext j
    simpa only [pow_two] using cos_sq_add_sin_sq (g.θ j)
  rw [e,diagonal_one,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,(g.rot h).2]

private theorem lossFull (M : RMat m n) (X : RMat m r) (Y : RMat n r) (S : RMat r r) :
    lossF M Finset.univ X Y S = fSq (M-X*S*Yᵀ)/2 := by
  rw [lossF,Fintype.sum_prod_type]
  rfl

private theorem optFull {M : RMat m n} {X : RMat m r} {Y : RMat n r} {S : RMat r r}
    (h : Xᵀ*(M-X*S*Yᵀ)*Y = 0) :
    optF M Finset.univ X Y S := by
  intro T
  have q : fDot (M-X*S*Yᵀ) (X*(T-S)*Yᵀ) = 0 := by
    rw [dotFlip,dotR,transpose_transpose,dotL,← Matrix.mul_assoc,h]
    simp [fDot]
  have p : M-X*T*Yᵀ = M-X*S*Yᵀ-X*(T-S)*Yᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul];abel
  rw [lossFull,lossFull,p,dotSumSq (M-X*S*Yᵀ),q,mul_zero,sub_zero]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (fSqNN _)) (by norm_num)

private theorem spikeCor (k : ℕ) (w : ℝ) (h : (spike k w).valid) :
    (spike k w).Uᵀ*(spike k w).X 1 =
      (((k+1:ℕ):ℝ)*cos w) • (1:RMat 1 1) := by
  rw [Arc.atOne, Arc.crossMix _ h _ _ (by intro j hj; simp [hj])]
  change ((k+1:ℕ):ℝ) • makeM (1:RMat 1 1) (fun _ => cos w) 1 = _
  ext i j
  have ij := Subsingleton.elim i j
  subst j
  simp [makeM]

private theorem oneOpt68 (U X : RMat n 1) (u : frame U) (x : frame X) (c : ℝ)
    (k : Uᵀ*X = ((n:ℝ)*c) • (1:RMat 1 1)) :
    optF (makeM U (fun _ => 1) U) Finset.univ X X (c^2 • (1:RMat 1 1)) := by
  have l := congrArg Matrix.transpose k
  rw [transpose_mul,transpose_transpose,transpose_smul,transpose_one] at l
  apply optFull
  rw [makeM,diagonal_one,Matrix.mul_one,Matrix.mul_sub,Matrix.sub_mul,sub_eq_zero,
    ← Matrix.mul_assoc Xᵀ U,Matrix.mul_assoc _ Uᵀ X,k,l,
    ← Matrix.mul_assoc,← Matrix.mul_assoc Xᵀ X,Matrix.mul_assoc _ Xᵀ X,x]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul]
  congr 1
  ring

private theorem cross68 (U X : RMat n 1) (u : frame U) {c : ℝ}
    (k : Uᵀ*X = ((n:ℝ)*c) • (1:RMat 1 1)) (hn : 0 < n) (p : 0 < c) (q : c < 1) :
    let S := c^2 • (1:RMat 1 1)
    0 < fDot (U*S*(X-U)ᵀ) ((X-U)*S*Uᵀ) := by
  have e : Uᵀ*(X-U) = ((n:ℝ)*c-n) • (1:RMat 1 1) := by
    rw [Matrix.mul_sub,k,u,sub_smul]
  have r : 0 < (n:ℝ) := by exact_mod_cast hn
  have neg : (n:ℝ)*c-n < 0 := sub_neg.mpr (mul_lt_of_lt_one_right r q)
  have j := sq_pos_of_ne_zero neg.ne
  dsimp only
  rw [dotR,transpose_transpose,dotL, Matrix.mul_assoc _ Uᵀ (X-U),← Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᵀ (X-U),e]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul]
  simp only [fDot,Fin.sum_univ_one,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul]
  convert mul_pos j (pow_pos p 4) using 1
  ring

def claim_65 : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ (m n r : ℕ) (g : Arc m r) (f : Arc n r) (s : GridV r)
    (E : Obs m n) (S : RMat r r) (lo hi μ : ℝ),
    sourceFactors g.U s f.U → spectrumIn s lo hi → arcZone g f μ (d*lo/hi) →
    0 < E.card → optF (makeM g.U s f.U) E (g.X 1) (f.X 1) S →
    let P := g.U*S*f.Dᵀ
    let Q := g.D*S*f.Uᵀ
    let z := density m n E.card/(2*√((m:ℝ)*n))
    z*fSq (P+Q) = z*fSq P + z*fSq Q + z*fDot P Q

private theorem crossZero {P Q : RMat m n} {z : ℝ} (h : 0 < z)
    (p : z*fSq (P+Q) = z*fSq P + z*fSq Q + z*fDot P Q) :
    fDot P Q = 0 := by
  rw [fSelf,dotAddL,dotAdd,dotAdd,dotFlip Q P,← fSelf,← fSelf] at p
  apply (mul_eq_zero.mp (show z*fDot P Q = 0 by linarith only [p])).resolve_left h.ne'

theorem refute_claim_65 : ¬ claim_65 := by
  rintro ⟨d,a,h⟩
  obtain ⟨k,w,kk,p,q,b,e⟩ := smallSpike (d/2) (by positivity)
  let g := spike k w
  have v : g.valid := spikeValid k w (by omega) p.le q.le
  have t := spikeB k w (by omega) p q e
  have hh : arcZone g g 1 (d*1/1) := by
    refine ⟨le_rfl,v,v,one_pos,?_,t.1,t.1,by simpa using t.2,by simpa using t.2⟩
    simp only [g,spike,vSq,Fin.sum_univ_one,mul_one,div_one]
    nlinarith only [pow_le_pow_left₀ p.le b 2,sq_nonneg d]
  have u : 0 < k+1 := by omega
  have s : spectrumIn (fun _ : Fin 1 => (1:ℝ)) 1 1 :=
    ⟨one_pos,le_rfl,fun _ => ⟨le_rfl,le_rfl⟩⟩
  have n : 0 < (Finset.univ : Obs (k+1) (k+1)).card := by simp
  have cor := spikeCor k w v
  have opt := oneOpt68 _ _ (g.baseFrame v) (g.frameX v) _ cor
  have cl := h _ _ _ g g _ _ _ _ _ _ (allOnesSource _ u 1 one_pos) s hh n opt
  have hcos := Real.cos_pos_of_mem_Ioo (show w ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],q⟩)
  have c := cross68 _ _ (g.baseFrame v) cor u hcos (cosStrict p (by linarith))
  exact c.ne' (crossZero (by unfold density; positivity) cl)

noncomputable def vLen (x : GridV n) := √(vSq x)
noncomputable def svRange (A : RMat m n) : Set ℝ :=
  {s | ∃ x : GridV n, vSq x = 1 ∧ vLen (A *ᵥ x) = s}
noncomputable def svTop (A : RMat m n) := sSup (svRange A)
noncomputable def svBot (A : RMat m n) := sInf (svRange A)

private theorem vLenNN (x : GridV n) : 0 ≤ vLen x := Real.sqrt_nonneg _
private theorem vLenSq (x : GridV n) : vLen x ^ 2 = vSq x := Real.sq_sqrt (vSqNN _)

private theorem vLenAdd (x y : GridV n) : vLen (x+y) ≤ vLen x + vLen y := by
  have c : (∑ i, x i*y i) ≤ vLen x*vLen y := by
    apply le_of_sq_le_sq _ (mul_nonneg (vLenNN _) (vLenNN _))
    rw [mul_pow,vLenSq,vLenSq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  apply le_of_sq_le_sq _ (add_nonneg (vLenNN _) (vLenNN _))
  rw [vLenSq,add_sq,vLenSq,vLenSq]
  simp only [vSq,Pi.add_apply,add_sq,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  linarith

private theorem mvLen (A : RMat m n) {x : GridV n} (h : vSq x = 1) :
    vLen (A *ᵥ x) ≤ fLen A := by
  apply le_of_sq_le_sq _ (fLenNN _)
  rw [vLenSq,fLenSq]
  apply Finset.sum_le_sum
  intro i _
  have e : ((A *ᵥ x) i)^2 ≤ vSq (A i)*vSq x :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x
  rwa [h,mul_one] at e

private theorem svNonempty (A : RMat m n) (p : 0 < n) : (svRange A).Nonempty := by
  let x : GridV n := fun i => if i=⟨0,p⟩ then 1 else 0
  exact ⟨_,x,by simp [vSq,x],rfl⟩

private theorem boundSV {A : RMat m n} (p : 0 < n) {b a : ℝ}
    (h : ∀ x : GridV n, vSq x = 1 → b ≤ vLen (A *ᵥ x) ∧ vLen (A *ᵥ x) ≤ a) :
    b ≤ svBot A ∧ 0 ≤ svBot A ∧ 0 ≤ svTop A ∧ svTop A ≤ a := by
  have h0 : ∀ z ∈ svRange A, 0 ≤ z := by rintro _ ⟨x,w,rfl⟩; exact vLenNN _
  have hh : ∀ z ∈ svRange A, b ≤ z ∧ z ≤ a := by
    rintro _ ⟨x,w,rfl⟩
    exact h x w
  have ne := svNonempty A p
  refine ⟨le_csInf ne (fun z r => (hh z r).1),le_csInf ne h0,?_,
    csSup_le ne (fun z r => (hh z r).2)⟩
  obtain ⟨z,r⟩ := ne
  exact (h0 z r).trans (le_csSup ⟨a,fun t ht => (hh t ht).2⟩ r)

private theorem diagBand {s x : GridV r} {lo hi : ℝ} (p : spectrumIn s lo hi) (u : vSq x=1) :
    lo ≤ vLen (diagonal s *ᵥ x) ∧ vLen (diagonal s *ᵥ x) ≤ hi := by
  have low := p.1
  have high := low.le.trans p.2.1
  constructor
  · apply le_of_sq_le_sq _ (vLenNN _)
    rw [vLenSq,← mul_one (lo^2),← u,vSq,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mulVec_diagonal, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ low.le (p.2.2 i).1 2) (sq_nonneg _)
  · apply le_of_sq_le_sq _ high
    rw [vLenSq,← mul_one (hi^2),← u,vSq,vSq,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mulVec_diagonal, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (low.le.trans (p.2.2 i).1) (p.2.2 i).2 2)
      (sq_nonneg _)

private theorem perturbSV (S : RMat r r) (u : 0 < r) {s : GridV r} {lo hi : ℝ}
    (a : spectrumIn s lo hi) :
    lo - fLen (S-diagonal s) ≤ svBot S ∧ 0 ≤ svBot S ∧
    0 ≤ svTop S ∧ svTop S ≤ hi + fLen (S-diagonal s) := by
  apply boundSV u
  intro x h
  obtain ⟨l,k⟩ := diagBand a h
  have t := mvLen (S-diagonal s) h
  have v := mvLen (diagonal s-S) h
  have q : fLen (diagonal s-S) = fLen (S-diagonal s) := by
    rw [← neg_sub S, fLen,sqNeg];rfl
  rw [q] at v
  have e := vLenAdd (S *ᵥ x) ((diagonal s-S) *ᵥ x)
  have f := vLenAdd (diagonal s *ᵥ x) ((S-diagonal s) *ᵥ x)
  rw [← Matrix.add_mulVec,show S+(diagonal s-S) = diagonal s by abel] at e
  rw [← Matrix.add_mulVec,show diagonal s+(S-diagonal s) = S by abel] at f
  exact ⟨by linarith only [v,e,l],f.trans (add_le_add k t)⟩

def claim_56 : Prop :=
  ∀ (r : ℕ) (S : RMat r r) (s : GridV r) (lo hi : ℝ),
    0 < r → spectrumIn s lo hi →
    svBot S ^ 2 ≥ lo^2/2-fSq (S-diagonal s) ∧
    svTop S ^ 2 ≤ 2*hi^2+2*fSq (S-diagonal s)

theorem prove_claim_56 : claim_56 := by
  intro r S s lo hi h a
  obtain ⟨b,c,d,e⟩ := perturbSV S h a
  have t := pow_le_pow_left₀ a.1.le (sub_le_iff_le_add.mp b) 2
  have y := pow_le_pow_left₀ d e 2
  rw [← fLenSq]
  exact ⟨by nlinarith only [t,sq_nonneg (svBot S-fLen (S-diagonal s))],
    by nlinarith only [y,sq_nonneg (hi-fLen (S-diagonal s))]⟩

def claim_92 : Prop :=
  ∀ K : ℝ, 0 < K → ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧
    ∀ (r : ℕ) (S : RMat r r) (s : GridV r) (lo hi d : ℝ),
      0 < r → spectrumIn s lo hi → 0 ≤ d → d ≤ lo/(C₀*hi) →
      fSq (S-diagonal s) ≤ K*hi^2*d^2 →
      svTop S ≤ hi+C*hi*d ∧ hi+C*hi*d ≤ 2*hi ∧
      svBot S ≥ lo-C*hi*d ∧ lo-C*hi*d ≥ lo/2

theorem prove_claim_92 : claim_92 := by
  intro K p
  have t := Real.sqrt_pos_of_pos p
  refine ⟨√K,2*√K,t,by positivity,?_⟩
  intro r S s lo hi d u a w v e
  have y := a.2.1
  have j := a.1.trans_le y
  have b := (le_div_iff₀ (by positivity : 0 < 2*√K*hi)).mp v
  have l : fLen (S-diagonal s) ≤ √K*hi*d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [fLenSq,mul_pow,mul_pow,Real.sq_sqrt p.le]
    exact e
  obtain ⟨q,_,_,k⟩ := perturbSV S u a
  exact ⟨by linarith only [k,l],by linarith only [b,y,j],by linarith only [q,l],
    by linarith only [b]⟩

private theorem mvAll (A : RMat m n) (x : GridV n) :
    vLen (A *ᵥ x) ≤ fLen A*vLen x := by
  apply le_of_sq_le_sq _ (mul_nonneg (fLenNN _) (vLenNN _))
  rw [vLenSq,mul_pow,fLenSq,vLenSq,fSq,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x

private theorem gramScale {X : RMat m n} {c : ℝ} (h : Xᵀ*X = c • (1:RMat n n))
    (p : 0 ≤ c) (x : GridV n) : vLen (X *ᵥ x) = √c*vLen x := by
  have a : (X *ᵥ x) ⬝ᵥ (X *ᵥ x) = c*(x ⬝ᵥ x) := by
    rw [Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,← Matrix.dotProduct_mulVec,
      h,Matrix.smul_mulVec, Matrix.one_mulVec,dotProduct_smul,smul_eq_mul]
  have b (k : ℕ) (y : GridV k) : vSq y = y ⬝ᵥ y := by simp [vSq,dotProduct,pow_two]
  rw [vLen,vLen,b,b,a,Real.sqrt_mul p]

private theorem gramIsom {Q : RMat n n} (h : Qᵀ*Q=1) (x : GridV n) :
    vLen (Q *ᵥ x) = vLen x := by
  have u : Qᵀ*Q = (1:ℝ) • (1:RMat n n) := by simpa using h
  simpa using gramScale u zero_le_one x

private theorem clipBand {U P W : RMat n r} {Q R : RMat r r} {δ : ℝ}
    (p : 0 < n) (h : frame U) (g : frame W) (q : rotM Q) (v : P = W*R)
    (d : 0 ≤ δ) (u : fSq (U-P*Q) ≤ n*δ^2) (x : GridV r) :
    (1-δ)*vLen x ≤ vLen (R *ᵥ x) ∧ vLen (R *ᵥ x) ≤ (1+δ)*vLen x := by
  let y := Qᵀ *ᵥ x
  have ne : 0 < (n:ℝ) := by exact_mod_cast p
  have ns := Real.sqrt_pos_of_pos ne
  have hv : vLen y = vLen x := gramIsom (rotateTrans q).1 x
  have sw : (P*Q) *ᵥ y = W *ᵥ (R *ᵥ x) := by
    unfold y
    rw [← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec x Q Qᵀ,q.2,Matrix.one_mulVec,
       v,← Matrix.mulVec_mulVec]
  have f : fLen (U-P*Q) ≤ √(n:ℝ)*δ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [fLenSq,mul_pow,Real.sq_sqrt ne.le]
    exact u
  have j := (mvAll (U-P*Q) y).trans (mul_le_mul_of_nonneg_right f (vLenNN _))
  have k : fLen (P*Q-U) ≤ √(n:ℝ)*δ := by
    rw [← neg_sub U,fLen,sqNeg]
    exact f
  have a := (mvAll (P*Q-U) y).trans (mul_le_mul_of_nonneg_right k (vLenNN _))
  have s := vLenAdd ((P*Q) *ᵥ y) ((U-P*Q) *ᵥ y)
  have b := vLenAdd (U *ᵥ y) ((P*Q-U) *ᵥ y)
  rw [← Matrix.add_mulVec,show P*Q+(U-P*Q)=U by abel,sw,gramScale h ne.le,
    gramScale g ne.le,hv] at s
  rw [← Matrix.add_mulVec,show U+(P*Q-U)=P*Q by abel,sw,gramScale h ne.le,
    gramScale g ne.le,hv] at b
  rw [hv] at j a
  constructor
  · exact le_of_mul_le_mul_left (by linarith only [s,j]) ns
  · exact le_of_mul_le_mul_left (by linarith only [b,a]) ns

def claim_77 : Prop :=
  ∀ (n r : ℕ) (U P : RMat n r) (A R Q : RMat r r) (μ δ : ℝ),
    0 < n → 0 < r → r ≤ n → 0 < μ → 0 ≤ δ → δ ≤ 1/16 →
    frame U → tube U μ → tube P μ → Aᵀ=A → A*R=1 → R*A=1 →
    frame (P*A) → rotM Q → fSq (U-P*Q) ≤ n*δ^2 →
    svTop R ^ 2 ≤ 1+2*δ+δ^2 ∧ svBot R ^ 2 ≥ 1-2*δ-δ^2 ∧
    svTop R ≤ √3 ∧ svBot R ≥ 1/√3 ∧ tube (P*A) (3*μ)

theorem prove_claim_77 : claim_77 := by
  intro n r U P A R Q μ δ hp hr _ _ hd hu h _ l ha ar ra g q f
  have s : Rᵀ=R := by
    have u := congrArg Matrix.transpose ar
    rw [transpose_mul,ha,transpose_one] at u
    calc
      Rᵀ = Rᵀ * (A*R) := by rw [ar,Matrix.mul_one]
      _ = R := by rw [← Matrix.mul_assoc,u, Matrix.one_mul]
  have v : P = P*A*R := by rw [Matrix.mul_assoc,ar,Matrix.mul_one]
  have m := clipBand hp h g q v hd f
  have e : ∀ x : GridV r, vSq x=1 → 1-δ ≤ vLen (R *ᵥ x) ∧ vLen (R *ᵥ x) ≤ 1+δ := by
    intro x hx
    have w : vLen x = 1 := by simp [vLen,hx]
    simpa only [w, mul_one] using m x
  obtain ⟨t,p,a,b⟩ := boundSV hr e
  have w : 0 ≤ 1-δ := by linarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [pow_le_pow_left₀ a b 2]
  · nlinarith only [pow_le_pow_left₀ w t 2,sq_nonneg δ]
  · apply b.trans
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num)]
    nlinarith only [pow_le_pow_left₀ (by linarith : 0 ≤ 1+δ)
      (show 1+δ ≤ 1+1/16 by linarith) 2]
  · refine le_trans ?_ t
    apply le_of_sq_le_sq _ w
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 15/16)
      (show 15/16 ≤ 1-δ by linarith) 2]
  · intro i
    have y : R *ᵥ ((P*A) i) = P i := by
      rw [← Matrix.vecMul_transpose,s]
      exact congrArg (fun B : RMat n r => B i) v.symm
    have u := (m ((P*A) i)).1
    rw [y] at u
    have k : 3/4*vLen ((P*A) i) ≤ vLen (P i) := le_trans
      (mul_le_mul_of_nonneg_right (by linarith : 3/4 ≤ 1-δ) (vLenNN _)) u
    have z := pow_le_pow_left₀ (mul_nonneg (by norm_num) (vLenNN _)) k 2
    rw [mul_pow,vLenSq,vLenSq] at z
    linarith only [z,l i,vSqNN (P i)]

noncomputable def trimCap (X : RMat n r) (μ : ℝ) : RMat n r :=
  of fun i j => if vLen (X i) ≤ √(μ*r) then X i j else X i j/vLen (X i)*√(μ*r)

def preClip (U X : RMat n r) (μ δ : ℝ) : Prop :=
  0 < n ∧ 0 < r ∧ r ≤ n ∧ 0 < μ ∧ 0 ≤ δ ∧ δ ≤ 1/16 ∧
  frame U ∧ frame X ∧ tube U μ ∧ dArc X U ≤ δ

def renorm (P : RMat n r) (A R : RMat r r) :=
  Aᵀ = A ∧ A*R = 1 ∧ R*A = 1 ∧ frame (P*A)

def claim_76 : Prop :=
  ∀ (n r : ℕ) (U X : RMat n r) (A R : RMat r r) (μ δ : ℝ),
    preClip U X μ δ → renorm (trimCap X μ) A R →
    let P := trimCap X μ
    ∃ Q : RMat r r, rotM Q ∧
      let D := U-P*Q
      fSq D ≤ n*δ^2 ∧ (n:ℝ) • (Rᵀ*R) = Pᵀ*P ∧
        Pᵀ*P = Q*((n:ℝ) • (1:RMat r r)-Dᵀ*U+Uᵀ*D+Dᵀ*D)*Qᵀ

private theorem capSame {X : RMat n r} {μ : ℝ} (h : tube X μ) :
    trimCap X μ = X := by
  ext i j
  have l : vLen (X i) ≤ √(μ*r) := Real.sqrt_le_sqrt (h i)
  simp only [trimCap,of_apply,if_pos l]

private theorem arcWithin {U X : RMat n r} {w : GridV r} (h : principal X U w) :
    dArc X U ≤ √(vSq w) := by
  unfold dArc
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro _ ⟨t,_,rfl⟩
    exact Real.sqrt_nonneg _
  · exact ⟨w,h,rfl⟩

private theorem gramBreak (U X : RMat n 1) (p : 0 < n) (u : frame U) (x : frame X)
    {c : ℝ} (s : 0 < c) (a : c < 1) (e : Uᵀ*X = ((n:ℝ)*c) • (1:RMat 1 1))
    (Q : RMat 1 1) (q : rotM Q) :
    let D := U-X*Q
    Xᵀ*X ≠ Q*((n:ℝ) • (1:RMat 1 1)-Dᵀ*U+Uᵀ*D+Dᵀ*D)*Qᵀ := by
  intro D h
  have b : Q 0 0 * Q 0 0 = 1 := by
    simpa [Matrix.mul_apply] using congrArg (fun A : RMat 1 1 => A 0 0) q.1
  have h1 := congrArg (fun A : RMat 1 1 => A 0 0) h
  rw [x] at h1
  have z : (Dᵀ*U) 0 0 = (Uᵀ*D) 0 0 := by
    change (Dᵀ*U)ᵀ 0 0 = _
    rw [transpose_mul,transpose_transpose]
  have hh : (Dᵀ*D) 0 0 = 0 := by
    rw [Matrix.mul_apply,Fin.sum_univ_one,Matrix.mul_apply,Fin.sum_univ_one] at h1
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,
      Matrix.add_apply,transpose_apply,z] at h1
    linarith only [h1,congrArg (fun t => t * ((n:ℝ)+(Dᵀ*D) 0 0)) b]
  have dd : fSq D = 0 := by rw [fSelf,dotTrace,trace,Fin.sum_univ_one,diag_apply,hh]
  have cf : fDot U (X*Q) = (n:ℝ)*c*Q 0 0 := by
    rw [dotTrace,← Matrix.mul_assoc,e]
    simp [trace,Matrix.mul_apply]
  have j : frame (X*Q) := rotFrame x q
  unfold D at dd
  rw [dotSumSq,frameSq u,frameSq j,cf,Nat.cast_one] at dd
  have np : 0 < (n:ℝ) := by exact_mod_cast p
  have bound : Q 0 0 ≤ 1 := by nlinarith only [b,sq_nonneg (Q 0 0-1)]
  linarith only [dd,mul_lt_of_lt_one_right np a,
    mul_le_mul_of_nonneg_left bound (mul_pos np s).le]

private theorem principalFlip {U X : RMat n 1} {w : ℝ} (p : 0 ≤ w) (l : w ≤ π/2)
    (eq : Uᵀ*X = ((n:ℝ)*cos w) • (1:RMat 1 1)) :
    dArc X U ≤ w := by
  have k : principal X U (fun _ => w) := by
    refine ⟨fun _ => ⟨by linarith [pi_pos],l⟩,1,1,by simp [rotM],by simp [rotM],?_⟩
    rw [← transpose_transpose (Xᵀ*U),transpose_mul,transpose_transpose,eq,transpose_smul,transpose_one]
    ext i j
    have ij := Subsingleton.elim i j
    subst j
    simp [makeM]
  simpa [vSq,Real.sqrt_sq p] using arcWithin k

theorem refute_claim_76 : ¬ claim_76 := by
  intro h
  obtain ⟨k,w,d,p,q,b,e⟩ := smallSpike (1/16) (by norm_num)
  let g := spike k w
  have v : g.valid := spikeValid k w (by omega) p.le q.le
  have s := spikeCor k w v
  have t : tube g.U 4 := by
    intro i
    norm_num [g,spike,onesF,vSq]
  have j : preClip g.U (g.X 1) 4 w :=
    ⟨v.1,v.2.1,v.2.2.1,by norm_num,p.le,b,g.baseFrame v,g.frameX v,t,principalFlip p.le q.le s⟩
  have a := capSame (spikeB k w (by omega) p q e).2
  have m : renorm (trimCap (g.X 1) 4) 1 1 := by
    rw [show trimCap (g.X 1) 4 = g.X 1 from a]
    simpa [renorm] using g.frameX v
  obtain ⟨Q,u,_,_,r⟩ := h _ _ _ _ _ _ _ _ j m
  rw [show trimCap (g.X 1) 4 = g.X 1 from a] at r
  have pos := Real.cos_pos_of_mem_Ioo (show w ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],q⟩)
  exact gramBreak _ _ v.1 (g.baseFrame v) (g.frameX v) pos (cosStrict p (by linarith)) s Q u r

def claim_89 : Prop :=
  ∀ (n r : ℕ) (U X : RMat n r) (A R Q : RMat r r) (μ δ : ℝ),
    preClip U X μ δ → renorm (trimCap X μ) A R → rotM Q →
    fSq (U-trimCap X μ*Q) ≤ n*δ^2 →
    let P := trimCap X μ
    let W := P*A
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 3*δ ∧
      IsLeast {u | ∃ T : RMat r r, rotM T ∧ u=(1/(n:ℝ))*fSq (P-W*T)} (d^2) ∧
      d^2 ≤ (1/(n:ℝ))*fSq (W*R-W) ∧
      (1/(n:ℝ))*fSq (W*R-W) = fSq (R-1) ∧
      fSq (R-1) ≤ fSq ((R-1)*(R+1)) ∧
      fSq ((R-1)*(R+1)) ≤ fSq (Rᵀ*R-1) ∧ fSq (Rᵀ*R-1) ≤ 9*δ^2

theorem refute_claim_89 : ¬ claim_89 := by
  intro h
  let U := onesF 2
  have t : tube U 1 := by intro i;norm_num [U,onesF,vSq]
  have f : frame U := gramOne _
  have w : dArc U U ≤ 0 :=
    principalFlip le_rfl (by positivity) (by rw [cos_zero,mul_one];exact f)
  have b : preClip U U 1 0 := ⟨by decide,by decide,by decide,one_pos,le_rfl,by norm_num,f,f,t,w⟩
  have j : renorm (trimCap U 1) (-1) (-1) := by
    rw [capSame t]
    have a : frame (-U) := by rw [frame,transpose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]; exact f
    simpa [renorm] using a
  have v : fSq (U-trimCap U 1*(1:RMat 1 1)) ≤ (2:ℝ)*(0:ℝ)^2 := by
    rw [capSame t];norm_num [fSq, vSq]
  obtain ⟨_,_,_,_,_,_,k,_⟩ := h _ _ U U (-1) (-1) 1 1 0 b j (by simp [rotM]) v
  norm_num [fSq,vSq,Matrix.mul_apply] at k

def regParams (U : RMat m r) (s : GridV r) (V : RMat n r)
    (lo hi μ : ℝ) (k : ℕ) :=
  sourceFactors U s V ∧ spectrumIn s lo hi ∧ 0 < μ ∧ tube U μ ∧ tube V μ ∧
  0 < k ∧ k ≤ m*n

def localLift (U : RMat m r) (V : RMat n r) (μ δ : ℝ)
    (g : Arc m r) (f : Arc n r) :=
  g.U=U ∧ f.U=V ∧ arcZone g f μ δ

noncomputable def regScale (m n r : ℕ) (lo hi μ : ℝ) :=
  μ*√(asp m n)*r * max (log n) (μ*r*√(asp m n)*(hi/lo)^4)

noncomputable def energyAt (M : RMat m n) (E : Obs m n) (μ ε : ℝ) (X : RMat m r) (Y : RMat n r) :=
  costF M E X Y + n*ε*costG μ X Y

def twoSided (M : RMat m n) (s : GridV r) (E : Obs m n)
    (g : Arc m r) (f : Arc n r) (ε lo hi C₁ C₂ : ℝ) :=
  let X := g.X 1
  let Y := f.X 1
  let a := √(asp m n)
  let u := vSq g.θ + vSq f.θ
  let t := costF M E X Y/(n*ε)
  (∃ S, optF M E X Y S) ∧ ∀ S, optF M E X Y S →
    C₁*a*lo^2*u + C₁*a*fSq (S-diagonal s) ≤ t ∧ t ≤ C₂*a*hi^2*u

def claim_13 : Prop :=
  ∃ C₀ C₁ C₂ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
  ∀ (m n r k : ℕ) (U : RMat m r) (s : GridV r) (V : RMat n r) (lo hi μ δ : ℝ),
    regParams U s V lo hi μ k → 0 ≤ δ → δ ≤ lo/(C₀*hi) →
    C₀*regScale m n r lo hi μ ≤ density m n k →
    1-1/(n:ℝ)^4 ≤ pFixed m n k (fun E =>
      ∀ g f, localLift U V μ δ g f →
        twoSided (makeM U s V) s E g f (density m n k) lo hi C₁ C₂)

def claim_14 : Prop :=
  ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧
  ∀ (m n r k : ℕ) (U : RMat m r) (s : GridV r) (V : RMat n r) (lo hi μ δ : ℝ),
    regParams U s V lo hi μ k → 0 ≤ δ → δ ≤ lo/(C₀*hi) →
    C₀*(hi/lo)^2*regScale m n r lo hi μ ≤ density m n k →
    let ε := density m n k
    1-1/(n:ℝ)^4 ≤ pFixed m n k (fun E =>
      ∀ g f, localLift U V μ δ g f →
        ∃ G H, grassGrad (energyAt (makeM U s V) E μ ε) (g.X 1) (f.X 1) G H ∧
          C*n*ε^2*lo^4*(vSq g.θ+vSq f.θ) ≤ fSq G+fSq H)

def claim_83 : Prop :=
  ∃ C₀ C₁ C₁' C₂ C D : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₁' ∧ 0 < C₂ ∧ 0 < C ∧ 0 < D ∧
  ∀ (m n r k : ℕ) (U : RMat m r) (s : GridV r) (V : RMat n r) (lo hi μ δ : ℝ),
    regParams U s V lo hi μ k → 0 ≤ δ → δ ≤ lo/(C₀*hi) →
    C₀*regScale m n r lo hi μ ≤ density m n k →
    let ε := density m n k
    let M := makeM U s V
    1-1/(n:ℝ)^4 ≤ pFixed m n k (fun E =>
      ∀ g f, localLift U V μ δ g f →
        let X := g.X 1
        let Y := f.X 1
        let a := √(asp m n)
        let z := vSq g.θ+vSq f.θ
        let u := costF M E X Y/(n*ε)
        (∃ S, optF M E X Y S) ∧ (∀ S, optF M E X Y S →
          C₁*a*lo^2*z + C₁*a*fSq (S-diagonal s) - C₁'*a*hi*z*fLen (S-diagonal s) ≤ u ∧
          u ≤ C₂*a*hi^2*z ∧
          (δ ≤ 1 → fSq (S-diagonal s) ≤ C*hi^2*z)) ∧
        twoSided M s E g f ε lo hi D C₂)

def claim_85 : Prop :=
  ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧
  ∀ (m n r k : ℕ) (U : RMat m r) (s : GridV r) (V : RMat n r) (lo hi μ δ : ℝ),
    regParams U s V lo hi μ k → 0 ≤ δ → δ ≤ lo/(C₀*hi) →
    C₀*(hi/lo)^2*regScale m n r lo hi μ ≤ density m n k →
    let ε := density m n k
    1-1/(n:ℝ)^4 ≤ pFixed m n k (fun E =>
      ∀ g f, localLift U V μ δ g f →
        ∃ G H P Q, grassGrad (costF (makeM U s V) E) (g.X 1) (f.X 1) G H ∧
          grassGrad (costG μ) (g.X 1) (f.X 1) P Q ∧
          fDot G g.H + fDot H f.H ≥ C*√(asp m n)*n*ε*lo^2*(vSq g.θ+vSq f.θ) ∧
          0 ≤ fDot P g.H + fDot Q f.H)

def claim_84 : Prop :=
  ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧ ∀ (m n r : ℕ) (U : RMat m r) (s : GridV r) (V : RMat n r)
    (μ ε lo hi : ℝ), sourceFactors U s V → spectrumIn s lo hi → 0 < μ → tube U μ → tube V μ →
    drawOK m n ε → C*μ*√(asp m n)*r*log n ≤ ε →
    let p := edgePr m n ε
    let M := makeM U s V
    let event := fun (D : RMat m n) (E : Obs m n) =>
      (1/2)*avgInd m n p (fun F => obsSq F D) ≤ obsSq E D
    let bound := fun (D : RMat m n) (E : Obs m n) =>
      obsSq E D ≤ 2*avgInd m n p (fun F => obsSq F D)
    1-1/(n:ℝ)^5 < pInd m n p (fun E =>
      ∀ g f δ, localLift U V μ δ g f → 0 ≤ δ → δ ≤ lo/(C₀*hi) →
      ∀ S, optF M E (g.X 1) (f.X 1) S →
      event (leadingTS U V s g.D f.D S) E) ∧
    1-1/(n:ℝ)^5 ≤ pInd m n p (fun E =>
      ∀ g f δ, localLift U V μ δ g f → 0 ≤ δ → δ ≤ lo/(C₀*hi) →
      bound (U*diagonal s*f.Dᵀ+g.D*diagonal s*Vᵀ) E)

def loadWindow (E : Obs m n) (a b : ℝ) :=
  let w := log n/log (log n)
  let r := ((Finset.univ.sup (dRow E) : ℕ) : ℝ)
  let c := ((Finset.univ.sup (dCol E) : ℕ) : ℝ)
  a*w ≤ r ∧ r ≤ b*w ∧ a*w ≤ c ∧ c ≤ b*w

def claim_22 : Prop :=
  ∀ α l u : ℝ, 1 ≤ α → 0 < l → l ≤ u →
  ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ (m n k : ℕ), N ≤ n → dimOK m n → asp m n=α → k ≤ m*n →
      l*n ≤ k → (k:ℝ) ≤ u*n →
      1-η ≤ pFixed m n k (fun E => loadWindow E a b)

def claim_29 : Prop :=
  ∀ α : ℝ, 1 ≤ α → ∃ A : ℝ, 0 < A ∧
    ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ m n : ℕ, N ≤ n → dimOK m n → asp m n=α →
    ∀ ε : ℝ, drawOK m n ε →
    1-η ≤ pInd m n (edgePr m n ε) (fun E =>
      ε*√α*n - A*√(n*log n) ≤ E.card ∧
        (E.card:ℝ) ≤ ε*√α*n + A*√(n*log n))

abbrev IndexPair (m n : ℕ) := Finset (Fin m) × Finset (Fin n)

noncomputable def selected (E : Obs m n) : IndexPair m n :=
  (leftSet E,rightSet E)

def lightEvent (M : RMat m n) (b ε C Δ : ℝ) (E : Obs m n) (A : IndexPair m n) :=
  ∃ (x : GridV m) (y : GridV n), mesh Δ x ∧ mesh Δ y ∧
    C*b*√(asp m n*ε) < |zLight x M y A.1 A.2 b ε E|

noncomputable def lossLevel (m n : ℕ) (ε c t : ℝ) :=
  max (exp (-c*ε)) (t*asp m n)

def claim_93 : Prop :=
  ∀ (m n k : ℕ) (M : RMat m n) (b C Δ c t : ℝ),
    dimOK m n → 0 < k → k ≤ m*n → 0 < b → capped M b → 0 < C → 0 < Δ → Δ < 1 →
    0 < c → 0 < t → 1-1/(n:ℝ)^4 < pFixed m n k (fun E => trimOK E c t) →
    let ε := density m n k
    let H := lightEvent M b ε C Δ
    let δ := lossLevel m n ε c t
    let cuts := Finset.univ.filter (fun A : IndexPair m n => fewLost A.1 A.2 δ)
    let q := fun A => pFixed m n k (fun E => H E A ∧ selected E=A)
    pFixed m n k (fun E => H E (selected E)) = ∑ A, q A ∧
    ∑ A, q A ≤ (∑ A ∈ cuts, q A) + 1/(n:ℝ)^4

private theorem fixedAsSum (m n k : ℕ) (P : Obs m n → Prop) :
    pFixed m n k P =
    let sets := (Finset.univ : Obs m n).powersetCard k
    (∑ e ∈ sets, if P e then (1:ℝ) else 0)/sets.card := by
  rw [pFixed]
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

private theorem partition104 (k : ℕ) (H : Obs m n → IndexPair m n → Prop)
    (cuts : Finset (IndexPair m n)) :
    (∑ A ∈ cuts, pFixed m n k (fun E => H E A ∧ selected E=A)) =
    pFixed m n k (fun E => H E (selected E) ∧ selected E ∈ cuts) := by
  simp only [fixedAsSum,← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro E _
  by_cases z : selected E ∈ cuts
  · rw [Finset.sum_eq_single_of_mem (selected E) z]
    · simp [z]
    · intro A _ a
      simp [Ne.symm a]
  · rw [Finset.sum_eq_zero]
    · simp [z]
    · intro A ha
      have r : selected E ≠ A := fun k => z (k.symm ▸ ha)
      simp [r]

private theorem fixedLoser (k : ℕ) (hk : k ≤ m*n) (H T B : Obs m n → Prop)
    (hb : ∀ E : Obs m n, E.card=k → H E → T E → B E) :
    pFixed m n k H + pFixed m n k T ≤ pFixed m n k B + 1 := by
  let s := (Finset.univ : Obs m n).powersetCard k
  have pos : (0:ℝ) < s.card := by
    unfold s
    rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hk
  have hh : (∑ e ∈ s, if H e then (1:ℝ) else 0) + (∑ e ∈ s, if T e then (1:ℝ) else 0)
      ≤ (∑ e ∈ s, if B e then (1:ℝ) else 0) + (s.card:ℝ) := by
    rw [show (s.card:ℝ) = ∑ _ ∈ s,(1:ℝ) by simp,← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e he
    have z := hb e (Finset.mem_powersetCard.mp he).2
    by_cases a : H e <;> by_cases b : T e
    · simp [a,b,z a b]
    · by_cases c : B e <;> norm_num [a,b,c]
    · by_cases c : B e <;> norm_num [a,b,c]
    · by_cases c : B e <;> norm_num [a,b,c]
  have j := div_le_div_of_nonneg_right hh pos.le
  rw [add_div,add_div,div_self pos.ne'] at j
  simp only [fixedAsSum]
  exact j

private theorem trimLoss (E : Obs m n) (a : dimOK m n) {c t : ℝ} (p : 0 < t)
    (h : trimOK E c t) :
    fewLost (leftSet E) (rightSet E) (lossLevel m n (density m n E.card) c t) := by
  let u := exp (-c*density m n E.card)
  let v := t*asp m n
  let d := max u v
  have hi : 1 ≤ asp m n := (le_div_iff₀ (by exact_mod_cast a.1 : (0:ℝ)<n)).mpr
    (by rw [one_mul];exact_mod_cast a.2)
  have l : 1 ≤ (n:ℝ) := by exact_mod_cast a.1
  have r : 1 ≤ (m:ℝ) := by exact_mod_cast (a.1.trans_le a.2)
  have w : t ≤ v := le_mul_of_one_le_right p.le hi
  have o : 0 ≤ v := p.le.trans w
  have f : max (u*m) v ≤ d*m :=
    max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
      ((le_mul_of_one_le_right o r).trans
       (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)))
  have g : max (u*n) t ≤ d*n :=
    max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
      (w.trans ((le_mul_of_one_le_right o l).trans
       (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))))
  change (m:ℝ)-max (u*m) v ≤ _ ∧ (n:ℝ)-max (u*n) t ≤ _ at h
  change fewLost _ _ d
  refine ⟨o.trans (le_max_right _ _),?_,?_⟩
  · linarith only [f,h.1]
  · linarith only [g,h.2]

theorem prove_claim_93 : claim_93 := by
  intro m n k M b C Δ c t h _ hk _ _ _ _ _ _ p e
  let H := lightEvent M b (density m n k) C Δ
  let R := fun E : Obs m n => H E (selected E)
  let cuts := Finset.univ.filter (fun A : IndexPair m n => fewLost A.1 A.2
    (lossLevel m n (density m n k) c t))
  let B := fun E : Obs m n => R E ∧ selected E ∈ cuts
  let q := fun A => pFixed m n k (fun E => H E A ∧ selected E=A)
  have all : (∑ A, q A) = pFixed m n k R := by
    simpa only [Finset.mem_univ,and_true] using partition104 k H Finset.univ
  have part : (∑ A ∈ cuts, q A) = pFixed m n k B := partition104 k H cuts
  refine ⟨all.symm,?_⟩
  change (∑ A, q A) ≤ (∑ A ∈ cuts, q A) + _
  rw [all,part]
  have u := fixedLoser k hk R (fun E => trimOK E c t) B (by
    intro E a z r
    refine ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rw [← a]
    exact trimLoss E h p r)
  linarith only [e,u]

def initialSVD (M : RMat m n) (E : Obs m n) (X : RMat m r) (Y : RMat n r) :=
  frame X ∧ frame Y ∧
    ∃ (P : RMat m n) (σ : GridV n) (Q : RMat n n) (S : RMat r r),
      svData (trimmed E M) P σ Q ∧ X*S*Yᵀ = spectral r E.card P σ Q

noncomputable def initScale (m n r k : ℕ) (lo hi ν : ℝ) :=
  (hi/lo)*ν*r*√(asp m n)/√(density m n k)

def claim_46 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (m n r k : ℕ) (U : RMat m r) (s : GridV r) (V : RMat n r) (lo hi μ ν : ℝ),
    regParams U s V lo hi μ k → 0 < ν → incoherent U s V μ ν →
    1-1/(n:ℝ)^3 < pFixed m n k (fun E =>
      ∀ X Y, initialSVD (makeM U s V) E X Y →
        dPair U X V Y ≤ C*initScale m n r k lo hi ν)

def flight (g : Arc n r) :=
  0 < n ∧ 0 < r ∧ r ≤ n ∧ frame g.U ∧ frame g.L ∧ rotM g.R ∧
    (∀ j, 0 ≤ g.θ j) ∧ ∀ j, g.θ j ≠ 0 → ∀ i, (g.Uᵀ*g.L) i j = 0

def lineUpdate (F : RMat m r → RMat n r → ℝ) (γ : ℝ) (X₀ : RMat m r) (Y₀ : RMat n r)
    (X : RMat m r) (Y : RMat n r) (X' : RMat m r) (Y' : RMat n r) :=
  ∃ (g : Arc m r) (f : Arc n r) (t : ℝ),
    g.U=X ∧ f.U=Y ∧ flight g ∧ flight f ∧ grassGrad F X Y g.W f.W ∧
    0 ≤ t ∧ dPair (g.X t) X₀ (f.X t) Y₀ ≤ γ ∧
    (∀ z : ℝ, 0 ≤ z → dPair (g.X z) X₀ (f.X z) Y₀ ≤ γ →
      F (g.X t) (f.X t) ≤ F (g.X z) (f.X z)) ∧
    X'=g.X t ∧ Y'=f.X t

def trajectory (F : RMat m r → RMat n r → ℝ) (γ : ℝ)
    (X : ℕ → RMat m r) (Y : ℕ → RMat n r) :=
  ∀ k : ℕ, frame (X k) ∧ frame (Y k) ∧
    lineUpdate F γ (X 0) (Y 0) (X k) (Y k) (X (k+1)) (Y (k+1))

def exactLimit (M : RMat m n) (E : Obs m n)
    (X : ℕ → RMat m r) (Y : ℕ → RMat n r) :=
  (∀ i, ∃ S, optF M E (X i) (Y i) S) ∧
  ∀ a : ℝ, 0 < a → ∃ K : ℕ, ∀ i : ℕ, K ≤ i → ∀ S, optF M E (X i) (Y i) S →
    fLen (X i*S*(Y i)ᵀ-M) < a

def clipInitial (B A : RMat n r) (μ : ℝ) :=
  if tube B (3*μ) then A=B else
    ∃ Q R, renorm (trimCap B μ) Q R ∧ A=trimCap B μ * Q ∧ tube A (3*μ)

def startClean (M : RMat m n) (E : Obs m n) (μ : ℝ) (X : RMat m r) (Y : RMat n r) :=
  ∃ P Q, initialSVD M E P Q ∧ clipInitial P X μ ∧ clipInitial Q Y μ

def exactSize (m n r k : ℕ) (lo hi μ ν C : ℝ) :=
  C*n*r*√(asp m n)*(hi/lo)^2 *
    max (μ*log n) ((max μ ν)^2*r*√(asp m n)*(hi/lo)^4) ≤ k

def exactEvent (U : RMat m r) (s : GridV r) (V : RMat n r) (E : Obs m n)
    (μ ε γ : ℝ) :=
  let M := makeM U s V
  let F := energyAt M E μ ε
  (∃ (X₀ : RMat m r) (Y₀ : RMat n r), startClean M E μ X₀ Y₀) ∧
    ∀ X₀ Y₀, startClean M E μ X₀ Y₀ →
      dPair U X₀ V Y₀ ≤ γ ∧
      (∃ X Y, X 0=X₀ ∧ Y 0=Y₀ ∧ trajectory F γ X Y) ∧
      ∀ X Y, X 0=X₀ → Y 0=Y₀ → trajectory F γ X Y → exactLimit M E X Y

def asymptoticExact
    (Good : ∀ {m n r : ℕ}, RMat m r → GridV r → RMat n r → Obs m n → ℝ → ℝ → ℝ → Prop) :=
  ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
    ∀ α a b η : ℝ, 1 ≤ α → 0 < a → a ≤ b → 0 < η → ∃ N : ℕ,
    ∀ (m n r k : ℕ) (U : RMat m r) (s : GridV r) (V : RMat n r) (lo hi μ ν : ℝ),
      N ≤ n → asp m n=α → a ≤ lo → hi ≤ b → a ≤ μ → μ ≤ b → a ≤ ν → ν ≤ b →
      regParams U s V lo hi μ k → incoherent U s V μ ν →
      exactSize m n r k lo hi μ ν C →
      1-η ≤ pFixed m n k (fun E =>
        Good U s V E μ (density m n k) (B*initScale m n r k lo hi ν))

def claim_2 : Prop := asymptoticExact (@exactEvent)

def radiusEvent (U : RMat m r) (s : GridV r) (V : RMat n r) (E : Obs m n)
    (μ ε γ : ℝ) :=
  let M := makeM U s V
  ∀ (X : ℕ → RMat m r) (Y : ℕ → RMat n r),
    startClean M E μ (X 0) (Y 0) → dPair U (X 0) V (Y 0) ≤ γ →
    trajectory (energyAt M E μ ε) γ X Y →
    ∀ i : ℕ, dPair (X (i+1)) (X 0) (Y (i+1)) (Y 0) < γ

def claim_81 : Prop := asymptoticExact (@radiusEvent)

def claim_91 : Prop :=
  ∀ (m n r : ℕ) (U : RMat m r) (s : GridV r) (V : RMat n r) (E : Obs m n)
    (lo hi μ δ C₁ C₂ : ℝ) (X : ℕ → RMat m r) (Y : ℕ → RMat n r),
    regParams U s V lo hi μ E.card → 0 < C₁ → 0 < C₂ → 0 < δ →
    δ ≤ √((exp (1/9)-1)/C₂) →
    let M := makeM U s V
    let ε := density m n E.card
    let a := √(asp m n)
    let ρ := n*ε*a*hi^2
    (∀ P Q, frame P → frame Q → tube P (4*μ) → tube Q (4*μ) →
      dPair U P V Q ≤ δ →
      C₁*a*lo^2*dPair U P V Q ^ 2 ≤ costF M E P Q/(n*ε) ∧
      costF M E P Q/(n*ε) ≤ C₂*a*hi^2*dPair U P V Q ^ 2) →
    tube (X 0) (3*μ) → tube (Y 0) (3*μ) →
    dPair U (X 0) V (Y 0) ≤ min 1 (√(C₁/C₂)*(lo/hi))*δ/10 →
    trajectory (fun P Q => costF M E P Q+ρ*costG μ P Q) (δ/4) X Y →
    ∀ j, tube (X j) (4*μ) ∧ tube (Y j) (4*μ) ∧ dPair U (X j) V (Y j) ≤ δ/10

abbrev SubChart (s : Finset (Fin n)) := (↥s → ℝ) →ₗ[ℝ] GridV n

def varPair (M : RMat m n) (q : Fin n) (σ : ℝ) :=
  (∀ H : SubChart (Finset.Ici q), Function.Injective H →
    ∃ z, vSq (H z)=1 ∧ σ ≤ vLen (M *ᵥ (H z))) ∧
  (∃ H : SubChart (Finset.Ici q), Function.Injective H ∧
    ∀ z, vSq (H z)=1 → vLen (M *ᵥ (H z)) ≤ σ) ∧
  (∀ H : SubChart (Finset.Iic q), Function.Injective H →
    ∃ z, vSq (H z)=1 ∧ vLen (M *ᵥ (H z)) ≤ σ) ∧
  (∃ H : SubChart (Finset.Iic q), Function.Injective H ∧
    ∀ z, vSq (H z)=1 → σ ≤ vLen (M *ᵥ (H z)))

def claim_40 : Prop :=
  ∀ (m n : ℕ) (M : RMat m n) (E : Obs m n) (X : RMat m n) (σ : GridV n) (Y : RMat n n),
    dimOK m n → svData (trimmed E M) X σ Y → ∀ q, varPair (trimmed E M) q (σ q)

private noncomputable def padChart (Y : RMat n n) (s : Finset (Fin n)) : SubChart s where
  toFun z := Y *ᵥ (fun i => if h : i ∈ s then z ⟨i,h⟩ else 0)
  map_add' z w := by
    rw [← Matrix.mulVec_add]
    congr 1
    funext i
    by_cases a : i ∈ s <;> simp [a]
  map_smul' k z := by
    simp only [RingHom.id_apply]
    rw [← Matrix.mulVec_smul]
    congr 1
    funext i
    by_cases a : i ∈ s <;> simp [a]

private theorem padUndo {Y : RMat n n} (h : Yᵀ*Y=1)
    (s : Finset (Fin n)) (z : ↥s → ℝ) :
    Yᵀ *ᵥ (padChart Y s z) = fun i => if h : i ∈ s then z ⟨i,h⟩ else 0 := by
  change Yᵀ *ᵥ (Y *ᵥ _) = _
  rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec]

private theorem padInj {Y : RMat n n} (h : Yᵀ*Y=1) (s : Finset (Fin n)) :
    Function.Injective (padChart Y s) := by
  intro z w e
  have u := congrArg (fun v => Yᵀ *ᵥ v) e
  simp only [padUndo h] at u
  funext i
  simpa [i.property] using congrFun u i.val

private noncomputable def blockMap (Y : RMat n n) {s : Finset (Fin n)}
    (H : SubChart s) (q : Fin n) : (↥s → ℝ) →ₗ[ℝ] (↥(s.erase q) → ℝ) where
  toFun x i := (Yᵀ *ᵥ H x) i.val
  map_add' z w := by simp [Matrix.mulVec_add];rfl
  map_smul' c z := by simp [Matrix.mulVec_smul];rfl

private theorem pickSub (Y : RMat n n) {s : Finset (Fin n)} (q : Fin n) (hq : q∈s)
    (H : SubChart s) (h : Function.Injective H) :
    ∃ z, vSq (H z) = 1 ∧ ∀ i ∈ s.erase q, (Yᵀ *ᵥ H z) i = 0 := by
  let B := blockMap Y H q
  have r : ¬ Function.Injective B := by
    intro f
    have e := LinearMap.finrank_le_finrank_of_injective f
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_coe,Fintype.card_coe] at e
    exact (not_le_of_gt (Finset.card_erase_lt_of_mem hq)) e
  unfold Function.Injective at r
  obtain ⟨z,k⟩ := not_forall.mp r
  obtain ⟨w,l⟩ := not_forall.mp k
  obtain ⟨a,b⟩ := not_imp.mp l
  have u : B (z-w)=0 := by rw [map_sub,a,sub_self]
  have d : 0 < vSq (H (z-w)) := by
    apply lt_of_le_of_ne (vSqNN _)
    intro e
    have g := (Finset.sum_eq_zero_iff_of_nonneg
      (f:=fun i => (H (z-w) i)^2) (fun _ _ => sq_nonneg _)).mp e.symm
    apply b
    apply h
    apply sub_eq_zero.mp
    rw [← map_sub]
    funext i
    exact sq_eq_zero_iff.mp (g i (Finset.mem_univ _))
  let t := (vLen (H (z-w)))⁻¹
  refine ⟨t • (z-w),?_,?_⟩
  · rw [map_smul]
    have e (x : GridV n) : vSq (t • x) = t^2*vSq x := by
      simp [vSq,mul_pow, Finset.mul_sum]
    rw [e,show t^2 = (vSq (H (z-w)))⁻¹ by rw [show t=(vLen (H (z-w)))⁻¹ from rfl,inv_pow,vLenSq],
      inv_mul_cancel₀ d.ne']
  · intro i hi
    have e : B (t • (z-w)) = 0 := by rw [map_smul,u,smul_zero]
    exact congrFun e ⟨i,hi⟩

private theorem svExpr {M X : RMat m n} {σ : GridV n} {Y : RMat n n}
    (a : svData M X σ Y) (x : GridV n) (h : vSq x=1) :
    vSq (Yᵀ *ᵥ x) = 1 ∧
    vLen (M *ᵥ x)^2 = ∑ i, (σ i)^2 * ((Yᵀ *ᵥ x) i)^2 := by
  have y : Y * Yᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp a.2.1
  have f := gramIsom (Q:=Yᵀ) (by rwa [transpose_transpose]) x
  constructor
  · rw [← vLenSq,f,vLenSq,h]
  · rw [a.2.2.2.2,makeM,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    have g : vLen (X *ᵥ (diagonal σ *ᵥ Yᵀ *ᵥ x)) = vLen (diagonal σ *ᵥ Yᵀ *ᵥ x) := by
      simpa using gramScale (X:=X) (c:=1) (by simpa using a.1) zero_le_one
        (diagonal σ *ᵥ Yᵀ *ᵥ x)
    rw [g,vLenSq,vSq]
    apply Finset.sum_congr rfl
    intro i _
    rw [mulVec_diagonal,mul_pow]

private theorem svBelow {M X : RMat m n} {σ : GridV n} {Y : RMat n n}
    (a : svData M X σ Y) (q : Fin n) (x : GridV n) (h : vSq x=1)
    (p : ∀ i, i < q → (Yᵀ *ᵥ x) i=0) :
    vLen (M *ᵥ x) ≤ σ q := by
  obtain ⟨f,g⟩ := svExpr a x h
  apply le_of_sq_le_sq _ (a.2.2.2.1 _)
  rw [g,← mul_one (σ q ^ 2),← f,vSq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases lt_or_ge i q with u|v
  · simp [p i u]
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (a.2.2.2.1 i) (a.2.2.1 v) 2) (sq_nonneg _)

private theorem svAbove {M X : RMat m n} {σ : GridV n} {Y : RMat n n}
    (a : svData M X σ Y) (q : Fin n) (x : GridV n) (h : vSq x=1)
    (p : ∀ i, q < i → (Yᵀ *ᵥ x) i=0) :
    σ q ≤ vLen (M *ᵥ x) := by
  obtain ⟨f,g⟩ := svExpr a x h
  apply le_of_sq_le_sq _ (vLenNN _)
  rw [g,← mul_one (σ q ^ 2),← f,vSq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases lt_or_ge q i with u|v
  · simp [p i u]
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (a.2.2.2.1 q) (a.2.2.1 v) 2) (sq_nonneg _)

theorem prove_claim_40 : claim_40 := by
  intro m n M E X σ Y _ a q
  refine ⟨?_,⟨_,padInj a.2.1 (Finset.Ici q),?_⟩,?_,⟨_,padInj a.2.1 (Finset.Iic q),?_⟩⟩
  · intro H h
    obtain ⟨z,r,w⟩ := pickSub Y q (Finset.mem_Ici.mpr le_rfl) H h
    exact ⟨z,r,svAbove a q _ r (fun i hi =>
      w i (Finset.mem_erase.mpr ⟨hi.ne',Finset.mem_Ici.mpr hi.le⟩))⟩
  · intro z r
    apply svBelow a q _ r
    intro i hi
    rw [padUndo a.2.1]
    simp [not_le.mpr hi]
  · intro H h
    obtain ⟨z,r,w⟩ := pickSub Y q (Finset.mem_Iic.mpr le_rfl) H h
    exact ⟨z,r,svBelow a q _ r (fun i hi =>
      w i (Finset.mem_erase.mpr ⟨hi.ne,Finset.mem_Iic.mpr hi.le⟩))⟩
  · intro z r
    apply svAbove a q _ r
    intro i hi
    rw [padUndo a.2.1]
    simp [not_le.mpr hi]

def scalarOp {Ω : Type} (trig : Prop) (S : Set (Ω → ℝ)) (out : Ω → ℝ) : Prop :=
  (∃ f ∈ S, ∃ g ∈ S, out=(fun u => f u+g u) ∨ out=(fun u => f u-g u) ∨
    out=(fun u => f u*g u) ∨ (out=(fun u => f u/g u) ∧ ∀ u, g u ≠ 0)) ∨
  (∃ f ∈ S, (out=(fun u => √(f u)) ∧ ∀ u, 0 ≤ f u) ∨
    (trig ∧ (out=(fun u => sin (f u)) ∨ out=(fun u => cos (f u))))) ∨
  (∃ f ∈ S, ∃ g ∈ S, ∃ h ∈ S, out=(fun u => if 0 ≤ f u then g u else h u))

def calcBudget {Ω : Type} (trig : Prop) (data answers : Set (Ω → ℝ)) (T : ℕ) :=
  ∃ u : ℕ → Ω → ℝ,
    let stored := fun i => data ∪ {f | ∃ c : ℚ, f=(fun _ => (c:ℝ))} ∪ u '' (Set.Iio i)
    (∀ i, i<T → scalarOp trig (stored i) (u i)) ∧ answers ⊆ stored T

abbrev ClipArg (n r : ℕ) := RMat n r × ℝ

def clipWorks {n r : ℕ} (F : ClipArg n r → RMat n r) :=
  ∀ (U X : RMat n r) (μ δ : ℝ), preClip U X μ δ →
    let W := F (X,μ)
    frame W ∧ tube W (3*μ) ∧ dArc W U ≤ 4*δ

def clipProgram {n r : ℕ} (F : ClipArg n r → RMat n r) (K : ℕ) :=
  calcBudget False
    {f | f=Prod.snd ∨ ∃ i j, f=(fun v : ClipArg n r => v.1 i j)}
    {f | ∃ i j, f=(fun v => F v i j)} K

def claim_11 : Prop :=
  ∃ C N : ℕ, 0<C ∧ ∀ (n r : ℕ), 0 < n → 0 < r → r ≤ n →
    ∃ F : ClipArg n r → RMat n r, clipWorks F ∧
    (N ≤ n → ∃ K : ℕ, K ≤ C*n*r^2 ∧ clipProgram F K)

abbrev GeoArg (n r : ℕ) := {g : Arc n r // flight g} × ℝ

def geoProgram (n r K : ℕ) :=
  calcBudget True
    {f | f=Prod.snd ∨ (∃ i j, f=(fun v : GeoArg n r => v.1.val.U i j)) ∨
      (∃ i j, f=(fun v : GeoArg n r => v.1.val.R i j)) ∨
      (∃ i j, f=(fun v : GeoArg n r => v.1.val.L i j)) ∨
      (∃ j, f=(fun v : GeoArg n r => v.1.val.θ j))}
    {f | ∃ i j, f=(fun v : GeoArg n r => v.1.val.X v.2 i j)} K

def arcShortest (g : Arc n r) :=
  pathJet g.X g.U g.W ∧ (∀ t, frame (g.X t)) ∧
    ∃ a : ℝ, 0 < a ∧ ∀ s t : ℝ, |t-s| ≤ a →
      dArc (g.X s) (g.X t) = |t-s| * vLen g.θ

def claim_42 : Prop :=
  ∃ C N : ℕ, 0<C ∧ ∀ (m n r : ℕ), dimOK m n → 0 < r → r ≤ n →
    (∀ (g : Arc m r) (f : Arc n r), flight g → flight f →
      arcShortest g ∧ arcShortest f) ∧
    (N ≤ n → (∃ K : ℕ, K ≤ C*m*r ∧ geoProgram m r K) ∧
      ∃ L : ℕ, L ≤ C*n*r ∧ geoProgram n r L)

def identifiesRank (E : Obs m n) (r : ℕ) :=
  ∀ A B : RMat m n, A.rank = r → B.rank = r → sample E A=sample E B → A=B

noncomputable def freeDim (m n r : ℕ) : ℕ := r*(m+n-r)

def claim_25 : Prop :=
  ∀ α : ℝ, 1 ≤ α → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ,
    ∀ (m n r : ℕ) (E : Obs m n), sizeOK m n r → N ≤ n → asp m n ≤ α →
    c*n*r ≤ (freeDim m n r:ℝ) ∧ (freeDim m n r:ℝ) ≤ C*n*r ∧
    (identifiesRank E r → c*n*r ≤ E.card)

def fullySeen (E : Obs m n) :=
  (∀ i, 0 < dRow E i) ∧ (∀ j, 0 < dCol E j)

def claim_26 : Prop :=
  (∀ (m n r : ℕ) (E : Obs m n), sizeOK m n r → identifiesRank E r → fullySeen E) ∧
  ∀ α : ℝ, 1 ≤ α → ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ m n k : ℕ, dimOK m n → asp m n=α → N ≤ n → k ≤ m*n →
    (k:ℝ) < c*n*log n → pFixed m n k fullySeen ≤ η

noncomputable def sampleTerm (m n r : ℕ) (lo hi μ ν C : ℝ) :=
  C*n*r*√(asp m n)*(hi/lo)^2 *
    max (μ*log n) ((max μ ν)^2*r*√(asp m n)*(hi/lo)^4)

def claim_90 : Prop :=
  ∀ α a b C L : ℝ, 1 ≤ α → 0 < a → a ≤ b → 0 < C → 0 < L →
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∃ N : ℕ,
    ∀ (m n r : ℕ) (lo hi μ ν : ℝ), sizeOK m n r → asp m n ≤ α → N ≤ n →
      a ≤ lo → lo ≤ hi → hi ≤ b → a ≤ μ → μ ≤ b → a ≤ ν → ν ≤ b →
      let T := sampleTerm m n r lo hi μ ν C
      c*n*log n ≤ T ∧
      ((r:ℝ) ≤ L → T ≤ B*n*log n) ∧
      ((r:ℝ) ≤ L*log n → T ≤ B*n*(log n)^2)

theorem prove_claim_90 : claim_90 := by
  intro α a b C L ha u v p q
  obtain ⟨N,hN⟩ := exists_nat_gt (exp 1)
  let J := b^2*L*√α*(b/a)^4
  let K := max b J
  let D := C*L*√α*(b/a)^2*K
  have bb := u.trans_le v
  have aa : 0 < α := by linarith
  have kp : 0 < K := bb.trans_le (le_max_left _ _)
  refine ⟨C*a,D,mul_pos p u,by unfold D;positivity,N,?_⟩
  intro m n r lo hi μ ν sz al nN alow lh hb um mb un nb
  have np : (0:ℝ) < n := by exact_mod_cast sz.1.1
  have g : 1 ≤ log n := (Real.le_log_iff_exp_le np).mpr
    (hN.le.trans (Nat.cast_le.mpr nN))
  have e : 1 ≤ asp m n := (le_div_iff₀ np).mpr
    (by rw [one_mul]; exact_mod_cast sz.1.2)
  have s := Real.one_le_sqrt.mpr e
  have ss := Real.sqrt_le_sqrt al
  have l := u.trans_le alow
  have z := l.trans_le lh
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast sz.2.1
  have r2 : (1:ℝ) ≤ hi/lo := (one_le_div l).mpr lh
  have gt : hi/lo ≤ b/a := by gcongr
  have y := max_le mb nb
  have l0 : 0 ≤ log n := zero_le_one.trans g
  have pm := u.trans_le um
  have pn := u.trans_le un
  have cut (hr : (r:ℝ) ≤ L*log n) :
      max (μ*log n) ((max μ ν)^2*r*√(asp m n)*(hi/lo)^4) ≤ K*log n := by
    apply max_le
    · exact mul_le_mul_of_nonneg_right (mb.trans (le_max_left _ _)) l0
    · calc
        _ ≤ b^2*(L*log n)*√α*(b/a)^4 := by gcongr
        _ = J*log n := by unfold J;ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) l0
  dsimp only [sampleTerm]
  refine ⟨?_,?_,?_⟩
  · calc
      _ = C*n*1*1*(1:ℝ)^2*(a*log n) := by ring
      _ ≤ C*n*r*√(asp m n)*(hi/lo)^2*(μ*log n) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  · intro hr
    have h := cut (hr.trans (le_mul_of_one_le_right q.le g))
    calc
      _ ≤ C*n*L*√α*(b/a)^2*(K*log n) := by gcongr
      _ = _ := by unfold D;ring
  · intro hr
    have h := cut hr
    calc
      _ ≤ C*n*(L*log n)*√α*(b/a)^2*(K*log n) := by gcongr
      _ = _ := by unfold D;ring

end Audit.A10903
