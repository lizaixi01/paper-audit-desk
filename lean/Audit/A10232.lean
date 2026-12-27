import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Mul
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Gaussian.Multivariate

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232

open Finset Matrix MeasureTheory ProbabilityTheory
variable {n p k m : ℕ}
abbrev V (p : ℕ) := Fin p → ℝ
abbrev Mat (n p : ℕ) := Matrix (Fin n) (Fin p) ℝ
abbrev Idx (p : ℕ) := Finset (Fin p)
def e2 (v : V p) : ℝ := v ⬝ᵥ v
noncomputable def len (x : V p) : ℝ := Real.sqrt (e2 x)
noncomputable def mass (v : V p) : ℝ := ∑ i, |v i|
def cap (v : V p) (a : ℝ) : Prop := ∀ i, |v i| ≤ a
def onSet (v : V p) (T : Idx p) : Prop := ∀ i, i ∉ T → v i = 0
def cut (v : V p) (T : Idx p) : V p := fun i => if i ∈ T then v i else 0
def sparse (v : V p) (s : ℕ) : Prop := ∃ T : Idx p, T.card ≤ s ∧ onSet v T
def unitCols (X : Mat n p) : Prop := ∀ i, e2 (X.col i) = 1
def orthogonal (X : Mat n p) : Prop := ∀ v : V p, Xᵀ *ᵥ X *ᵥ v = v
def rip (X : Mat n p) (s : ℕ) (d : ℝ) : Prop :=
  0 ≤ d ∧ ∀ v : V p, sparse v s →
    (1-d)*e2 v ≤ e2 (X *ᵥ v) ∧ e2 (X *ᵥ v) ≤ (1+d)*e2 v
def delta (X : Mat n p) (s : ℕ) (d : ℝ) : Prop :=
  IsLeast {a | rip X s a} d
def ro (X : Mat n p) (s t : ℕ) (q : ℝ) : Prop :=
  0 ≤ q ∧ ∀ T U : Idx p, T.card ≤ s → U.card ≤ t → Disjoint T U →
    ∀ x y : V p, onSet x T → onSet y U →
    |(X *ᵥ x) ⬝ᵥ (X *ᵥ y)| ≤ q * len x * len y
def theta (X : Mat n p) (s t : ℕ) (q : ℝ) : Prop :=
  IsLeast {a | ro X s t a} q
def design (X : Mat n p) (s : ℕ) (d q : ℝ) : Prop :=
  0 < n ∧ 0 < s ∧ 3*s ≤ p ∧ unitCols X ∧ delta X (2*s) d ∧ theta X s (2*s) q
def feasible (X : Mat n p) (y : V n) (a : ℝ) (b : V p) : Prop :=
  cap (Xᵀ *ᵥ (y - X *ᵥ b)) a
def ds (X : Mat n p) (y : V n) (a : ℝ) (b : V p) : Prop :=
  feasible X y a b ∧ ∀ v, feasible X y a v → mass b ≤ mass v

lemma e2sum (v : V p) : e2 v = ∑ i, v i ^ 2 := by simp [e2, dotProduct, sq]
lemma e2nn (v : V p) : 0 ≤ e2 v := by
  rw [e2sum]; exact sum_nonneg fun _ _ => sq_nonneg _
lemma lensq (v : V p) : len v ^ 2 = e2 v := Real.sq_sqrt (e2nn v)
lemma lenn (v : V p) : 0 ≤ len v := Real.sqrt_nonneg _
lemma massnn (v : V p) : 0 ≤ mass v := sum_nonneg fun i _ => abs_nonneg _
lemma e2zero {v : V p} (hv : e2 v = 0) : v = 0 := by
  apply dotProduct_self_star_eq_zero.mp
  rw [show star v = v by simp]
  exact hv
lemma orth_one : orthogonal (1 : Mat p p) := by intro; simp
lemma unit_orth {X : Mat n p} (h : orthogonal X) : unitCols X := by
  intro i
  have a : e2 (X *ᵥ Pi.single i 1) = 1 := by
    unfold e2
    rw [dotProduct_mulVec, ← mulVec_transpose, h, dotProduct_single_one]
    simp
  simpa using a
lemma norm_orth {X : Mat n p} (h : orthogonal X) (v : V p) :
    e2 (X *ᵥ v) = e2 v := by
  unfold e2
  rw [dotProduct_mulVec, ← mulVec_transpose,h]
lemma delta_orth {X : Mat n p} (h : orthogonal X) (s : ℕ) : delta X s 0 := by
  refine ⟨⟨le_rfl, fun v _ => ?_⟩, fun a ha => ha.1⟩
  simp [norm_orth h]
lemma dot_sep {T U : Idx p} {x y : V p} (hu : Disjoint T U)
    (hx : onSet x T) (hy : onSet y U) : x ⬝ᵥ y = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ T
  · rw [hy i (disjoint_left.mp hu hi),mul_zero]
  · rw [hx i hi,zero_mul]
lemma theta_orth {X : Mat n p} (h : orthogonal X) (s t : ℕ) : theta X s t 0 := by
  refine ⟨⟨le_rfl, fun _ _ _ _ htu _ _ hx hy => ?_⟩, fun _ ha => ha.1⟩
  rw [dotProduct_mulVec, ← mulVec_transpose, h, dot_sep htu hx hy]
  simp
lemma cut_sum (v : V p) (T : Idx p) : cut v T + cut v Tᶜ = v := by
  ext i; by_cases h : i ∈ T <;> simp [cut,h]
lemma on_cut (v : V p) (T : Idx p) : onSet (cut v T) T := by
  intro i hi; simp [cut,hi]
lemma mass_cut (v : V p) (T : Idx p) : mass (cut v T) = ∑ i ∈ T, |v i| := by
  simp [mass,cut,apply_ite abs,← sum_filter]
lemma e2_cut (v : V p) (T : Idx p) : e2 (cut v T) = ∑ i ∈ T, v i ^ 2 := by
  simp [e2sum,cut,← sum_filter]
lemma mass_split (v : V p) (T : Idx p) : mass (cut v T) + mass (cut v Tᶜ) = mass v := by
  rw [mass_cut,mass_cut]; exact sum_add_sum_compl _ _
lemma e2_split (v : V p) (T : Idx p) : e2 (cut v T) + e2 (cut v Tᶜ) = e2 v := by
  rw [e2_cut,e2_cut,e2sum]; exact sum_add_sum_compl _ _
lemma zero_best {X : Mat n p} {y : V n} {a : ℝ} (h : cap (Xᵀ *ᵥ y) a) :
    ds X y a 0 := by
  refine ⟨by simpa [feasible] using h,fun b _ => ?_⟩
  simpa [mass] using massnn b

noncomputable def noise (n : ℕ) (σ : ℝ) : Measure (V n) :=
  Measure.pi fun _ => gaussianReal 0 (σ.toNNReal ^ 2)
noncomputable def proxy (x : V p) (σ : ℝ) : ℝ := ∑ i, min (x i ^ 2) (σ ^ 2)
noncomputable def thresh (p : ℕ) (a : ℝ) := Real.sqrt (2*(1+a)*Real.log p)
noncomputable def confidence (p : ℕ) (a : ℝ) :=
  1 - (Real.sqrt (Real.pi * Real.log p) * (p : ℝ) ^ a)⁻¹
def accurate (X : Mat n p) (b : V p) (σ l a B : ℝ) : Prop :=
  confidence p a < (noise n σ).real {z | ∀ w, ds X (X *ᵥ b + z) (l * σ) w → e2 (w-b) ≤ B}

def claim_1 : Prop := ∀ {n p : ℕ} (X : Mat n p) (b : V p) (S : ℕ) (d q dS σ : ℝ),
    design X S d q → d+q<1 → delta X S dS → sparse b S → 0 ≤ σ →
    ∀ a : ℝ, 0 ≤ a →
      let l := thresh p a
      let C₁ := 4/(1-dS-q)
      accurate X b σ l a (C₁^2 * l^2 * S * σ^2)

noncomputable def Czero (d q : ℝ) :=
  2*Real.sqrt 2 * (1+(1-d^2)/(1-d-q)) + (1+1/Real.sqrt 2) * (1+d)^2/(1-d-q)
noncomputable def Ctwo (d q : ℝ) :=
  2*Czero d q/(1-d-q) + 2*q*(1+d)/(1-d-q)^2 + (1+d)/(1-d-q)
def claim_2 : Prop := ∀ {n p : ℕ} (X : Mat n p) (b : V p) (S : ℕ) (d q σ t : ℝ),
    design X S d q → 0 < t → d+q < 1-t → sparse b S → 0 ≤ σ →
    ∀ a : ℝ, 0 ≤ a →
      let l := (Real.sqrt (1+a) + t⁻¹)*Real.sqrt (2*Real.log p)
      accurate X b σ l a ((Ctwo d q)^2 * l^2 * (σ^2 + proxy b σ))

noncomputable def decayExp (s : ℝ) : ℝ := 1/s - 1/2
def ordered (b : V p) := Antitone (fun i => |b i|)
def decays (b : V p) (R s : ℝ) : Prop :=
  0 < R ∧ 0 < s ∧ s ≤ 1 ∧ ∃ e : Equiv.Perm (Fin p), ordered (b ∘ e) ∧
    ∀ i : Fin p, |b (e i)| ≤ R * ((i.val : ℝ)+1) ^ (-(1/s))
noncomputable def biasTerm (s R : ℝ) (k : ℕ) : ℝ :=
  R^2 * (k : ℝ) ^ (-2*decayExp s)
def claim_3 : Prop := ∀ s d q : ℝ, ∃ C₃ : ℝ, 0 < C₃ ∧
    ∀ {n p : ℕ} (X : Mat n p) (b : V p) (Sstar : ℕ) (R σ : ℝ),
    design X Sstar d q → d+q < 1 → decays b R s → 0 ≤ σ →
    confidence p 0 < (noise n σ).real {z | ∀ w, ds X (X *ᵥ b + z) (thresh p 0 * σ) w →
      ∀ S : ℕ, 1 ≤ S → S ≤ Sstar →
      e2 (w-b) ≤ C₃ * (2*Real.log p) * (S*σ^2 + biasTerm s R S)}

def claim_22 : Prop := ContinuousAt (fun x : ℝ × ℝ => Ctwo x.1 x.2) (0,0) ∧
    Ctwo 0 0 = 2*(4*Real.sqrt 2 + 1 + 1/Real.sqrt 2) + 1 ∧ Ctwo 0 0 ≤ 16

theorem prove_claim_22 : claim_22 := by
  refine ⟨?_,?_,?_⟩
  · unfold Ctwo Czero
    fun_prop (disch := norm_num)
  · unfold Ctwo Czero; ring
  · have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hp : 0 < Real.sqrt 2 := by positivity
    have h2 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      apply (div_eq_iff hp.ne').mpr; nlinarith
    have h3 : Real.sqrt 2 ≤ 13 / 9 := by nlinarith
    unfold Ctwo Czero
    rw [h2]; linarith

def topOutside (v : V p) (T U : Idx p) (S : ℕ) : Prop :=
  U.card = S ∧ Disjoint T U ∧ ∀ i ∈ U, ∀ j ∉ T ∪ U, |v j| ≤ |v i|

def claim_4 : Prop := ∀ {n p : ℕ} (X : Mat n p) (S : ℕ) (d q : ℝ)
    (T U : Idx p) (h : V p), design X S d q → d+q<1 →
    T.card = S → topOutside h T U S →
    let A := T ∪ U
    len (cut h A) ≤ len (cut (Xᵀ *ᵥ X *ᵥ h) A)/(1-d) +
      q/((1-d) * Real.sqrt S) * mass (cut h Tᶜ) ∧
    e2 h ≤ e2 (cut h A) + (S : ℝ)⁻¹ * mass (cut h Tᶜ)^2

def claim_5 : Prop := ∀ {n p : ℕ} (X : Mat n p) (S : ℕ) (d : ℝ) (b : V p),
    0 < n → unitCols X → 0 < S → 2*S ≤ p → delta X (2*S) d →
    len (X *ᵥ b) ≤ Real.sqrt (1+d) * (len b + (Real.sqrt (2*S))⁻¹ * mass b)

def agreesDual (X : Mat n p) (v c : V p) (T : Idx p) : Prop :=
  ∀ j ∈ T, (Xᵀ *ᵥ X *ᵥ v) j = c j

def claim_6 : Prop := ∀ {n p : ℕ} (X : Mat n p) (S : ℕ) (d q : ℝ) (T : Idx p) (c : V p),
    design X S d q → d+q<1 → T.card ≤ 2*S → onSet c T →
    ∃ (v : V p) (E : Idx p), onSet v T ∧ Disjoint T E ∧ E.card ≤ S ∧
    agreesDual X v c T ∧
    (∀ j ∉ T ∪ E, |(Xᵀ *ᵥ X *ᵥ v) j| ≤ q/((1-d)*Real.sqrt S) * len c) ∧
    len (cut (Xᵀ *ᵥ X *ᵥ v) E) ≤ q/(1-d) * len c ∧
    len v ≤ 1/(1-d) * len c ∧ mass v ≤ Real.sqrt (2*S)/(1-d) * len c

def claim_7 : Prop := ∀ {n p : ℕ} (X : Mat n p) (S : ℕ) (d q : ℝ) (T : Idx p) (c : V p),
    design X S d q → d+q<1 → T.card ≤ S → onSet c T →
    ∃ v : V p, agreesDual X v c T ∧
    (∀ j ∉ T, |(Xᵀ *ᵥ X *ᵥ v) j| ≤ q/((1-d-q)*Real.sqrt S) * len c) ∧
    len v ≤ 1/(1-d-q) * len c ∧ mass v ≤ Real.sqrt (2*S)/(1-d-q) * len c

def claim_8 : Prop := ∀ {n p : ℕ} (X : Mat n p) (S : ℕ) (d q l : ℝ) (b : V p),
    design X S d q → d+q<1 → sparse b S → 0 < l → len b < l*Real.sqrt S →
    ∃ u v : V p, b = u+v ∧ len u ≤ (1+d)/(1-d-q) * len b ∧
    mass u ≤ (1+d)/(1-d-q) * (e2 b / l) ∧
    ∀ j, |(Xᵀ *ᵥ X *ᵥ v) j| < (1-d^2)/(1-d-q) * l

lemma eplus (x y : V p) : e2 (x+y) = e2 x + e2 y + 2 * (x ⬝ᵥ y) := by
  unfold e2
  rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm y x]; ring
lemma eminus (x y : V p) : e2 (x-y) = e2 x + e2 y - 2 * (x ⬝ᵥ y) := by
  unfold e2
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm y x]; ring
lemma escale (x : V p) (a : ℝ) : e2 (a • x) = a^2 * e2 x := by
  unfold e2; rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]; ring

lemma restrictedPolar {X : Mat n p} {s t : ℕ} {d : ℝ} (h : rip X (s+t) d) : ro X s t d := by
  refine ⟨h.1,?_⟩
  intro T U ht hu htu x y hx hy
  have card : (T∪U).card ≤ s+t := (card_union_le T U).trans (Nat.add_le_add ht hu)
  have bound (v w : V p) (hv : onSet v T) (hw : onSet w U) :
      2*|(X *ᵥ v) ⬝ᵥ (X *ᵥ w)| ≤ d * (e2 v+e2 w) := by
    have p1 : sparse (v+w) (s+t) := by
      refine ⟨_,card,?_⟩
      intro i hi
      simp only [mem_union,not_or] at hi
      simp [hv i hi.1,hw i hi.2]
    have p2 : sparse (v-w) (s+t) := by
      refine ⟨_,card,?_⟩
      intro i hi
      simp only [mem_union,not_or] at hi
      simp [hv i hi.1,hw i hi.2]
    have a := h.2 _ p1
    have b := h.2 _ p2
    rw [mulVec_add,eplus,eplus,dot_sep htu hv hw] at a
    rw [mulVec_sub,eminus,eminus,dot_sep htu hv hw] at b
    rcases le_total 0 ((X *ᵥ v) ⬝ᵥ (X *ᵥ w)) with h0|h0
    · rw [abs_of_nonneg h0]; linarith
    · rw [abs_of_nonpos h0]; linarith
  rcases (lenn x).eq_or_lt with hz|h1
  · have hx0 := e2zero (v:=x) (by rw [←lensq,←hz];norm_num)
    simp [hx0,← hz,len,e2]
  rcases (lenn y).eq_or_lt with hz|h2
  · have hy0 := e2zero (v:=y) (by rw [←lensq,←hz];norm_num)
    simp [hy0,← hz,len,e2]
  have a := bound (len y • x) (len x • y)
    (fun i hi => by simp [hx i hi]) (fun i hi => by simp [hy i hi])
  rw [mulVec_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      abs_mul,abs_mul,abs_of_pos h2,abs_of_pos h1,escale,escale,←lensq x,←lensq y] at a
  apply le_of_mul_le_mul_left _ (show 0 < 2*len y*len x by positivity)
  linarith

lemma joinRip {X : Mat n p} {s t : ℕ} {d q : ℝ} (st : s ≤ t)
    (hd : rip X t d) (hq : ro X s t q) : rip X (s+t) (d+q) := by
  refine ⟨add_nonneg hd.1 hq.1,?_⟩
  rintro v ⟨A,hA,hv⟩
  obtain ⟨T,hta,ht⟩ := exists_subset_card_eq (show min s A.card ≤ A.card from min_le_right _ _)
  let U := A \ T
  have hu : U.card ≤ t := by
    unfold U; rw [card_sdiff_of_subset hta,ht]; omega
  have htu : Disjoint T U := disjoint_left.mpr fun _ h hh => (mem_sdiff.mp hh).2 h
  have hx : T.card ≤ s := by omega
  let x := cut v T
  let y := cut v Tᶜ
  have sy : onSet y U := by
    intro i hi
    by_cases a : i ∈ T
    · simp [y,cut,a]
    · have b : i ∉ A := fun b => hi (mem_sdiff.mpr ⟨b,a⟩)
      simp [y,cut,hv i b]
  have h1 := hd.2 x ⟨T,hx.trans st,on_cut v T⟩
  have h2 := hd.2 y ⟨U,hu,sy⟩
  have h3 := hq.2 T U hx hu htu x y (on_cut v T) sy
  have h4 : 2 * (q * len x * len y) ≤ q * (e2 x+e2 y) := by
    rw [←lensq,←lensq]
    nlinarith [mul_nonneg hq.1 (sq_nonneg (len x - len y))]
  have e : x + y = v := cut_sum .. 
  have t1 : e2 x + e2 y = e2 v := e2_split ..
  rw [←t1,←e,mulVec_add,eplus]
  constructor <;> linarith [(abs_le.mp h3).1,(abs_le.mp h3).2]

def claim_9 : Prop := ∀ {n p : ℕ} (X : Mat n p) (s t : ℕ) (d a q : ℝ),
    0 < s → s ≤ t → s+t ≤ p → delta X (s+t) d → delta X t a → theta X s t q →
    d-a ≤ q ∧ q ≤ d

theorem prove_claim_9 : claim_9 := by
  intro n p X s t d a q _ st _ hd ha hq
  have e : d ≤ a+q := hd.2 (joinRip st ha.1 hq.1)
  exact ⟨by linarith,hq.2 (restrictedPolar hd.1)⟩

def claim_57 : Prop := ∀ {n p : ℕ} (X : Mat n p) (S : ℕ) (d q e : ℝ),
    design X S d q → delta X (3*S) e →
    q ≤ e ∧ (d+e < 1 → d+q < 1)

theorem prove_claim_57 : claim_57 := by
  intro n p X S d q e h he
  rw [show 3*S = S + 2*S by omega] at he
  have z : q ≤ e := h.2.2.2.2.2.2 (restrictedPolar he.1)
  exact ⟨z,fun w => by linarith⟩

def claim_10 : Prop := ∀ {n p : ℕ} (X : Mat n p) (d lam σ : ℝ) (r : V n),
    0 < n → 0 < p → 0 < lam → 0 ≤ σ → delta X 1 d →
    (∀ i, |(Xᵀ *ᵥ r) i| ≤ lam * σ * len (X.col i)) →
    cap (Xᵀ *ᵥ r) (Real.sqrt (1+d) * lam * σ) ∧
    ∀ i, len (X.col i) < Real.sqrt (1+d)

lemma col_bound (X : Mat n p) {d : ℝ} (h : delta X 1 d) (i : Fin p) :
    len (X.col i) ≤ Real.sqrt (1+d) := by
  have hs : sparse (Pi.single i 1 : V p) 1 := by
    refine ⟨{i}, by simp,fun j hj => ?_⟩
    simp only [mem_singleton] at hj
    simp [hj]
  apply Real.sqrt_le_sqrt
  have hd : e2 (Pi.single i 1 : V p) = 1 := by
    unfold e2; rw [dotProduct_single_one]; simp
  simpa [hd] using (h.1.2 _ hs).2

lemma uniform_col (X : Mat n p) {d a σ : ℝ} (r : V n)
    (ha : 0 < a) (hs : 0 ≤ σ) (h : delta X 1 d)
    (hr : ∀ i, |(Xᵀ *ᵥ r) i| ≤ a * σ * len (X.col i)) :
    cap (Xᵀ *ᵥ r) (Real.sqrt (1+d)*a*σ) := by
  intro i
  calc
    _ ≤ a*σ*len (X.col i) := hr i
    _ ≤ a*σ*Real.sqrt (1+d) := mul_le_mul_of_nonneg_left (col_bound X h i) (by positivity)
    _ = _ := by ring

theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  have a := (h (1 : Mat 2 2) 0 1 1 0 (by decide) (by decide)
    one_pos zero_le_one (delta_orth orth_one _) (fun i => by
      simp [len,unit_orth orth_one i])).2 0
  unfold len at a
  rw [unit_orth (orth_one (p:=2)) 0] at a
  norm_num at a

def claim_11 : Prop := ∀ {m n p : ℕ} (U : Mat m n) (X : Mat n p)
    (y : V n) (b : V p) (lam σ : ℝ), orthogonal U → unitCols X → 0 < lam → 0 ≤ σ →
    (U * X)ᵀ *ᵥ ((U * X) *ᵥ b - U *ᵥ y) = Xᵀ *ᵥ (X *ᵥ b - y) ∧
    (feasible (U*X) (U *ᵥ y) (lam*σ) b ↔ feasible X y (lam*σ) b) ∧
    (ds (U*X) (U *ᵥ y) (lam*σ) b ↔ ds X y (lam*σ) b)

theorem prove_claim_11 : claim_11 := by
  intro m n p U X y b lam σ hu _ _ _
  have f (v : V p) (a : ℝ) : feasible (U*X) (U *ᵥ y) a v ↔ feasible X y a v := by
    unfold feasible
    rw [← mulVec_mulVec,← mulVec_sub,transpose_mul,← mulVec_mulVec,hu]
  refine ⟨?_,f _ _,?_⟩
  · rw [← mulVec_mulVec,← mulVec_sub,transpose_mul,← mulVec_mulVec,hu]
  · simp only [ds,f]

def rawFit (X : Mat n p) (y : V n) (a : ℝ) (b : V p) : Prop :=
  cap (y - X *ᵥ b) a ∧ ∀ v, cap (y - X *ᵥ v) a → mass b ≤ mass v

def claim_12 : Prop := ∃ (n p : ℕ) (U : Mat n n) (X : Mat n p) (y : V n)
    (a : ℝ) (b : V p), 0 < n ∧ 0 < p ∧ 0 < a ∧ orthogonal U ∧ unitCols X ∧
    (∀ i, |(U *ᵥ y - (U*X) *ᵥ b) i| < a) ∧ rawFit (U*X) (U *ᵥ y) a b ∧
    ¬cap (y - X *ᵥ b) a ∧ ¬rawFit X y a b

theorem prove_claim_12 : claim_12 := by
  let U : Mat 2 2 := !![3/5,-4/5;4/5,3/5]
  let y : V 2 := ![1,0]
  have g : ∀ i : Fin 2, |(U *ᵥ y - (U*(1 : Mat 2 2)) *ᵥ (0 : V 2)) i| < (9:ℝ)/10 := by
    intro i; fin_cases i <;> norm_num [U,y,mulVec,dotProduct,Fin.sum_univ_two]
  have h : ¬ cap (y - (1 : Mat 2 2) *ᵥ 0) (9/10) := by
    intro he; have v := he 0; norm_num [y] at v
  refine ⟨2,2,U,1,y,9/10,0,by decide,by decide,by norm_num,?_,unit_orth orth_one,
    g,⟨fun i => (g i).le,fun v _ => by simpa [mass] using massnn v⟩,h,fun hh => h hh.1⟩
  intro x; ext i; fin_cases i <;> norm_num [U,mulVec,dotProduct,Fin.sum_univ_two] <;> ring

def epigraph (X : Mat n p) (y : V n) (a : ℝ) (v u : V p) : Prop :=
  (∀ i, -u i ≤ v i ∧ v i ≤ u i) ∧
  ∀ i, -a ≤ (Xᵀ *ᵥ (y - X *ᵥ v)) i ∧ (Xᵀ *ᵥ (y - X *ᵥ v)) i ≤ a
def lpMin (X : Mat n p) (y : V n) (a : ℝ) (v u : V p) : Prop :=
  epigraph X y a v u ∧ ∀ w z, epigraph X y a w z → ∑ i, u i ≤ ∑ i, z i
lemma epi_iff (X : Mat n p) (y : V n) (a : ℝ) (v u : V p) :
    epigraph X y a v u ↔ (∀ i, |v i| ≤ u i) ∧ feasible X y a v := by
  simp only [epigraph,feasible,cap,abs_le]
lemma mix_abs {t u x y : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    |t*x + u*y| ≤ t*|x| + u*|y| := by
  simpa [abs_mul,abs_of_nonneg ht,abs_of_nonneg hu] using abs_add_le (t*x) (u*y)
def claim_14 : Prop := ∀ {n p : ℕ} (X : Mat n p) (y : V n) (lam σ : ℝ),
    unitCols X → 0 < lam → 0 ≤ σ →
    (∀ v w : V p, ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → t+u=1 →
      mass (t • v + u • w) ≤ t * mass v + u * mass w ∧
      (feasible X y (lam*σ) v → feasible X y (lam*σ) w →
        feasible X y (lam*σ) (t • v + u • w))) ∧
    ∀ v, ds X y (lam*σ) v ↔ ∃ z, lpMin X y (lam*σ) v z ∧ ∑ i, z i = mass v

theorem prove_claim_14 : claim_14 := by
  intro n p X y l σ _ _ _
  constructor
  · intro v w t u ht hu htu
    constructor
    · unfold mass; rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_le_sum fun i _ => mix_abs ht hu
    · intro hv hw i
      have he : y-X *ᵥ (t • v + u • w) = t • (y-X *ᵥ v)+u • (y-X *ᵥ w) := by
        rw [mulVec_add,mulVec_smul,mulVec_smul]
        ext j; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        nlinarith [congrArg (fun r : ℝ => r * y j) htu]
      rw [he,mulVec_add,mulVec_smul,mulVec_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
        smul_eq_mul,smul_eq_mul]
      exact (mix_abs ht hu).trans (by
        nlinarith [mul_le_mul_of_nonneg_left (hv i) ht,
          mul_le_mul_of_nonneg_left (hw i) hu,congrArg (fun r : ℝ => r*(l*σ)) htu])
  · intro v
    constructor
    · intro h
      refine ⟨fun i => |v i|,⟨(epi_iff ..).mpr ⟨fun _ => le_rfl,h.1⟩,?_⟩,rfl⟩
      intro w z hz
      obtain ⟨hw,hy⟩ := (epi_iff ..).mp hz
      exact (h.2 w hy).trans (sum_le_sum fun i _ => hw i)
    · rintro ⟨z,⟨hz,h⟩,he⟩
      refine ⟨((epi_iff ..).mp hz).2,fun w hw => ?_⟩
      rw [← he]
      exact h w (fun i => |w i|) ((epi_iff ..).mpr ⟨fun _ => le_rfl,hw⟩)

def padT (T : Idx p) : (T → ℝ) →ₗ[ℝ] V p where
  toFun f i := if h : i ∈ T then f ⟨i,h⟩ else 0
  map_add' := by intro f g;ext i;by_cases h : i ∈ T <;> simp [h]
  map_smul' := by intro a f;ext i;by_cases h : i ∈ T <;> simp [h]

lemma padOn (T : Idx p) (x : T → ℝ) : onSet (padT T x) T := by
  intro i hi;simp [padT,hi]
lemma padInj (T : Idx p) : Function.Injective (padT T) := by
  intro x y h
  ext i
  simpa [padT,i.property] using congrFun h i
lemma ripZero {X : Mat n p} {k : ℕ} {d : ℝ} {v : V p}
    (hr : rip X k d) (hd : d < 1) (hs : sparse v k) (hv : X *ᵥ v = 0) :
    v = 0 := by
  have hh := (hr.2 v hs).1
  rw [hv,show e2 (0:V n) = 0 by simp [e2]] at hh
  exact e2zero (le_antisymm (nonpos_of_mul_nonpos_right hh (by linarith)) (e2nn _))

lemma dimRip {X : Mat n p} {k : ℕ} {d : ℝ}
    (hr : rip X k d) (hd : d < 1) (hk : k ≤ p) : k ≤ n := by
  obtain ⟨T,_,ht⟩ := exists_subset_card_eq (show k ≤ (univ : Idx p).card by simpa)
  let L := X.mulVecLin.comp (padT T)
  have hL : Function.Injective L := by
    intro a b he
    apply padInj T
    apply sub_eq_zero.mp
    refine ripZero hr hd ⟨T,ht.le,?_⟩ ?_
    · intro i hi;rw [Pi.sub_apply,padOn _ _ i hi,padOn _ _ i hi,sub_self]
    · rw [mulVec_sub,sub_eq_zero]
      exact he
  have h := LinearMap.finrank_le_finrank_of_injective hL
  simpa [Module.finrank_pi,ht,V] using h

def claim_16 : Prop :=
    (∀ {n p : ℕ} (X : Mat n p) (S : ℕ) (d : ℝ),
      2*S ≤ p → delta X (2*S) d → n < 2*S → 1 ≤ d) ∧
    ∀ {n p : ℕ} (X : Mat n p) (S : ℕ) (d q : ℝ),
      design X S d q → d+q < 1 → 2*S < n

theorem prove_claim_16 : claim_16 := by
  constructor
  · intro n p X S d hp hd hn
    by_contra! h
    exact hn.not_ge (dimRip hd.1 h hp)
  · intro n p X S d q hx hd
    have hs := hx.2.1
    have hp := hx.2.2.1
    have ro1 : ro X 1 (2*S) q := by
      have a := hx.2.2.2.2.2.1
      exact ⟨a.1,fun T U h => a.2 T U (h.trans hs)⟩
    have h := dimRip (joinRip (show 1 ≤ 2*S by omega) hx.2.2.2.2.1.1 ro1) hd (by omega)
    omega

noncomputable def high (x : V p) (σ : ℝ) : Idx p := univ.filter fun i => σ < |x i|
lemma hi_mem (x : V p) (σ : ℝ) (i : Fin p) : i ∈ high x σ ↔ σ < |x i| := by
  simp [high]
lemma sum_model (x : V p) (I : Idx p) (σ : ℝ) :
    e2 (x - cut x I) + I.card * σ^2 = ∑ i, if i ∈ I then σ^2 else x i^2 := by
  have a : x - cut x I = cut x Iᶜ := by rw [sub_eq_iff_eq_add', cut_sum]
  rw [a,e2_cut,← sum_add_sum_compl I (fun i => if i ∈ I then σ^2 else x i^2)]
  have b : (∑ i ∈ I, if i ∈ I then σ^2 else x i^2) = I.card * σ^2 := by
    calc
      _ = ∑ _i ∈ I, σ^2 := sum_congr rfl fun _ hi => if_pos hi
      _ = _ := by simp
  rw [b,add_comm]
  congr 1
  exact sum_congr rfl fun _ hi => (if_neg (mem_compl.mp hi)).symm

lemma high_eval (x : V p) {σ : ℝ} (hs : 0 ≤ σ) :
    e2 (x-cut x (high x σ)) + (high x σ).card * σ^2 = proxy x σ := by
  rw [sum_model]
  apply sum_congr rfl
  intro i _
  simp only [hi_mem]
  split
  next h => exact (min_eq_right (by nlinarith [sq_abs (x i)])).symm
  next h => exact (min_eq_left (by nlinarith [abs_nonneg (x i),sq_abs (x i)])).symm

def claim_21 : Prop := ∀ {p : ℕ} (x : V p) (σ : ℝ), 0 ≤ σ →
    IsLeast (Set.range fun I : Idx p => e2 (x-cut x I)+ I.card * σ^2) (proxy x σ)

theorem prove_claim_21 : claim_21 := by
  intro p x σ hs
  refine ⟨⟨_,high_eval x hs⟩,?_⟩
  rintro _ ⟨I,rfl⟩
  dsimp only
  rw [sum_model]
  apply sum_le_sum
  intro i _
  split
  · exact min_le_right _ _
  · exact min_le_left _ _

def claim_23 : Prop := ∀ {n p : ℕ} (X : Mat n p) (S : ℕ) (T U : Idx p),
    0 < n → 0 < S → 2*S ≤ p → unitCols X → T.card = S → U.card = S → Disjoint T U →
    (∃ h : V p, h ≠ 0 ∧ onSet h (T ∪ U) ∧ X *ᵥ h = 0) →
    ∃ b b' : V p, b ≠ b' ∧ onSet b T ∧ onSet b' U ∧ X *ᵥ b = X *ᵥ b' ∧
      (b-b' ≠ 0 ∧ X *ᵥ (b-b') = 0)

theorem prove_claim_23 : claim_23 := by
  rintro n p X S T U _ _ _ _ _ _ _ ⟨h,h0,hs,hX⟩
  have he : cut h T - (-cut h Tᶜ) = h := by rw [sub_neg_eq_add, cut_sum]
  have hu : onSet (-cut h Tᶜ) U := by
    intro i hi
    by_cases ht : i ∈ T
    · simp [cut,ht]
    · have hn := hs i (by simp [ht,hi])
      simp [cut,hn]
  have hx : X *ᵥ (cut h T - (-cut h Tᶜ)) = 0 := by rw [he,hX]
  refine ⟨cut h T,-cut h Tᶜ,sub_ne_zero.mp (show cut h T - (-cut h Tᶜ) ≠ 0 by rw [he]; exact h0),
    on_cut h T,hu,sub_eq_zero.mp (by rw [← mulVec_sub,hx]),by rw [he]; exact h0,hx⟩

def identifiable (X : Mat n p) (S : ℕ) : Prop :=
  ∀ b b' : V p, sparse b S → sparse b' S → X *ᵥ b = X *ᵥ b' → b = b'

def claim_24 : Prop := ∀ {n p : ℕ} (X : Mat n p) (S : ℕ),
    0 < n → 0 < S → 3*S ≤ p → unitCols X → identifiable X S →
    ∃ d : ℝ, delta X (2*S) d ∧ d < 1

noncomputable def distinctDesign : Mat 6 6 := !![1,3/5,3/5,0,0,0;
  0,4/5,0,0,0,0; 0,0,4/5,0,0,0; 0,0,0,1,0,0; 0,0,0,0,1,0; 0,0,0,0,0,1]
lemma distinct_unit : unitCols distinctDesign := by
  intro i; fin_cases i <;> norm_num [e2sum,distinctDesign,Fin.sum_univ_succ,Matrix.col]
lemma distinct_inj : identifiable distinctDesign 2 := by
  intro x y _ _ h
  have b (i : Fin 6) := congrFun h i
  have b0 := b 0; have b1 := b 1; have b2 := b 2
  norm_num [mulVec,dotProduct,Fin.sum_univ_succ,distinctDesign] at b0 b1 b2
  ext i
  have a := b i
  fin_cases i <;> norm_num [mulVec,dotProduct,Fin.sum_univ_succ,distinctDesign] at a ⊢ <;> linarith

theorem refute_claim_24 : ¬claim_24 := by
  intro h
  obtain ⟨d,hd,lt⟩ := h distinctDesign 2 (by decide) (by decide) (by decide) distinct_unit distinct_inj
  let w : V 6 := ![1,1,1,0,0,0]
  have s : sparse w (2*2) := by
    refine ⟨{0,1,2},by decide,?_⟩
    intro i hi; fin_cases i <;> norm_num [w] <;> norm_num at hi
  have hi := (hd.1.2 w s).2
  norm_num [e2sum,Fin.sum_univ_succ,w,mulVec,dotProduct,distinctDesign] at hi
  linarith

def claim_26 : Prop := ∀ {p : ℕ} (x : V p) (R σ s : ℝ), decays x R s →
    0 < σ → ((high x σ).card : ℝ) ≤ (R/σ)^(1/s)

theorem prove_claim_26 : claim_26 := by
  rintro p x R σ s ⟨hr,hs,h1,e,_,h⟩ hσ
  by_cases hi : (high x σ).Nonempty
  · obtain ⟨i,hi,himax⟩ := exists_max_image (high x σ) e.symm hi
    let j := e.symm i
    have card : (high x σ).card ≤ j.val+1 := by
      have z : (high x σ).image e.symm ⊆ Iic j := by
        intro l hl
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hl
        exact mem_Iic.mpr (himax a ha)
      simpa [card_image_of_injective _ e.symm.injective,Fin.card_Iic] using card_le_card z
    have hh := h j
    rw [show e j = i from e.apply_symm_apply i,Real.rpow_neg (by positivity),←div_eq_mul_inv] at hh
    have hp : σ ≤ R/((j.val:ℝ)+1)^(1/s) := ((hi_mem ..).mp hi).le.trans hh
    have q : ((j.val:ℝ)+1)^(1/s) ≤ R/σ :=
      (le_div_iff₀ hσ).mpr (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hp)
    have h2 : 1 ≤ 1/s := (le_div_iff₀ hs).mpr (by simpa)
    have a1 : (1:ℝ) ≤ j.val+1 := by simp
    have a2 : (j.val:ℝ)+1 ≤ ((j.val:ℝ)+1)^(1/s) :=
      (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le a1 h2)
    exact (show ((high x σ).card:ℝ) ≤ (j.val:ℝ)+1 by exact_mod_cast card).trans
      ((a2.trans q).trans ((Real.rpow_one _).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le (a1.trans (a2.trans q)) h2)))
  · rw [not_nonempty_iff_eq_empty.mp hi,card_empty,Nat.cast_zero]
    positivity

def claim_36 : Prop := ∀ s : ℝ, 0 < s → s ≤ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ {p : ℕ} (x : V p) (R : ℝ) (S : ℕ) (T : Idx p),
    decays x R s → 0 < S → S ≤ p → topOutside x ∅ T S →
    mass (cut x Tᶜ) / Real.sqrt S ≤ C * R * (S:ℝ) ^ (-decayExp s)

theorem refute_claim_36 : ¬claim_36 := by
  intro H
  obtain ⟨C,_,hc⟩ := H 1 one_pos le_rfl
  obtain ⟨p,hp,hp1⟩ := ((Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (Filter.eventually_gt_atTop (C+1))).and (Filter.eventually_ge_atTop 1)).exists
  let x : V p := fun i => 1/((i.val:ℝ)+1)
  let j : Fin p := ⟨0,hp1⟩
  have pos (i : Fin p) : 0 < x i := by unfold x; positivity
  have ht : ordered x := by
    intro a b hab
    dsimp only
    rw [abs_of_pos (pos a), abs_of_pos (pos b)]
    unfold x; exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (show a.val ≤ b.val from hab) 1)
  have hdec : decays x 1 1 := by
    refine ⟨one_pos,one_pos,le_rfl,Equiv.refl _,ht,?_⟩
    intro i
    change |x i| ≤ 1 * _
    rw [abs_of_pos (pos i)]
    simp [x,one_div,Real.rpow_neg_one]
  have htop : topOutside x ∅ {j} 1 := by
    refine ⟨by simp,by simp,?_⟩
    intro i hi a _
    rw [mem_singleton] at hi
    subst i
    exact ht (show j ≤ a from Nat.zero_le _)
  have q := hc x 1 1 {j} hdec one_pos hp1 htop
  simp only [Nat.cast_one,Real.sqrt_one,div_one,mul_one,Real.one_rpow] at q
  have e : mass (cut x {j}) = 1 := by rw [mass_cut,sum_singleton,abs_of_pos (pos j)];simp [x,j]
  have ex : mass x = ∑ i ∈ range p, (1/((i:ℝ)+1)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => abs_of_pos (pos i)
  change C+1 < ∑ i ∈ range p, (1/((i:ℝ)+1)) at hp
  linarith [mass_split x {j}]

noncomputable def soft (y a : ℝ) := max (|y|-a) 0 * (if y < 0 then -1 else if y = 0 then 0 else 1)
lemma softFeasible {a : ℝ} (y : ℝ) (ha : 0 ≤ a) : |y-soft y a| ≤ a := by
  unfold soft
  rw [abs_le]
  rcases lt_trichotomy y 0 with h|h|h
  · rw [abs_of_neg h,if_pos h]
    rcases le_total (-y-a) 0 with h1|h1
    · rw [max_eq_right h1]; constructor <;> linarith
    · rw [max_eq_left h1]; constructor <;> linarith
  · simp [h,ha]
  · rw [abs_of_pos h,if_neg h.not_gt,if_neg h.ne']
    rcases le_total (y-a) 0 with h1|h1
    · rw [max_eq_right h1]; constructor <;> linarith
    · rw [max_eq_left h1]; constructor <;> linarith
lemma softBest {x y a : ℝ} (h : |y-x| ≤ a) :
    |soft y a| ≤ |x| ∧ (|x| ≤ |soft y a| → x=soft y a) := by
  have hh := abs_le.mp h
  by_cases hy : |y| ≤ a
  · have hv : soft y a = 0 := by simp [soft,max_eq_right (sub_nonpos.mpr hy)]
    simp [hv]
  rw [not_le] at hy
  unfold soft; rw [max_eq_left (sub_pos.mpr hy).le]
  rcases lt_trichotomy y 0 with k|k|k
  · rw [if_pos k,abs_of_neg k,abs_of_neg (show x < 0 by rw [abs_of_neg k] at hy; linarith),
        abs_of_neg (show (-y-a)*(-1) < 0 by rw [abs_of_neg k] at hy; linarith)]
    constructor
    · linarith
    · intro;linarith
  · simp [k] at hy
    linarith [abs_nonneg (y-x)]
  · rw [if_neg k.not_gt,if_neg k.ne',abs_of_pos k,abs_of_pos (show x > 0 by rw [abs_of_pos k] at hy; linarith),
        abs_of_pos (show (y-a)*1 > 0 by rw [abs_of_pos k] at hy; linarith)]
    constructor
    · linarith
    · intro;linarith

lemma orthoDS {X : Mat n p} (hx : orthogonal X) (y : V n) {a : ℝ} (ha : 0 ≤ a) (w : V p) :
    ds X y a w ↔ ∀ i, w i = soft ((Xᵀ *ᵥ y) i) a := by
  let u := Xᵀ *ᵥ y
  let q : V p := fun i => soft (u i) a
  have fe (v : V p) : feasible X y a v ↔ ∀ i, |u i-v i| ≤ a := by
    unfold feasible
    rw [mulVec_sub,hx]; rfl
  have hq : feasible X y a q := (fe q).mpr fun i => softFeasible _ ha
  have best (v : V p) (hv : feasible X y a v) (i : Fin p) : |q i| ≤ |v i| :=
    (softBest ((fe v).mp hv i)).1
  constructor
  · intro hh i
    apply (softBest ((fe w).mp hh.1 i)).2
    by_contra! hc
    exact (not_lt.mpr (hh.2 q hq)) (sum_lt_sum (fun j _ => best w hh.1 j)
      ⟨i,mem_univ i,hc⟩)
  · intro h
    have e : w = q := funext h
    rw [e]
    exact ⟨hq,fun v hv => sum_le_sum fun j _ => best v hv j⟩

def claim_29 : Prop := ∀ {p : ℕ} (X : Mat p p) (y w : V p) (lam σ : ℝ),
    orthogonal X → 0 < lam → 0 ≤ σ →
    (feasible X y (lam*σ) w ↔ cap (Xᵀ *ᵥ y - w) (lam*σ)) ∧
    (ds X y (lam*σ) w ↔ ∀ i, w i = soft ((Xᵀ *ᵥ y) i) (lam*σ))

theorem prove_claim_29 : claim_29 := by
  intro p X y w l σ h hl hs
  exact ⟨by unfold feasible;rw [mulVec_sub,h],orthoDS h y (by positivity) w⟩

lemma cone {b w : V p} {T : Idx p} (hs : onSet b T) (hw : mass w ≤ mass b) :
    mass (cut (w-b) Tᶜ) ≤ mass (cut (w-b) T) := by
  have hl : mass (cut b T) ≤ mass (cut (w-b) T) + mass (cut w T) := by
    rw [mass_cut,mass_cut,mass_cut,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [Pi.sub_apply,abs_sub_comm]
    simpa using abs_add_le (b i - w i) (w i)
  have h0 : cut b Tᶜ = 0 := by
    ext i
    by_cases h : i ∈ T
    · simp [cut,h]
    · simp [cut,h,hs i h]
  have he : cut (w-b) Tᶜ = cut w Tᶜ := by
    ext i
    by_cases h : i ∈ T
    · simp [cut,h]
    · simp [cut,h,hs i h]
  have a : mass (cut b Tᶜ) = 0 := by simp [h0,mass]
  rw [he]
  linarith [mass_split b T,mass_split w T]

lemma slab {X : Mat n p} {b w : V p} {a : ℝ} {y : V n}
    (hb : feasible X y a b) (hw : feasible X y a w) :
    cap (Xᵀ *ᵥ X *ᵥ (w-b)) (2*a) := by
  intro j
  have e : X *ᵥ (w-b) = (y-X *ᵥ b) - (y-X *ᵥ w) := by rw [mulVec_sub]; abel
  rw [e,mulVec_sub,Pi.sub_apply]
  exact (abs_sub _ _).trans (by linarith [hb j,hw j])

def claim_33 : Prop := ∀ {n p : ℕ} (X : Mat n p) (b w : V p) (z : V n)
    (l : ℝ) (T : Idx p), 0 < l → unitCols X → (∀ i, i ∈ T ↔ b i ≠ 0) →
    cap (Xᵀ *ᵥ z) l → ds X (X *ᵥ b + z) l w →
    feasible X (X *ᵥ b + z) l b ∧ mass w ≤ mass b ∧
    mass (cut (w-b) Tᶜ) ≤ mass (cut (w-b) T) ∧ cap (Xᵀ *ᵥ X *ᵥ (w-b)) (2*l)

theorem prove_claim_33 : claim_33 := by
  intro n p X b w z l T _ _ hT hz hw
  have hf : feasible X (X *ᵥ b+z) l b := by simpa [feasible] using hz
  have ho : onSet b T := by
    intro i hi
    by_contra hn
    exact hi ((hT i).mpr hn)
  exact ⟨hf,hw.2 b hf,cone ho (hw.2 b hf),slab hf hw.1⟩

lemma id3 : design (1 : Mat 3 3) 1 0 0 := by
  exact ⟨by decide,by decide,by decide,unit_orth orth_one,delta_orth orth_one _,
    theta_orth orth_one _ _⟩
lemma logthree : 1 < Real.sqrt (2*Real.log 3) := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 3 by norm_num)
  have hh : 1 < 2*Real.log 3 := by linarith
  nlinarith [Real.sq_sqrt (show 0 ≤ 2*Real.log 3 by linarith),
    Real.sqrt_nonneg (2*Real.log 3)]
lemma sp_one (c : ℝ) : sparse (![c,0,0] : V 3) 1 := by
  refine ⟨{0},by simp,?_⟩
  intro i hi; fin_cases i <;> simp_all
def claim_35 : Prop := ∀ d q : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ {n p : ℕ} (X : Mat n p) (b w : V p) (z : V n) (S : ℕ) (σ : ℝ),
      design X S d q → d+q<1 → sparse b S → 0 < σ →
      let y := X *ᵥ b + z
      let a := Real.sqrt (2*Real.log p)*σ
      let T := high b σ
      cap (Xᵀ *ᵥ z) a → feasible X y a (cut b T) → ds X y a w →
      e2 (w-cut b T) ≤ C * Real.log p * T.card * σ^2 ∧
      e2 (w-b) ≤ C * Real.log p * T.card * σ^2 + 2*∑ i ∈ univ.filter (fun i => |b i| < σ), b i ^ 2

theorem refute_claim_35 : ¬ claim_35 := by
  intro h
  obtain ⟨C,_,H⟩ := h 0 0
  let b : V 3 := ![1,0,0]
  let l := Real.sqrt (2*Real.log 3)
  have hl : 1 < l := logthree
  have a : cap b l := by intro i; fin_cases i <;> norm_num [b] <;> linarith
  have hh : high b 1 = ∅ := by ext i; fin_cases i <;> norm_num [hi_mem,b]
  have he : cut b (high b 1) = 0 := by ext i; simp [hh,cut]
  have hf : ds (1 : Mat 3 3) b l 0 := zero_best (by simpa using a)
  have hz : cap (0 : V 3) l := by intro i; simp; linarith
  have g := H (1 : Mat 3 3) b 0 0 1 1 id3 (by norm_num) (sp_one _) one_pos
  norm_num [he,-Real.sqrt_mul] at g
  have q := (g hz hf.1 hf).2
  norm_num [e2sum,Fin.sum_univ_succ, sum_filter, hh,b] at q

def effSize (b : V p) (l : ℝ) (m : ℕ) : Prop :=
  IsLeast {k : ℕ | proxy b l ≤ k * l^2} m
def firstPart (b : V p) (m : ℕ) : V p := fun i => if i.val < m then b i else 0
def claim_37 : Prop := ∀ {n p : ℕ} (X : Mat n p) (S S₀ : ℕ) (d q t : ℝ)
    (b w u v : V p) (z : V n), design X S d q → 0 < t → d+q < 1-t →
    sparse b S → ordered b →
    let l := Real.sqrt (2*Real.log p)
    let y := X *ᵥ b + z
    let f := firstPart b S₀
    let a := (1-d^2)/(1-d-q)
    let r := (1+d)/(1-d-q)
    cap (Xᵀ *ᵥ z) l → ds X y ((1+t⁻¹)*l) w → effSize b l S₀ →
    b - f = u + v → len u ≤ r*l*Real.sqrt S₀ → mass u ≤ r*l*S₀ →
    (∀ i, |(Xᵀ *ᵥ X *ᵥ v) i| < a*l) → feasible X y ((1+a)*l) (f+u) →
    cap (Xᵀ *ᵥ X *ᵥ (u-(w-f))) (2*(1+a)*l)

theorem refute_claim_37 : ¬ claim_37 := by
  intro H
  let l := Real.sqrt (2*Real.log 3)
  let b : V 3 := ![6*l,0,0]
  have hl : 0 < l := lt_trans one_pos logthree
  have hf : firstPart b 1 = b := by
    ext i; fin_cases i <;> norm_num [firstPart,b]
  have hord : ordered b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [b,abs_of_pos hl] <;> norm_num at hij <;> linarith
  have hp : proxy b l = l^2 := by
    unfold proxy
    norm_num [Fin.sum_univ_succ,b,min_eq_left (sq_nonneg l),min_eq_right
      (show l^2 ≤ (6*l)^2 by nlinarith [sq_nonneg l])]
  have e : effSize b l 1 := by
    refine ⟨by simp [hp],?_⟩
    intro k hk
    by_contra hn
    have h0 : k = 0 := by omega
    simp [h0,hp] at hk
    nlinarith [sq_pos_of_pos hl]
  have a : ds (1 : Mat 3 3) b (7*l) 0 := by
    apply zero_best
    intro i; fin_cases i <;> norm_num [b,abs_of_pos hl] <;> linarith
  have hz : cap (0 : V 3) l := fun i => by simp [hl.le]
  have hw : feasible (1 : Mat 3 3) b (2*l) b := by
    intro i; simp; linarith
  have g := H (1 : Mat 3 3) 1 1 0 0 (1/6) b 0 0 0 0 id3
    (by norm_num) (by norm_num) (sp_one _) hord
  have h1 : len (0 : V 3) = 0 := by simp [len,e2]
  have h2 : mass (0 : V 3) = 0 := by simp [mass]
  norm_num [hf,h1,h2,-Real.sqrt_mul] at g
  have q := g hz a e (Real.log_pos (by norm_num)) hw 0
  change |6*l| ≤ 4*l at q
  rw [abs_of_pos (by positivity)] at q
  linarith

def basisV (i : Fin p) : V p := Pi.single i 1
lemma singleton_on (i : Fin p) : onSet (basisV i) {i} := by
  intro j hj; simp only [mem_singleton] at hj; simp [basisV,hj]
lemma spike (i : Fin p) : sparse (basisV i) 1 :=
  ⟨{i},by simp,singleton_on i⟩
lemma identical_of_zero {X : Mat n p} {S : ℕ} {q : ℝ}
    (h : design X S 0 q) : orthogonal X := by
  have a (v : V p) (hs : sparse v (2*S)) : e2 (X *ᵥ v) = e2 v := by
    have hh := h.2.2.2.2.1.1.2 v hs
    simp only [add_zero,sub_zero,one_mul] at hh
    exact le_antisymm hh.2 hh.1
  have hg : Xᵀ * X = 1 := by
    ext i j
    have s (l : Fin p) : e2 (X *ᵥ basisV l) = e2 (basisV l) :=
      a _ ⟨{l},by simpa using (show 1 ≤ 2*S by have := h.2.1;omega),singleton_on l⟩
    have sp : sparse (basisV i + basisV j) (2*S) := by
      refine ⟨{i,j},?_,?_⟩
      · have h1 := card_insert_le i ({j} : Idx p)
        simp only [card_singleton] at h1
        have := h.2.1;omega
      · intro l hl
        simp only [mem_insert,mem_singleton,not_or] at hl
        simp [basisV,hl.1,hl.2]
    have g := a _ sp
    rw [mulVec_add,eplus,eplus,s,s] at g
    have he : (X *ᵥ basisV i) ⬝ᵥ (X *ᵥ basisV j) = basisV i ⬝ᵥ basisV j := by linarith
    rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec] at he
    have symm : (Xᵀ * X) j i = (Xᵀ * X) i j := by
      change (Xᵀ * X)ᵀ i j = _
      rw [transpose_mul,transpose_transpose]
    simpa [basisV,Matrix.one_apply,Pi.single_apply,eq_comm,symm] using he
  intro v
  rw [mulVec_mulVec,hg,one_mulVec]

lemma softLoss (b z a : ℝ) (h : |z| ≤ a) :
    (b-soft (b+z) a)^2 ≤ min (b^2) (4*a^2) := by
  have ha := (abs_nonneg _).trans h
  have e := abs_le.mp h
  have g := abs_le.mp (softFeasible (b+z) ha)
  apply le_min
  · by_cases c : |b+z| ≤ a
    · simp [soft,max_eq_right (sub_nonpos.mpr c)]
    rw [not_le] at c
    unfold soft;rw [max_eq_left (sub_pos.mpr c).le]
    rcases lt_trichotomy (b+z) 0 with k|k|k
    · rw [abs_of_neg k] at c
      rw [abs_of_neg k,if_pos k]
      nlinarith [mul_nonneg (show 0 ≤ -(b+z)-a by linarith) (show 0 ≤ -b+z+a by linarith)]
    · simp [k] at c;linarith
    · rw [abs_of_pos k] at c
      rw [abs_of_pos k,if_neg k.not_gt,if_neg k.ne']
      nlinarith [mul_nonneg (show 0 ≤ b+z-a by linarith) (show 0 ≤ b-z+a by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ 2*a-(b-soft (b+z) a) by linarith)
      (show 0 ≤ 2*a+(b-soft (b+z) a) by linarith)]

def claim_38 : Prop := ∀ {n p : ℕ} (X : Mat n p) (S : ℕ) (b w : V p) (z : V n) (l : ℝ),
    design X S 0 0 → 0 < l → cap (Xᵀ *ᵥ z) l → ds X (X *ᵥ b + z) l w →
    orthogonal X ∧ (∀ j, w j = soft ((Xᵀ *ᵥ (X *ᵥ b + z)) j) l) ∧
      e2 (b-w) ≤ ∑ i, min (b i ^ 2) (4*l^2)

theorem prove_claim_38 : claim_38 := by
  intro n p X S b w z l h hl hz hw
  have hx := identical_of_zero h
  have he := (orthoDS hx _ hl.le w).mp hw
  refine ⟨hx,he,?_⟩
  rw [e2sum]
  apply sum_le_sum
  intro i _
  rw [Pi.sub_apply,he,mulVec_add,hx,Pi.add_apply]
  exact softLoss _ _ _ (hz i)

def binaryArray (X : Mat n p) (ε : Mat n p) : Prop :=
  ∀ i j, (ε i j = 1 ∨ ε i j = -1) ∧ X i j = ε i j / Real.sqrt n
def claim_41 : Prop := ∀ {n p : ℕ} (X ε : Mat n p) (b : V p),
    0 < n → binaryArray X ε → unitCols X ∧
      ∀ i, (X *ᵥ b) i = ((∑ j ∈ univ.filter (fun j => ε i j = 1), b j) -
         ∑ j ∈ univ.filter (fun j => ε i j = -1), b j) / Real.sqrt n

theorem prove_claim_41 : claim_41 := by
  intro n p X ε b hn h
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · intro j; rw [e2sum]
    calc
      _ = ∑ _i : Fin n, (1:ℝ)/n := by
        refine sum_congr rfl fun i _ => ?_
        change (X i j)^2 = _
        rw [(h i j).2,div_pow,Real.sq_sqrt h0.le]
        rcases (h i j).1 with h'|h' <;> rw [h'] <;> ring
      _ = _ := by simp [h0.ne']
  · intro i
    rw [sum_filter,sum_filter,←sum_sub_distrib,sum_div]
    unfold mulVec dotProduct
    apply sum_congr rfl; intro j _
    change X i j * b j = _
    rw [(h i j).2]
    rcases (h i j).1 with h'|h' <;> norm_num [h'] <;> ring

noncomputable def printedPhi (k : Fin n → Fin p) : Mat n p :=
  Matrix.of fun i j => Real.sqrt (2/(n:ℝ)) *
    Real.cos (Real.pi * (((k i).val:ℝ)+1/2) * ((j.val:ℝ)+1/2))

def claim_46 : Prop := ∀ {n p : ℕ} (k : Fin n → Fin p) (W : Mat p p)
    (f b : V p) (y z : V n), 0 < n → orthogonal W → f = W *ᵥ b →
    (∀ j, y j = f ⬝ᵥ (printedPhi k) j + z j) → y = (printedPhi k * W) *ᵥ b + z

theorem prove_claim_46 : claim_46 := by
  intro n p k W f b y z _ _ hf hy
  rw [←mulVec_mulVec,←hf]
  ext j; rw [hy,Pi.add_apply,dotProduct_comm];rfl

def claim_49 : Prop :=
    let p₁ := 256^2
    let p₂ := 512^2
    let n₁ := 22*256
    let n₂ := 22*512
    n₁ = 5632 ∧ p₁ = 65536 ∧ n₂ = 11264 ∧ p₂ = 262144 ∧
    (n₁:ℚ)/p₁ = 11/128 ∧ (n₂:ℚ)/p₂ = 11/256 ∧
    |(n₁:ℚ)/p₁ - 86/1000| < 1/2000 ∧ |(n₂:ℚ)/p₂ - 43/1000| < 1/2000 ∧
    |(1 - (n₁:ℚ)/p₁) - 915/1000| < 1/1000 ∧ |(1 - (n₂:ℚ)/p₂) - 96/100| < 1/200

theorem prove_claim_49 : claim_49 := by
  norm_num [claim_49,abs_of_neg,abs_of_pos]

def timesV (v w : V n) : V n := fun i => v i * w i
noncomputable def byV (v w : V n) : V n := fun i => v i / w i
def newtonEquations (F : Mat m p) (l f : V m) (rd : V p) (rc : V m)
    (db : V p) (dl : V m) : Prop :=
  Fᵀ *ᵥ dl = -rd ∧ -timesV l (F *ᵥ db) - timesV f dl = -rc
def claim_52 : Prop := ∀ {m p : ℕ} (F : Mat m p) (l f : V m) (rd : V p)
    (rc : V m) (db : V p) (dl : V m), (∀ i, f i ≠ 0) →
    (newtonEquations F l f rd rc db dl ↔
      dl = -byV (timesV l (F *ᵥ db) - rc) f ∧
      -(Fᵀ *ᵥ timesV (byV l f) (F *ᵥ db)) = -(rd + Fᵀ *ᵥ byV rc f))

theorem prove_claim_52 : claim_52 := by
  intro m p F l f rd rc db dl hf
  let v := F *ᵥ db
  have e : -byV (timesV l v - rc) f = -(timesV (byV l f) v) + byV rc f := by
    ext j
    simp only [Pi.neg_apply,Pi.add_apply,byV,Pi.sub_apply,timesV];ring
  have h1 : -timesV l v - timesV f dl = -rc ↔ dl = -byV (timesV l v - rc) f := by
    rw [funext_iff,funext_iff]
    apply forall_congr'
    intro j
    simp only [Pi.neg_apply,byV,Pi.sub_apply,timesV]
    rw [←neg_div,eq_div_iff (hf j)]
    constructor <;> intro <;> linarith
  change Fᵀ *ᵥ dl = -rd ∧ -timesV l v - timesV f dl = -rc ↔ _
  rw [h1,and_comm]
  apply and_congr_right
  intro he
  rw [he,e,mulVec_add,mulVec_neg,neg_add]
  rw [← sub_eq_add_neg,eq_sub_iff_add_eq]

def blocksF (U : Mat p p) (x u : V p) : Fin 4 → V p :=
  ![x-u,-x-u,U *ᵥ x,-(U *ᵥ x)]
def blocksFt (U : Mat p p) (v : Fin 4 → V p) : V p × V p :=
  (v 0 - v 1 + Uᵀ *ᵥ (v 2 - v 3),-v 0 - v 1)
def gramPart (U : Mat p p) (d : Fin 4 → V p) (x : V p) : V p :=
  Uᵀ *ᵥ timesV (d 2 + d 3) (U *ᵥ x)
def weightedSystem (U : Mat p p) (d : Fin 4 → V p) (x u : V p) : V p × V p :=
  (timesV (d 0+d 1) x + gramPart U d x + timesV (d 1-d 0) u,
   timesV (d 1-d 0) x + timesV (d 0+d 1) u)
def rhsBlocks (yy : V p) (a : ℝ) : Fin 4 → V p :=
  ![0,0,(fun i => a+yy i),(fun i => a-yy i)]
def claim_53 : Prop := ∀ {n p : ℕ} (X : Mat n p) (y : V n) (a : ℝ)
    (b u x z : V p) (d : Fin 4 → V p), 0 < a →
    let U := Xᵀ*X
    let B := rhsBlocks (Xᵀ *ᵥ y) a
    (epigraph X y a b u ↔ ∀ k i, blocksF U b u k i ≤ B k i) ∧
    (0 : V p) ⬝ᵥ b + (fun _ => (1:ℝ)) ⬝ᵥ u = ∑ i, u i ∧
    (∀ v : Fin 4 → V p, (∑ k, v k ⬝ᵥ blocksF U x z k) =
      (blocksFt U v).1 ⬝ᵥ x + (blocksFt U v).2 ⬝ᵥ z) ∧
    blocksFt U (fun k => timesV (d k) (blocksF U x z k)) = weightedSystem U d x z

theorem prove_claim_53 : claim_53 := by
  intro n p X y a b u x z d _
  let U := Xᵀ*X
  refine ⟨?_,?_,?_,?_⟩
  · unfold epigraph
    rw [mulVec_sub,mulVec_mulVec]
    constructor
    · rintro ⟨h,g⟩ k i
      have e := h i
      have r := g i
      simp only [Pi.sub_apply] at r
      fin_cases k <;> simp [blocksF,rhsBlocks] <;> linarith
    · intro h
      have g (i : Fin p) := And.intro (And.intro (h 0 i) (h 1 i)) (And.intro (h 2 i) (h 3 i))
      simp [blocksF,rhsBlocks] at g
      constructor <;> intro i <;> (try simp only [Pi.sub_apply]) <;> constructor <;> linarith [g i]
  · simp [dotProduct]
  · intro v
    change (∑ k, v k ⬝ᵥ blocksF U x z k) = (blocksFt U v).1 ⬝ᵥ x + (blocksFt U v).2 ⬝ᵥ z
    simp [blocksFt,blocksF,Fin.sum_univ_succ,add_dotProduct,sub_dotProduct,neg_dotProduct,
      dotProduct_neg,dotProduct_sub, mulVec_transpose,←dotProduct_mulVec]
    all_goals ring
  · have r : timesV (d 2) (U *ᵥ x) - timesV (d 3) (-(U *ᵥ x)) =
        timesV (d 2 + d 3) (U *ᵥ x) := by
      ext i; simp [timesV];ring
    change (timesV (d 0) (x-z) - timesV (d 1) (-x-z) +
      Uᵀ *ᵥ (timesV (d 2) (U *ᵥ x) - timesV (d 3) (-(U *ᵥ x))),
      -timesV (d 0) (x-z) - timesV (d 1) (-x-z)) = weightedSystem U d x z
    rw [r]
    apply Prod.ext <;> ext i <;> simp [weightedSystem,gramPart,timesV] <;> ring

def elimStep (X : Mat n p) (y : V n) (a : ℝ)
    (b u : V p) (l : Fin 4 → V p) (t : ℝ) (db du : V p) : Prop :=
  let U := Xᵀ*X
  let f := blocksF U b u - rhsBlocks (Xᵀ *ᵥ y) a
  let d := fun j => byV (l j) (f j)
  let rc := fun j i => -(l j i)*(f j i)-1/t
  let s := blocksFt U (fun j => l j + byV (rc j) (f j))
  let r := (s.1,s.2 + fun _ => 1)
  (∀ j i, f j i < 0 ∧ 0 < l j i) → weightedSystem U d db du = r →
    ∀ i, 4/(d 0 i+d 1 i)*d 0 i*d 1 i*db i+(gramPart U d db) i =
        r.1 i - (d 0 i+d 1 i)⁻¹*(d 0 i-d 1 i)*r.2 i ∧
        (d 0 i+d 1 i)*du i = r.2 i - (d 1 i-d 0 i)*db i
def claim_54 : Prop := ∀ {n p : ℕ} (X : Mat n p) (y : V n) (a : ℝ)
    (b u : V p) (l : Fin 4 → V p) (t : ℝ) (db du : V p), 0 < n → 0 < p →
    unitCols X → 0 < a → 0 < t → elimStep X y a b u l t db du

theorem refute_claim_54 : ¬claim_54 := by
  intro H
  let l : Fin 4 → V 1 := ![![1],![2],![1],![1]]
  let db : V 1 := ![-1/14]
  let du : V 1 := ![5/14]
  have q := H (1 : Mat 1 1) 0 1 0 ![1] l 1 db du (by decide) (by decide)
    (unit_orth orth_one) one_pos one_pos
  unfold elimStep at q
  dsimp only at q
  have z : False := by
    have hh := q (by
        intro j i
        fin_cases j <;> fin_cases i <;> norm_num [blocksF,rhsBlocks,l])
      (by
        apply Prod.ext <;> ext i <;> fin_cases i <;>
          norm_num [weightedSystem,gramPart,vecHead,byV,timesV,blocksF,rhsBlocks,blocksFt,l,db,du]) 0
    norm_num [weightedSystem,gramPart,vecHead,byV,timesV,blocksF,rhsBlocks,blocksFt,l,db,du] at hh
  exact z

lemma woodbury (D : Mat p p) (Y : Mat p n) (B : Mat n p)
    (hd : IsUnit D.det) (ha : IsUnit (D+Y*B).det)
    (hu : IsUnit ((1:Mat n n)+B*D⁻¹*Y).det) :
    (D+Y*B)⁻¹ = D⁻¹ - D⁻¹*Y*(1+B*D⁻¹*Y)⁻¹*B*D⁻¹ := by
  let A := D+Y*B
  let U := (1 : Mat n n) + B*D⁻¹*Y
  have a : A*D⁻¹ = 1 + Y*B*D⁻¹ := by unfold A;rw [add_mul,mul_nonsing_inv D hd]
  have b : A*(D⁻¹*Y) = Y*U := by
    rw [←Matrix.mul_assoc,a,Matrix.add_mul,Matrix.one_mul]
    unfold U
    rw [Matrix.mul_add,Matrix.mul_one];simp only [Matrix.mul_assoc]
  have h : A*(D⁻¹ - D⁻¹*Y*U⁻¹*B*D⁻¹) = 1 := by
    rw [mul_sub,a,←Matrix.mul_assoc,←Matrix.mul_assoc,←Matrix.mul_assoc,
      b,Matrix.mul_assoc Y U,Matrix.mul_nonsing_inv U hu,Matrix.mul_one,add_sub_cancel_right]
  have m := congrArg (fun Z => A⁻¹ * Z) h
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul A ha,Matrix.one_mul,Matrix.mul_one] at m
  exact m.symm

def claim_55 : Prop := ∀ {n p : ℕ} (X : Mat n p) (d : Fin 4 → V p), 0 < n → n < p →
    let U := Xᵀ*X
    let C := diagonal (d 2 + d 3)
    let B := X*C*Xᵀ*X
    let D := diagonal (fun i => 4/(d 0 i+d 1 i)*d 0 i*d 1 i)
    (∀ i, d 0 i + d 1 i ≠ 0) → IsUnit D.det → IsUnit (D+Xᵀ*B).det →
    IsUnit ((1 : Mat n n)+B*D⁻¹*Xᵀ).det →
    Uᵀ*C*U = Xᵀ*B ∧
    (D+Xᵀ*B)⁻¹ = D⁻¹ - D⁻¹*Xᵀ*(1+B*D⁻¹*Xᵀ)⁻¹*B*D⁻¹

theorem prove_claim_55 : claim_55 := by
  intro n p X d _ _ U C B D _ hd ha hu
  refine ⟨?_,woodbury D Xᵀ B hd ha hu⟩
  simp only [B,U,transpose_mul,transpose_transpose,Matrix.mul_assoc]

noncomputable def hard (y a : ℝ) : ℝ := if a < |y| then y else 0
noncomputable def zerosCost (v : V p) (r : ℝ) : ℝ :=
  r * ((univ.filter (fun i => v i ≠ 0)).card : ℝ)
lemma oneHard (u v a : ℝ) (ha : 0 ≤ a) :
    (u-hard u a)^2 + (if hard u a ≠ 0 then a^2 else 0) ≤
      (u-v)^2 + (if v ≠ 0 then a^2 else 0) := by
  by_cases h : a < |u|
  · have hn : u ≠ 0 := fun he => by simp [he] at h;linarith
    rw [hard,if_pos h,if_pos hn,sub_self]
    by_cases hv : v = 0
    · simp [hv];nlinarith [sq_abs u]
    · rw [if_pos hv];linarith [sq_nonneg (u-v)]
  · rw [hard,if_neg h]
    by_cases hv : v = 0
    · simp [hv]
    · simp [hv];nlinarith [sq_abs u,abs_nonneg u,sq_nonneg (u-v)]
lemma decompCost (y v : V p) (a : ℝ) :
    e2 (y-v) + zerosCost v (a^2) =
      ∑ i, ((y i-v i)^2 + (if v i ≠ 0 then a^2 else 0)) := by
  rw [e2sum,sum_add_distrib,←sum_filter]
  simp [zerosCost,mul_comm]
def claim_58 : Prop := ∀ {p : ℕ} (X : Mat p p) (y : V p) (l σ : ℝ),
    0 < p → orthogonal X → 0 < l → 0 ≤ σ →
    let a := l * σ
    let hardFit : V p := fun i => hard ((Xᵀ *ᵥ y) i) a
    let softFit : V p := fun i => soft ((Xᵀ *ᵥ y) i) a
    (∀ v, e2 (y - X *ᵥ hardFit) + zerosCost hardFit (l^2*σ^2) ≤
      e2 (y - X *ᵥ v) + zerosCost v (l^2*σ^2)) ∧ ds X y a softFit

theorem prove_claim_58 : claim_58 := by
  intro p X y l σ _ hx hl hs a b w
  have ha : 0 ≤ a := mul_nonneg hl.le hs
  refine ⟨?_,(orthoDS hx y ha w).mpr (fun _ => rfl)⟩
  intro v
  let u := Xᵀ *ᵥ y
  have e (q : V p) : e2 (y-X *ᵥ q) = e2 y - e2 u + e2 (u-q) := by
    rw [eminus,eminus,norm_orth hx,dotProduct_mulVec,←mulVec_transpose]
    unfold u;ring
  rw [e,e,←mul_pow,add_assoc,add_assoc (e2 y - e2 u),decompCost,decompCost]
  exact add_le_add_right (sum_le_sum fun i _ => oneHard (u i) (v i) a ha) _

lemma massCS (v : V p) (T : Idx p) :
    mass (cut v T) ≤ Real.sqrt T.card * len (cut v T) := by
  have h : mass (cut v T) ^ 2 ≤ (T.card:ℝ) * e2 (cut v T) := by
    rw [mass_cut,e2_cut]
    simpa [sq_abs] using sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun i => |v i|)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (lenn _))
  rw [mul_pow,Real.sq_sqrt (by positivity),lensq]
  exact h
lemma cs (v w : V p) : |v ⬝ᵥ w| ≤ len v * len w := by
  apply le_of_sq_le_sq _ (mul_nonneg (lenn _) (lenn _))
  rw [sq_abs,mul_pow,lensq,lensq,e2sum,e2sum]
  exact sum_mul_sq_le_sq_mul_sq _ v w
lemma normLe (x : V p) (T : Idx p) : len (cut x T) ≤ len x := by
  apply Real.sqrt_le_sqrt
  linarith [e2_split x T,e2nn (cut x Tᶜ)]
lemma normPos {v : V p} (h : v ≠ 0) : 0 < len v := by
  refine lt_of_le_of_ne (lenn _) ?_
  intro he
  apply h
  exact e2zero (by rw [←lensq,←he];norm_num)
lemma nncut {v : V p} {T : Idx p} (hs : onSet v T) : cut v T = v := by
  ext i;by_cases h : i ∈ T
  · simp [cut,h]
  · simp [cut,h,hs i h]
lemma capLen (v : V p) {a : ℝ} (hc : cap v a) (ha : 0 ≤ a) (T : Idx p) :
    len (cut v T) ≤ Real.sqrt T.card * a := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [lensq,e2_cut,mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _i ∈ T, a^2 := sum_le_sum fun i _ => by
      rw [←sq_abs (v i)];exact pow_le_pow_left₀ (abs_nonneg _) (hc i) _
    _ = _ := by simp
lemma cutDot (v w : V p) (T : Idx p) : cut v T ⬝ᵥ w = v ⬝ᵥ cut w T := by
  apply sum_congr rfl;intro i _;by_cases hi : i ∈ T <;> simp [cut,hi]
lemma cutDotSelf (v : V p) (T : Idx p) : v ⬝ᵥ cut v T = e2 (cut v T) := by
  unfold e2
  rw [cutDot,nncut (on_cut v T)]

lemma topPick (v : V p) (A : Idx p) (k : ℕ) (hk : k ≤ A.card) :
    ∃ T ⊆ A, T.card=k ∧ ∀ i ∈ T, ∀ j ∈ A, j ∉ T → |v j| ≤ |v i| := by
  induction k generalizing A with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨i,hi,hm⟩ := exists_max_image A (fun i => |v i|)
      (card_pos.mp (by omega))
    obtain ⟨U,hu,hc,h⟩ := ih (A.erase i) (by rw [card_erase_of_mem hi]; omega)
    have hn : i ∉ U := fun e => notMem_erase i A (hu e)
    refine ⟨insert i U,insert_subset hi (hu.trans (erase_subset i A)),
      by rw [card_insert_of_notMem hn,hc],?_⟩
    intro a ha j hj he
    simp only [mem_insert,not_or] at he
    rcases mem_insert.mp ha with rfl|hw
    · exact hm j hj
    · exact h a hw j (mem_erase.mpr ⟨he.1,hj⟩) he.2

lemma findOutside (v : V p) (T : Idx p) {S : ℕ} (h : S+T.card ≤ p) :
    ∃ U, topOutside v T U S := by
  obtain ⟨U,hu,hc,he⟩ := topPick v Tᶜ S (by rw [card_compl,Fintype.card_fin];omega)
  refine ⟨U,hc,disjoint_left.mpr fun _ hi hj => mem_compl.mp (hu hj) hi,?_⟩
  intro i hi j hj
  simp only [mem_union,not_or] at hj
  exact he i hi j (mem_compl.mpr hj.1) hj.2

lemma testBound (a : V p) (A : Idx p) (k : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ v, onSet v A → sparse v k → |a ⬝ᵥ v| ≤ M * len v)
    (T : Idx p) (ht : T ⊆ A) (hc : T.card ≤ k) :
    len (cut a T) ≤ M := by
  have hh := h (cut a T) (fun i hi => on_cut a T i (fun e => hi (ht e)))
    ⟨T,hc,on_cut a T⟩
  rw [cutDotSelf,abs_of_nonneg (e2nn _),←lensq] at hh
  nlinarith

lemma topDual (a x : V p) (A : Idx p) (k : ℕ) (L M : ℝ) (hk : 0 < k)
    (ha : k ≤ A.card) (hL : 0 ≤ L) (hx : onSet x A) (hcap : cap x L)
    (hm : mass x ≤ k*L) (h : ∀ T ⊆ A, T.card ≤ k → len (cut a T) ≤ M) :
    |a ⬝ᵥ x| ≤ M * Real.sqrt k * L := by
  obtain ⟨T,ht,hc,ho⟩ := topPick a A k ha
  obtain ⟨i,hi,hmin⟩ := exists_min_image T (fun j => |a j|) (card_pos.mp (hc.symm ▸ hk))
  let b := |a i|
  have step (j : Fin p) :
      |a j * x j| ≤ (if j ∈ T then (|a j|-b)*L else 0) + b*|x j| := by
    rw [abs_mul]
    by_cases hj : j ∈ T
    · rw [if_pos hj]
      nlinarith [mul_nonneg (sub_nonneg.mpr (show b ≤ |a j| from hmin j hj))
        (sub_nonneg.mpr (hcap j))]
    rw [if_neg hj,zero_add]
    by_cases hy : j ∈ A
    · exact mul_le_mul_of_nonneg_right (ho i hi j hy hj) (abs_nonneg _)
    · simp [hx j hy]
  have h1 : ∑ j, (if j ∈ T then (|a j|-b)*L else 0) =
      (mass (cut a T) - k*b)*L := by
    rw [mass_cut,← sum_filter]
    simp only [filter_mem_eq_inter,univ_inter,← sum_mul,sum_sub_distrib,
      sum_const,nsmul_eq_mul,hc]
  have hm1 : mass (cut a T) ≤ Real.sqrt k * M := by
    have g := massCS a T
    rw [hc] at g
    exact g.trans (mul_le_mul_of_nonneg_left (h T ht hc.le) (Real.sqrt_nonneg _))
  calc
    _ ≤ ∑ j, |a j * x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ((if j ∈ T then (|a j|-b)*L else 0)+b*|x j|) :=
      sum_le_sum fun j _ => step j
    _ = (mass (cut a T) - k*b)*L + b*mass x := by
      rw [sum_add_distrib,h1,← mul_sum];rfl
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ b from abs_nonneg _),
        mul_le_mul_of_nonneg_right hm1 hL]

lemma topTail {v : V p} {T U : Idx p} {k : ℕ} (hk : 0 < k)
    (h : topOutside v T U k) :
    let w := cut v (T∪U)ᶜ
    let L := mass (cut v Tᶜ)/(k:ℝ)
    cap w L ∧ mass w ≤ k*L ∧ e2 w ≤ (k:ℝ)⁻¹*mass (cut v Tᶜ)^2 := by
  let w := cut v (T∪U)ᶜ
  let M := mass (cut v Tᶜ)
  have hm : 0 ≤ M := massnn _
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hc : cap w (M/k) := by
    intro i
    by_cases hi : i ∈ T∪U
    · simp only [w,cut,mem_compl,hi,not_true_eq_false,ite_false,abs_zero]
      exact div_nonneg hm hp.le
    simp only [w,cut,mem_compl,hi,not_false_eq_true,ite_true]
    apply (le_div_iff₀ hp).mpr
    calc
      _ = ∑ _j ∈ U, |v i| := by simp [h.1,mul_comm]
      _ ≤ ∑ j ∈ U, |v j| := sum_le_sum fun j hj => h.2.2 j hj i hi
      _ ≤ M := by
        unfold M; rw [mass_cut]
        exact sum_le_sum_of_subset_of_nonneg
          (fun j hj => mem_compl.mpr fun he => disjoint_left.mp h.2.1 he hj)
          (fun _ _ _ => abs_nonneg _)
  have hw : mass w ≤ M := by
    unfold M w;rw [mass_cut,mass_cut]
    exact sum_le_sum_of_subset_of_nonneg
      (fun _ he => mem_compl.mpr fun e => mem_compl.mp he (mem_union_left _ e))
      (fun _ _ _ => abs_nonneg _)
  refine ⟨hc,?_,?_⟩
  · change mass w ≤ k * (M / k)
    rwa [mul_div_cancel₀ _ hp.ne']
  · change e2 w ≤ (k:ℝ)⁻¹*M^2
    rw [e2sum]
    calc
      _ ≤ ∑ i, (M/k)*|w i| := sum_le_sum fun i _ => by
        rw [←sq_abs (w i),sq]; exact mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)
      _ = M/k * mass w := by rw [← mul_sum];rfl
      _ ≤ M/k * M := mul_le_mul_of_nonneg_left hw (div_nonneg hm hp.le)
      _ = _ := by rw [div_eq_mul_inv];ring

lemma rootRatio (M : ℝ) (k : ℕ) (hk : 0 < k) :
    Real.sqrt k * (M/k) = M / Real.sqrt k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have a := Real.sq_sqrt hk'.le
  field_simp;rw [a];ring

lemma geomHead {X : Mat n p} {S : ℕ} {d q : ℝ} {T U : Idx p} {h : V p}
    (hx : design X S d q) (hd : d+q < 1)
    (ht : T.card = S) (hu : topOutside h T U S) :
    (1-d)*len (cut h (T∪U)) ≤ len (cut (Xᵀ *ᵥ X *ᵥ h) (T∪U)) +
      q * (mass (cut h Tᶜ)/Real.sqrt S) := by
  let A := T∪U
  let v := cut h A
  let w := cut h Aᶜ
  let a := Xᵀ *ᵥ X *ᵥ v
  let g := Xᵀ *ᵥ X *ᵥ h
  let L := mass (cut h Tᶜ)/(S:ℝ)
  have hs := hx.2.1
  have hp := hx.2.2.1
  have hr : rip X (2*S) d := hx.2.2.2.2.1.1
  have ho : ro X S (2*S) q := hx.2.2.2.2.2.1
  have hc : A.card = 2*S := by
    exact (card_union_of_disjoint hu.2.1).trans (by rw [ht,hu.1];omega)
  have hA : S ≤ Aᶜ.card := by rw [card_compl,Fintype.card_fin];omega
  have ha : ∀ u, onSet u Aᶜ → sparse u S → |a ⬝ᵥ u| ≤ q * len v * len u := by
    rintro u hz ⟨B,hb,heu⟩
    let C := B ∩ Aᶜ
    have hC : onSet u C := by
      intro i hi
      by_cases hi' : i ∈ B
      · exact hz i fun h1 => hi (mem_inter.mpr ⟨hi',h1⟩)
      exact heu i hi'
    have dis : Disjoint C A := disjoint_left.mpr fun _ hi => mem_compl.mp (mem_inter.mp hi).2
    have r := ho.2 C A ((card_le_card inter_subset_left).trans hb) hc.le dis u v hC (on_cut h A)
    unfold a
    rw [mulVec_transpose,←dotProduct_mulVec,dotProduct_comm]
    exact r.trans_eq (by ring)
  have hq := ho.1
  have hl := topTail hs hu
  have hu1 : |a ⬝ᵥ w| ≤ q * len v * (mass (cut h Tᶜ)/Real.sqrt S) := by
    have z := topDual a w Aᶜ S L (q * len v) hs hA
      (div_nonneg (massnn _) (Nat.cast_nonneg _)) (on_cut h _) hl.1 hl.2.1
      (testBound a Aᶜ S _ (mul_nonneg hq (lenn _)) ha)
    rwa [mul_assoc,show Real.sqrt S * L = _ from rootRatio _ _ hs] at z
  have hu2 : g ⬝ᵥ v ≤ len (cut g A) * len v := by
    have e : g ⬝ᵥ v = cut g A ⬝ᵥ v := by rw [cutDot,nncut (on_cut h A)]
    rw [e]
    exact (le_abs_self _).trans (cs _ _)
  have norm : (1-d)*len v ^ 2 ≤ g ⬝ᵥ v - a ⬝ᵥ w := by
    have e : g ⬝ᵥ v = (X *ᵥ h) ⬝ᵥ (X *ᵥ v) := by rw [dotProduct_mulVec,←mulVec_transpose]
    have e' : a ⬝ᵥ w = (X *ᵥ w) ⬝ᵥ (X *ᵥ v) := by
      rw [dotProduct_comm (X *ᵥ w),dotProduct_mulVec,←mulVec_transpose]
    have v1 : X *ᵥ h = X *ᵥ v + X *ᵥ w := by rw [←mulVec_add,show v+w=h from cut_sum ..]
    rw [lensq,e,e',v1,add_dotProduct,add_sub_cancel_right]
    exact (hr.2 v ⟨A,hc.le,on_cut h A⟩).1
  change (1-d)*len v ≤ len (cut g A)+q*_
  rcases (lenn v).eq_or_lt with z|z
  · rw [←z,mul_zero]
    exact add_nonneg (lenn _) (mul_nonneg hq (div_nonneg (massnn _) (Real.sqrt_nonneg _)))
  apply le_of_mul_le_mul_right _ z
  linarith [(abs_le.mp hu1).1]

theorem prove_claim_4 : claim_4 := by
  intro n p X S d q T U h hx hd ht hu
  have q0 := hx.2.2.2.2.2.1.1
  have hd' : 0 < 1-d := by linarith
  have hs : 0 < S := hx.2.1
  have hp : 0 < Real.sqrt S := by positivity
  refine ⟨?_,?_⟩
  · have g := geomHead hx hd ht hu
    calc
      _ ≤ (len (cut (Xᵀ *ᵥ X *ᵥ h) (T ∪ U)) +
          q * (mass (cut h Tᶜ)/Real.sqrt S)) / (1-d) :=
        (le_div_iff₀ hd').mpr (by linarith)
      _ = _ := by field_simp <;> ring
  · have ht1 := (topTail hs hu).2.2
    linarith [e2_split h (T∪U)]

lemma ripUpper {X : Mat n p} {k : ℕ} {d : ℝ} (hx : rip X k d)
    (x : V p) (hs : sparse x k) : len (X *ᵥ x) ≤ Real.sqrt (1+d) * len x := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (lenn _))
  rw [lensq,mul_pow,Real.sq_sqrt (by linarith [hx.1] : 0 ≤ 1+d),lensq]
  exact (hx.2 x hs).2

theorem prove_claim_5 : claim_5 := by
  intro n p X S d b _ _ hs hp hd
  let k := 2*S
  have hk : 0 < k := by unfold k;omega
  let f := X *ᵥ b
  let a := Xᵀ *ᵥ f
  let M := len f * Real.sqrt (1+d)
  have mh : 0 ≤ M := mul_nonneg (lenn _) (Real.sqrt_nonneg _)
  have bound (v : V p) (hsv : sparse v k) : |a ⬝ᵥ v| ≤ M * len v := by
    unfold a M
    rw [mulVec_transpose,← dotProduct_mulVec,mul_assoc]
    exact (cs _ _).trans (mul_le_mul_of_nonneg_left (ripUpper hd.1 v hsv) (lenn _))
  obtain ⟨U,hu⟩ := findOutside b ∅ (S:=k) (by simpa using hp)
  have ht : cap (cut b Uᶜ) (mass b / k) ∧ mass (cut b Uᶜ) ≤ k * (mass b / k) := by
    have a0 := topTail hk hu
    have h0 : cut b (∅ : Idx p)ᶜ = b := by ext i;simp [cut]
    simpa only [empty_union,h0] using And.intro a0.1 a0.2.1
  have hT := topDual a (cut b Uᶜ) univ k (mass b / k) M hk
    (by simpa using hp) (div_nonneg (massnn _) (Nat.cast_nonneg _)) (fun _ hi => False.elim (hi (mem_univ _)))
    ht.1 ht.2 (testBound a univ k M mh (fun v _ hv => bound v hv))
  rw [mul_assoc,rootRatio _ _ hk] at hT
  have hH := (bound (cut b U) ⟨_,hu.1.le,on_cut b U⟩).trans
    (mul_le_mul_of_nonneg_left (normLe b U) mh)
  have he : len f ^ 2 = a ⬝ᵥ cut b U + a ⬝ᵥ cut b Uᶜ := by
    rw [←dotProduct_add,cut_sum,lensq]
    unfold a;rw [mulVec_transpose,←dotProduct_mulVec];rfl
  have hX : len f ^ 2 ≤ M * (len b+mass b / Real.sqrt k) := by
    rw [he,mul_add]
    exact add_le_add (abs_le.mp hH).2 (abs_le.mp hT).2
  have hge : 0 ≤ mass b/Real.sqrt k := div_nonneg (massnn _) (Real.sqrt_nonneg _)
  have hle : len f ≤ Real.sqrt (1+d)*(len b + mass b/Real.sqrt k) := by
    rcases (lenn f).eq_or_lt with e|e
    · rw [←e];exact mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (lenn _) hge)
    apply le_of_mul_le_mul_left _ e
    rw [←sq,←mul_assoc]
    exact hX
  simpa only [k,Nat.cast_mul,Nat.cast_ofNat,div_eq_inv_mul] using hle

lemma geomSup {X : Mat n p} {S : ℕ} {d q l : ℝ} {T : Idx p} {h : V p}
    (hx : design X S d q) (hd : d + q < 1) (hl : 0 ≤ l) (ht : T.card = S)
    (hc : mass (cut h Tᶜ) ≤ mass (cut h T)) (hb : cap (Xᵀ *ᵥ X *ᵥ h) (2*l)) :
    e2 h ≤ (16/(1-d-q)^2)*l^2*S := by
  have hp := hx.2.2.1
  have hs := hx.2.1
  have hs' : (0 : ℝ) < S := by exact_mod_cast hs
  have hsqrt : 0 < Real.sqrt S := by positivity
  have hq := hx.2.2.2.2.2.1.1
  have hg : 0 < 1-d-q := by linarith
  obtain ⟨U,hu⟩ := findOutside h T (S:=S) (by omega)
  let A := T ∪ U
  let v := cut h A
  have hcA : A.card = 2*S := by
    rw [show A=T∪U from rfl,card_union_of_disjoint hu.2.1,ht,hu.1];omega
  have hle : len (cut h T) ≤ len v := by
    apply Real.sqrt_le_sqrt
    unfold v
    rw [e2_cut,e2_cut]
    exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => sq_nonneg _)
  have h1 : mass (cut h Tᶜ) ≤ len v * Real.sqrt S := by
    have hh := hc.trans (massCS h T)
    rw [ht,mul_comm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hle hsqrt.le)
  have h2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hsqrt).mpr h1) hq
  have h3 := geomHead hx hd ht hu
  have h4 := capLen _ hb (by positivity) A
  rw [hcA] at h4
  have main : len v ≤ Real.sqrt ((2*S : ℕ):ℝ) * (2*l) / (1-d-q) := by
    apply (le_div_iff₀ hg).mpr
    unfold v at *
    unfold A at *
    linarith
  have h5 : e2 h ≤ 2*len v^2 := by
    have h6 := ((prove_claim_4 X S d q T U h hx hd ht hu).2)
    have h7 := pow_le_pow_left₀ (massnn _) h1 2
    rw [mul_pow,Real.sq_sqrt hs'.le] at h7
    have ha : (S:ℝ)⁻¹ * mass (cut h Tᶜ)^2 ≤ len v^2 := by
      rw [← div_eq_inv_mul]
      exact (div_le_iff₀ hs').mpr h7
    rw [←lensq (cut h (T∪U))] at h6
    change e2 h ≤ len v ^ 2 + _ at h6
    linarith
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lenn _) main 2) (by norm_num : (0:ℝ) ≤ 2)
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)] at hh
  push_cast at hh
  exact h5.trans (hh.trans_eq (by ring))

def claim_34 : Prop := ∀ d q : ℝ, d+q<1 → ∃ C : ℝ, 0 < C ∧
    ∀ {n p : ℕ} (X : Mat n p) (S : ℕ) (T : Idx p) (l : ℝ),
    design X S d q → T.card=S → 0 < l →
    ∀ h : V p, mass (cut h Tᶜ) ≤ mass (cut h T) → cap (Xᵀ *ᵥ X *ᵥ h) (2*l) →
      e2 h ≤ C*l^2*T.card

theorem prove_claim_34 : claim_34 := by
  intro d q hd
  have h : 0 < 1-d-q := by linarith
  refine ⟨16/(1-d-q)^2,by positivity,?_⟩
  intro n p X S T l hx ht hl v hc hb
  rw [ht]
  exact geomSup hx hd hl.le ht hc hb

def claim_17 : Prop := ∀ {n p : ℕ} (X : Mat n p) (S : ℕ) (d q : ℝ),
    design X S d q →
    (∀ ds0 qs : ℝ, delta X S ds0 → theta X S S qs → ds0+qs+q<1 → d+q<1) ∧
    (d+q<1 → ∀ b w : V p, sparse b S → ds X (X *ᵥ b) 0 w → w=b)

theorem prove_claim_17 : claim_17 := by
  intro n p X S d q hx
  constructor
  · intro ds0 qs h1 h2 h3
    have hh := joinRip (Nat.le_refl S) h1.1 h2.1
    rw [←two_mul] at hh
    have a : d ≤ ds0 + qs := hx.2.2.2.2.1.2 hh
    linarith
  · rintro hd b w ⟨T,ht,hb⟩ hw
    obtain ⟨U,hu,_,hc⟩ := exists_subsuperset_card_eq (subset_univ T) ht
      (show S ≤ (univ : Idx p).card by simp;have := hx.2.2.1;omega)
    have hf : feasible X (X *ᵥ b) 0 b := by intro i;simp
    have hb' : onSet b U := fun i hi => hb i (fun he => hi (hu he))
    have hh := geomSup hx hd (le_refl 0) hc (cone hb' (hw.2 b hf)) (slab hf hw.1)
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] at hh
    exact sub_eq_zero.mp (e2zero (le_antisymm hh (e2nn _)))

def restrictTo (T : Idx p) : V p →ₗ[ℝ] (T → ℝ) where
  toFun f i := f i.val
  map_add' := by intro f g;rfl
  map_smul' := by intro c f;rfl
lemma dotAgree {v g f : V p} {T : Idx p} (hv : onSet v T)
    (he : ∀ i ∈ T, g i = f i) : g ⬝ᵥ v = f ⬝ᵥ v := by
  unfold dotProduct
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ T
  · simp [he i hi]
  · simp [hv i hi]
lemma fitted_on {X : Mat n p} {k : ℕ} {d : ℝ} (hr : rip X k d) (hd : d < 1)
    {T : Idx p} (ht : T.card ≤ k) (c : V p) :
    ∃ v, onSet v T ∧ agreesDual X v c T ∧ len v ≤ 1/(1-d) * len c := by
  let L := (restrictTo T).comp (Xᵀ.mulVecLin.comp (X.mulVecLin.comp (padT T)))
  have hL : Function.Injective L := by
    intro x y h
    apply padInj T
    apply sub_eq_zero.mp
    let w := padT T x - padT T y
    have hw : onSet w T := fun i hi => by simp [w,padOn T x i hi,padOn T y i hi]
    have hz : ∀ i ∈ T, (Xᵀ *ᵥ X *ᵥ w) i = (0:V p) i := by
      intro i hi
      have he := congrFun h ⟨i,hi⟩
      unfold w;rw [mulVec_sub,mulVec_sub,Pi.sub_apply,Pi.zero_apply,sub_eq_zero]
      exact he
    have he : e2 (X *ᵥ w) = 0 := by
      unfold e2;rw [dotProduct_mulVec,←mulVec_transpose,dotAgree hw hz,zero_dotProduct]
    exact ripZero hr hd ⟨T,ht,hw⟩ (e2zero he)
  obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective.mp hL) (restrictTo T c)
  let v := padT T z
  have h1 : onSet v T := padOn T z
  have h2 : agreesDual X v c T := fun i hi => congrFun hz ⟨i,hi⟩
  refine ⟨v,h1,h2,?_⟩
  have he : e2 (X *ᵥ v) = c ⬝ᵥ v := by
    unfold e2;rw [dotProduct_mulVec,←mulVec_transpose,dotAgree h1 h2]
  have g := (hr.2 v ⟨T,ht,h1⟩).1
  rw [he,←lensq] at g
  have hd1 : 0 < 1-d := by linarith
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ hd1]
  rcases (lenn v).eq_or_lt with e|e
  · rw [←e,zero_mul];exact lenn _
  apply le_of_mul_le_mul_right _ e
  linarith [(abs_le.mp (cs c v)).2]

lemma dualOff {X : Mat n p} {T : Idx p} {v : V p} {S : ℕ} {q : ℝ}
    (ho : ro X S (2*S) q) (ht : T.card ≤ 2*S) (hv : onSet v T)
    {E : Idx p} (he : E.card ≤ S) (he' : Disjoint T E) :
    len (cut (Xᵀ *ᵥ X *ᵥ v) E) ≤ q * len v := by
  let b := Xᵀ *ᵥ X *ᵥ v
  let x := cut b E
  have h := ho.2 E T he ht he'.symm x v (on_cut b E) hv
  rw [dotProduct_comm,dotProduct_mulVec,←mulVec_transpose] at h
  change |b ⬝ᵥ cut b E| ≤ _ at h
  rw [cutDotSelf,abs_of_nonneg (e2nn _),←lensq] at h
  change len x ≤ q * len v
  have a := ho.1
  have l := lenn v
  rcases (lenn x).eq_or_lt with e|e
  · rw [←e]; positivity
  apply le_of_mul_le_mul_left _ e
  change len x ^ 2 ≤ q * len x * len v at h
  linarith

theorem prove_claim_6 : claim_6 := by
  intro n p X S d q T c hx hd ht _
  have hs := hx.2.1
  have hp := hx.2.2.1
  have ho := hx.2.2.2.2.2.1
  have hq := ho.1
  have hd' : 0 < 1-d := by linarith
  have hS : 0 < Real.sqrt S := by positivity
  obtain ⟨v,hv,hv1,hv2⟩ := fitted_on hx.2.2.2.2.1.1 (by linarith) ht c
  let g := Xᵀ *ᵥ X *ᵥ v
  obtain ⟨E,he⟩ := findOutside g T (S:=S) (by omega)
  have hG : len (cut g E) ≤ q/(1-d)*len c :=
    (dualOff ho ht hv he.1.le he.2.1).trans
      ((mul_le_mul_of_nonneg_left hv2 hq).trans_eq (by ring))
  refine ⟨v,E,hv,he.2.1,he.1.le,hv1,?_,hG,hv2,?_⟩
  · intro j hj
    have h1 : |g j| * Real.sqrt S ≤ len (cut g E) := by
      apply le_of_sq_le_sq _ (lenn _)
      rw [mul_pow, Real.sq_sqrt (by positivity),lensq,e2_cut]
      calc
        _ = ∑ _i ∈ E, |g j| ^ 2 := by simp [he.1,mul_comm]
        _ ≤ _ := sum_le_sum fun i hi => by
          rw [←sq_abs (g i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (he.2.2 i hi j hj) 2
    exact ((le_div_iff₀ hS).mpr (h1.trans hG)).trans_eq (by field_simp)
  · have h1 := massCS v T
    rw [nncut hv] at h1
    have h2 : Real.sqrt T.card ≤ Real.sqrt (2*S) := Real.sqrt_le_sqrt (by exact_mod_cast ht)
    exact h1.trans ((mul_le_mul h2 hv2 (lenn _) (Real.sqrt_nonneg _)).trans_eq (by ring))

lemma noiseEval (n : ℕ) (σ : ℝ) (i : Fin n) : MeasurePreserving (fun z : V n => z i)
    (noise n σ) (gaussianReal 0 (σ.toNNReal ^ 2)) := measurePreserving_eval _ i
lemma coordLp (σ : ℝ) (i : Fin n) : MemLp (fun z : V n => z i) 2 (noise n σ) :=
  (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving (noiseEval n σ i)
lemma coordMean (σ : ℝ) (i : Fin n) : (∫ z : V n, z i ∂noise n σ) = 0 := by
  have e := integral_map (noiseEval n σ i).aemeasurable (f:=fun x : ℝ => x)
    (by exact measurable_id.aestronglyMeasurable)
  rw [(noiseEval n σ i).map_eq,integral_id_gaussianReal] at e
  exact e.symm
lemma dotLp (x : V n) (σ : ℝ) : MemLp (fun z : V n => x ⬝ᵥ z) 2 (noise n σ) := by
  unfold dotProduct
  exact memLp_finsetSum _ fun i _ => (coordLp σ i).const_mul _
lemma dotMean (x : V n) (σ : ℝ) : (∫ z : V n, x ⬝ᵥ z ∂noise n σ) = 0 := by
  letI : IsProbabilityMeasure (noise n σ) := by unfold noise;infer_instance
  unfold dotProduct
  rw [integral_finsetSum]
  · simp [integral_const_mul,coordMean]
  · exact fun i _ => ((coordLp σ i).const_mul _).integrable (by norm_num)
lemma dotVariance (x : V n) (σ : ℝ) (hσ : 0 ≤ σ) :
    variance (fun z : V n => x ⬝ᵥ z) (noise n σ) = e2 x * σ^2 := by
  let X := fun i : Fin n => fun w : ℝ => x i * id w
  have e : (fun z : V n => x ⬝ᵥ z) = ∑ i, fun z : V n => X i (z i) := by
    ext z; simp [dotProduct,X]
  rw [e,noise,variance_sum_pi (X:=X),e2sum,sum_mul]
  · simp only [X,variance_const_mul,variance_id_gaussianReal]
    simp [Real.toNNReal_of_nonneg hσ]
  · exact fun i => (memLp_id_gaussianReal' _ (by simp)).const_mul _
lemma shiftedRisk (x : V n) (b σ : ℝ) (hσ : 0 ≤ σ) :
    Integrable (fun z : V n => (b+x ⬝ᵥ z)^2) (noise n σ) ∧
    (∫ z : V n, (b+x ⬝ᵥ z)^2 ∂noise n σ) = b^2 + σ^2*e2 x := by
  letI : IsProbabilityMeasure (noise n σ) := by unfold noise;infer_instance
  have a := dotLp x σ
  have m : MemLp (fun z : V n => b+x ⬝ᵥ z) 2 (noise n σ) :=
    (memLp_const b).add a
  refine ⟨m.integrable_sq,?_⟩
  have g := variance_eq_sub m
  rw [variance_const_add a.aestronglyMeasurable,dotVariance _ _ hσ,
    integral_add (integrable_const _) (a.integrable (by norm_num)),dotMean,integral_const] at g
  simp only [probReal_univ,one_smul,add_zero,Pi.pow_apply] at g
  linarith

lemma totalRisk (A : Mat p n) (b : V p) (σ : ℝ) (hs : 0 ≤ σ) :
    (∫ z, e2 (b + A *ᵥ z) ∂noise n σ) = e2 b + σ^2 * ∑ i, e2 (A i) := by
  simp only [e2sum (b + _),Pi.add_apply,mulVec]
  rw [integral_finsetSum,e2sum b,mul_sum,←sum_add_distrib]
  · exact sum_congr rfl fun i _ => (shiftedRisk (A i) (b i) σ hs).2
  · exact fun i _ => (shiftedRisk (A i) (b i) σ hs).1

def gramInv (X : Mat n p) (T : Idx p) (G : Mat p p) : Prop :=
  (∀ i, onSet (G i) T) ∧ (∀ i, i ∉ T → G i = 0) ∧
  ∀ i j, j ∈ T → ((G*Xᵀ)*X) i j = (1 : Mat p p) i j
def predict (X : Mat n p) (G : Mat p p) (b : V p) (z : V n) : V p :=
  (G*Xᵀ) *ᵥ (X *ᵥ b + z)
noncomputable def risk (X : Mat n p) (G : Mat p p) (b c : V p) (σ : ℝ) : ℝ :=
  ∫ z, e2 (predict X G b z - c) ∂noise n σ
lemma oracle_rows {X : Mat n p} {T : Idx p} {G : Mat p p} (hg : gramInv X T G)
    (y : V n) : onSet ((G*Xᵀ) *ᵥ y) T := by
  rw [←mulVec_mulVec]
  intro i hi; simp [mulVec,hg.2.1 i hi]
lemma left_proj {X : Mat n p} {T : Idx p} {G : Mat p p} (hg : gramInv X T G)
    (x : V p) (hx : onSet x T) : (G*Xᵀ) *ᵥ X *ᵥ x = x := by
  rw [mulVec_mulVec]
  calc
    _ = (1 : Mat p p) *ᵥ x := by
      ext i
      unfold mulVec dotProduct
      refine sum_congr rfl fun j _ => ?_
      dsimp only
      by_cases hj : j ∈ T
      · rw [hg.2.2 i j hj]
      · rw [hx j hj]; ring
    _ = _ := one_mulVec _
lemma row_sq {X : Mat n p} {T : Idx p} {G : Mat p p} (hg : gramInv X T G) (i : Fin p) :
    e2 ((G * Xᵀ) i) = G i i := by
  let A := G * Xᵀ
  have e : X *ᵥ G i = A i := by
    ext j
    simp [A,Matrix.mul_apply,mulVec,dotProduct,mul_comm]
  have h := congrFun (left_proj hg (G i) (hg.1 i)) i
  rw [e] at h
  exact h
lemma gram_bound {X : Mat n p} {T : Idx p} {G : Mat p p} (hg : gramInv X T G)
    (hu : unitCols X) : (T.card:ℝ) ≤ Matrix.trace G := by
  have h1 (i : Fin p) (hi : i ∈ T) : 1 ≤ G i i := by
    have z := cs ((G*Xᵀ) i) (X.col i)
    have a : ((G*Xᵀ) i) ⬝ᵥ X.col i = 1 := by
      change ((G*Xᵀ)*X) i i = _
      rw [hg.2.2 i i hi,Matrix.one_apply_eq]
    rw [a,abs_one] at z
    have h := pow_le_pow_left₀ (zero_le_one' ℝ) z 2
    rw [mul_pow,lensq,lensq,hu,row_sq hg] at h
    simpa using h
  calc
    _ = ∑ _i ∈ T, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ T, G i i := sum_le_sum h1
    _ ≤ ∑ i, G i i := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      (e2nn _).trans_eq (row_sq hg i)
    _ = _ := rfl

lemma riskGeneral (X : Mat n p) (G : Mat p p) (b c : V p) (T : Idx p) (σ : ℝ)
    (hσ : 0 ≤ σ) (hg : gramInv X T G) :
    risk X G b c σ = e2 ((G*Xᵀ) *ᵥ X *ᵥ b - c) + σ^2*Matrix.trace G := by
  have e (z : V n) : predict X G b z - c =
      ((G * Xᵀ) *ᵥ X *ᵥ b - c) + (G * Xᵀ) *ᵥ z := by
    unfold predict;rw [mulVec_add];abel
  unfold risk
  simp only [e]
  rw [totalRisk _ _ _ hσ]
  simp only [row_sq hg]
  rfl
lemma splitModel {X : Mat n p} {T : Idx p} {G : Mat p p} (hg : gramInv X T G)
    (b : V p) : (G*Xᵀ) *ᵥ X *ᵥ b = cut b T + (G*Xᵀ) *ᵥ X *ᵥ cut b Tᶜ := by
  have h := congrArg (fun v => (G*Xᵀ) *ᵥ X *ᵥ v) (cut_sum b T)
  rw [mulVec_add,mulVec_add,left_proj hg _ (on_cut b T)] at h
  exact h.symm

def claim_19 : Prop := ∀ {n p : ℕ} (X : Mat n p) (b : V p) (T : Idx p)
    (G : Mat p p) (σ : ℝ), unitCols X → gramInv X T G → 0 ≤ σ →
    (∀ z : V n, e2 (predict X G b z - b) =
       e2 (predict X G b z - cut b T) + e2 (cut b T - b) ∧
       predict X G b z - cut b T = (G*Xᵀ) *ᵥ X *ᵥ cut b Tᶜ + (G*Xᵀ) *ᵥ z) ∧
    risk X G b (cut b T) σ = e2 ((G*Xᵀ) *ᵥ X *ᵥ cut b Tᶜ) + σ^2 * Matrix.trace G

theorem prove_claim_19 : claim_19 := by
  intro n p X b T G σ _ hg hσ
  constructor
  · intro z
    constructor
    · rw [e2sum,e2sum,e2sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ T
      · simp [cut,hi]
      have h0 : predict X G b z i = 0 := oracle_rows hg _ i hi
      simp [cut,hi,h0]
    · unfold predict
      rw [mulVec_add,splitModel hg b]; abel
  · rw [riskGeneral X G b _ T σ hσ hg,splitModel hg b,add_sub_cancel_left]

lemma traceLo {X : Mat n p} {T : Idx p} {G : Mat p p} (hg : gramInv X T G)
    (hu : unitCols X) (σ d : ℝ) (h : 0 ≤ d) :
    1/(1+d)*T.card*σ^2 ≤ σ^2 * Matrix.trace G := by
  have hh : 1 / (1+d) ≤ (1 : ℝ) := (div_le_iff₀ (by linarith : 0 < 1+d)).mpr (by linarith)
  have hl := mul_le_mul_of_nonneg_right hh (show 0 ≤ (T.card:ℝ) by positivity)
  rw [one_mul] at hl
  rw [mul_comm (σ^2)]
  exact mul_le_mul_of_nonneg_right (hl.trans (gram_bound hg hu)) (sq_nonneg _)

def claim_15 : Prop := ∀ {n p : ℕ} (X : Mat n p) (b : V p) (T : Idx p)
    (S : ℕ) (G : Mat p p) (d σ : ℝ), unitCols X → 0 ≤ σ →
    (∀ i, i ∈ T ↔ b i ≠ 0) → T.card=S → delta X S d → d<1 → gramInv X T G →
    (∀ z, predict X G b z = b + (G*Xᵀ) *ᵥ z) ∧
    risk X G b b σ = (∫ z, e2 ((G*Xᵀ) *ᵥ z) ∂noise n σ) ∧
    risk X G b b σ = σ^2*Matrix.trace G ∧
    1/(1+d)*S*σ^2 ≤ risk X G b b σ

theorem prove_claim_15 : claim_15 := by
  intro n p X b T S G d σ hu hs hT ht hd _ hg
  have hb : onSet b T := by intro i hi;by_contra he;exact hi ((hT i).mpr he)
  have g (z : V n) : predict X G b z = b + (G*Xᵀ) *ᵥ z := by
    unfold predict;rw [mulVec_add,left_proj hg b hb]
  have e := riskGeneral X G b b T σ hs hg
  rw [left_proj hg b hb,sub_self] at e
  simp [e2] at e
  refine ⟨g,?_,e,?_⟩
  · unfold risk
    simp only [g,add_sub_cancel_left]
  · rw [e,←ht]
    exact traceLo hg hu σ d hd.1.1

lemma generalLo {X : Mat n p} {T : Idx p} {G : Mat p p} (b : V p)
    (hu : unitCols X) (hg : gramInv X T G) {σ : ℝ} (hs : 0 ≤ σ) :
    e2 (b - cut b T) + T.card*σ^2 ≤ risk X G b b σ := by
  rw [riskGeneral X G b b T _ hs hg]
  apply add_le_add
  · rw [e2sum,e2sum]
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ T
    · simp only [Pi.sub_apply,cut,if_pos hi,sub_self,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · have hz := oracle_rows hg (X *ᵥ b) i hi
      simp [cut,hi,hz,-mulVec_mulVec]
  rw [mul_comm (σ^2)]
  exact mul_le_mul_of_nonneg_right (gram_bound hg hu) (sq_nonneg _)

def claim_20 : Prop := ∀ {n p : ℕ} (X : Mat n p) (b : V p) (T : Idx p)
    (G : Mat p p) (σ : ℝ), unitCols X → 0 ≤ σ → gramInv X T G →
    (∀ d, delta X T.card d →
      1/(1+d)*T.card*σ^2 ≤ risk X G b (cut b T) σ) ∧
    (∀ (S : ℕ) (d : ℝ), T.card ≤ S → delta X S d → d < 1 →
      1/2*((∑ i ∈ Tᶜ, b i^2) + T.card*σ^2) ≤ risk X G b b σ) ∧
    ((∀ (I : Idx p) (H : Mat p p), gramInv X I H → risk X G b b σ ≤ risk X H b b σ) →
      IsLeast (Set.range fun I : Idx p => 1/2*((∑ i ∈ Iᶜ, b i^2)+I.card*σ^2))
        (1/2 * proxy b σ) ∧ 1/2*proxy b σ ≤ risk X G b b σ)

theorem prove_claim_20 : claim_20 := by
  intro n p X b T G σ hx hs hg
  have e (I : Idx p) : b - cut b I = cut b Iᶜ := by rw [sub_eq_iff_eq_add',cut_sum]
  have g := generalLo b hx hg hs
  have r := prove_claim_21 b σ hs
  refine ⟨?_,?_,?_⟩
  · intro d hd
    rw [riskGeneral X G b _ T σ hs hg]
    exact (traceLo hg hx σ d hd.1.1).trans (le_add_of_nonneg_left (e2nn _))
  · intro S d _ _ _
    rw [e T, e2_cut] at g
    have z : 0 ≤ ∑ i ∈ Tᶜ, b i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    linarith [show 0 ≤ T.card * σ^2 by positivity]
  · intro _
    have z : 0 ≤ proxy b σ := sum_nonneg fun i _ => le_min (sq_nonneg _) (sq_nonneg _)
    have H := r.2 (show e2 (b-cut b T) + T.card*σ^2 ∈ _ from ⟨T,rfl⟩)
    refine ⟨⟨?_,?_⟩,by linarith⟩
    · obtain ⟨I,hi⟩ := r.1
      dsimp only at hi
      rw [e I,e2_cut] at hi
      exact ⟨I,congrArg (fun a : ℝ => (1:ℝ)/2*a) hi⟩
    · rintro _ ⟨I,rfl⟩
      have hi := r.2 (show e2 (b-cut b I) + I.card*σ^2 ∈ _ from ⟨I,rfl⟩)
      rw [e I,e2_cut] at hi
      exact mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 1/2)

lemma coordMoment (σ : ℝ) (hs : 0 ≤ σ) (i : Fin p) :
    (∫ z : V p, (z i)^2 ∂noise p σ) = σ^2 := by
  have h := (shiftedRisk (Pi.single i 1) 0 σ hs).2
  have he : e2 (Pi.single i 1 : V p) = 1 := by
    unfold e2;rw [dotProduct_single_one];simp
  simpa [he] using h

def claim_18 : Prop := ∀ {p : ℕ} (b : V p) (σ : ℝ), 0 ≤ σ →
    (∫ z, e2 (cut (b+z) (high b σ) - b) ∂noise p σ) = proxy b σ

theorem prove_claim_18 : claim_18 := by
  intro p b σ hs
  letI : IsProbabilityMeasure (noise p σ) := by unfold noise;infer_instance
  have h (i : Fin p) :
      Integrable (fun z : V p => (cut (b+z) (high b σ) i-b i)^2) (noise p σ) ∧
      (∫ z, (cut (b+z) (high b σ) i-b i)^2 ∂noise p σ) =
        (if i ∈ high b σ then σ^2 else b i^2) := by
    by_cases hi : i ∈ high b σ
    · simpa [cut,hi] using And.intro (coordLp σ i).integrable_sq (coordMoment σ hs i)
    · simp [cut,hi,integrable_const]
  simp only [e2sum,Pi.sub_apply]
  rw [integral_finsetSum _ (fun i _ => (h i).1),←high_eval b hs,sum_model]
  exact sum_congr rfl fun i _ => (h i).2

noncomputable def amplitudeMoment : ℝ :=
  ∫ r : ℝ, (1+|r|)^2 ∂gaussianReal 0 1
noncomputable def amplitudes (T : Idx p) (sgn g : V p) : V p :=
  fun i => if i ∈ T then sgn i * (1+|g i|) else 0
def claim_42 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ {n p : ℕ} (T : Idx p) (sgn : V p),
    0 < n → (∀ i ∈ T, sgn i = 1 ∨ sgn i = -1) →
    let σ := (1:ℝ)/3 * Real.sqrt (T.card / (n:ℝ))
    (∫ z, e2 z ∂noise n σ) = n*σ^2 ∧
    (∫ z, e2 z ∂noise n σ) = C * ∫ g, e2 (amplitudes T sgn g) ∂noise p 1

theorem prove_claim_42 : claim_42 := by
  have hm : MemLp (fun r : ℝ => 1+|r|) 2 (gaussianReal 0 1) :=
    (memLp_const _).add (memLp_id_gaussianReal' 2 (by simp)).norm
  have hp : 0 < amplitudeMoment := by
    have hh : (∫ _r : ℝ, (1:ℝ) ∂gaussianReal 0 1) ≤ amplitudeMoment :=
      integral_mono (integrable_const _) hm.integrable_sq (fun r => by
        dsimp;nlinarith [abs_nonneg r])
    simpa using lt_of_lt_of_le (by simp : 0 < ∫ _r : ℝ, (1:ℝ) ∂gaussianReal 0 1) hh
  refine ⟨1 / (9*amplitudeMoment),by positivity,?_⟩
  intro n p T s hn hs σ
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hσ : 0 ≤ σ := by unfold σ; positivity
  have hE : (∫ z, e2 z ∂noise n σ) = n*σ^2 := by
    simp only [e2sum]
    rw [integral_finsetSum _ (fun i _ => (coordLp σ i).integrable_sq)]
    simp [coordMoment σ hσ]
  refine ⟨hE,?_⟩
  have amp (g : V p) : e2 (amplitudes T s g) = ∑ i ∈ T, (1+|g i|)^2 := by
    rw [e2sum,←sum_subset (subset_univ T) (f:=fun i => amplitudes T s g i ^ 2)
      (fun i _ hi => by simp [amplitudes,hi])]
    apply sum_congr rfl
    intro i hi
    rcases hs i hi with e|e <;> simp [amplitudes,hi,e] <;> ring
  have hM (i : Fin p) : MeasurePreserving (fun z : V p => z i) (noise p 1)
      (gaussianReal 0 1) := by simpa using noiseEval p 1 i
  have he (i : Fin p) : (∫ g : V p, (1+|g i|)^2 ∂noise p 1) = amplitudeMoment := by
    have hh := integral_map (hM i).aemeasurable (f:=fun r : ℝ => (1+|r|)^2)
      (by fun_prop)
    rw [(hM i).map_eq] at hh
    exact hh.symm
  simp only [hE,amp]
  rw [integral_finsetSum T (f:=fun i (g : V p) => (1+|g i|)^2) (fun i _ =>
    (hM i).integrable_comp_of_integrable hm.integrable_sq)]
  simp only [he,sum_const,nsmul_eq_mul]
  unfold σ
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  field_simp <;> ring

def claim_25 : Prop := ∀ s : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ} (x : V p) (R σ : ℝ),
    0 < s → s ≤ 1 → 0 < R → 0 ≤ σ → ordered x →
    (∀ i : Fin p, |x i| ≤ R * ((i.val : ℝ)+1) ^ (-(1/s))) →
    let S := (high x σ).card
    proxy x σ = S*σ^2 + ∑ i ∈ univ.filter (fun i : Fin p => S ≤ i.val), x i^2 ∧
    (0 < S → proxy x σ ≤ C * (S*σ^2 + biasTerm s R S))

lemma sqDecay {x R s t a : ℝ} (hs : 0 < s) (h1 : s ≤ 1) (ht : 0 < t) (hat : t ≤ a)
    (hx : |x| ≤ R*(a+1)^(-(1/s))) :
    x^2 ≤ R^2*t^(2-2/s)/a - R^2*t^(2-2/s)/(a+1) := by
  have ha := ht.trans_le hat
  have e : 2-2/s ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hs).mpr (by linarith))
  have h := Real.rpow_le_rpow_of_nonpos ht (show t ≤ a+1 by linarith) e
  have g := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs,mul_pow,← Real.rpow_mul_natCast (by linarith : 0 ≤ a+1),
    show (-(1/s)) * ((2:ℕ):ℝ) = 2-2/s-2 by push_cast;ring,
    Real.rpow_sub (by linarith),Real.rpow_two,←mul_div_assoc] at g
  have m := mul_le_mul_of_nonneg_left h (sq_nonneg R)
  have r : 0 ≤ R^2*t^(2-2/s) := by positivity
  calc
    _ ≤ _ := g
    _ ≤ R^2*t^(2-2/s)/(a+1)^2 := div_le_div_of_nonneg_right m (sq_nonneg _)
    _ ≤ _ := by field_simp; nlinarith

theorem prove_claim_25 : claim_25 := by
  intro s
  refine ⟨1,one_pos,?_⟩
  intro p x R σ hs h1 hr hσ ho hx S
  have hhi (i : Fin p) : i ∈ (high x σ)ᶜ ↔ S ≤ i.val := by
    rw [mem_compl]
    constructor
    · intro h
      have e : high x σ ⊆ Iio i := by
        intro j hj
        rw [mem_Iio]
        by_contra! he
        exact h ((hi_mem ..).mpr (lt_of_lt_of_le ((hi_mem ..).mp hj) (ho he)))
      simpa [S,Fin.card_Iio] using card_le_card e
    · intro h hi
      have e : Iic i ⊆ high x σ := by
        intro j hj
        exact (hi_mem ..).mpr (lt_of_lt_of_le ((hi_mem ..).mp hi) (ho (mem_Iic.mp hj)))
      have := card_le_card e
      rw [Fin.card_Iic] at this
      unfold S at h;omega
  have e : (high x σ)ᶜ = univ.filter (fun i : Fin p => S ≤ i.val) := by
    ext i;simp only [hhi,mem_filter,mem_univ,true_and]
  have he := (high_eval x hσ).symm
  rw [sub_eq_iff_eq_add'.mpr (cut_sum x (high x σ)).symm,e2_cut,e,add_comm] at he
  refine ⟨he,?_⟩
  intro hS
  rw [one_mul,he]
  apply add_le_add (le_refl _)
  let K := R^2*(S:ℝ)^(2-2/s)
  let f := fun n : ℕ => K/(max S n : ℕ)
  have hs' : (0:ℝ) < S := by exact_mod_cast hS
  rw [sum_filter]
  calc
    _ ≤ ∑ i : Fin p, (f i.val - f (i.val+1)) := by
      apply sum_le_sum;intro i _
      by_cases h : S ≤ i.val
      · rw [if_pos h]
        unfold f K
        rw [max_eq_right h,max_eq_right (by omega : S ≤ i.val+1),Nat.cast_add,Nat.cast_one]
        exact sqDecay hs h1 hs' (by exact_mod_cast h) (hx i)
      · rw [if_neg h];unfold f
        rw [max_eq_left (by omega : i.val ≤ S),max_eq_left (by omega : i.val+1 ≤ S),sub_self]
    _ = f 0 - f p := by
      rw [Fin.sum_univ_eq_sum_range (fun i => f i - f (i+1)),sum_range_sub']
    _ ≤ f 0 := sub_le_self _ (by unfold f K;positivity)
    _ = biasTerm s R S := by
      unfold f K biasTerm decayExp
      rw [max_eq_left (Nat.zero_le S),show -2*(1/s-1/2) = 2-2/s-1 by ring,
        Real.rpow_sub hs' (2-2/s) 1,Real.rpow_one,mul_div_assoc]

def claim_27 : Prop := ∀ s d q : ℝ, ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ,
    ∀ {n p : ℕ} (X : Mat n p) (b : V p) (Sstar : ℕ) (R σ : ℝ),
    P₀ ≤ p → design X Sstar d q → d+q < 1 → decays b R s → 0 < σ →
    (R/σ)^(1/s) ≤ Sstar →
    let r := decayExp s
    accurate X b σ (thresh p 0) 0 (C*Real.log p*R^(2/(2*r+1))*(σ^2)^(2*r/(2*r+1)))

def claim_28 : Prop := ∀ s d q : ℝ, ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ,
    ∀ {n p : ℕ} (X : Mat n p) (b : V p) (Sstar : ℕ) (R σ : ℝ),
    P₀ ≤ p → design X Sstar d q → d+q < 1 → decays b R s → 0 < σ →
    (Sstar : ℝ) ≤ (R/σ)^(1/s) →
    accurate X b σ (thresh p 0) 0 (C*Real.log p*(biasTerm s R Sstar + Sstar*σ^2))

noncomputable def gaussDensity (u : ℝ) :=
  (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(u^2)/2)
def claim_32 : Prop := ∀ {n p : ℕ} (X : Mat n p), 0 < n → 1 < p → unitCols X →
    (∀ j, (noise n 1).map (fun z => (Xᵀ *ᵥ z) j) = gaussianReal 0 1) ∧
    (∀ u : ℝ, 0 < u → (noise n 1).real {z | ∃ j, u < |(Xᵀ *ᵥ z) j|} ≤
        2*p * gaussDensity u/u) ∧
    ∀ a : ℝ, 0 ≤ a → confidence p a < (noise n 1).real {z | cap (Xᵀ *ᵥ z) (thresh p a)}

def flatPower (p : ℕ) : Prop := ∃ H : Mat p p, H.IsHadamard
lemma powerHadamard (k : ℕ) : flatPower (2^k) := by
  have a : (1 : Mat 1 1).IsHadamard := by
    constructor
    · intro i j; fin_cases i;fin_cases j;simp
    · simp
    · simp
  have b : (!![1,1;1,-1] : Mat 2 2).IsHadamard := by
    constructor
    · intro i j;fin_cases i <;> fin_cases j <;> simp [Unitary.mem_iff]
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  induction k with
  | zero => exact ⟨1,a⟩
  | succ k ih =>
    obtain ⟨H,h⟩ := ih
    rw [pow_succ]
    exact ⟨_,(h.kronecker b).reindex finProdFinEquiv finProdFinEquiv⟩
lemma flatUnit {p : ℕ} (hp : 0 < p) (h : flatPower p) :
    ∃ U : Mat p p, orthogonal U ∧ ∀ i j, (U i j)^2 = 1/(p:ℝ) := by
  obtain ⟨H,hh⟩ := h
  have e : Hᵀ * H = (p:ℝ) • (1 : Mat p p) := by simpa using hh.conjTranspose_mul
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have w : (Real.sqrt p)⁻¹ * (Real.sqrt p)⁻¹ * p = 1 := by
    rw [←sq,inv_pow,Real.sq_sqrt hp'.le,inv_mul_cancel₀ hp'.ne']
  refine ⟨(Real.sqrt p)⁻¹ • H,?_,?_⟩
  · intro x
    rw [mulVec_mulVec,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,e,smul_smul,smul_smul,w,
      one_smul,Matrix.one_mulVec]
  · intro i j
    have g : H i j ^ 2 = 1 := by simpa [sq] using (Unitary.mem_iff.mp (hh.apply_mem i j)).1
    rw [Matrix.smul_apply,smul_eq_mul,mul_pow,g,mul_one,inv_pow,Real.sq_sqrt hp'.le,one_div]

def coherenceSq (U : Mat p p) (n : ℕ) (m : ℝ) : Prop :=
  (∀ i j, n * (U i j)^2 ≤ m) ∧ ∃ i j, n * (U i j)^2 = m
def goodSample (U : Mat p p) (n S : ℕ) (T : Idx p) : Prop :=
  ∃ (r : Fin n ↪ Fin p) (X : Mat n p) (d q : ℝ),
    T = univ.image r ∧ (∀ j, 0 < len (fun i => U (r i) j)) ∧
    (∀ i j, X i j = U (r i) j / len (fun l => U (r l) j)) ∧
    design X S d q ∧ d+q < 1
noncomputable def successCount (U : Mat p p) (n S : ℕ) : ℕ := by
  classical
  exact (((univ : Idx p).powersetCard n).filter (goodSample U n S)).card

def claim_30 : Prop := ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N : ℕ, ∀ (n p : ℕ) (U : Mat p p) (m : ℝ),
    1 < n → N ≤ n → n < p → orthogonal U → coherenceSq U n m → 0 < m →
    let R := n / (m * (Real.log p)^5)
    1 ≤ c*R → ∃ S : ℕ, c*R ≤ S ∧ (S:ℝ) ≤ C*R ∧
      (1-ε)*Nat.choose p n ≤ (successCount U n S : ℝ)

lemma countGood {n p S : ℕ} (U : Mat p p) (h : 0 < successCount U n S) : 2*S < n := by
  classical
  unfold successCount at h
  obtain ⟨T,ht⟩ := card_pos.mp h
  obtain ⟨r,X,d,q,_,_,_,hx,hd⟩ := (mem_filter.mp ht).2
  exact prove_claim_16.2 X S d q hx hd
lemma largeFlat (n : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ p, n < p ∧ flatPower p ∧ 0 < Real.log p ∧ (n:ℝ)*(Real.log p)^5 ≤ c*p := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (n:ℝ) (720*n/(c*Real.log 2)))
  have hk' : n < k := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hk
  let p := 2^k
  have hp : k < p := Nat.lt_two_pow_self
  have hn := hk'.trans hp
  have h1 : 1 < p := by omega
  have g : 0 < Real.log p := Real.log_pos (by exact_mod_cast h1)
  refine ⟨p,hn,powerHadamard k,g,?_⟩
  have exp := Real.pow_div_factorial_le_exp _ g.le 6
  rw [Real.exp_log (show 0 < (p:ℝ) from by positivity)] at exp
  norm_num [Nat.factorial] at exp
  have t : 720*(n:ℝ) ≤ c*Real.log p := by
    have b := (div_lt_iff₀ (show 0 < c*Real.log 2 from mul_pos hc (Real.log_pos (by norm_num)))).mp
      (lt_of_le_of_lt (le_max_right _ _) hk)
    unfold p
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    linarith
  linarith [mul_le_mul_of_nonneg_right t (pow_nonneg g.le 5),
    mul_le_mul_of_nonneg_left exp hc.le]

theorem refute_claim_30 : ¬claim_30 := by
  rintro ⟨c,C,hc,_,H⟩
  obtain ⟨N,hN⟩ := H (1/2) (by norm_num) (by norm_num)
  let n := N+2
  have hn : 1 < n := by unfold n;omega
  obtain ⟨p,hp,hf,g,h⟩ := largeFlat n c hc
  have hp' : 0 < p := by omega
  obtain ⟨U,hu,he⟩ := flatUnit hp' hf
  have hm : coherenceSq U n (n / (p:ℝ)) := by
    have e (i j : Fin p) : n * (U i j)^2 = n / (p:ℝ) := by rw [he];ring
    exact ⟨fun i j => (e i j).le,⟨⟨0,hp'⟩,⟨0,hp'⟩,e _ _⟩⟩
  have n1 : (0:ℝ)<n := by exact_mod_cast (show 0 < n by omega)
  have hh : (n:ℝ) ≤ c * (n/((n / (p:ℝ))*(Real.log p)^5)) := by
    rw [show c * (n/((n / (p:ℝ))*(Real.log p)^5)) = c*p/(Real.log p)^5 by field_simp]
    exact (le_div_iff₀ (by positivity)).mpr h
  obtain ⟨S,hs,_,hs'⟩ := hN n p U _ hn (by unfold n;omega) hp hu hm
    (by positivity) ((show (1:ℝ) ≤ n by exact_mod_cast hn.le).trans hh)
  have ne : 0 < Nat.choose p n := Nat.choose_pos hp.le
  have he1 : (0:ℝ) < (successCount U n S : ℝ) := lt_of_lt_of_le
    (mul_pos (by norm_num) (by exact_mod_cast ne)) hs'
  have h1 := countGood U (show 0 < successCount U n S by exact_mod_cast he1)
  have h2 : n ≤ S := by exact_mod_cast hh.trans hs
  omega

def claim_59 : Prop := ∀ n : ℕ, 0 < n → ∀ σ : ℝ, 0 < σ →
    (noise n σ).map e2 = (noise n 1).map (fun z => σ^2*len z) ∧
    (∫ z, e2 z ∂noise n σ) = n*σ^2

theorem refute_claim_59 : ¬claim_59 := by
  intro H
  let μ := noise 1 1
  letI : IsProbabilityMeasure μ := by unfold μ noise;infer_instance
  let A := {x : V 1 | (x 0)^2 ≤ 4}
  let B := {x : V 1 | |x 0| ≤ 4}
  have h : μ.map (fun z => (z 0)^2) = μ.map (fun z => |z 0|) := by
    have e : (e2 : V 1 → ℝ) = fun z => z 0 ^ 2 := by ext z;simp [e2sum]
    have g : (len : V 1 → ℝ) = fun z => |z 0| := by ext z;simp [len,e,Real.sqrt_sq_eq_abs]
    simpa only [one_pow,one_mul,e,g] using (H 1 (by decide) 1 one_pos).1
  have eq : μ A = μ B := by
    have hh := congrArg (fun ν : Measure ℝ => ν (Set.Iic 4)) h
    simp only [Measure.map_apply (by fun_prop : Measurable (fun z : V 1 => (z 0)^2)) measurableSet_Iic,
      Measure.map_apply (by fun_prop : Measurable (fun z : V 1 => |z 0|)) measurableSet_Iic] at hh
    exact hh
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have sub : A ⊆ B := by
    intro x hx
    change x 0 ^ 2 ≤ 4 at hx
    change |x 0| ≤ 4
    nlinarith [sq_abs (x 0)]
  have dif : μ (B \ A) = 0 := by
    rw [measure_sdiff sub hA.nullMeasurableSet (measure_ne_top _ _),eq,tsub_self]
  have mp : MeasurePreserving (fun z : V 1 => z 0) μ (gaussianReal 0 1) := by
    simpa [μ] using noiseEval 1 1 (0 : Fin 1)
  have zero : (gaussianReal 0 1) (Set.Ioo 2 3) = 0 := by
    rw [←mp.map_eq,Measure.map_apply mp.measurable measurableSet_Ioo]
    apply measure_mono_null _ dif
    intro z hz
    change 2 < z 0 ∧ z 0 < 3 at hz
    change |z 0| ≤ 4 ∧ ¬ (z 0)^2 ≤ 4
    rw [abs_of_pos (by linarith : 0 < z 0)]
    constructor <;> nlinarith
  have hz := gaussianReal_absolutelyContinuous' 0 (one_ne_zero) zero
  norm_num [Real.volume_Ioo] at hz

lemma topMass {h : V p} {T U : Idx p} {S : ℕ}
    (hs : 0 < S) (ht : T.card ≤ S) (hu : topOutside h ∅ U S) :
    mass (cut h T) ≤ mass (cut h U) := by
  obtain ⟨i,hi,hm⟩ := exists_min_image U (fun i => |h i|)
    (card_pos.mp (by rw [hu.1];exact hs))
  have h1 : (T \ U).card ≤ (U \ T).card := by
    rw [card_sdiff,card_sdiff,inter_comm,hu.1];omega
  have h2 : (∑ j ∈ T \ U, |h j|) ≤ ∑ j ∈ U \ T, |h j| := by
    calc
      _ ≤ ∑ _j ∈ T \ U, |h i| := sum_le_sum fun j hj =>
        hu.2.2 i hi j (by simpa using (mem_sdiff.mp hj).2)
      _ ≤ ∑ _j ∈ U \ T, |h i| := by
        simp only [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) (abs_nonneg _)
      _ ≤ _ := sum_le_sum fun j hj => hm j (mem_sdiff.mp hj).1
  rw [mass_cut,mass_cut]
  have e1 := sum_inter_add_sum_sdiff T U (fun j => |h j|)
  have e2 := sum_inter_add_sum_sdiff U T (fun j => |h j|)
  rw [inter_comm] at e2
  linarith

lemma headEstimate {X : Mat n p} {S : ℕ} {d q ds0 a : ℝ} {T : Idx p} {h : V p}
    (hx : design X S d q) (hd : d+q < 1) (hδ : delta X S ds0)
    (ha : 0 ≤ a) (ht : T.card ≤ S)
    (hc : mass (cut h Tᶜ) ≤ mass (cut h T)) (hb : cap (Xᵀ *ᵥ X *ᵥ h) (2*a)) :
    e2 h ≤ (4/(1-ds0-q))^2 * a^2 * S := by
  have hs := hx.2.1
  have hp := hx.2.2.1
  have hr := hx.2.2.2.2.1.1
  have ho : ro X S (2*S) q := hx.2.2.2.2.2.1
  have hq := ho.1
  have hsd : ds0 ≤ d := hδ.2 ⟨hr.1,by
    rintro v ⟨T,ht,hv⟩;exact hr.2 v ⟨T,by omega,hv⟩⟩
  have pos : 0 < 1-ds0-q := by linarith
  obtain ⟨U,hu⟩ := findOutside h ∅ (S:=S) (by simp; omega)
  let v := cut h U
  let w := cut h Uᶜ
  let g := Xᵀ *ᵥ X *ᵥ v
  have h1 : mass w ≤ mass v := by
    unfold w v
    linarith [mass_split h T,mass_split h U,topMass hs ht hu]
  have h2 : mass w ≤ Real.sqrt S * len v := h1.trans (by
    have hh := massCS h U
    rw [hu.1] at hh
    exact hh)
  have h3 : cap w (len v / Real.sqrt S) := by
    intro i
    by_cases hi : i ∈ U
    · simp only [w,cut,mem_compl,hi,not_true_eq_false,ite_false,abs_zero]
      exact div_nonneg (lenn _) (Real.sqrt_nonneg _)
    have h4 : Real.sqrt S * (|h i| * Real.sqrt S) ≤ Real.sqrt S * len v := by
      calc
        _ = ∑ _j ∈ U, |h i| := by
          simp only [sum_const,nsmul_eq_mul,hu.1]
          rw [mul_left_comm,←sq,Real.sq_sqrt (by positivity),mul_comm]
        _ ≤ ∑ j ∈ U, |h j| := sum_le_sum fun j hj => hu.2.2 j hj i (by simpa)
        _ ≤ _ := by rw [←mass_cut];simpa only [hu.1] using massCS h U
    simp only [w,cut,mem_compl,hi,not_false_eq_true,ite_true]
    exact (le_div_iff₀ (by positivity)).mpr (le_of_mul_le_mul_left h4 (by positivity))
  have h4 : Real.sqrt S * (len v/Real.sqrt S) = len v :=
    mul_div_cancel₀ _ (by positivity)
  have h5 : mass w ≤ S * (len v/Real.sqrt S) := h2.trans_eq (by
    conv_lhs => rw [← h4]
    rw [←mul_assoc,←sq,Real.sq_sqrt (by positivity)])
  have h6 : |g ⬝ᵥ w| ≤ q * len v * len v := by
    have e := topDual g w Uᶜ S (len v/Real.sqrt S) (q * len v) hs
      (by rw [card_compl,Fintype.card_fin,hu.1];omega)
      (div_nonneg (lenn _) (Real.sqrt_nonneg _)) (on_cut h Uᶜ) h3 h5
      (fun E hc he => dualOff ho (hu.1.le.trans (by omega)) (on_cut h U) he
        (disjoint_left.mpr fun _ hi hj => mem_compl.mp (hc hj) hi))
    rw [mul_assoc (q * len v),h4] at e;exact e
  have h7 : (Xᵀ *ᵥ X *ᵥ h) ⬝ᵥ v ≤ 2*a * mass v := by
    unfold mass
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    exact (le_abs_self _).trans ((abs_mul ..).le.trans (mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _)))
  have norm : (1-ds0)*len v ^ 2 ≤ (Xᵀ *ᵥ X *ᵥ h) ⬝ᵥ v - g ⬝ᵥ w := by
    have v1 : X *ᵥ h = X *ᵥ v + X *ᵥ w := by rw [←mulVec_add,show v+w=h from cut_sum ..]
    unfold g
    rw [mulVec_transpose,mulVec_transpose,←dotProduct_mulVec,←dotProduct_mulVec,
      v1,add_dotProduct,dotProduct_comm (X *ᵥ w),add_sub_cancel_right,lensq]
    exact (hδ.1.2 v ⟨_,hu.1.le,on_cut h U⟩).1
  have h8 : len v ≤ 2*a*Real.sqrt S/(1-ds0-q) := by
    rcases (lenn v).eq_or_lt with e|e
    · rw [←e];positivity
    rw [le_div_iff₀ pos]
    apply le_of_mul_le_mul_right _ e
    have zz : mass v ≤ Real.sqrt S * len v := by simpa only [hu.1] using massCS h U
    linarith [(abs_le.mp h6).1,mul_le_mul_of_nonneg_left zz (show 0 ≤ 2*a by positivity)]
  have h9 : e2 w ≤ len v ^ 2 := by
    rw [e2sum]
    calc
      _ ≤ ∑ i, (len v / Real.sqrt S)*|w i| := sum_le_sum fun i _ => by
        rw [←sq_abs (w i),sq];exact mul_le_mul_of_nonneg_right (h3 i) (abs_nonneg _)
      _ = len v / Real.sqrt S * mass w := by rw [← mul_sum];rfl
      _ ≤ len v / Real.sqrt S * (Real.sqrt S * len v) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg (lenn _) (Real.sqrt_nonneg _))
      _ = _ := by rw [←mul_assoc, mul_comm _ (Real.sqrt S),h4,sq]
  have sqh := pow_le_pow_left₀ (lenn v) h8 2
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)] at sqh
  have ew : e2 v + e2 w = e2 h := e2_split .. 
  have sum : e2 h ≤ 2*len v^2 := by linarith [lensq v]
  calc
    _ ≤ 4*len v^2 := by linarith [sq_nonneg (len v)]
    _ ≤ _ := (mul_le_mul_of_nonneg_left sqh (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by field_simp <;> ring)

lemma oneMills (u : ℝ) (hu : 0 < u) :
    (gaussianReal 0 1).real (Set.Ioi u) < gaussDensity u / u := by
  let K := (Real.sqrt (2*Real.pi))⁻¹
  let f := gaussianPDFReal 0 1
  let g := fun x : ℝ => (K*Real.exp (u^2/2))*Real.exp (-u*x)
  have hk : 0 < K := by unfold K;positivity
  have hlt (x : ℝ) (hx : x ∈ Set.Ioi u) : f x < g x := by
    change u < x at hx
    unfold f g
    rw [gaussianPDFReal_def,mul_assoc K,← Real.exp_add]
    simp only [NNReal.coe_one,mul_one,sub_zero]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
      (by nlinarith [sq_pos_of_pos (sub_pos.mpr hx)])) hk
  have hf : IntegrableOn f (Set.Ioi u) := (integrable_gaussianPDFReal _ _).restrict
  have hg : IntegrableOn g (Set.Ioi u) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) u).const_mul _
  have pos : 0 < ∫ x in Set.Ioi u, g x - f x := by
    apply (integral_pos_iff_support_of_nonneg_ae _ (hg.sub hf)).mpr
    · apply lt_of_lt_of_le _ (measure_mono (show Set.Ioi u ⊆ Function.support (fun x => g x - f x)
        from fun x h => (sub_pos.mpr (hlt x h)).ne'))
      rw [Measure.restrict_apply_self]
      simp
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun x hx => (sub_pos.mpr (hlt x hx)).le
  rw [integral_sub hg hf] at pos
  have eq : (∫ x in Set.Ioi u, g x) = gaussDensity u / u := by
    unfold g gaussDensity K
    rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hu),
      show -(u^2)/2 = u^2/2 + (-u)*u by ring,Real.exp_add]
    ring
  rw [measureReal_def,gaussianReal_apply_eq_integral 0 (by norm_num),
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact (sub_pos.mp pos).trans_eq eq

lemma bothMills (u : ℝ) (hu : 0 < u) :
    (gaussianReal 0 1).real {x | u < |x|} < 2*gaussDensity u/u := by
  let μ := gaussianReal 0 1
  let A := Set.Ioi u
  let B := (fun x : ℝ => -x) ⁻¹' A
  have e : {x : ℝ | u < |x|} = A ∪ B := by
    ext x;change u < |x| ↔ u<x ∨ u< -x
    rcases le_total x 0 with h|h
    · rw [abs_of_nonpos h];simp [show ¬ u<x by linarith]
    · rw [abs_of_nonneg h];simp [show ¬ u< -x by linarith]
  have he : μ.real B = μ.real A := by
    unfold B
    rw [measureReal_def,← Measure.map_apply (by fun_prop : Measurable (fun x : ℝ => -x))
      (show MeasurableSet A from measurableSet_Ioi)]
    unfold μ;rw [gaussianReal_map_neg,neg_zero];rfl
  rw [e]
  apply lt_of_le_of_lt (measureReal_union_le A B)
  change μ.real A + μ.real B < _
  rw [he,mul_div_assoc];unfold μ A;linarith [oneMills u hu]

open WithLp in
lemma stdProject (x : V n) (hx : e2 x = 1) :
    (noise n 1).map (fun z => x ⬝ᵥ z) = gaussianReal 0 1 := by
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (toLp 2 x)
  have hf : (fun z => x ⬝ᵥ z) = L ∘ (toLp 2) := by
    ext z
    simp [L,InnerProductSpace.toDual_apply_apply,EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
  have h : (noise n 1).map (toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    simpa [noise] using map_pi_eq_stdGaussian (ι:=Fin n)
  rw [hf,←Measure.map_map L.continuous.measurable (by fun_prop),h,IsGaussian.map_eq_gaussianReal,←h,
    variance_map L.continuous.aemeasurable (by fun_prop),←hf,
    integral_map (by fun_prop) L.continuous.aestronglyMeasurable]
  change gaussianReal (∫ z, (L ∘ toLp 2) z ∂noise n 1) _ = _
  rw [← hf,dotMean,dotVariance _ _ zero_le_one,hx]
  simp

lemma threshPos (hp : 1 < p) {a : ℝ} (ha : 0 ≤ a) : 0 < thresh p a := by
  have g : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  unfold thresh;positivity
lemma confBound (hp : 1 < p) {a : ℝ} (ha : 0 ≤ a) :
    p*(2*gaussDensity (thresh p a)/thresh p a) ≤ 1 - confidence p a := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp
  have hn : 0 < (p:ℝ) := by linarith
  have hg : 0 < Real.log p := Real.log_pos hp'
  have he : -(thresh p a ^ 2)/2 = -(Real.log p*a) + -Real.log p := by
    unfold thresh
    rw [Real.sq_sqrt (by positivity)];ring
  have h1 : Real.exp (-(thresh p a^2)/2) = ((p:ℝ)^a)⁻¹ * (p:ℝ)⁻¹ := by
    rw [he,Real.exp_add,Real.exp_neg,Real.exp_neg,Real.exp_log hn,Real.rpow_def_of_pos hn]
  have h2 : Real.sqrt (2*Real.log p) ≤ thresh p a := Real.sqrt_le_sqrt
    (by nlinarith [mul_nonneg ha hg.le])
  unfold gaussDensity confidence
  rw [h1,sub_sub_cancel]
  apply mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
    (show 0 < Real.sqrt (2*Real.log p) by positivity) h2) hn.le |>.trans
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2) Real.pi,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.sqrt_mul Real.pi_pos.le]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
lemma measurableCorr (X : Mat n p) (j : Fin p) : Measurable (fun z : V n => (Xᵀ *ᵥ z) j) := by
  simp only [mulVec,dotProduct]
  fun_prop
lemma measurableCap (X : Mat n p) (u : ℝ) : MeasurableSet {z | cap (Xᵀ *ᵥ z) u} := by
  simp only [cap,Set.setOf_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le
    (show Measurable (fun z => |(Xᵀ *ᵥ z) j|) by simpa only [Real.norm_eq_abs] using (measurableCorr X j).norm) measurable_const

theorem prove_claim_32 : claim_32 := by
  intro n p X _ hp hx
  let μ := noise n 1
  letI : IsProbabilityMeasure μ := by unfold μ noise;infer_instance
  letI : Nonempty (Fin p) := ⟨⟨0,by omega⟩⟩
  have h (j : Fin p) : μ.map (fun z => (Xᵀ *ᵥ z) j) = gaussianReal 0 1 :=
    stdProject (X.col j) (hx j)
  have bound (u : ℝ) (hu : 0 < u) : μ.real {z | ∃ j, u < |(Xᵀ *ᵥ z) j|} <
      p*(2*gaussDensity u/u) := by
    let A := fun j => {z : V n | u < |(Xᵀ *ᵥ z) j|}
    have e (j : Fin p) : μ.real (A j) < 2*gaussDensity u/u := by
      have g := bothMills u hu
      rw [←h j,measureReal_def,Measure.map_apply (measurableCorr _ _)
        (measurableSet_lt measurable_const (by fun_prop : Measurable (fun x : ℝ => |x|)))] at g
      exact g
    rw [Set.setOf_exists]
    apply (measureReal_iUnion_fintype_le A).trans_lt
    have b : (∑ j, μ.real (A j)) < ∑ _j : Fin p, 2*gaussDensity u/u :=
      sum_lt_sum_of_nonempty univ_nonempty fun j _ => e j
    simpa using b
  refine ⟨h,fun u hu => (bound u hu).le.trans_eq (by ring),?_⟩
  intro a ha
  have e : {z | ∃ j, thresh p a < |(Xᵀ *ᵥ z) j|} = {z | cap (Xᵀ *ᵥ z) (thresh p a)}ᶜ := by
    ext z;simp [cap]
  have r := (bound _ (threshPos hp ha)).trans_le (confBound hp ha)
  rw [e,measureReal_compl (measurableCap _ _),probReal_univ] at r
  change confidence p a < μ.real _
  linarith

lemma scaledNoise (n : ℕ) {σ : ℝ} (hs : 0 ≤ σ) :
    (noise n 1).map (fun z => σ • z) = noise n σ := by
  have h :
      (gaussianReal 0 (Real.toNNReal 1^2)).map (fun x => σ*x) =
        gaussianReal 0 (σ.toNNReal ^ 2) := by
    rw [gaussianReal_map_const_mul,mul_zero]
    congr 1
    ext; simp [Real.toNNReal_of_nonneg hs]
  have m := Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 (Real.toNNReal 1^2))
    (f := fun _ => fun x : ℝ => σ*x) (fun _ => by fun_prop)
  simp only [h] at m
  exact m

theorem prove_claim_1 : claim_1 := by
  rintro n p X b S d q dS σ hx hd hδ ⟨T,ht,hb⟩ hs a ha
  let l := thresh p a
  have hp : 1 < p := by have := hx.2.1;have := hx.2.2.1;omega
  have hl : 0 < l := threshPos hp ha
  letI : IsProbabilityMeasure (noise n σ) := by unfold noise;infer_instance
  letI : IsProbabilityMeasure (noise n 1) := by unfold noise;infer_instance
  have prob := (prove_claim_32 X hx.1 hp hx.2.2.2.1).2.2 a ha
  have h1 : confidence p a < (noise n σ).real {z | cap (Xᵀ *ᵥ z) (l*σ)} := by
    rw [←scaledNoise n hs,measureReal_def,Measure.map_apply (by fun_prop : Measurable (fun z : V n => σ • z))
      (measurableCap X _)]
    apply prob.trans_le
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro z hz j
    change |(Xᵀ *ᵥ (σ • z)) j| ≤ l*σ
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hs,mul_comm l]
    exact mul_le_mul_of_nonneg_left (hz j) hs
  apply h1.trans_le
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz w hw
  have hf : feasible X (X *ᵥ b + z) (l*σ) b := by
    unfold feasible;rw [add_sub_cancel_left];exact hz
  have e := headEstimate hx hd hδ (mul_nonneg hl.le hs) ht (cone hb (hw.2 b hf)) (slab hf hw.1)
  exact e.trans_eq (by unfold l;ring)

end Audit.A10232
