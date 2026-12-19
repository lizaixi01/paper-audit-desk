import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7770

open MeasureTheory Filter
open scoped Asymptotics

abbrev Clock := AddCircle (1:ℝ)
abbrev Speeds (n : ℕ) := Fin n → ℤ

def goodSpeeds {n : ℕ} (v : Speeds n) : Prop :=
  (∀ i, v i ≠ 0) ∧ Function.Injective v

noncomputable def margin {n : ℕ} (v : Speeds n) (x : Clock) : ℝ :=
  ⨅ i : Fin n, ‖v i • x‖

noncomputable def clearance {n : ℕ} (v : Speeds n) : ℝ :=
  ⨆ x : Clock, margin v x

noncomputable def gap (n : ℕ) : ℝ :=
  sInf {d : ℝ | ∃ v : Speeds n, goodSpeeds v ∧ clearance v = d}

def through (n₀ : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ n₀ → gap n = 1 / ((n:ℝ)+1)

def claim_1 : Prop := ∀ n : ℕ, 1 ≤ n → 1 / (2 * (n:ℝ)) ≤ gap n

def claim_2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    1 / (2 * (n:ℝ)) + c * Real.log n /
      ((n:ℝ)^2 * (Real.log (Real.log n))^2) ≤ gap n

-- A binary decision machine on the unary encoding of the positive bound.
def claim_3 : Prop :=
  ∃ (answer : ℕ → Bool) (M : Turing.TM2ComputableInTime
      (fun n : ℕ => List.replicate n true) (fun b : Bool => [b]) answer),
    (∀ k, Finite (M.tm.Γ k)) ∧ (∀ n : ℕ, 1 ≤ n → (answer n = true ↔ through n)) ∧
    ∃ C K : ℕ, 0 < C ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop, M.time n ≤ K * n ^ (C*n^2)

def claim_4 : Prop :=
  ∀ (n : ℕ) (v : Speeds n), 1 ≤ n → (∀ i, 0 < v i ∧ 5 * v i ≤ 6 * (n:ℤ)) →
    1 / ((n:ℝ)+1) ≤ clearance v

def claim_5 : Prop :=
  ∀ C : ℝ, 0 < C → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ v : Speeds n,
    (∀ i, 0 < v i ∧ (v i:ℝ) ≤ C*n) → (1+c) / (2 * (n:ℝ)) ≤ clearance v

noncomputable def coeffBox {r : ℕ} (N : Fin r → ℝ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (-⌊N i⌋) ⌊N i⌋

def dotZ {r : ℕ} (w a : Speeds r) : ℤ := ∑ i, a i * w i

noncomputable def prog {r : ℕ} (w : Speeds r) (N : Fin r → ℝ) : Finset ℤ :=
  (coeffBox N).image (dotZ w)

def tProper {r : ℕ} (t : ℝ) (w : Speeds r) (N : Fin r → ℝ) : Prop :=
  Set.InjOn (dotZ w) (↑(coeffBox (fun i => t * N i)) : Set (Speeds r))

noncomputable def multZero {r : ℕ} (w : Speeds r) (N : Fin r → ℝ) : ℕ :=
  ((coeffBox N).filter fun a => dotZ w a = 0).card

def claim_6 : Prop :=
  ∀ (r : ℕ) (w : Speeds r) (N : Fin r → ℝ) (t : ℝ), 1 ≤ r → (∀ i, 0 < N i) → 1 ≤ t →
    ∃ (s : ℕ) (u : Speeds s) (M : Fin s → ℝ),
      1 ≤ s ∧ s ≤ r ∧ (∀ i, 0 < M i) ∧ tProper t u M ∧ prog w N ⊆ prog u M ∧
      ((prog u M).card : ℝ) ≤ (2*t)^r * (r:ℝ)^(6*r^2) * ∏ i, (2*N i+1)

def bohr {r : ℕ} (v : Speeds r) (d : Fin r → ℝ) : Set Clock :=
  {x | ∀ i, ‖v i • x‖ ≤ d i}

-- Ranks r+1 keep a last coordinate. The product in print repeats that coordinate.
noncomputable def printedProduct {r : ℕ} (d : Fin (r+1) → ℝ) : ℝ :=
  ∏ _j : Fin (r+1), d (Fin.last r)

noncomputable def printedWeight {r : ℕ} (v : Speeds (r+1)) (d : Fin (r+1) → ℝ) : ℝ :=
  (multZero v (fun i => 1 / d i) : ℝ) * printedProduct d

def claim_7 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (v : Speeds (r+1)) (d : Fin (r+1) → ℝ),
    (∀ i, 0 < d i ∧ d i < 1/2) →
    Real.exp (-C * ((r:ℝ)+1)) * printedWeight v d ≤ volume.real (bohr v d) ∧
    volume.real (bohr v d) ≤ Real.exp (C * ((r:ℝ)+1)) * printedWeight v d

def claim_8 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (v : Speeds (r+1)) (d : Fin (r+1) → ℝ),
    (∀ i, 0 < d i) →
    Real.exp (-C * ((r:ℝ)+1)) * printedProduct d ≤ volume.real (bohr v d)

-- The argument in Part 3 takes a subsequence of values of n tending to infinity.
noncomputable def excess (n : ℕ) : ℝ :=
  (n:ℝ)^2 * (gap n - 1 / (2*(n:ℝ)))

noncomputable def overlap {n : ℕ} (v : Speeds n) (x : Clock) : ℝ := by
  classical
  exact ∑ i, if ‖v i • x‖ ≤ gap n then 1 else 0

def setup3 (N : ℕ → ℕ) (v : ∀ m, Speeds (N m)) : Prop :=
  Tendsto N atTop atTop ∧
  ((fun m => excess (N m)) =o[atTop]
    (fun m => Real.log (N m) / (Real.log (Real.log (N m)))^2)) ∧
  (∃ b : ℝ, 0 < b ∧ ∀ᶠ m in atTop, b ≤ excess (N m)) ∧
  ∀ᶠ m in atTop, 1 ≤ N m ∧ goodSpeeds (v m) ∧ clearance (v m) = gap (N m)

def claim_9 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ → ℕ) (v : ∀ m, Speeds (N m)), setup3 N v →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      1 + c - ε ≤ ∫ x : Clock, (overlap (v m) x)^2

-- Equation (3.12) with a two-sided constant uniform in the eligible indices k.
def ratio312 {n : ℕ} (v : Speeds n) (i j k : Fin n) (B D : ℝ) : Prop :=
  let M₂ : ℝ := multZero ![v i,v j] (fun _ => 1 / gap n)
  let M₃ : ℝ := multZero ![v i,v j,v k] (fun _ => 1 / gap n)
  (n:ℝ) / B * M₂ ≤ D * M₃ ∧ M₃ ≤ D * ((n:ℝ) / B * M₂)

def scale3 (N : ℕ → ℕ) (B : ℕ → ℝ) : Prop :=
  (∃ b : ℝ, 0 < b ∧ ∀ᶠ m in atTop, b ≤ B m) ∧
  (B =O[atTop] (fun m => excess (N m)))

def claim_10 : Prop :=
  ∀ (N : ℕ → ℕ) (v : ∀ m, Speeds (N m)) (B : ℕ → ℝ)
    (i j : ∀ m, Fin (N m)) (D : ℝ), setup3 N v → scale3 N B → 0 < D →
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      ∀ k, ratio312 (v m) (i m) (j m) k (B m) D →
        ∃ a p q : ℤ, 0 < a ∧ (a:ℝ) ≤ C * B m ∧ (a:ℝ) ≤ ε * Real.log (N m) ∧
          a * v m k = p * v m (i m) + q * v m (j m) ∧
          |(p:ℝ)| ≤ 2 / gap (N m) ∧ |(q:ℝ)| ≤ 2 / gap (N m)

def claim_11 : Prop :=
  ∀ (N : ℕ → ℕ) (v : ∀ m, Speeds (N m)) (B : ℕ → ℝ)
    (i j : ∀ m, Fin (N m)) (D : ℝ), setup3 N v → scale3 N B → 0 < D →
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      ∀ v₀ u w : ℤ, v₀ ≠ 0 → IsCoprime u w →
        v m (i m) = u*v₀ → v m (j m) = w*v₀ →
        ∃ E : Finset (Fin (N m)), (E.card:ℝ) ≤ (N m:ℝ) ^ (3/4 + ε) ∧
          ∀ k, k ∉ E → ratio312 (v m) (i m) (j m) k (B m) D →
          ∃ a p : ℤ, 1 ≤ a ∧ IsCoprime p a ∧ (a:ℝ) ≤ C * B m ∧
            |(p:ℝ)| ≤ C * B m * N m ∧ a * v m k = p * v₀

def lineThroughZero {r : ℕ} (b v : Fin r → ℝ) : Prop := ∃ x : ℝ, v = x • b

def claim_12 : Prop :=
  ∀ (n r : ℕ) (a : Fin n → Fin r → ℝ), (∀ i, a i ≠ 0) →
    (¬ ∃ b, ∀ i, lineThroughZero b (a i)) →
    ∃ flip : Fin n → Bool, let u := fun i => if flip i then -a i else a i
    ∃ i j, u i - u j ≠ 0 ∧ ∀ k, ¬ lineThroughZero (u i - u j) (u k)

def primVec {r : ℕ} (c : Speeds r) : Prop :=
  ∀ d : ℤ, (∀ i, d ∣ c i) → IsUnit d

def lacunary {r : ℕ} (n L : ℕ) (c a : Speeds (r+1)) : ℤ :=
  ∑ j, (n:ℤ) ^ ((j.val + 1)*L*n^100) * (a j * c (Fin.last r) - a (Fin.last r) * c j)

def collisionSetup {n r : ℕ} (L K : ℕ) (w c : Speeds (r+1))
    (N : Fin (r+1) → ℝ) (a : Fin n → Speeds (r+1)) : Prop :=
  r+1 ≤ n ∧ (∀ j, 0 < N j) ∧ tProper ((n:ℝ) ^ (L*n)) w N ∧
  (prog w N).card ≤ K * n^(K*L*n^2) ∧
  (∀ i, a i ∈ coeffBox N) ∧ goodSpeeds (fun i => dotZ w (a i)) ∧
  primVec c ∧ c (Fin.last r) ≠ 0 ∧
  (∀ j, |(c j:ℝ)| / N j ≤ |(c (Fin.last r):ℝ)| / N (Fin.last r)) ∧
  (∃ (i j : Fin n) (q : ℤ), 0 < q ∧ a j - a i = q • c) ∧
  (∀ i, ¬ lineThroughZero (fun j => (c j:ℝ)) (fun j => (a i j:ℝ)))

def claim_13 : Prop :=
  ∀ K : ℕ, 0 < K → ∀ᶠ L : ℕ in atTop, ∀ n r : ℕ, 2 ≤ n →
    ∀ (w c : Speeds (r+1)) (N : Fin (r+1) → ℝ) (a : Fin n → Speeds (r+1)),
      collisionSetup L K w c N a → ∀ i, lacunary n L c (a i) ≠ 0

noncomputable def harmonics (M : ℝ) : Finset ℤ := Finset.Icc (-⌊M⌋) ⌊M⌋

def shortFourier (n L : ℕ) (η : Clock → ℝ) : Prop :=
  ∃ b : ℤ → ℂ, ∀ x, (η x:ℂ) =
    ∑ j ∈ harmonics ((n:ℝ) ^ ((L:ℝ)*n/10)), b j * fourier j x

def claim_14 : Prop :=
  ∀ᶠ L : ℕ in atTop, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∃ η : Clock → ℝ, shortFourier n L η ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x, 1 / (n:ℝ) - 1 / (10*(n:ℝ)^2) ≤ ‖x‖ → c ≤ η x) ∧
      ∀ x, 1 / ((n:ℝ)+1) ≤ ‖x‖ → η x ≤ C * (n:ℝ) ^ (-(100*(L:ℤ)*n))

def claim_15 : Prop :=
  ∀ (n k : ℕ) (v : Speeds n), 1 ≤ n → 1 ≤ k →
    (∀ i, 0 < v i ∧ v i ≤ (k:ℤ)*n) → clearance v < 1 / ((n:ℝ)+1) →
    (∀ j : ℕ, 1 ≤ j → j ≤ n+1 → ∃ i, (j:ℤ) ∣ v i) ∧
    ∀ (j : ℕ) (a : ℤ), 1 ≤ j → j ≤ n → IsCoprime a (j:ℤ) → ∃ i,
      (∃ c : ℕ, 1 ≤ c ∧ c < k ∧ v i = (c:ℤ)*j) ∨
      (v i ≡ a [ZMOD (j:ℤ)] ∧ (k:ℤ)*((n:ℤ)+1-j) < v i)

theorem mBall (a : ℝ) (ha : 0 ≤ a) :
    volume.real (Metric.closedBall (0 : Clock) a) = min 1 (2*a) := by
  rw [measureReal_def, AddCircle.volume_closedBall, ENNReal.toReal_ofReal]
  exact le_min zero_le_one (by positivity)

theorem narrowBohr (C : ℝ) (hc : 0 < C) :
    ∃ (v : Speeds 2) (d : Fin 2 → ℝ), (∀ i, 0 < d i ∧ d i < 1/2) ∧
      volume.real (bohr v d) < Real.exp (-C * ((1:ℝ)+1)) * printedProduct d := by
  let q := Real.exp (-C * ((1:ℝ)+1))
  have qpos : 0 < q := Real.exp_pos _
  have qle : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let v : Speeds 2 := ![1,2]
  let d : Fin 2 → ℝ := ![q / 64,1/4]
  have small : ∀ i, 0 < d i ∧ d i < 1/2 := by
    intro i
    fin_cases i <;> norm_num [d]
    constructor <;> linarith
  refine ⟨v,d,small,?_⟩
  have sub : bohr v d ⊆ Metric.closedBall (0 : Clock) (q/64) := by
    intro x hx
    have h := hx 0
    rw [Metric.mem_closedBall,dist_zero_right]
    simpa [v,d] using h
  refine lt_of_le_of_lt (measureReal_mono sub) ?_
  rw [mBall _ (by positivity)]
  apply lt_of_le_of_lt (min_le_right _ _)
  change 2 * (q/64) < q * printedProduct d
  have eq : printedProduct d = 1/16 := by norm_num [printedProduct, d, Fin.last]
  rw [eq]
  linarith

theorem multAtLeastOne {r : ℕ} (v : Speeds r) (N : Fin r → ℝ) (h : ∀ i, 0 < N i) :
    1 ≤ multZero v N := by
  apply Finset.card_pos.mpr
  refine ⟨0,Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,by simp [dotZ]⟩⟩
  intro i
  rw [Finset.mem_Icc,Pi.zero_apply]
  exact ⟨neg_nonpos.mpr (Int.floor_nonneg.mpr (h i).le), Int.floor_nonneg.mpr (h i).le⟩

theorem refute_claim_7 : ¬ claim_7 := by
  rintro ⟨C,hc,bounds⟩
  obtain ⟨v,d,small,tiny⟩ := narrowBohr C hc
  apply tiny.not_ge
  refine le_trans ?_ (bounds 1 v d small).1
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  unfold printedWeight
  apply le_mul_of_one_le_left
  · exact Finset.prod_nonneg fun _ _ => (small _).1.le
  exact_mod_cast multAtLeastOne v (fun i => 1 / d i) (fun i => one_div_pos.mpr (small i).1)

theorem refute_claim_8 : ¬ claim_8 := by
  rintro ⟨C,hc,bounds⟩
  obtain ⟨v,d,small,tiny⟩ := narrowBohr C hc
  exact tiny.not_ge (bounds 1 v d (fun i => (small i).1))

noncomputable def rankOne (v : ℤ) (d : ℝ) : Set Clock :=
  (fun x : Clock => v • x) ⁻¹' Metric.closedBall 0 d

theorem rankOneVolume (v : ℤ) (hv : v ≠ 0) (d : ℝ) (hd : 0 ≤ d) :
    volume.real (rankOne v d) ≤ 2 * d := by
  unfold rankOne
  rw [(Measure.measurePreserving_zsmul volume hv).measureReal_preimage
    Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,mBall d hd]
  exact min_le_right _ _

theorem mAt {n : ℕ} (v : Speeds n) (hn : 1 ≤ n) (x : Clock) :
    ∃ i, margin v x = ‖v i • x‖ := by
  let i : Fin n := ⟨0,hn⟩
  have nonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i,Finset.mem_univ _⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ (fun j => ‖v j • x‖) nonempty
  let : Nonempty (Fin n) := ⟨i⟩
  refine ⟨a,le_antisymm ?_ (le_ciInf fun j => ha j (Finset.mem_univ _))⟩
  exact ciInf_le (Set.finite_range (fun j => ‖v j • x‖)).bddBelow a

theorem mBelow {n : ℕ} (v : Speeds n) (hn : 1 ≤ n) (x : Clock) :
    margin v x ≤ clearance v := by
  apply le_ciSup (f := margin v)
  refine ⟨1/2,?_⟩
  rintro _ ⟨y,rfl⟩
  obtain ⟨i,hi⟩ := mAt v hn y
  rw [hi]
  simpa using (AddCircle.norm_le_half_period 1 (x := v i • y) one_ne_zero)

theorem halfBound {n : ℕ} (v : Speeds n) (hn : 1 ≤ n) (h : ∀ i, v i ≠ 0) :
    1 / (2 * (n:ℝ)) ≤ clearance v := by
  have cov : (Set.univ : Set Clock) ⊆ ⋃ i, rankOne (v i) (clearance v) := by
    intro x _
    obtain ⟨i,hi⟩ := mAt v hn x
    refine Set.mem_iUnion.mpr ⟨i,?_⟩
    change v i • x ∈ Metric.closedBall (0 : Clock) (clearance v)
    rw [Metric.mem_closedBall,dist_zero_right,← hi]
    exact mBelow v hn x
  have hd : 0 ≤ clearance v := by
    obtain ⟨i,hi⟩ := mAt v hn 0
    exact le_trans (by rw [hi]; exact norm_nonneg _) (mBelow v hn 0)
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (div_le_iff₀ (by positivity : 0 < 2 * (n:ℝ))).mpr
  calc
    (1:ℝ) = volume.real (Set.univ : Set Clock) := by
      rw [measureReal_def,AddCircle.measure_univ]
      simp
    _ ≤ _ := measureReal_mono cov
    _ ≤ _ := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n, 2 * clearance v :=
      Finset.sum_le_sum fun i _ => rankOneVolume _ (h i) _ hd
    _ = clearance v * (2 * n) := by simp; ring

theorem prove_claim_1 : claim_1 := by
  intro n hn
  let v : Speeds n := fun i => (i.val : ℤ) + 1
  have good : goodSpeeds v := by
    constructor
    · intro i
      unfold v
      omega
    intro i j h
    unfold v at h
    omega
  refine le_csInf ⟨_,v,good,rfl⟩ ?_
  rintro _ ⟨w,hw,rfl⟩
  exact halfBound w hn hw.1

theorem rationalStep {n : ℕ} (v : Speeds n) (hn : 1 ≤ n)
    (bad : clearance v < 1/((n:ℝ)+1)) (p q : ℤ) (hq : 0 < q) :
    ∃ (i : Fin n) (m : ℤ), |v i * p - m * q| * ((n:ℤ)+1) < q := by
  let x := (p:ℝ) / q
  obtain ⟨i,hi⟩ := mAt v hn (x : Clock)
  have small := (mBelow v hn (x : Clock)).trans_lt bad
  rw [hi,← AddCircle.coe_zsmul,zsmul_eq_mul,UnitAddCircle.norm_eq] at small
  let m := round ((v i:ℝ)*x)
  refine ⟨i,m,?_⟩
  have pq : 0 < (q:ℝ) := by exact_mod_cast hq
  have h : |((v i:ℝ)*p - m*(q:ℝ))| * ((n:ℝ)+1) < (q:ℝ) := by
    have s : |(v i:ℝ)*x - m| * ((n:ℝ)+1) < 1 := (lt_div_iff₀ (by positivity)).mp small
    have eq : (v i:ℝ)*p - m*(q:ℝ) = ((v i:ℝ)*x - m) * q := by
      unfold x
      field_simp
    rw [eq,abs_mul,abs_of_pos pq,mul_right_comm]
    simpa using mul_lt_mul_of_pos_right s pq
  exact_mod_cast h

theorem residueStep (v d m j k n : ℤ) (h : 0 < v) (hv : v ≤ k*n)
    (hj : 0 < j) (jn : j ≤ n) (hk : 0 < k)
    (small : |v*(d*(k*(n+1))+1) - m*(k*j*(n+1))| < k*j) :
    (v*d - m*j = 0 ∧ v < k*j) ∨ (v*d - m*j = -1 ∧ k*(n+1-j) < v) := by
  let z := v*d - m*j
  have eq : v*(d*(k*(n+1))+1) - m*(k*j*(n+1)) = z*(k*(n+1)) + v := by
    unfold z
    ring
  rw [eq,abs_lt] at small
  have kjn := mul_le_mul_of_nonneg_left jn hk.le
  have pos : 0 < k*(n+1) := mul_pos hk (by omega)
  have upper : z ≤ 0 := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_right (by omega : 1 ≤ z) pos.le
    linarith
  have lower : -1 ≤ z := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_right (by omega : z ≤ -2) pos.le
    linarith
  rcases (show z = 0 ∨ z = -1 by omega) with e|e
  · rw [e] at small
    exact Or.inl ⟨e,by linarith⟩
  rw [e] at small
  exact Or.inr ⟨e,by linarith⟩

theorem prove_claim_15 : claim_15 := by
  intro n k v hn hk speed bad
  constructor
  · intro j hj ub
    obtain ⟨i,m,l⟩ := rationalStep v hn bad 1 j (by omega)
    rw [mul_one] at l
    have eq : v i - m*j = 0 := by
      by_contra z
      have u : 1 ≤ |v i - m*j| := by have := abs_pos.mpr z; omega
      have w := mul_le_mul_of_nonneg_right u (show (0:ℤ) ≤ n+1 by omega)
      omega
    exact ⟨i,m,by rw [mul_comm]; exact sub_eq_zero.mp eq⟩
  intro j a hj jn ha
  obtain ⟨b,e,hbe⟩ := ha
  let d := -b
  have jp : (0:ℤ) < j := by omega
  have kp : (0:ℤ) < k := by omega
  have pn : (0:ℤ) < n+1 := by omega
  obtain ⟨i,m,small⟩ := rationalStep v hn bad (d*(k*((n:ℤ)+1))+1)
    (k*j*((n:ℤ)+1)) (by positivity)
  have z := residueStep (v i) d m j k n (speed i).1 (speed i).2 jp (by omega) kp
    ((mul_lt_mul_iff_left₀ pn).mp small)
  have eq : v i + a*(v i*d - m*j) = (j:ℤ) * (v i*e - m*a) := by
    unfold d
    linear_combination -v i * hbe
  refine ⟨i,?_⟩
  rcases z with ⟨w,l⟩|⟨w,l⟩
  · left
    rw [w,mul_zero,add_zero,mul_comm (j:ℤ)] at eq
    have p : 0 < v i*e - m*a := pos_of_mul_pos_left (eq ▸ (speed i).1) jp.le
    have q : v i*e - m*a < k := (mul_lt_mul_iff_left₀ jp).mp (eq ▸ l)
    refine ⟨(v i*e - m*a).toNat,by omega,by omega,?_⟩
    rwa [Int.toNat_of_nonneg p.le]
  right
  refine ⟨Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨v i*e - m*a,?_⟩),l⟩
  rw [w] at eq
  linarith

theorem prove_claim_4 : claim_4 := by
  intro n v hn hv
  by_contra! bad
  have s2 : ∀ i, 0 < v i ∧ v i ≤ ((2:ℕ):ℤ)*n := by
    intro i
    have := hv i
    omega
  have s3 : ∀ i, 0 < v i ∧ v i ≤ ((3:ℕ):ℤ)*n := by
    intro i
    have := hv i
    omega
  have h2 := prove_claim_15 n 2 v hn (by decide) s2 bad
  have h3 := prove_claim_15 n 3 v hn (by decide) s3 bad
  have choices (j : ℕ) (one : 1 ≤ j) (bound : j ≤ n+1) :
      ∃ i, v i = j ∨ (v i = 2*(j:ℤ) ∧ (n:ℤ)+1 < 2*(j:ℤ)) := by
    by_cases large : 3*n < 5*j
    · obtain ⟨i,c,eq⟩ := h2.1 j one bound
      have := hv i
      have pc : 0 < c := pos_of_mul_pos_right (eq ▸ this.1) (by positivity)
      have cc : c < 2 := by
        by_contra! l
        have := mul_le_mul_of_nonneg_left l (Int.natCast_nonneg j)
        omega
      exact ⟨i,Or.inl (by rw [eq,show c = 1 by omega,mul_one])⟩
    have jn : j ≤ n := by omega
    by_cases upper : n+1 < 2*j
    · obtain ⟨i,alt⟩ := h3.2 j 1 one jn ⟨1,0,by ring⟩
      have := hv i
      rcases alt with ⟨c,pos,tiny,eq⟩|⟨_,big⟩
      · refine ⟨i,?_⟩
        rcases (show c = 1 ∨ c = 2 by omega) with rfl|rfl
        · left
          simpa using eq
        right
        exact ⟨by simpa using eq,by omega⟩
      omega
    obtain ⟨i,alt⟩ := h2.2 j (-1) one jn ⟨-1,0,by ring⟩
    have hi := hv i
    rcases alt with ⟨c,pos,tiny,eq⟩|⟨res,big⟩
    · exact ⟨i,Or.inl (by simpa [show c = 1 by omega] using eq)⟩
    obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp res.symm
    have up : w < 3 := by
      by_contra! a
      have := mul_le_mul_of_nonneg_left a (Int.natCast_nonneg j)
      omega
    have := mul_le_mul_of_nonneg_left (show w ≤ 2 by omega) (Int.natCast_nonneg j)
    omega
  have pick (x : Fin (n+1)) :
      ∃ i, v i = ((x.val:ℤ)+1) ∨
        (v i = 2*((x.val:ℤ)+1) ∧ (n:ℤ)+1 < 2*((x.val:ℤ)+1)) := by
    simpa using choices (x.val+1) (by omega) (by omega)
  choose f hf using pick
  have inject : Function.Injective f := by
    intro x y e
    have eq := congrArg v e
    rcases hf x with u|u <;> rcases hf y with w|w <;> omega
  have absurd := Fintype.card_le_of_injective f inject
  simp at absurd

theorem refute_claim_14 : ¬ claim_14 := by
  intro h
  obtain ⟨L,⟨c,C,hc,hC,hη⟩,hL⟩ := (h.and (eventually_ge_atTop 1)).exists
  obtain ⟨m,hm⟩ := exists_nat_gt (C/c)
  obtain ⟨n,⟨η,_,_,lo,hi⟩,hn,mn⟩ :=
    (hη.and ((eventually_ge_atTop 2).and (eventually_ge_atTop m))).exists
  let x : Clock := ((1/2:ℝ) : Clock)
  have normx : ‖x‖ = 1/2 := by
    simpa [x] using AddCircle.norm_half_period_eq 1
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have low : c ≤ η x := lo x (by
    rw [normx]
    refine le_trans (sub_le_self _ (by positivity)) ?_
    exact one_div_le_one_div_of_le (by norm_num) hn')
  have high := hi x (by
    rw [normx]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith))
  have ex : (1:ℤ) ≤ 100 * (L:ℤ) * n := by
    have a : 1 ≤ 100 * (L:ℤ) := by omega
    exact one_le_mul_of_one_le_of_one_le a (by omega)
  have bigger : (n:ℝ) ≤ (n:ℝ)^(100*(L:ℤ)*n) := by
    simpa using (zpow_le_zpow_right₀ (by linarith : 1 ≤ (n:ℝ)) ex)
  have hm' : C / c < (n:ℝ) := hm.trans_le (by exact_mod_cast mn)
  rw [zpow_neg,← div_eq_mul_inv] at high
  exact (lt_irrefl c) (low.trans_lt (high.trans_lt
    ((div_lt_iff₀ (hn0.trans_le bigger)).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ hc).mp (hm'.trans_le bigger)))))

-- Send one vector to (1,0); compare slopes in the other direction.
theorem prove_claim_12 : claim_12 := by
  classical
  intro n r a nz lines
  obtain ⟨i⟩ : Nonempty (Fin n) := by
    by_contra no
    exact lines ⟨0,fun i => (no ⟨i⟩).elim⟩
  obtain ⟨p,hp⟩ := Function.ne_iff.mp (nz i)
  change a i p ≠ 0 at hp
  let P : (Fin r → ℝ) →ₗ[ℝ] ℝ := (a i p)⁻¹ • LinearMap.proj p
  have pi : P (a i) = 1 := inv_mul_cancel₀ hp
  obtain ⟨z,hz⟩ : ∃ z, a z ≠ P (a z) • a i := by
    by_contra! h
    exact lines ⟨a i,fun z => ⟨_,h z⟩⟩
  obtain ⟨q,hq⟩ := Function.ne_iff.mp hz
  let Q : (Fin r → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj q - a i q • P
  have qi : Q (a i) = 0 := by
    change a i q - a i q * P (a i) = 0
    rw [pi,mul_one,sub_self]
  have qz : Q (a z) ≠ 0 := by
    change a z q - a i q * P (a z) ≠ 0
    exact sub_ne_zero.mpr (by rw [mul_comm]; exact hq)
  let S := Finset.univ.filter (fun k => Q (a k) ≠ 0)
  have ne : S.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,qz⟩⟩
  obtain ⟨j,hj,maxj⟩ := Finset.exists_max_image S (fun k => P (a k) / Q (a k)) ne
  have qj : Q (a j) ≠ 0 := (Finset.mem_filter.mp hj).2
  have ji : j ≠ i := by rintro rfl; exact qj qi
  let flip := fun k => decide (k = i ∧ 0 < Q (a j))
  let u := fun k => if flip k then -a k else a k
  have uj : u j = a j := by simp [u,flip,ji]
  have ui : u i = if 0 < Q (a j) then -a i else a i := by simp [u,flip]
  let b := u j - u i
  have qb : Q b = Q (a j) := by
    rw [show b = u j - u i from rfl,uj,ui]
    split_ifs <;> simp [qi]
  have pb : P (a j) / Q (a j) < P b / Q b := by
    rw [qb,show b = u j - u i from rfl,uj,ui,map_sub]
    split_ifs with h
    · rw [map_neg,pi]
      exact div_lt_div_of_pos_right (by linarith) h
    rw [pi]
    exact div_lt_div_of_neg_of_lt (lt_of_le_of_ne (not_lt.mp h) qj) (by linarith)
  refine ⟨flip,j,i,?_,?_⟩
  · intro h
    apply qj
    rw [← qb,show b = 0 from h,map_zero]
  intro k par
  change lineThroughZero b (u k) at par
  obtain ⟨t,ht⟩ := par
  obtain ⟨v,hv⟩ : ∃ v : ℝ, a k = v • b := by
    unfold u at ht
    split_ifs at ht
    · exact ⟨-t,by rw [neg_smul,← ht,neg_neg]⟩
    exact ⟨t,ht⟩
  have nv : v ≠ 0 := by
    intro h
    exact nz k (by rw [hv,h,zero_smul])
  have qk : Q (a k) ≠ 0 := by
    rw [hv,map_smul,smul_eq_mul,qb]
    exact mul_ne_zero nv qj
  have up := maxj k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,qk⟩)
  rw [hv,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _ nv] at up
  exact pb.not_ge up

end Audit.A7770
