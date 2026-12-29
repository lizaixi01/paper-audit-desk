import Mathlib
import Audit.A7951

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10895

open Audit.A7951 Finset Filter MeasureTheory

open Finset

noncomputable def primesD5 (m : ℕ) := (Finset.Ioc (16^(m-1)) (16^m)).filter Nat.Prime

theorem powersD5 {m : ℕ} (hm : 6 ≤ m) : 100*(m:ℝ) ≤ (4:ℝ)^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h : (6:ℝ) ≤ m := by exact_mod_cast hm
    rw [pow_succ, Nat.cast_succ]
    linarith

theorem splitD5 {a b : ℕ} (ab : a ≤ b) :
    Chebyshev.theta b - Chebyshev.theta a =
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log p := by
  rw [Chebyshev.theta,Chebyshev.theta,Nat.floor_natCast,Nat.floor_natCast,
    ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) ab,filter_union,
    sum_union,add_sub_cancel_left]
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (Ioc_disjoint_Ioc_of_le le_rfl)

theorem lowerD5 {m : ℕ} (hm : 6 ≤ m) :
    (16:ℝ)^m/2*Real.log 2 ≤ ∑ p ∈ primesD5 m, Real.log p := by
  have lp := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have one : (1:ℝ) ≤ 16^m := one_le_pow₀ (by norm_num)
  have n : (16:ℝ)^m = (4^m)^2 := by rw [←pow_mul,mul_comm, pow_mul]; norm_num
  have sq : Real.sqrt (16^m) = (4:ℝ)^m := by
    rw [n,Real.sqrt_sq (by positivity)]
  have k : (16:ℝ)^(m-1)*16 = 16^m := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  have log16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]; norm_num
  have log4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
  have w : Real.log (16^m+1) ≤ Real.log 2 + m*(4*Real.log 2) := by
    have e := Real.log_le_log (by positivity : (0:ℝ) < 16^m+1)
      (by linarith : (16:ℝ)^m+1 ≤ 2 * 16^m)
    rwa [Real.log_mul (by norm_num) (by positivity),Real.log_pow,log16] at e
  have y := Chebyshev.theta_ge (16^m)
  have z := Chebyshev.theta_le_log4_mul_x (x:=((16^(m-1):ℕ):ℝ)) (by positivity)
  push_cast at y z
  rw [Real.log_pow,log16,sq] at y
  rw [log4] at z
  have a : 4 * (m:ℝ) + 1 + 8 * m * (4:ℝ)^m ≤ 3 * (16:ℝ)^m / 8 := by
    rw [n]
    have p := powersD5 hm
    have b : (1:ℝ) ≤ 4^m := one_le_pow₀ (by norm_num)
    linarith only [p,b,show (6:ℝ) ≤ m by exact_mod_cast hm,mul_le_mul_of_nonneg_right p (by positivity : (0:ℝ) ≤ 4^m),
      mul_le_mul_of_nonneg_right b (by positivity : (0:ℝ) ≤ 4^m)]
  rw [primesD5,← splitD5 (pow_le_pow_right₀ (by norm_num) (Nat.sub_le m 1))]
  push_cast
  linarith only [w,y,z,congrArg (fun r : ℝ => r * Real.log 2) k,
    mul_le_mul_of_nonneg_right a lp.le]

theorem abundantD5 {M m : ℕ} (hM : 1 ≤ M) (lo : 3000*M ≤ m) (hi : m ≤ 8000*M) :
    (16:ℝ)^m ≤ (1000000*(M:ℝ))*(primesD5 m).card := by
  have lp := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have log16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]; norm_num
  have w : ∑ p ∈ primesD5 m, Real.log p ≤ (primesD5 m).card * (m*(4*Real.log 2)) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hp
    have x := (mem_filter.mp hp)
    have y := (mem_Ioc.mp x.1).2
    have z := Real.log_le_log (by exact_mod_cast x.2.pos : (0:ℝ) < p)
      (by exact_mod_cast y : (p:ℝ) ≤ 16^m)
    rwa [Real.log_pow,log16] at z
  have size : 8*(m:ℝ) ≤ 1000000*M := by exact_mod_cast (show 8*m ≤ 1000000*M by omega)
  apply le_of_mul_le_mul_right _ lp
  linarith only [lowerD5 (m:=m) (by omega),w,
    mul_le_mul_of_nonneg_right size (by positivity : (0:ℝ) ≤ (primesD5 m).card * Real.log 2)]

-- Four incident edges per vertex. Each exponent varies within its own band.
def star5 : Fin 5 → Fin 4 → Fin 10 :=
  ![![0, 5, 8, 4], ![1, 6, 9, 0], ![2, 7, 5, 1], ![3, 8, 6, 2], ![4, 9, 7, 3]]

def band5 : Fin 10 → ℕ :=
  ![5300, 5500, 5700, 5900, 6100, 4900, 4700, 3500, 3300, 4100]

theorem starInj5 (i : Fin 5) : Function.Injective (star5 i) := by
  have h : ∀ (v : Fin 5) (a b : Fin 4), star5 v a = star5 v b → a = b := by decide
  exact fun {a b} => h i a b

theorem bandLo5 (e : Fin 10) : 3000 ≤ band5 e ∧ band5 e + 200 ≤ 8000 := by
  revert e
  decide

theorem bandSep5 {e f : Fin 10} (h : e ≠ f) : band5 e + 200 ≤ band5 f ∨ band5 f + 200 ≤ band5 e := by
  revert e f
  decide

theorem starProd5 (p : Fin 10 → ℕ) : IsSquare (∏ i : Fin 5, ∏ j : Fin 4, p (star5 i j)) := by
  refine ⟨∏ e, p e,?_⟩
  simp [Fin.prod_univ_succ,star5]
  ring

-- Each parameter moves the four exponents of a cycle with alternating signs.
def signedD5 {M : ℕ} (d : Fin 5 → ℕ) (t : Fin 5 → Fin 3 → Fin M) : Fin 10 → ℤ :=
  ![(5400*(M:ℤ) - 4*((d 0:ℤ) + d 1) + (∑ i, (d i:ℤ))
      + (t 0 0).val - (t 1 0).val - (t 1 1).val - (t 1 2).val + (t 2 1).val - (t 3 1).val - (t 4 0).val),
    (5600*(M:ℤ) - 4*((d 1:ℤ) + d 2) + (∑ i, (d i:ℤ))
      - (t 0 0).val + (t 1 0).val - (t 2 0).val - (t 2 1).val - (t 2 2).val + (t 3 1).val - (t 4 1).val),
    (5800*(M:ℤ) - 4*((d 2:ℤ) + d 3) + (∑ i, (d i:ℤ))
      - (t 0 1).val - (t 1 0).val + (t 2 0).val - (t 3 0).val - (t 3 1).val - (t 3 2).val + (t 4 1).val),
    (6000*(M:ℤ) - 4*((d 3:ℤ) + d 4) + (∑ i, (d i:ℤ))
      + (t 0 1).val - (t 1 1).val - (t 2 0).val + (t 3 0).val - (t 4 0).val - (t 4 1).val - (t 4 2).val),
    (6200*(M:ℤ) - 4*((d 4:ℤ) + d 0) + (∑ i, (d i:ℤ))
      - (t 0 0).val - (t 0 1).val - (t 0 2).val + (t 1 1).val - (t 2 1).val - (t 3 0).val + (t 4 0).val),
    (5000*(M:ℤ) - 4*((d 0:ℤ) + d 2) + (∑ i, (d i:ℤ))
      + (t 0 1).val + (t 1 2).val + (t 2 2).val + (t 3 0).val - (t 4 2).val),
    (4800*(M:ℤ) - 4*((d 1:ℤ) + d 3) + (∑ i, (d i:ℤ))
      - (t 0 2).val + (t 1 1).val + (t 2 2).val + (t 3 2).val + (t 4 0).val),
    (3600*(M:ℤ) - 4*((d 2:ℤ) + d 4) + (∑ i, (d i:ℤ))
      + (t 0 0).val - (t 1 2).val + (t 2 1).val + (t 3 2).val + (t 4 2).val),
    (3400*(M:ℤ) - 4*((d 3:ℤ) + d 0) + (∑ i, (d i:ℤ))
      + (t 0 2).val + (t 1 0).val - (t 2 2).val + (t 3 1).val + (t 4 2).val),
    (4200*(M:ℤ) - 4*((d 4:ℤ) + d 1) + (∑ i, (d i:ℤ))
      + (t 0 2).val + (t 1 2).val + (t 2 0).val - (t 3 2).val + (t 4 1).val)]

theorem bandD5 {M : ℕ} (_hM : 1 ≤ M) (d : Fin 5 → ℕ) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ 10*M)
    (t : Fin 5 → Fin 3 → Fin M) (e : Fin 10) :
    (band5 e:ℤ)*M ≤ signedD5 d t e ∧ signedD5 d t e < ((band5 e:ℤ)+200)*M := by
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  have h3 := hd 3
  have h4 := hd 4
  fin_cases e <;> simp [band5,signedD5,Fin.sum_univ_succ] <;> omega

theorem sumD5 {M : ℕ} (d : Fin 5 → ℕ) (t : Fin 5 → Fin 3 → Fin M) (i : Fin 5) :
    (∑ j : Fin 4, signedD5 d t (star5 i j)) + 12*(d i:ℤ) = 20000*M := by
  fin_cases i <;> simp [star5,signedD5,Fin.sum_univ_succ] <;> ring

theorem recoverD5 {M : ℕ} (d : Fin 5 → ℕ) (t : Fin 5 → Fin 3 → Fin M) (i : Fin 5) :
    Function.Injective (fun y : Fin 3 → Fin M => fun j : Fin 4 =>
      signedD5 d (Function.update t i y) (star5 i j)) := by
  intro x y h
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h 2
  clear h
  funext j
  apply Fin.ext
  fin_cases i <;> simp [star5,signedD5,Function.update] at a b c <;> fin_cases j <;> simp <;> omega

theorem perturb5 {M : ℕ} (hM : 1 ≤ M) (d : Fin 5 → ℕ) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ 10*M) :
    ∃ m : (Fin 5 → Fin 3 → Fin M) → Fin 10 → ℕ,
      (∀ t e, band5 e*M ≤ m t e ∧ m t e < (band5 e+200)*M) ∧
      (∀ t i, (∑ j : Fin 4, m t (star5 i j)) + 12*d i = 20000*M) ∧
      ∀ (t : Fin 5 → Fin 3 → Fin M) (i : Fin 5),
        Function.Injective (fun y : Fin 3 → Fin M => fun j : Fin 4 =>
          m (Function.update t i y) (star5 i j)) := by
  let m := fun (t : Fin 5 → Fin 3 → Fin M) e => (signedD5 d t e).toNat
  have key (t : Fin 5 → Fin 3 → Fin M) (e : Fin 10) : (m t e : ℤ) = signedD5 d t e :=
    Int.toNat_of_nonneg (le_trans (by positivity) (bandD5 hM d hd t e).1)
  refine ⟨m,?_,?_,?_⟩
  · intro t e
    have b := bandD5 hM d hd t e
    rw [← key] at b
    exact_mod_cast b
  · intro t i
    have s := sumD5 d t i
    simp_rw [← key] at s
    exact_mod_cast s
  · intro t i x y h
    apply recoverD5 d t i
    funext j
    have f := congrArg (fun a : ℕ => (a:ℤ)) (congrFun h j)
    simpa only [key] using f

open Finset

noncomputable def badE5 (B : Finset ℕ) (w x : ℕ) (a : Fin 4 → ℕ) :=
  ((Fintype.piFinset fun j => primesD5 (a j)).filter
    (fun p => w*(x*∏ j, p j) ∈ B)).card

-- Each prime identifies its interval, and intervals in distinct bands do not overlap.
noncomputable def bandE5 (M b : ℕ) :=
  (Ico (b*M) ((b+200)*M)).biUnion primesD5

theorem uniqueE5 {p a b : ℕ} (ha : p ∈ primesD5 a) (hb : p ∈ primesD5 b) : a = b := by
  obtain ⟨l,h⟩ := mem_Ioc.mp (mem_filter.mp ha).1
  obtain ⟨l',h'⟩ := mem_Ioc.mp (mem_filter.mp hb).1
  rcases lt_trichotomy a b with u | e | u
  · exact False.elim (l'.not_ge (h.trans (Nat.pow_le_pow_right (by decide) (by omega))))
  · exact e
  · exact False.elim (l.not_ge (h'.trans (Nat.pow_le_pow_right (by decide) (by omega))))

theorem bandPrimeE5 {M b p : ℕ} (hM : 1 ≤ M) (lo : 3000 ≤ b)
    (h : p ∈ bandE5 M b) : p.Prime ∧ 16^(100*M) < p := by
  obtain ⟨a,z,m⟩ := mem_biUnion.mp h
  have low := (mem_Ico.mp z).1
  obtain ⟨e,t⟩ := mem_filter.mp m
  have bound : 100*M ≤ a-1 := by
    have := (Nat.mul_le_mul_right M lo).trans low
    omega
  exact ⟨t, lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) bound) (mem_Ioc.mp e).1⟩

theorem distinctE5 {M p b c : ℕ} (u : p ∈ bandE5 M b) (v : p ∈ bandE5 M c)
    (h : b+200 ≤ c) : False := by
  obtain ⟨a,z,m⟩ := mem_biUnion.mp u
  obtain ⟨a',z',m'⟩ := mem_biUnion.mp v
  have eq := uniqueE5 m m'
  have w := ((mem_Ico.mp z).2.trans_le (Nat.mul_le_mul_right M h)).trans_le (mem_Ico.mp z').1
  exact w.ne eq

theorem multiplyE5 {M : ℕ} (hM : 1 ≤ M) (b : Fin 4 → ℕ)
    (hb : ∀ j, 3000 ≤ b j ∧ b j+200 ≤ 8000)
    (sep : ∀ j k, j ≠ k → b j+200 ≤ b k ∨ b k+200 ≤ b j)
    {x y : ℕ} (hy : y ∈ Icc 1 (16^(100*M))) {p q : Fin 4 → ℕ}
    (hp : ∀ j, p j ∈ bandE5 M (b j)) (hq : ∀ j, q j ∈ bandE5 M (b j))
    (e : x*(∏ j, p j) = y*(∏ j, q j)) : p = q ∧ x = y := by
  have h (j) := bandPrimeE5 hM (hb j).1 (hp j)
  have e' : p = q := by
    funext j
    have dvd : p j ∣ y*(∏ k, q k) := by
      rw [←e]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem p (mem_univ j)) _
    have no : ¬ p j ∣ y := by
      intro a
      exact (h j).2.not_ge ((Nat.le_of_dvd (mem_Icc.mp hy).1 a).trans (mem_Icc.mp hy).2)
    obtain ⟨k,_,dk⟩ := ((h j).1.prime.dvd_finsetProd_iff q).mp
      (((h j).1.dvd_mul.mp dvd).resolve_left no)
    have pj := (Nat.prime_dvd_prime_iff_eq (h j).1 (bandPrimeE5 hM (hb k).1 (hq k)).1).mp dk
    have same : p j ∈ bandE5 M (b k) := pj.symm ▸ hq k
    by_cases jk : j = k
    · subst k
      exact pj
    rcases sep j k jk with l|l
    · exact (distinctE5 (hp j) same l).elim
    · exact (distinctE5 same (hp j) l).elim
  subst q
  exact ⟨rfl,Nat.mul_right_cancel (prod_pos (fun j _ => (h j).1.pos)) e⟩

theorem countE5 {M : ℕ} (hM : 1 ≤ M) (b : Fin 4 → ℕ)
    (hb : ∀ j, 3000 ≤ b j ∧ b j+200 ≤ 8000)
    (sep : ∀ j k, j ≠ k → b j+200 ≤ b k ∨ b k+200 ≤ b j)
    (B : Finset ℕ) (w : ℕ) (hw : 0 < w) :
    ∃ H : ℕ → ℕ, (∑ x ∈ Finset.Icc 1 (16^(100*M)), H x) ≤ B.card ∧
    ∀ x ∈ Finset.Icc 1 (16^(100*M)), ∀ (a : (Fin 3 → Fin M) → Fin 4 → ℕ),
      Function.Injective a → (∀ y j, b j*M ≤ a y j ∧ a y j < (b j+200)*M) →
      (∑ y, badE5 B w x (a y)) ≤ H x := by
  let T (x : ℕ) := (Fintype.piFinset fun j => bandE5 M (b j)).filter
    (fun p => w*(x*∏ j, p j) ∈ B)
  refine ⟨fun x => (T x).card,?_,?_⟩
  · rw [← card_sigma (σ := fun _ => Fin 4 → ℕ) _ T]
    let f : (Σ _ : ℕ, Fin 4 → ℕ) → ℕ := fun z => w*(z.1*∏ j, z.2 j)
    apply card_le_card_of_injOn f
    · intro z hz
      exact (mem_filter.mp (mem_sigma.mp hz).2).2
    rintro ⟨x,p⟩ hx ⟨y,q⟩ hy e
    have eq : w*(x*∏ j, p j) = w*(y*∏ j, q j) := e
    have hp := Fintype.mem_piFinset.mp (mem_filter.mp (mem_sigma.mp hx).2).1
    have hq := Fintype.mem_piFinset.mp (mem_filter.mp (mem_sigma.mp hy).2).1
    obtain ⟨h₁,h₂⟩ := multiplyE5 hM b hb sep (mem_sigma.mp hy).1 hp hq
      (Nat.mul_left_cancel hw eq)
    change p = q at h₁
    change x = y at h₂
    subst x q
    rfl
  intro x _ a inj ha
  let U (y : Fin 3 → Fin M) := (Fintype.piFinset fun j => primesD5 (a y j)).filter
    (fun p => w*(x*∏ j, p j) ∈ B)
  change (∑ y, (U y).card) ≤ (T x).card
  rw [← card_sigma (σ := fun _ => Fin 4 → ℕ) _ U]
  apply card_le_card_of_injOn (fun z => z.2)
  · rintro ⟨y,p⟩ hp
    obtain ⟨h,k⟩ := mem_filter.mp (mem_sigma.mp hp).2
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j => ?_),k⟩
    exact mem_biUnion.mpr ⟨a y j,mem_Ico.mpr (ha y j),Fintype.mem_piFinset.mp h j⟩
  rintro ⟨y,p⟩ hp ⟨z,q⟩ hq eq
  change p = q at eq
  subst q
  have py := Fintype.mem_piFinset.mp (mem_filter.mp (mem_sigma.mp hp).2).1
  have pz := Fintype.mem_piFinset.mp (mem_filter.mp (mem_sigma.mp hq).2).1
  have yz : y = z := inj (funext fun j => uniqueE5 (py j) (pz j))
  subst z
  rfl

open Finset

theorem logsE5 {M : ℕ} (hm : 1 ≤ M) (X : Fin 5 → ℕ)
    (hx : ∀ i, X i ∈ Finset.Icc 1 (16^(100*M))) :
    ∃ d : Fin 5 → ℕ, (∀ i, 1 ≤ d i ∧ d i ≤ 10*M) ∧
      (∀ i, X i < 16^(12*d i) ∧ 16^(12*d i) ≤ 16^12 * X i) := by
  let b : ℕ := 16^12
  have hb : 1 < b := by unfold b; decide
  have h (i) := mem_Icc.mp (hx i)
  refine ⟨fun i => Nat.log b (X i) + 1, ?_, ?_⟩
  · intro i
    have cmp : 100*M < 12*(10*M) := by omega
    have ub : X i < b^(10*M) := by
      unfold b
      rw [←pow_mul]
      exact (h i).2.trans_lt (pow_lt_pow_right₀ (by decide) cmp)
    exact ⟨Nat.le_add_left _ _,Nat.log_lt_of_lt_pow (Nat.ne_of_gt (h i).1) ub⟩
  intro i
  rw [pow_mul]
  refine ⟨Nat.lt_pow_succ_log_self hb (X i),?_⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self b (Nat.ne_of_gt (h i).1))

theorem sizeE5 {L x d : ℕ} (a p : Fin 4 → ℕ) (lo : ∀ j, 1 ≤ a j)
    (eq : (∑ j, a j) + 12*d = L)
    (hx : x < 16^(12*d) ∧ 16^(12*d) ≤ 16^12 * x)
    (hp : ∀ j, p j ∈ primesD5 (a j)) :
    x*(∏ j, p j) < 16^L ∧ 16^L ≤ 16^16 * (x*∏ j, p j) := by
  have h (j) := mem_Ioc.mp (mem_filter.mp (hp j)).1
  have l (j) : 16^a j ≤ 16 * p j := by
    have e : 16 * 16^(a j-1) = 16^a j := by
      rw [←pow_succ',Nat.sub_add_cancel (lo j)]
    exact e.ge.trans (Nat.mul_le_mul_left _ (h j).1.le)
  have pos : 0 < ∏ j, p j := prod_pos fun j _ => (mem_filter.mp (hp j)).2.pos
  have small : ∏ j, p j ≤ 16^(∑ j, a j) := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod fun j _ => (h j).2
  have big : 16^(∑ j, a j) ≤ 16^4 * ∏ j, p j := by
    have u := prod_le_prod (s := univ) (fun j _ => l j)
    rw [prod_pow_eq_pow_sum,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at u
    exact u
  rw [←eq,add_comm,pow_add]
  refine ⟨(Nat.mul_lt_mul_of_pos_right hx.1 pos).trans_le (Nat.mul_le_mul_left _ small),?_⟩
  refine (Nat.mul_le_mul hx.2 big).trans_eq ?_
  rw [show 16^16 = (16:ℕ)^12 * 16^4 from (pow_add (16:ℕ) 12 4)]
  exact mul_mul_mul_comm _ _ _ _

-- The five half-open size intervals are consecutive and disjoint.
theorem tagsE5 {L : ℕ} (hL : 1 ≤ L) (Y : Fin 5 → ℕ)
    (h : ∀ i, Y i < 16^L ∧ 16^L ≤ 16^16 * Y i) :
    let v := fun i : Fin 5 => 16^(16*i.val)*Y i
    Function.Injective v ∧ (∀ i, v i ∈ Finset.Icc 1 (16^(L+64))) := by
  let v := fun i : Fin 5 => 16^(16*i.val)*Y i
  have pos : 0 < 16^L := lt_of_lt_of_le (show 0 < (16:ℕ)^1 by decide)
    (Nat.pow_le_pow_right (by decide) hL)
  have up (i) : v i < 16^(16*i.val + L) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (h i).1 (by positivity)
  have y (i) : 0 < Y i := pos_of_mul_pos_right (pos.trans_le (h i).2) (Nat.zero_le _)
  have mono : StrictMono v := by
    intro i k hl
    have lt : i.val < k.val := hl
    calc
      v i < 16^(16*i.val+L) := up i
      _ = 16^(16*i.val)*16^L := pow_add _ _ _
      _ ≤ 16^(16*i.val)*(16^16*Y k) := Nat.mul_le_mul_left _ (h k).2
      _ = 16^(16*i.val+16)*Y k := by rw [pow_add,mul_assoc]
      _ ≤ v k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨mono.injective,fun i => mem_Icc.mpr ⟨Nat.mul_pos (by positivity) (y i),?_⟩⟩
  exact (up i).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem decodeE5 {M : ℕ} (hm : 1 ≤ M) (X d : Fin 5 → ℕ)
    (sq : IsSquare (∏ i, X i))
    (bounds : ∀ i, X i < 16^(12*d i) ∧ 16^(12*d i) ≤ 16^12 * X i)
    (m p : Fin 10 → ℕ) (lo : ∀ e, 1 ≤ m e)
    (eq : ∀ i, (∑ j : Fin 4, m (star5 i j)) + 12*d i = 20000*M)
    (inP : ∀ e, p e ∈ primesD5 (m e)) :
    let v := fun i : Fin 5 => 16^(16*i.val)*(X i*∏ j, p (star5 i j))
    Function.Injective v ∧ (∀ i, v i ∈ Finset.Icc 1 (16^(20000*M+64))) ∧
      IsSquare (∏ i, v i) := by
  let Y := fun i : Fin 5 => X i*∏ j, p (star5 i j)
  have h (i) : Y i < 16^(20000*M) ∧ 16^(20000*M) ≤ 16^16 * Y i :=
    sizeE5 (fun j => m (star5 i j)) (fun j => p (star5 i j))
      (fun j => lo _) (eq i) (bounds i) (fun j => inP _)
  obtain ⟨inj,range⟩ := tagsE5 (L:=20000*M) (by omega) Y h
  refine ⟨inj,range,?_⟩
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum]
  exact IsSquare.mul (IsSquare.pow _ (show IsSquare (16:ℕ) from ⟨4,rfl⟩))
    (sq.mul (starProd5 p))

open Finset

-- The unnormalised marginal cost of a single vertex.
noncomputable def sumX5 (P : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ S ∈ P.powerset, f (∏ p ∈ S, p) / ((∏ p ∈ S, p : ℕ) : ℝ)

noncomputable def normX5 (P : Finset ℕ) := sumX5 P (fun _ => 1)

theorem normPosX5 (P : Finset ℕ) : 0 < normX5 P := by
  apply sum_pos' (fun i _ => by positivity)
  exact ⟨∅, by simp, by simp⟩

theorem insertX5 {p : ℕ} {P : Finset ℕ} (hp : p ∉ P) (f : ℕ → ℝ) :
    sumX5 (insert p P) f = sumX5 P f + sumX5 P (fun x => f (p*x)) / p := by
  unfold sumX5
  rw [sum_powerset_insert hp,sum_div]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  rw [prod_insert (notMem_mono (mem_powerset.mp hS) hp),Nat.cast_mul,div_div,mul_comm (p:ℝ)]

theorem insertNormX5 {p : ℕ} {P : Finset ℕ} (hp : p ∉ P) :
    normX5 (insert p P) = normX5 P + normX5 P / p :=
  insertX5 hp _

noncomputable def stepX5 (p : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  ((p:ℝ)*f x + f (p*x))/(p+1)

theorem avgX5 {p : ℕ} {P : Finset ℕ} (hp : p ∉ P) (pp : p.Prime) (f : ℕ → ℝ) :
    sumX5 P (stepX5 p f) / normX5 P = sumX5 (insert p P) f / normX5 (insert p P) := by
  have q : 0 < (p:ℝ) := by exact_mod_cast pp.pos
  have n := normPosX5 P
  have e : sumX5 P (stepX5 p f) =
      ((p:ℝ)*sumX5 P f + sumX5 P (fun x => f (p*x))) / (p+1) := by
    unfold sumX5 stepX5
    rw [mul_sum,←sum_add_distrib,sum_div]
    exact sum_congr rfl fun _ _ => by ring
  rw [e,insertX5 hp,insertNormX5 hp]
  field_simp

-- For each prime, either omit every vertex or omit exactly one.
theorem selectX5 {p : ℕ} (pp : p.Prime) (f : Fin 5 → ℕ → ℝ) (X : Fin 5 → ℕ)
    (pos : ∀ i, 0 < X i) (sqx : IsSquare (∏ i, X i)) :
    ∃ Y : Fin 5 → ℕ, (∀ i, 0 < Y i) ∧ IsSquare (∏ i, Y i) ∧
      ∑ i, f i (Y i) ≤ ∑ i, stepX5 p (f i) (X i) := by
  let H := ∑ i, f i (X i)
  let K := ∑ i, f i (p * X i)
  let T := ∑ i, stepX5 p (f i) (X i)
  by_cases ok : H ≤ T
  · exact ⟨X,pos,sqx,ok⟩
  let Y (j i : Fin 5) := (if j=i then 1 else p)*X i
  have total : (∑ j, ∑ i, f i (Y j i)) = H + 4*K := by
    rw [sum_comm]
    unfold H K
    rw [mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have e (j) : f i (Y j i) =
        f i (p*X i) + if j=i then f i (X i) - f i (p*X i) else 0 := by
      by_cases h : j=i <;> simp [Y,h]
    simp_rw [e]
    rw [sum_add_distrib]
    simp
    ring
  have eq : T*((p:ℝ)+1) = (p:ℝ)*H + K := by
    unfold T H K stepX5
    rw [←sum_div,sum_add_distrib,←mul_sum,div_mul_cancel₀ _ (by positivity)]
  obtain ⟨j,good⟩ : ∃ j, ∑ i, f i (Y j i) ≤ T := by
    by_contra! bad
    have k := sum_lt_sum_of_nonempty univ_nonempty (fun j _ => bad j)
    rw [total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at k
    norm_num at k
    have b : (1:ℝ) ≤ p := by exact_mod_cast pp.pos
    linarith only [k,eq,mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr (le_of_not_ge ok)),ok]
  refine ⟨Y j,?_,?_,good⟩
  · intro i
    have := pp.pos
    unfold Y
    split <;> exact Nat.mul_pos (by omega) (pos i)
  unfold Y
  rw [prod_mul_distrib]
  refine IsSquare.mul ?_ sqx
  refine ⟨p^2,?_⟩
  fin_cases j <;> norm_num [Fin.prod_univ_succ] <;> ring

theorem chooseX5 (P : Finset ℕ) (pr : ∀ p ∈ P, Nat.Prime p) (f : Fin 5 → ℕ → ℝ) :
    ∃ X : Fin 5 → ℕ, (∀ i, 0 < X i) ∧ IsSquare (∏ i, X i) ∧
      ∑ i, f i (X i) ≤ ∑ i, sumX5 P (f i) / normX5 P := by
  induction P using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨fun _ => 1, fun _ => one_pos, by simp,by simp [sumX5,normX5]⟩
  | @insert p P hp ih =>
    have pp := pr p (mem_insert_self _ _)
    obtain ⟨X,pos,sqx,b⟩ := ih (fun x h => pr x (mem_insert_of_mem h))
      (fun i => stepX5 p (f i))
    obtain ⟨Y,pos',sqy,le⟩ := selectX5 pp f X pos sqx
    exact ⟨Y,pos',sqy,le.trans (b.trans_eq (sum_congr rfl fun _ _ => avgX5 hp pp _))⟩

theorem recipSqX5 (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ Icc 1 n, 1/(i:ℝ)^2 ≤ 2-1/(n:ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n=0
    · subst n
      norm_num
    have np : 0 < n := by omega
    have p : 0 < (n:ℝ) := by positivity
    rw [sum_Icc_succ_top (by omega)]
    refine (add_le_add_left (ih np) _).trans ?_
    push_cast
    field_simp
    nlinarith

-- Expand the harmonic sum according to the square part of each integer.
theorem normLowerX5 (Y : ℕ) (hY : 0 < Y) :
    Real.log (Y:ℝ) ≤ 2*normX5 Y.primesLE := by
  let I := Icc 1 Y
  let P := Y.primesLE
  let r (x : ℕ × Finset ℕ) := x.1^2 * ∏ p ∈ x.2, p
  have sub : I ⊆ (I ×ˢ P.powerset).image r := by
    intro n hn
    obtain ⟨a,d,e,sq⟩ := exists_sq_mul_squarefree n
    obtain ⟨npos,yn⟩ := mem_Icc.mp hn
    have ad : a ∣ n := by rw [←e,pow_two,mul_assoc];exact dvd_mul_right _ _
    have dd : d ∣ n := by rw [←e];exact dvd_mul_left _ _
    have an := Nat.le_of_dvd npos ad
    have dn := Nat.le_of_dvd npos dd
    have az : a ≠ 0 := by rintro rfl; simp at e; omega
    refine mem_image.mpr ⟨(a,d.primeFactors),mem_product.mpr
      ⟨mem_Icc.mpr ⟨by omega,an.trans yn⟩,mem_powerset.mpr ?_⟩,?_⟩
    · intro p hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans (dn.trans yn),
        Nat.prime_of_mem_primeFactors hp⟩
    · simpa [r,Nat.prod_primeFactors_of_squarefree sq] using e
  have l : Real.log Y ≤ ∑ n ∈ I, 1/(n:ℝ) := by
    have h := log_le_harmonic_floor (Y:ℝ) (by positivity)
    simpa [I,one_div,harmonic_eq_sum_Icc] using h
  have u : ∑ n ∈ I, 1/(n:ℝ) ≤ ∑ x ∈ I ×ˢ P.powerset, 1/(r x:ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
    exact sum_image_le_of_nonneg (f:=fun n : ℕ => 1/(n:ℝ)) (fun _ _ => by positivity)
  apply (l.trans u).trans
  have hsq := (recipSqX5 Y hY).trans (sub_le_self _ (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right hsq (normPosX5 P).le)
  rw [sum_product,sum_mul]
  refine sum_le_sum fun n _ => ?_
  unfold normX5 sumX5
  rw [mul_sum]
  exact sum_le_sum fun S _ => by simp [r,mul_comm]

theorem bigNormX5 (M : ℕ) : (M:ℝ) ≤ normX5 (16^M).primesLE := by
  have q : (2:ℝ) ≤ Real.log 16 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
    norm_num
    linarith only [Real.log_two_gt_d9]
  have u := normLowerX5 (16^M) (by positivity)
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at u
  linarith only [u,mul_le_mul_of_nonneg_left q (Nat.cast_nonneg M)]

theorem avgLogX5 (P : Finset ℕ) (pr : ∀ p ∈ P, Nat.Prime p) :
    sumX5 P (fun n => Real.log n) ≤ (∑ p ∈ P, Real.log p / (p:ℝ)) * normX5 P := by
  induction P using Finset.induction_on with
  | empty => simp [sumX5]
  | @insert p P hp ih =>
    have pp := pr p (mem_insert_self _ _)
    have sub : ∀ q ∈ P, Nat.Prime q := fun q h => pr q (mem_insert_of_mem h)
    have pb : 0 < (p:ℝ) := by exact_mod_cast pp.pos
    have h : sumX5 P (fun n => Real.log ↑(p*n)) =
        Real.log p * normX5 P + sumX5 P (fun n => Real.log n) := by
      unfold normX5 sumX5
      rw [mul_sum,←sum_add_distrib]
      refine sum_congr rfl fun S hs => ?_
      have dn : 0 < ∏ q ∈ S, q := prod_pos fun q hq => (sub q (mem_powerset.mp hs hq)).pos
      simp only [Nat.cast_mul,Real.log_mul pb.ne' (show ((∏ q ∈ S, q : ℕ):ℝ) ≠ 0 by positivity)]
      ring
    rw [insertX5 hp,h,sum_insert hp,insertNormX5 hp]
    have w := normPosX5 P
    have b := ih sub
    have e := div_le_div_of_nonneg_right b pb.le
    have v : 0 ≤ Real.log p / p * (normX5 P / p) :=
      mul_nonneg (div_nonneg (Real.log_natCast_nonneg p) pb.le) (by positivity)
    rw [add_div]
    simp only [div_eq_mul_inv] at b e v ⊢
    linarith only [b,e,v]

theorem totalLogX5 (Y : ℕ) (hY : 0 < Y) :
    ∑ p ∈ Y.primesLE, Real.log p / (p:ℝ) ≤ 2*Real.log Y := by
  have pY : 0 < (Y:ℝ) := by positivity
  have row (n : ℕ) (hn : n ∈ range Y) :
      (∑ p ∈ Y.primesLE, if p ∣ n+1 then Real.log p else 0) ≤ Real.log Y := by
    have same : Y.primesLE.filter (fun p => p ∣ n+1) = (n+1).primeFactors := by
      ext p
      rw [mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors_of_ne_zero (by omega)]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,
        fun h => ⟨⟨(Nat.le_of_dvd (Nat.succ_pos n) h.2).trans (mem_range.mp hn),h.1⟩,h.2⟩⟩
    rw [←sum_filter,same,←Real.log_prod (f:=fun p : ℕ => (p:ℝ)) (s:=(n+1).primeFactors) (fun p hp =>
      (show (p:ℝ) ≠ 0 by have := Nat.pos_of_mem_primeFactors hp; positivity)),← Nat.cast_prod]
    have dn : 0 < ∏ p ∈ (n+1).primeFactors, p :=
      prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp
    apply Real.log_le_log (by positivity)
    exact_mod_cast (Nat.le_of_dvd (Nat.succ_pos n) (Nat.prod_primeFactors_dvd _)).trans (mem_range.mp hn)
  have all := sum_le_sum row
  rw [sum_comm,sum_const,card_range,nsmul_eq_mul] at all
  apply le_of_mul_le_mul_left _ pY
  rw [mul_sum,mul_left_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left all (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [←sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]
  obtain ⟨py,pp⟩ := Nat.mem_primesLE.mp hp
  have lo : p ≤ Y/p*p := le_mul_of_one_le_left (Nat.zero_le p) (Nat.div_pos py pp.pos)
  have z : (Y:ℝ) ≤ 2*↑(Y/p : ℕ)*p := by
    exact_mod_cast (show Y ≤ 2*(Y/p)*p by rw [mul_assoc]; have := Nat.lt_div_mul_add (a:=Y) pp.pos;omega)
  have b := mul_le_mul_of_nonneg_right z (Real.log_natCast_nonneg p)
  have pos : 0 < (p:ℝ) := by exact_mod_cast pp.pos
  field_simp
  linarith only [b]

theorem logBoundX5 (Y : ℕ) (hY : 0 < Y) :
    sumX5 Y.primesLE (fun n => Real.log n) / normX5 Y.primesLE ≤ 2*Real.log Y := by
  rw [div_le_iff₀ (normPosX5 _)]
  exact (avgLogX5 _ (fun _ hp => Nat.prime_of_mem_primesLE hp)).trans
    (mul_le_mul_of_nonneg_right (totalLogX5 Y hY) (normPosX5 _).le)

theorem costX5 (Y B : ℕ) (f : ℕ → ℝ) (nn : ∀ x, 0 ≤ f x) :
    sumX5 Y.primesLE (fun x => if x ∈ Icc 1 B then f x else 0) ≤
    ∑ x ∈ Icc 1 B, f x / x := by
  let a (S : Finset ℕ) := ∏ p ∈ S, p
  let R := Y.primesLE.powerset.filter fun S => a S ∈ Icc 1 B
  have inv (S) (h : S ∈ R) : (a S).primeFactors = S :=
    Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primesLE
      (mem_powerset.mp (mem_filter.mp h).1 hp))
  have inj : Set.InjOn a ↑R := by
    intro S hs T ht eq
    exact (inv S hs).symm.trans ((congrArg Nat.primeFactors eq).trans (inv T ht))
  have sub : R.image a ⊆ Icc 1 B := by
    intro x hx
    obtain ⟨S,h,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp h).2
  unfold sumX5
  simp only [ite_div,zero_div]
  rw [← sum_filter]
  exact sum_le_sum_of_injOn a inj sub (fun _ _ => le_rfl)
    (fun x _ _ => div_nonneg (nn x) (by positivity))

theorem penaltyX5 {M : ℕ} (hm : 0 < M) (B : ℕ) (f : ℕ → ℝ) (nn : ∀ x, 0 ≤ f x)
    {v : ℝ} (hv : 0 ≤ v) :
    let Y := 16^M
    let P := Nat.primesLE Y
    sumX5 P (fun x => (if x ∈ Icc 1 B then f x else 0) + v * Real.log x) / normX5 P ≤
      (∑ x ∈ Icc 1 B, f x / (x:ℝ)) / M + v * (2*Real.log Y) := by
  intro Y P
  have cost := costX5 Y B f nn
  have log := logBoundX5 Y (by unfold Y; positivity)
  have L : 0 ≤ ∑ x ∈ Icc 1 B, f x / (x:ℝ) :=
    sum_nonneg fun x _ => div_nonneg (nn x) (by positivity)
  refine le_trans ?_ (add_le_add (div_le_div₀ L cost (by positivity) (bigNormX5 M))
    (mul_le_mul_of_nonneg_left log hv))
  apply le_of_eq
  rw [←mul_div_assoc,←add_div]
  congr 1
  unfold P sumX5
  rw [mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem smallX5 {M : ℕ} (hm : 0 < M) (F : Fin 5 → ℕ → ℝ)
    (nn : ∀ i x, 0 ≤ F i x) :
    ∃ X : Fin 5 → ℕ, (∀ i, 1 ≤ X i ∧ X i ≤ 16^(100*M)) ∧
      IsSquare (∏ i, X i) ∧
      ∑ i, F i (X i) ≤ 2/(M:ℝ) *
        ∑ i, ∑ x ∈ Icc 1 (16^(100*M)), F i x / (x:ℝ) := by
  let B := 16^(100*M)
  let Y := 16^M
  let P := Nat.primesLE Y
  let A := ∑ i, ∑ x ∈ Icc 1 B, F i x / (x:ℝ)
  let q := 2/(M:ℝ) * A
  have mp : 0 < (M:ℝ) := by positivity
  have bp : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by unfold B; positivity)
  by_cases pos : 0 < A
  · have qp : 0 < q := by unfold q; positivity
    have yl : 0 < Real.log Y := by
      apply Real.log_pos
      exact_mod_cast (show 1 < Y from one_lt_pow₀ (by norm_num) hm.ne')
    let v := q / (100*Real.log Y)
    have vp : 0 < v := by unfold v; positivity
    have eq : v * (100*Real.log Y) = q := div_mul_cancel₀ _ (by positivity)
    let g (i : Fin 5) (x : ℕ) :=
      (if x ∈ Icc 1 B then F i x else 0) + v*Real.log x
    have gn (i : Fin 5) (x : ℕ) : 0 ≤ g i x := by
      unfold g
      exact add_nonneg (by split;exact nn i x;exact le_rfl)
        (mul_nonneg vp.le (Real.log_natCast_nonneg x))
    obtain ⟨X,xp,sqx,b⟩ := chooseX5 P (fun _ hp => Nat.prime_of_mem_primesLE hp) g
    have up : ∑ i, g i (X i) ≤ A/M + 5 * (v*(2*Real.log Y)) := by
      apply b.trans
      have s := sum_le_sum (s:=univ) (fun i _ => penaltyX5 hm B (F i) (nn i) vp.le)
      simpa only [sum_add_distrib, ← sum_div, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using s
    have good : ∑ i, g i (X i) < q := by
      have z : 2*(A/M) = q := by unfold q; ring
      linarith only [eq,z,qp,up]
    have bnd (i) : 1 ≤ X i ∧ X i ≤ B := by
      refine ⟨xp i,?_⟩
      by_contra! h
      have u : Real.log B ≤ Real.log (X i) :=
        Real.log_le_log (by positivity) (by exact_mod_cast h.le)
      have k : Real.log B = 100*Real.log Y := by
        unfold B Y
        rw [Nat.mul_comm,pow_mul,Nat.cast_pow,Real.log_pow]
        norm_num
      rw [k] at u
      have d : v*Real.log (X i) ≤ g i (X i) :=
        le_add_of_nonneg_left (by split;exact nn i _;exact le_rfl)
      have t := (single_le_sum (f:=fun j => g j (X j)) (fun j _ => gn j _) (mem_univ i)).trans_lt good
      exact t.not_ge (eq ▸ ((mul_le_mul_of_nonneg_left u vp.le).trans d))
    refine ⟨X,bnd,sqx,le_trans ?_ good.le⟩
    refine sum_le_sum fun i _ => ?_
    unfold g
    rw [ite_eq_left (mem_Icc.mpr (bnd i))]
    exact le_add_of_nonneg_right (mul_nonneg vp.le (Real.log_natCast_nonneg _))
  have lower : ∑ i, F i 1 ≤ A := by
    refine sum_le_sum fun i _ => ?_
    have u := single_le_sum (s:=Icc 1 B) (f:=fun x : ℕ => F i x / (x:ℝ))
      (fun x _ => div_nonneg (nn i x) (by positivity)) (mem_Icc.mpr ⟨le_rfl,bp⟩)
    simpa using u
  have an : 0 ≤ A := (sum_nonneg (s:=univ) (fun i _ => nn i 1)).trans lower
  have zero := le_antisymm (le_of_not_gt pos) an
  refine ⟨fun _ => 1, fun _ => ⟨le_rfl,bp⟩, by simp, ?_⟩
  change ∑ i, F i 1 ≤ 2/(M:ℝ)*A
  simpa only [zero,mul_zero] using lower

open Audit.A7951 Finset Filter

def denseD5 (k : ℕ) := ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ B : Finset ℕ,
    C*B.card < (N:ℝ) → ∃ v : Fin k → ℕ, Function.Injective v ∧
      (∀ i, v i ∈ Finset.Icc 1 N ∧ v i ∉ B) ∧ IsSquare (∏ i, v i)

theorem pairD5 {N : ℕ} (B : Finset ℕ) (hn : 8 ≤ N) (sm : 16*(B.card:ℝ) < N) :
    ∃ t : ℕ, (t ∈ Icc 1 N ∧ t ∉ B) ∧ (4*t ∈ Icc 1 N ∧ 4*t ∉ B) := by
  let D := B ∪ B.image (fun x => x / 4)
  have ub : D.card ≤ B.card + B.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have cnt : 16*B.card < N := by exact_mod_cast sm
  have h : ¬Icc 1 (N / 4) ⊆ D := by
    intro incl
    have a := (card_le_card incl).trans ub
    rw [Nat.card_Icc] at a
    omega
  obtain ⟨t,mem,out⟩ := not_subset.mp h
  have x := mem_Icc.mp mem
  refine ⟨t,⟨mem_Icc.mpr (by omega), fun z => out (mem_union_left _ z)⟩,
    mem_Icc.mpr (by omega),?_⟩
  intro b
  exact out (mem_union_right _ (mem_image.mpr ⟨4*t,b,by omega⟩))

theorem stepD5 {k : ℕ} (base : denseD5 k) : denseD5 (k+2) := by
  obtain ⟨C,p,left⟩ := base
  obtain ⟨L,hL⟩ := exists_nat_gt (4*C)
  refine ⟨16+2*C,by positivity,?_⟩
  filter_upwards [left,eventually_ge_atTop 8,eventually_ge_atTop L] with N h hn hN
  intro B small
  have pos : 0 ≤ C * B.card := by positivity
  obtain ⟨t,ht,hu⟩ := pairD5 B hn (by linarith)
  let D := insert t (insert (4*t) B)
  have card : D.card ≤ B.card+1+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) _)
  have size : C*D.card < (N:ℝ) := by
    have lb : 4*C < N := hL.trans_le (by exact_mod_cast hN)
    have ub : (D.card:ℝ) ≤ B.card+1+1 := by exact_mod_cast card
    linarith only [small,lb,mul_le_mul_of_nonneg_left ub p.le,Nat.cast_nonneg (α:=ℝ) B.card]
  obtain ⟨v,inj,good,sq⟩ := h D size
  have tu : 4*t ≠ t := by have := (mem_Icc.mp ht.1).1; omega
  let w : Fin (k+1) → ℕ := Fin.cons (4*t) v
  have iw : Function.Injective w := by
    refine Fin.cons_injective_of_injective ?_ inj
    rintro ⟨i,eq⟩
    exact (good i).2 (by simp [eq,D])
  refine ⟨Fin.cons t w,Fin.cons_injective_of_injective ?_ iw,?_,?_⟩
  · rintro ⟨i,eq⟩
    cases i using Fin.cases with
    | zero => exact tu (by simpa [w] using eq)
    | succ j =>
      have e : v j = t := by simpa [w] using eq
      exact (good j).2 (by simp [D,e])
  · intro i
    cases i using Fin.cases with
    | zero => simpa using ht
    | succ j =>
      cases j using Fin.cases with
      | zero => simpa [w] using hu
      | succ j =>
        simpa only [w,Fin.cons_succ] using
          And.intro (good j).1 (show v j ∉ B from fun b => (good j).2 (by simp [D,b]))
  · obtain ⟨a,ha⟩ := sq
    refine ⟨2*t*a,?_⟩
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
    simp only [w,Fin.cons_zero,Fin.cons_succ,ha]
    ring

theorem allDenseD5 (five : denseD5 5) (k : ℕ) (hk : 4 ≤ k) : denseD5 k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases a : k=4
    · subst k
      have z : denseD5 0 := by
        refine ⟨1,one_pos,Eventually.of_forall fun N B _ => ?_⟩
        exact ⟨Fin.elim0,fun {i} => Fin.elim0 i,fun i => Fin.elim0 i,by simp⟩
      exact stepD5 (stepD5 z)
    by_cases b : k=5
    · exact b.symm ▸ five
    have h := stepD5 (ih (k-2) (by omega) (by omega))
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ k)] at h

theorem liftD5 (five : denseD5 5) : Audit.A7951.claim_1 := by
  intro k hk
  obtain ⟨C,cp,dense⟩ := allDenseD5 five k hk
  have lower : ∀ᶠ N : ℕ in atTop, 1/C ≤ loss k N := by
    filter_upwards [dense,eventually_ge_atTop 1] with N hit hn
    obtain ⟨A,sub,no,sz⟩ := maximalSet (by omega : 0 < k) N
    let B := Icc 1 N \ A
    have bound : (N:ℝ) ≤ C*B.card := by
      by_contra! small
      obtain ⟨v,inj,good,sq⟩ := hit B small
      refine no v inj (fun i => ?_) sq
      by_contra h
      exact (good i).2 (mem_sdiff.mpr ⟨(good i).1,h⟩)
    have num : (B.card:ℝ) = (N:ℝ) - maxFree k N := by
      have z := card_sdiff_add_card_eq_card sub
      rw [sz,Nat.card_Icc,Nat.add_sub_cancel] at z
      exact eq_sub_of_add_eq (by exact_mod_cast z)
    rw [num] at bound
    have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    unfold loss
    rw [show 1 - (maxFree k N:ℝ) / N = ((N:ℝ) - maxFree k N) / N by
      rw [sub_div,div_self np.ne'],div_le_div_iff₀ cp np]
    linarith
  have upper : ∀ᶠ N : ℕ in atTop, loss k N ≤ 1 :=
    Eventually.of_forall fun _ => sub_le_self _ (by positivity)
  have bound := isBoundedUnder_of_eventually_le upper
  exact ⟨lt_of_lt_of_le (by positivity) (le_liminf_of_le bound.isCoboundedUnder_ge lower),
    liminf_le_limsup bound (isBoundedUnder_of_eventually_ge lower)⟩

open Finset Filter

theorem enlargeD5 {a b : ℕ} (ha : 1 ≤ a) (c : ℝ) (cp : 0 < c)
    (step : ∀ M : ℕ, 1 ≤ M → ∀ B : Finset ℕ, c*B.card < (16:ℝ)^(a*M) →
      ∃ v : Fin 5 → ℕ, Function.Injective v ∧
        (∀ i, v i ∈ Finset.Icc 1 (16^(a*M+b)) ∧ v i ∉ B) ∧ IsSquare (∏ i, v i)) :
    denseD5 5 := by
  refine ⟨(16:ℝ)^(a+b)*c,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ((16:ℕ)^(a+b))] with N hn
  intro B small
  have np : 0 < N := lt_of_lt_of_le (by positivity) hn
  have h : a+b ≤ Nat.log 16 N := Nat.le_log_of_pow_le (by norm_num) hn
  let M := (Nat.log 16 N - b)/a
  have mpos : 1 ≤ M := Nat.div_pos (by omega) ha
  have dec : a*M + (Nat.log 16 N - b)%a = Nat.log 16 N - b :=
    Nat.div_add_mod (Nat.log 16 N - b) a
  have rem := Nat.mod_lt (Nat.log 16 N - b) ha
  have low : 16^(a*M+b) ≤ N :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) (Nat.pow_log_le_self 16 np.ne')
  have high : N < (16:ℕ)^(a+b+a*M) :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num : 1 < 16) N)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have ub : (N:ℝ) < 16^(a+b+a*M) := by exact_mod_cast high
  rw [pow_add] at ub
  rw [mul_assoc] at small
  obtain ⟨v,inj,good,sq⟩ :=
    step M mpos B (lt_of_mul_lt_mul_left (small.trans ub) (by positivity))
  refine ⟨v,inj,fun i => ⟨?_,(good i).2⟩,sq⟩
  have q := mem_Icc.mp (good i).1
  exact mem_Icc.mpr ⟨q.1,q.2.trans low⟩

theorem scaleD5 (c : ℝ) (cp : 0 < c)
    (step : ∀ M : ℕ, 1 ≤ M → ∀ B : Finset ℕ, c*B.card < (16:ℝ)^(20000*M) →
      ∃ v : Fin 5 → ℕ, Function.Injective v ∧
        (∀ i, v i ∈ Finset.Icc 1 (16^(20000*M+64)) ∧ v i ∉ B) ∧ IsSquare (∏ i, v i)) :
    denseD5 5 :=
  enlargeD5 (a:=20000) (b:=64) (by decide) c cp step

open Finset
open scoped Classical

theorem switchR5 (S : Fin 10 → Finset ℕ) (f : Fin 4 → Fin 10) (inj : Function.Injective f)
    (P : (Fin 4 → ℕ) → Prop) [DecidablePred P] :
    ((Fintype.piFinset S).filter fun p => P (p ∘ f)).card *
       (Fintype.piFinset (S ∘ f)).card ≤
    (Fintype.piFinset S).card * ((Fintype.piFinset (S ∘ f)).filter P).card := by
  let new := fun (p : Fin 10 → ℕ) (q : Fin 4 → ℕ) (e : Fin 10) =>
    if h : ∃ j, f j = e then q h.choose else p e
  have back (p q j) : new p q (f j) = q j := by
    have h : ∃ k, f k = f j := ⟨j,rfl⟩
    simp only [new,dite_eq_left h,inj h.choose_spec]
  rw [←card_product,←card_product]
  apply card_le_card_of_injOn (fun a => (new a.1 a.2,a.1 ∘ f))
  · rintro ⟨p,q⟩ h
    obtain ⟨u,v⟩ := mem_product.mp h
    obtain ⟨a,b⟩ := mem_filter.mp u
    have hp := Fintype.mem_piFinset.mp a
    have hq := Fintype.mem_piFinset.mp v
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_,
      mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j => hp (f j)),b⟩⟩
    intro e
    change new p q e ∈ S e
    by_cases w : ∃ j, f j=e
    · obtain ⟨j,rfl⟩ := w
      rw [back]
      exact hq j
    simpa only [new,dite_eq_right w] using hp e
  rintro ⟨p,q⟩ _ ⟨p',q'⟩ _ h
  obtain ⟨a,b⟩ := Prod.mk.inj h
  apply Prod.ext
  · funext e
    by_cases w : ∃ j, f j=e
    · obtain ⟨j,rfl⟩ := w
      exact congrFun b j
    simpa only [new,dite_eq_right w] using congrFun a e
  funext j
  simpa only [back] using congrFun a (f j)

theorem rowR5 {M : ℕ} (i : Fin 5)
    (A : (Fin 5 → Fin 3 → Fin M) → ℝ) (B : ℝ)
    (h : ∀ t, (∑ y, A (Function.update t i y)) ≤ B) :
    (∑ t, A t)*(M:ℝ)^3 ≤ (Fintype.card (Fin 5 → Fin 3 → Fin M):ℝ)*B := by
  let T := Fin 5 → Fin 3 → Fin M
  let Y := Fin 3 → Fin M
  let swap : T × Y → T × Y := fun a => (Function.update a.1 i a.2, a.1 i)
  have loop : Function.Involutive swap := by
    rintro ⟨x,y⟩
    simp [swap]
  have same : (∑ t, ∑ y, A (Function.update t i y)) = ∑ t, ∑ _ : Y, A t := by
    rw [←Fintype.sum_prod_type',←Fintype.sum_prod_type']
    exact Fintype.sum_bijective swap loop.bijective _ _ (fun _ => rfl)
  have u := sum_le_sum (s:=univ) (fun t _ => h t)
  rw [same] at u
  simp only [sum_const,card_univ,nsmul_eq_mul] at u
  rw [←mul_sum] at u
  rw [mul_comm]
  simpa only [Y,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using u

theorem poolSizeR5 {M d x : ℕ} (hm : 1 ≤ M)
    (a : Fin 4 → ℕ) (lo : ∀ j, 3000*M ≤ a j) (hi : ∀ j, a j ≤ 8000*M)
    (add : (∑ j, a j)+12*d=20000*M) (hx : 16^(12*d) ≤ 16^12*x) :
    (16:ℝ)^(20000*M) ≤
      ((Fintype.piFinset fun j => primesD5 (a j)).card:ℝ) *
       ((1000000*(M:ℝ))^4*16^12*x) := by
  have ub : (∏ j, (16:ℝ)^(a j)) ≤ ∏ j, ((1000000*(M:ℝ))*(primesD5 (a j)).card) :=
    prod_le_prod₀ (fun j _ => by positivity) (fun j _ => abundantD5 hm (lo j) (hi j))
  rw [Finset.prod_pow_eq_pow_sum,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at ub
  have x' : (16:ℝ)^(12*d) ≤ 16^12*x := by exact_mod_cast hx
  rw [←add,pow_add,Fintype.card_piFinset,Nat.cast_prod]
  exact (mul_le_mul ub x' (by positivity) (by positivity)).trans_eq (by ring)

theorem selectR5 {M : ℕ} (hm : 1 ≤ M) (a : Fin 10 → ℕ)
    (lo : ∀ j, 3000*M ≤ a j) (hi : ∀ j, a j ≤ 8000*M)
    (f : Fin 5 → Fin 4 → Fin 10) (inj : ∀ i, Function.Injective (f i))
    (w X d : Fin 5 → ℕ) (B : Finset ℕ)
    (add : ∀ i, (∑ j, a (f i j))+12*d i=20000*M)
    (hx : ∀ i, 16^(12*d i) ≤ 16^12*X i)
    (hit : ∀ p : Fin 10 → ℕ, (∀ e, p e ∈ primesD5 (a e)) →
      ∃ i, w i*(X i*∏ j, p (f i j)) ∈ B) :
    (16:ℝ)^(20000*M) ≤ (1000000*(M:ℝ))^4*16^12*
      ∑ i, ((X i:ℝ)*badE5 B (w i) (X i) (a ∘ f i)) := by
  let S := fun e => primesD5 (a e)
  let P := fun (i : Fin 5) (v : Fin 4 → ℕ) => w i*(X i*∏ j, v j) ∈ B
  let Ω := Fintype.piFinset S
  let bad := fun i => Ω.filter fun p => P i (p ∘ f i)
  have pos : (0:ℝ) < Ω.card := by
    rw [show Ω=Fintype.piFinset S from rfl,Fintype.card_piFinset,Nat.cast_prod]
    apply prod_pos
    intro e _
    have h := abundantD5 hm (lo e) (hi e)
    have b : (0:ℝ) < 1000000*M*(primesD5 (a e)).card := lt_of_lt_of_le (by positivity) h
    exact pos_of_mul_pos_right b (by positivity)
  have total : (Ω.card:ℝ) ≤ ∑ i, ((bad i).card:ℝ) := by
    have sub : Ω ⊆ univ.biUnion bad := by
      intro p hp
      obtain ⟨i,h⟩ := hit p (Fintype.mem_piFinset.mp hp)
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hp,h⟩⟩
    exact_mod_cast (card_le_card sub).trans card_biUnion_le
  apply le_of_mul_le_mul_left _ pos
  apply (mul_le_mul_of_nonneg_right total (by positivity : (0:ℝ) ≤ 16^(20000*M))).trans
  rw [sum_mul, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have sel : ((bad i).card:ℝ)*((Fintype.piFinset (S ∘ f i)).card:ℝ) ≤
      (Ω.card:ℝ)*(badE5 B (w i) (X i) (a ∘ f i):ℝ) := by
    exact_mod_cast switchR5 S (f i) (inj i) (P i)
  have bound := poolSizeR5 hm (a ∘ f i) (fun j => lo _) (fun j => hi _) (add i) (hx i)
  apply (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (bad i).card)).trans
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right sel (by positivity)).trans_eq (by ring)

-- An upper bound for each row average yields an upper bound for the full average.
theorem totalR5 {M : ℕ} (hm : 1 ≤ M)
    (A : Fin 5 → (Fin 5 → Fin 3 → Fin M) → ℝ) (b : Fin 5 → ℝ)
    (h : ∀ i t, (∑ y, A i (Function.update t i y)) ≤ b i)
    (low : ∀ t, (16:ℝ)^(20000*M) ≤ (1000000*(M:ℝ))^4*16^12*∑ i, A i t)
    (B : ℕ) (ub : (∑ i, b i) ≤ 2/(M:ℝ)*(5*B)) :
    (16:ℝ)^(20000*M) ≤ (1000000:ℝ)^4 * 16^12 * 10 * B := by
  let T := Fin 5 → Fin 3 → Fin M
  have mp : (0:ℝ) < M := by exact_mod_cast hm
  have cp : (0:ℝ) < Fintype.card T := by
    simp only [T,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    positivity
  let K := (1000000*(M:ℝ))^4*16^12
  have k : 0 ≤ K := by unfold K; positivity
  have l := sum_le_sum (s:=univ) (fun t _ => low t)
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_sum,sum_comm] at l
  have t := sum_le_sum (s:=univ) (fun i _ => rowR5 i (A i) (b i) (h i))
  rw [←sum_mul,←mul_sum] at t
  apply le_of_mul_le_mul_left _ cp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (M:ℝ)^3 by positivity)
  apply (mul_le_mul_of_nonneg_right l (by positivity : (0:ℝ) ≤ (M:ℝ)^3)).trans
  rw [mul_assoc K]
  apply (mul_le_mul_of_nonneg_left (t.trans (mul_le_mul_of_nonneg_left ub cp.le)) k).trans
  unfold K T
  field_simp
  <;> ring_nf <;> exact le_rfl

theorem pickXR5 {M : ℕ} (_hm : 1 ≤ M) (B : Finset ℕ)
    (H : Fin 5 → ℕ → ℕ) (count : ∀ i, (∑ x ∈ Icc (1:ℕ) (16^(100*M)), H i x) ≤ B.card)
    (selectX : ∀ (F : Fin 5 → ℕ → ℝ), (∀ i x, 0 ≤ F i x) →
      ∃ X : Fin 5 → ℕ, (∀ i, 1 ≤ X i ∧ X i ≤ 16^(100*M)) ∧ IsSquare (∏ i, X i) ∧
        ∑ i, F i (X i) ≤ 2/(M:ℝ) * ∑ i, ∑ x ∈ Icc (1:ℕ) (16^(100*M)), F i x / (x:ℝ)) :
    ∃ X : Fin 5 → ℕ, (∀ i, X i ∈ Icc 1 (16^(100*M))) ∧ IsSquare (∏ i, X i) ∧
      (∑ i, ((X i:ℝ)*H i (X i))) ≤ 2/(M:ℝ)*(5*B.card) := by
  obtain ⟨X,hx,sq,cost⟩ := selectX (fun i x => (x:ℝ)*H i x) (fun _ _ => by positivity)
  refine ⟨X,fun i => mem_Icc.mpr (hx i),sq,cost.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  have ind (i : Fin 5) :
      (∑ x ∈ Icc (1:ℕ) (16^(100*M)), (x:ℝ)*H i x/(x:ℝ)) ≤ B.card := by
    have z : (∑ x ∈ Icc (1:ℕ) (16^(100*M)), (H i x:ℝ)) ≤ B.card := by exact_mod_cast count i
    refine le_trans (sum_le_sum ?_) z
    intro x h
    have p : 0 < x := (mem_Icc.mp h).1
    exact le_of_eq (mul_div_cancel_left₀ _ (by positivity))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
    sum_le_sum (s:=univ) (fun i _ => ind i)

theorem denseR5 : denseD5 5 := by
  apply scaleD5 ((1000000:ℝ)^4*16^12*10) (by positivity)
  intro M hm B small
  let w : Fin 5 → ℕ := fun i => 16^(16*i.val)
  let b : Fin 5 → Fin 4 → ℕ := fun i j => band5 (star5 i j)
  have sep (i : Fin 5) (j k : Fin 4) (ne : j ≠ k) :
      b i j+200 ≤ b i k ∨ b i k+200 ≤ b i j :=
    bandSep5 (fun eq => ne (starInj5 i eq))
  choose H cnt key using fun i => countE5 hm (b i) (fun j => bandLo5 _) (sep i)
    B (w i) (by unfold w;positivity)
  obtain ⟨X,hx,sq,cost⟩ := pickXR5 hm B H cnt (smallX5 hm)
  obtain ⟨d,hd,xbd⟩ := logsE5 hm X hx
  obtain ⟨m,band,add,inj⟩ := perturb5 hm d hd
  let T := Fin 5 → Fin 3 → Fin M
  let A := fun (i : Fin 5) (t : T) => (X i:ℝ)*badE5 B (w i) (X i) (m t ∘ star5 i)
  have rows (i : Fin 5) (t : T) :
      (∑ y, A i (Function.update t i y)) ≤ (X i:ℝ)*H i (X i) := by
    have q := key i (X i) (hx i) _ (inj t i) (fun y j => band _ _)
    unfold A
    rw [←mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast q
  by_contra fail
  apply small.not_ge
  refine totalR5 hm A (fun i => (X i:ℝ)*H i (X i)) rows ?_ B.card cost
  intro t
  have lo (e) : 3000*M ≤ m t e :=
    (Nat.mul_le_mul_right M (bandLo5 e).1).trans (band t e).1
  have hi (e) : m t e ≤ 8000*M :=
    (band t e).2.le.trans (Nat.mul_le_mul_right M (bandLo5 e).2)
  refine selectR5 hm (m t) lo hi star5 starInj5 w X d B (add t) (fun i => (xbd i).2) ?_
  intro p hp
  by_contra! avoid
  obtain ⟨injV,size,isSq⟩ := decodeE5 hm X d sq xbd (m t) p
    (fun e => le_trans (by omega) (lo e)) (add t) hp
  exact fail ⟨_,injV,fun i => ⟨size i,avoid i⟩,isSq⟩

variable {k N : ℕ} {c C ε : ℝ} {μ : Measure (Draw k)}

open ProbabilityTheory

def legal (N : ℕ) (x : Draw k) : Prop :=
  x.2 = true ∧ Function.Injective x.1 ∧ (∀ i, x.1 i ∈ Icc 1 N) ∧ IsSquare (∏ i, x.1 i)

def separated (W : Finset (Draw k)) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, ∀ i j, x.1 i = y.1 j → x = y

theorem largePacking (hk : 4 ≤ k) (N : ℕ) :
    ∃ W : Finset (Draw k), (∀ x ∈ W, legal N x) ∧ separated W ∧
      N ≤ maxFree k N + W.card*k := by
  classical
  let T : Finset (Draw k) :=
    (Fintype.piFinset (fun _ : Fin k => Icc 1 N)).image fun v => (v,true)
  let all := T.powerset.filter fun W => (∀ x ∈ W, legal N x) ∧ separated W
  have ne : all.Nonempty := ⟨∅,by simp [all,separated]⟩
  obtain ⟨W,w,maxW⟩ := exists_max_image all Finset.card ne
  obtain ⟨sub,nice,sep⟩ := mem_filter.mp w
  refine ⟨W,nice,sep,?_⟩
  let U := W.biUnion fun x => univ.image x.1
  let A := Icc 1 N \ U
  have no : avoids k A := by
    intro v inj mem sq
    let z : Draw k := (v,true)
    have hv (i) : v i ∈ Icc 1 N := (Finset.mem_sdiff.mp (mem i)).1
    have fresh (x) (hx : x ∈ W) (i j) : v i ≠ x.1 j := fun eq =>
      (Finset.mem_sdiff.mp (mem i)).2 (mem_biUnion.mpr
        ⟨x,hx,mem_image.mpr ⟨j,mem_univ _,eq.symm⟩⟩)
    have p : z ∉ W := by intro hz; exact fresh z hz ⟨0,by omega⟩ ⟨0,by omega⟩ rfl
    have tz : z ∈ T := mem_image.mpr ⟨v,Fintype.mem_piFinset.mpr hv,rfl⟩
    have bigger : insert z W ∈ all := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset tz (mem_powerset.mp sub)),?_,?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl|h
        · exact ⟨rfl,inj,hv,sq⟩
        exact nice _ h
      intro x hx y hy i j eq
      rcases mem_insert.mp hx with h|h <;> rcases mem_insert.mp hy with d|d
      · exact h.trans d.symm
      · subst x; exact (fresh y d i j eq).elim
      · subst y; exact (fresh x h j i eq.symm).elim
      exact sep _ h _ d i j eq
    have bad := maxW _ bigger
    rw [card_insert_of_notMem p] at bad
    omega
  have upper : A.card ≤ maxFree k N := by
    have bd : BddAbove (pool k N) := by
      refine ⟨N,?_⟩
      rintro _ ⟨B,b,_,rfl⟩
      simpa using card_le_card b
    exact le_csSup bd (show A.card ∈ pool k N from ⟨A,sdiff_subset,no,rfl⟩)
  have size : U.card ≤ W.card*k := by
    refine card_biUnion_le.trans ?_
    have h : ∑ x ∈ W, (univ.image x.1).card ≤ ∑ _x ∈ W, k := by
      apply sum_le_sum
      intro x _
      simpa using (card_image_le (s := univ) (f:=x.1))
    simpa using h
  have subu : U ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨x,hx,a⟩ := mem_biUnion.mp hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    exact (nice _ hx).2.2.1 i
  have sum : A.card + U.card = N := by simpa [A] using card_sdiff_add_card_eq_card subu
  omega

-- A disjoint family makes the one-point marginals transparent.
noncomputable def thinLaw (W : Finset (Draw k)) (a : Draw k) (p : ℝ) : Measure (Draw k) :=
  ENNReal.ofReal p • uniformOn (↑W : Set (Draw k)) +
  ENNReal.ofReal (1-p) • Measure.dirac (a.1,false)

theorem zeroOutside (W : Finset (Draw k)) (a : Draw k) (p : ℝ) (B : Set (Draw k))
    (miss : ∀ x ∈ W, x ∉ B) (ha : (a.1,false) ∉ B) : thinLaw W a p B = 0 := by
  have h : (↑W : Set (Draw k)) ∩ B = ∅ := by
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx => miss _ hx.1 hx.2
  have eq := (uniformOn_eq_zero_iff W.finite_toSet).mpr h
  simp [thinLaw,Measure.dirac_apply,ha,eq]

theorem eventReal (W : Finset (Draw k)) (a : Draw k) (p : ℝ) (hp : 0 ≤ p)
    (B : Set (Draw k)) (miss : (a.1,false) ∉ B) :
    (thinLaw W a p).real B = p * (uniformOn (↑W : Set (Draw k))).real B := by
  simp [thinLaw,measureReal_def,Measure.dirac_apply,miss,
    ENNReal.toReal_ofReal hp]

theorem singleAtom {W : Finset (Draw k)} (sep : separated W) (i : Fin k) (n : ℕ) :
    (uniformOn (↑W : Set (Draw k))).real (hit i n) ≤ 1 / (W.card:ℝ) := by
  classical
  let D := W.filter fun x => x ∈ hit i n
  have one : D.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨u,v⟩ := mem_filter.mp hy
    exact sep x a y u i i (b.1.trans v.1.symm)
  have t : (↑W : Set (Draw k)) ∩ hit i n = (↑D : Set (Draw k)) := by
    ext x
    exact (mem_filter).symm
  rw [measureReal_def,← uniformOn_inter_self W.finite_toSet,t,
    uniformOn_apply_finset,inter_eq_right.mpr (filter_subset _ _),
    ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast one) (by positivity)

theorem thinDraw {W : Finset (Draw k)} (legalW : ∀ x ∈ W, legal N x)
    (sep : separated W) (a : Draw k) (ha : a ∈ W)
    (lg : 1 ≤ Real.log N) (hn : 0 < N) (_hC : 0 < C) (size : (N:ℝ) ≤ C * W.card) :
    ∀ ε : ℝ, 0 < ε → drawBounds N (thinLaw W a (1 / (Real.log N)^k)) 1 C ε := by
  let p := 1 / (Real.log N)^k
  have p0 : 0 < p := one_div_pos.mpr (pow_pos (zero_lt_one.trans_le lg) _)
  have p1 : p ≤ 1 := (div_le_one (pow_pos (zero_lt_one.trans_le lg) _)).mpr (one_le_pow₀ lg)
  have wne : (↑W : Set (Draw k)).Nonempty := ⟨a,ha⟩
  have orig := legalW _ ha
  have prob : IsProbabilityMeasure (thinLaw W a p) := by
    rw [isProbabilityMeasure_iff,thinLaw,add_apply,smul_apply,smul_apply,
      smul_eq_mul,smul_eq_mul,uniformOn_of_univ W.finite_toSet wne,measure_univ,
      mul_one,mul_one,← ENNReal.ofReal_add p0.le (sub_nonneg.mpr p1)]
    simp
  intro ε he
  refine ⟨prob,ae_iff.mpr ?_,ae_iff.mpr ?_,?_,?_,?_⟩
  · have good (x) (hx : x ∈ W) : (∀ i, 1 ≤ x.1 i) ∧ IsSquare (∏ i, x.1 i) :=
      ⟨fun i => (mem_Icc.mp ((legalW _ hx).2.2.1 i)).1,(legalW _ hx).2.2.2⟩
    exact zeroOutside W a p _ (fun x hx bad => bad (good x hx)) (fun bad => bad (good a ha))
  · apply zeroOutside
    · exact fun x hx bad => bad (fun _ i => (mem_Icc.mp ((legalW x hx).2.2.1 i)).2)
    exact fun bad => bad (fun h => by cases (show false = true from h))
  · rw [eventReal W a p p0.le _ (by simp [eventE]),measureReal_def,
      uniformOn_eq_one_of W.finite_toSet wne (show (↑W : Set (Draw k)) ⊆ eventE k
        from fun x hx => (legalW _ hx).1),ENNReal.toReal_one,mul_one]
  · intro i j lt
    rw [measureReal_def,zeroOutside W a p _ (fun x hx eq => lt.ne ((legalW _ hx).2.1 eq))
      (fun eq => lt.ne (orig.2.1 eq)),ENNReal.toReal_zero]
    have lp := zero_lt_one.trans_le lg
    positivity
  intro i n _
  rw [eventReal W a p p0.le _ (by simp [hit])]
  have card : 0 < (W.card:ℝ) := by exact_mod_cast card_pos.mpr (show W.Nonempty from ⟨a,ha⟩)
  refine le_trans (mul_le_mul_of_nonneg_left (singleAtom sep i n) p0.le) ?_
  have l : 0 < Real.log N := zero_lt_one.trans_le lg
  unfold p
  field_simp
  simpa [mul_comm] using size

theorem densityImpliesConstruction (main : claim_1) : claim_2 := by
  intro k hk
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ub (N : ℕ) : maxFree k N ≤ N := by
    obtain ⟨A,sub,_,eq⟩ := maximalSet (show 0 < k by omega) N
    rw [← eq]
    simpa using card_le_card sub
  have low : IsBoundedUnder (· ≥ ·) atTop (loss k) := by
    apply isBoundedUnder_of_eventually_ge (a:=0)
    filter_upwards [eventually_ge_atTop 1] with N hn
    have pos : (0:ℝ) < N := by exact_mod_cast hn
    exact sub_nonneg.mpr ((div_le_one pos).mpr (by exact_mod_cast ub N))
  obtain ⟨b,p,fit⟩ := exists_between (main k hk).1
  have eventually : ∀ᶠ N : ℕ in atTop, b < loss k N :=
    eventually_lt_of_lt_liminf fit low
  have grows : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let C := (k:ℝ)/b
  have cp : 0 < C := div_pos kp p
  have make (N : ℕ) : ∃ μ : Measure (Draw k),
      (0 < N ∧ 1 ≤ Real.log N ∧ b < loss k N) → ∀ ε : ℝ, 0 < ε → drawBounds N μ 1 C ε := by
    by_cases ok : 0 < N ∧ 1 ≤ Real.log N ∧ b < loss k N
    · obtain ⟨W,valid,sep,size⟩ := largePacking hk N
      have npos : (0:ℝ) < N := by exact_mod_cast ok.1
      have w : b*N < (W.card:ℝ)*k := by
        have h : (N:ℝ) ≤ maxFree k N + (W.card:ℝ)*k := by exact_mod_cast size
        have v := (lt_sub_iff_add_lt.mp ok.2.2)
        have z := (div_lt_iff₀ npos).mp (show (maxFree k N:ℝ) / N < 1-b by linarith)
        linarith
      have nonempty : W.Nonempty := by
        by_contra! e
        rw [e,card_empty,Nat.cast_zero,zero_mul] at w
        exact (mul_pos p npos).not_gt w
      obtain ⟨a,ha⟩ := nonempty
      have fit : (N:ℝ) ≤ C * W.card := by
        unfold C
        rw [div_mul_eq_mul_div,le_div_iff₀ p]
        linarith
      exact ⟨_,fun _ => thinDraw valid sep a ha ok.2.1 ok.1 cp fit⟩
    exact ⟨0,fun z => (ok z).elim⟩
  choose μ good using make
  refine ⟨μ,1,C,one_pos,cp,fun ε he => ?_⟩
  filter_upwards [eventually_ge_atTop 1,grows.eventually (eventually_ge_atTop 1),
    eventually] with N n l bnd
  exact good N ⟨n,l,bnd⟩ ε he


-- [REPAIR] PROOF_COMPLETION L176-177,L229: we prove the density gap directly with five
-- distinct values whose product is a square, and extend by square-product pairs.
theorem prove_claim_1 : Audit.A7951.claim_1 := liftD5 denseR5

-- [REPAIR] PROOF_COMPLETION L217-227,L231-368: starting from the independent density
-- proof above, use disjoint tuples and random thinning to obtain the joint law.
-- The tuple is collision-free also off the event. No probabilistic bound is assumed.
theorem prove_claim_2 : Audit.A7951.claim_2 := densityImpliesConstruction prove_claim_1

end Sub.S10895
