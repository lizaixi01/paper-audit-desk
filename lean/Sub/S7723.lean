import Mathlib
import Audit.A3271

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7723

open Audit.A3271 Finset Filter Topology
open scoped Classical
variable {n m : ℕ} {X : LX n m} {y : LV n} {b : ℝ → LV m} {a t u v C D : ℝ}

open MeasureTheory

abbrev FitMap (n : ℕ) := lsrV n →ₗ[ℝ] lsrV n
abbrev ScalarMap (n : ℕ) := lsrV n →ₗ[ℝ] ℝ

noncomputable def dotForm (x : lsrV n) : ScalarMap n where
  toFun y := lsrDot x y
  map_add' a b := by simp [lsrDot,mul_add,sum_add_distrib]
  map_smul' t y := by
    simp [lsrDot,mul_sum]
    apply sum_congr rfl
    intro i _
    ring

noncomputable def corrMap (X : lsrX n m) : lsrV n →ₗ[ℝ] lsrV m :=
  LinearMap.pi (fun i => dotForm (X i))

-- Full column rank lets us prescribe all residual correlations. In particular
-- there is a perturbation supported on just one correlation outside a face.
theorem prescribe (hx : lsrDesign X) (c : lsrV m) : ∃ y, lsrCorr X y = c := by
  let M := (corrMap X).comp (lrLinear X)
  have inject : Function.Injective M := by
    intro p q eq
    have same (j) (_ : j ∈ (univ : lsrA m)) :
        lsrDot (X j) (lsrFit X p) = lsrDot (X j) (lsrFit X q) := congrFun eq j
    have he := lsrSpanUnique (show lsrSpans X univ (lsrFit X p) from ⟨p,rfl⟩)
      (show lsrSpans X univ (lsrFit X q) from ⟨q,rfl⟩) same
    exact funext (fun j => hx.2.2 univ p q he j (mem_univ j))
  obtain ⟨p,hp⟩ := LinearMap.surjective_of_injective inject c
  exact ⟨lsrFit X p,hp⟩

theorem avoidTie {p q : ScalarMap n} (h : ∃ v, p v ≠ q v) :
    ∀ᵐ y ∂(volume : Measure (lsrV n)), p y ≠ q y := by
  have proper : LinearMap.ker (p-q) ≠ ⊤ := by
    rintro eq
    obtain ⟨v,hv⟩ := h
    have hm : v ∈ LinearMap.ker (p-q) := by rw [eq]; trivial
    exact hv (sub_eq_zero.mp (LinearMap.mem_ker.mp hm))
  rw [ae_iff]
  convert Measure.addHaar_submodule (volume : Measure (lsrV n)) _ proper using 2
  ext y
  simp [LinearMap.mem_ker,sub_eq_zero]

theorem localAE {p q : lsrV n → Prop} (hp : ∀ᵐ y ∂volume, p y)
    (step : ∀ y, p y → ∃ S ∈ 𝓝 y, ∀ᵐ z ∂volume, z ∈ S → q z) :
    ∀ᵐ y ∂volume, q y := by
  have h : ∀ᵐ y ∂volume, p y → q y := by
    rw [ae_iff]
    apply measure_null_of_locally_null
    intro y hy
    change ¬ (p y → q y) at hy
    obtain ⟨S,mem,good⟩ := step y (not_imp.mp hy).1
    refine ⟨{z | ¬(z ∈ S → q z)},?_,ae_iff.mp good⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds mem,self_mem_nhdsWithin] with z hz bad
    exact fun hz' => bad (fun _ => hz' hz)
  exact hp.mp h

noncomputable def diagSum (L : FitMap n) := ∑ i, L (lsrBasis n i) i

theorem vecExpansion (x : lsrV n) :
    (∑ i, x i • lsrBasis n i) = x := by
  ext j
  simp [sum_apply,lsrBasis]

theorem traceStep (L : FitMap n) (p : ScalarMap n) (u : lsrV n) (unit : p u = 1) :
    diagSum (L + p.smulRight u) = diagSum L + 1 := by
  have h := congrArg p (vecExpansion u)
  simp only [map_sum,map_smul,smul_eq_mul,unit] at h
  simp only [diagSum,LinearMap.add_apply,LinearMap.smulRight_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,sum_add_distrib]
  rw [←h]
  congr 1
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

theorem divEq {f : lsrV n → lsrV n} {L : FitMap n}
    (h : ∀ᶠ z in 𝓝 y, f z = L z) : lsrDiv f y = diagSum L := by
  apply sum_congr rfl
  intro i _
  have ht : Tendsto (fun t : ℝ => y + t • lsrBasis n i) (𝓝 0) (𝓝 y) := by
    have ev : Continuous (fun t : ℝ => y + t • lsrBasis n i) := by fun_prop
    simpa only [zero_smul,add_zero] using ev.tendsto (0:ℝ)
  have eq : (fun t => f (lsrRay y t (lsrBasis n i)) i) =ᶠ[𝓝 0]
      (fun t : ℝ => L y i + t * L (lsrBasis n i) i) := by
    filter_upwards [ht.eventually h] with t ht'
    change f (y + t • lsrBasis n i) i = _
    rw [ht',map_add,map_smul]
    rfl
  unfold lsrDiag
  rw [eq.deriv_eq]
  simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const (L (lsrBasis n i) i)).const_add
    (L y i)).deriv)

abbrev Bid (m : ℕ) := Fin m × Bool
noncomputable def sg (b : Bool) : ℝ := if b then 1 else -1
theorem absSg (b : Bool) : |sg b| = 1 := by cases b <;> norm_num [sg]
theorem represent {s : ℝ} (h : |s| = 1) : ∃ b, sg b = s := by
  rcases (abs_eq one_pos.le).mp h with rfl|rfl
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩

noncomputable def post (X : lsrX n m) (L : FitMap n) (j : Fin m) : ScalarMap n :=
  (dotForm (X j)).comp (LinearMap.id - L)
noncomputable def den (X : lsrX n m) (u : lsrV n) (i : Bid m) :=
  1 - sg i.2 * lsrDot (X i.1) u
noncomputable def bidMap (X : lsrX n m) (L : FitMap n) (F : ScalarMap n)
    (u : lsrV n) (i : Bid m) : ScalarMap n :=
  (den X u i)⁻¹ • (F - sg i.2 • post X L i.1)
theorem bidAt (X : lsrX n m) (L : FitMap n) (F : ScalarMap n)
    (u : lsrV n) (i : Bid m) (z : lsrV n) :
    bidMap X L F u i z = (F z - sg i.2 * lsrCorr X (z-L z) i.1) / den X u i := by
  rw [div_eq_inv_mul]
  rfl

def admissible (X : lsrX n m) (A : lsrA m) (u : lsrV n) (i : Bid m) :=
  i.1 ∉ A ∧ 0 < den X u i

def crosses (X : lsrX n m) (L : FitMap n) (F : ScalarMap n) (u : lsrV n)
    (z : lsrV n) (r : ℝ) (i : Bid m) :=
  sg i.2 * lsrCorr X (z - (L z + r • u)) i.1 = F z - r

def meets (X : lsrX n m) (L : FitMap n) (F : ScalarMap n) (u : lsrV n) (A : lsrA m)
    (z : lsrV n) (r : ℝ) :=
  (∀ i : Bid m, i.1 ∉ A →
    sg i.2 * lsrCorr X (z - (L z + r • u)) i.1 ≤ F z - r ∧
      (crosses X L F u z r i → 0 < den X u i)) ∧
  ∃ i : Bid m, i.1 ∉ A ∧ crosses X L F u z r i

variable {A : lsrA m} {L : FitMap n} {F : ScalarMap n} {U : lsrV n}

theorem expandCorr (X : lsrX n m) (z p u : lsrV n) (r : ℝ) (j : Fin m) :
    lsrCorr X (z - (p + r • u)) j =
      lsrCorr X (z-p) j - r * lsrDot (X j) u := by
  change lsrDot (X j) (z-(p+lsrScale r u)) = _
  rw [←sub_sub,lsrDotSub,lsrDotScaleR]
  rfl

theorem boundBid (i : Bid m) (h : 0 < den X U i) :
    a ≤ bidMap X L F U i y ↔
      sg i.2 * lsrCorr X (y - (L y + a • U)) i.1 ≤ F y - a := by
  rw [bidAt,le_div_iff₀ h,den,expandCorr]
  constructor <;> intro hx <;> linarith

theorem equalBid (i : Bid m) (h : 0 < den X U i) :
    a = bidMap X L F U i y ↔ crosses X L F U y a i := by
  rw [bidAt,eq_div_iff h.ne',den,crosses,expandCorr]
  constructor <;> intro hx <;> linarith

theorem unequalMaps (hx : lsrDesign X)
    (kill : ∀ v, (∀ j ∈ A, lsrCorr X v j = 0) → L v = 0 ∧ F v = 0)
    {i j : Bid m} (hi : admissible X A U i) (hj : admissible X A U j) (ne : i ≠ j) :
    ∃ v, bidMap X L F U i v ≠ bidMap X L F U j v := by
  obtain ⟨v,hv⟩ := prescribe hx (lsrBasis m i.1)
  obtain ⟨h1,h2⟩ := kill v (by
    intro k hk
    rw [hv,lsrBasis,if_neg (show i.1 ≠ k from fun e => hi.1 (e.symm ▸ hk))])
  refine ⟨v,?_⟩
  rw [bidAt,bidAt,h1,h2,sub_zero,hv,lsrBasis,if_pos rfl,lsrBasis]
  by_cases eq : i.1 = j.1
  · rw [if_pos eq,ne_eq,div_eq_div_iff hi.2.ne' hj.2.ne']
    have d : i.2 ≠ j.2 := fun e => ne (Prod.ext eq e)
    have d' : sg i.2 = -sg j.2 := by
      cases a : i.2 <;> cases b : j.2 <;> simp_all [sg]
    rw [d']
    have nz : sg j.2 ≠ 0 := abs_pos.mp (by rw [absSg]; norm_num)
    intro h
    have z : sg j.2 * (den X U j + den X U i) = 0 := by linarith
    exact (mul_ne_zero nz (add_pos hj.2 hi.2).ne') z
  · rw [if_neg eq]
    have nz : sg i.2 ≠ 0 := abs_pos.mp (by rw [absSg]; norm_num)
    simp [nz,hi.2.ne']

theorem noTies (hx : lsrDesign X)
    (kill : ∀ v, (∀ j ∈ A, lsrCorr X v j = 0) → L v = 0 ∧ F v = 0) (U : lsrV n) :
    ∀ᵐ z ∂volume, ∀ i j : Bid m, admissible X A U i → admissible X A U j → i ≠ j →
      bidMap X L F U i z ≠ bidMap X L F U j z := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases h : admissible X A U i ∧ admissible X A U j ∧ i ≠ j
  · filter_upwards [avoidTie (unequalMaps hx kill h.1 h.2.1 h.2.2)] with _ he
    exact fun _ _ _ => he
  · exact Eventually.of_forall (fun _ h1 h2 h3 => (h ⟨h1,h2,h3⟩).elim)

def winner (X : lsrX n m) (L : FitMap n) (F : ScalarMap n) (U : lsrV n) (A : lsrA m)
    (z : lsrV n) (i : Bid m) :=
  admissible X A U i ∧ ∀ j, admissible X A U j → j ≠ i →
    bidMap X L F U i z < bidMap X L F U j z

theorem stableWinner {r : ℝ}
    (nt : ∀ i j : Bid m, admissible X A U i → admissible X A U j → i ≠ j →
      bidMap X L F U i y ≠ bidMap X L F U j y)
    (meet : meets X L F U A y r) :
    ∃ i, admissible X A U i ∧ ∀ᶠ z in 𝓝 y, winner X L F U A z i := by
  obtain ⟨i,hi,eq⟩ := meet.2
  have hi' : admissible X A U i := ⟨hi,(meet.1 i hi).2 eq⟩
  have r' := (equalBid i hi'.2).mpr eq
  refine ⟨i,hi',Eventually.and (Eventually.of_forall (fun _ => hi')) ?_⟩
  apply eventually_all.mpr
  intro j
  by_cases h : admissible X A U j ∧ j ≠ i
  · have le : bidMap X L F U i y ≤ bidMap X L F U j y :=
      r' ▸ (boundBid j h.1.2).mpr (meet.1 _ h.1.1).1
    have lt := lt_of_le_of_ne le (nt i j hi' h.1 h.2.symm)
    have ev := (isOpen_lt (bidMap X L F U i).continuous_of_finiteDimensional
      (bidMap X L F U j).continuous_of_finiteDimensional).eventually_mem lt
    exact ev.mono fun _ he _ _ => he
  · exact Eventually.of_forall fun _ hj ne => (h ⟨hj,ne⟩).elim

theorem winnerEq {i : Bid m} {r : ℝ} (best : winner X L F U A y i)
    (meet : meets X L F U A y r) :
    r = bidMap X L F U i y ∧ ∀ j : Bid m, j.1 ∉ A →
      (crosses X L F U y r j ↔ j = i) := by
  have le : r ≤ bidMap X L F U i y := (boundBid i best.1.2).mpr (meet.1 i best.1.1).1
  have all (j : Bid m) (hj : j.1 ∉ A) (h : crosses X L F U y r j) : j = i := by
    have valid : admissible X A U j := ⟨hj,(meet.1 j hj).2 h⟩
    by_contra ne
    exact (le.trans_lt (best.2 j valid ne)).ne ((equalBid _ valid.2).mpr h)
  obtain ⟨j,hj,h⟩ := meet.2
  have e := all j hj h
  subst j
  exact ⟨(equalBid _ best.1.2).mpr h,fun j hj => ⟨all j hj,fun eq => eq.symm ▸ h⟩⟩

theorem signedValue {s x : ℝ} (hs : |s| = 1) (h : s*x = C) (hc : 0 < C) :
    |x| = C ∧ lsrSign x = s := by
  rcases (abs_eq one_pos.le).mp hs with rfl|rfl
  · have hx : 0 < x := by linarith
    simp [lsrSign,abs_of_pos hx,hx,not_lt.mpr hx.le]
    linarith
  · have hx : x < 0 := by linarith
    simp [lsrSign,abs_of_neg hx,hx]
    linarith

theorem nextFace {i : Bid m} {r : ℝ} {s : lsrV m}
    (best : winner X L F U A y i) (meet : meets X L F U A y r)
    (old : ∀ j ∈ A, |s j| = 1 ∧
      s j * lsrCorr X (y-(L y+r • U)) j = F y-r) :
    let c := lsrCorr X (y - (L y+r • U))
    let s' := fun j => if j = i.1 then sg i.2 else s j
    lsrInitial c (F y-r) (insert i.1 A) ∧ ∀ j ∈ insert i.1 A, lsrSign (c j) = s' j := by
  intro c s'
  have ties := (winnerEq best meet).2
  have ni := best.1.1
  have eq : sg i.2 * c i.1 = F y-r := (ties i ni).mpr rfl
  have opposite : sg (!i.2) * c i.1 < F y-r := by
    refine lt_of_le_of_ne (meet.1 (i.1,!i.2) ni).1 (fun h => ?_)
    have e := (ties (i.1,!i.2) ni).mp h
    have wrong : (!i.2) = i.2 := congrArg Prod.snd e
    cases h : i.2 <;> simp [h] at wrong
  have pos : 0 < F y-r := by
    cases h : i.2 <;> norm_num [sg,h] at opposite eq <;> linarith
  have good (j) (hj : j ∈ insert i.1 A) : |c j| = F y-r ∧ lsrSign (c j) = s' j := by
    by_cases ej : j = i.1
    · rw [ej,show s' i.1 = sg i.2 from if_pos rfl]
      exact signedValue (absSg _) eq pos
    · rw [show s' j = s j from if_neg ej]
      have ha := old j ((mem_insert.mp hj).resolve_left ej)
      exact signedValue ha.1 ha.2 pos
  have outside (j) (nj : j ∉ insert i.1 A) : |c j| < F y-r := by
    have hj : j ∉ A := fun h => nj (mem_insert_of_mem h)
    have lt (b : Bool) : sg b * c j < F y-r := by
      refine lt_of_le_of_ne (meet.1 (j,b) hj).1 (fun h => ?_)
      have he : j = i.1 := congrArg Prod.fst ((ties (j,b) hj).mp h)
      exact nj (he ▸ mem_insert_self _ _)
    have lo := lt false
    have hi := lt true
    norm_num [sg] at lo hi
    exact abs_lt.mpr ⟨by linarith,hi⟩
  refine ⟨⟨pos,⟨?_,i.1,(good _ (mem_insert_self _ _)).1⟩,?_⟩,fun j h => (good _ h).2⟩
  · intro j
    by_cases h : j ∈ insert i.1 A
    · exact (good j h).1.le
    · exact (outside j h).le
  · ext j
    rw [lsrActive,mem_filter]
    exact ⟨fun h => ⟨mem_univ _,(good _ h).1⟩,fun h => by
      by_contra hn
      exact (outside _ hn).ne h.2⟩

def aligned (X : lsrX n m) (A : lsrA m) (s : lsrV m) (U : lsrV n) :=
  lsrSpans X A U ∧ ∀ j ∈ A, s j * lsrDot (X j) U = 1

theorem aligned_unique {s : lsrV m} {V : lsrV n}
    (hu : aligned X A s U) (hv : aligned X A s V) : U = V := by
  apply lsrSpanUnique hu.1 hv.1
  intro i hi
  have u := hu.2 i hi
  have ne : s i ≠ 0 := by intro z; rw [z,zero_mul] at u; norm_num at u
  exact mul_left_cancel₀ ne (u.trans (hv.2 i hi).symm)

theorem normalized {c g s : lsrV m}
    (hf : lsrFace (lsrFlip X (lsrSigns c)) A g) (hs : ∀ j ∈ A, lsrSigns c j = s j) :
    aligned X A s (lsrScale (lsrGauge A g)⁻¹ (lsrStepDir X c A g)) := by
  constructor
  · apply lsrSpanScale
    refine ⟨fun j => lsrW A g j * lsrSigns c j,?_⟩
    funext k
    apply sum_congr rfl
    intro j _
    simp only [lsrFlip,lsrScale,mul_assoc]
  · intro j hj
    have he := lsrEqual hf hj
    rw [lsrFlip,lsrDotScale,hs _ hj] at he
    rw [lsrDotScaleR,mul_left_comm,lsrStepDir,he,inv_mul_cancel₀ (lsrGaugePos hf).ne']

theorem nextToMeets {g : lsrV m} (proper : A ≠ univ)
    (hc : lsrInitial (lsrCorr X (y-L y)) (F y) A)
    (next : lsrNext X (lsrCorr X (y-L y)) A (F y) g t)
    (eq : lsrStepDir X (lsrCorr X (y-L y)) A g = lsrScale (lsrGauge A g) U)
    (gp : 0 < lsrGauge A g) (pos : 0 < t) :
    meets X L F U A y (t * lsrGauge A g) := by
  let c := lsrCorr X (y-L y)
  let G := lsrGauge A g
  let num := fun i : Bid m => F y - sg i.2 * c i.1
  have np (i : Bid m) (hi : i.1 ∉ A) : 0 < num i := by
    have ne : |c i.1| ≠ F y := fun h => hi (hc.2.2.symm ▸ mem_filter.mpr ⟨mem_univ _,h⟩)
    have lt : |c i.1| < F y := lt_of_le_of_ne (hc.2.1.1 _) ne
    apply sub_pos.mpr
    refine lt_of_le_of_lt ?_ lt
    calc
      _ ≤ |sg i.2 * c i.1| := le_abs_self _
      _ = _ := by rw [abs_mul,absSg,one_mul]
  have raw (i : Bid m) : G - sg i.2 * lsrDot (X i.1) (lsrStepDir X c A g) =
      G * den X U i := by
    change G - sg i.2 * lsrDot (X i.1) (lsrStepDir X (lsrCorr X (y-L y)) A g) = _
    rw [eq,lsrDotScaleR,den]
    unfold G
    ring
  have candidate (i : Bid m) (hi : i.1 ∉ A) (hd : 0 < den X U i) :
      lsrHit X c A (F y) g i.1 (num i / (G * den X U i)) := by
    have h := mul_pos gp hd
    refine ⟨hi,div_pos (np i hi) h,sg i.2,absSg _,?_⟩
    dsimp only
    rw [raw i]
    exact ⟨h.ne',rfl⟩
  rcases next with ⟨⟨j,hj⟩,least⟩|⟨none,_⟩
  · constructor
    · intro i hi
      have bd : t * G * den X U i ≤ num i := by
        rcases le_or_gt (den X U i) 0 with h|h
        · exact (mul_nonpos_of_nonneg_of_nonpos (mul_pos pos gp).le h).trans (np i hi).le
        · rw [mul_assoc]
          exact (le_div_iff₀ (mul_pos gp h)).mp (least _ _ (candidate i hi h))
      have rearrange : F y - t*G - sg i.2 * lsrCorr X (y - (L y+(t*G) • U)) i.1 =
          num i - t*G*den X U i := by
        rw [expandCorr,den]
        unfold num c
        ring
      refine ⟨sub_nonneg.mp (rearrange.symm ▸ sub_nonneg.mpr bd),?_⟩
      intro tie
      change sg i.2 * lsrCorr X (y-(L y+(t*G) • U)) i.1 = F y-t*G at tie
      rw [tie,sub_self] at rearrange
      have p := np i hi
      exact pos_of_mul_pos_right (show 0 < t * G * den X U i by linarith) (mul_pos pos gp).le
    · obtain ⟨nj,_,s,hs,hn,ht⟩ := hj
      obtain ⟨b,rfl⟩ := represent hs
      refine ⟨(j,b),nj,?_⟩
      have he := (eq_div_iff hn).mp ht
      change t * (G - sg b * lsrDot (X j) (lsrStepDir X c A g)) = F y - sg b * c j at he
      rw [raw (j,b)] at he
      rw [crosses,expandCorr]
      simp only [den,G,c] at he
      dsimp only
      linarith
  · obtain ⟨j,nj⟩ : ∃ j, j ∉ A := by
      by_contra! h
      exact proper (eq_univ_of_forall h)
    obtain ⟨b,hb⟩ : ∃ b, 0 < den X U (j,b) := by
      by_cases h : 0 < den X U (j,true)
      · exact ⟨true,h⟩
      · refine ⟨false,?_⟩
        norm_num [den,sg] at h ⊢
        linarith
    exact (none j _ (candidate (j,b) nj hb)).elim

abbrev Field (n m : ℕ) := lsrV n → lsrTrack n m

variable {P : Field n m} {k : ℕ} {s : lsrV m}

def history (X : lsrX n m) (P : Field n m) (k : ℕ) (L : FitMap n) (z : lsrV n) :=
  k ≤ (P z).L ∧ lsrFit X ((P z).b k) = L z ∧
  (∀ l, l < k → ((P z).A l).card = l+1) ∧ (k = m → k = (P z).L)

def node (X : lsrX n m) (P : Field n m) (k : ℕ) (A : lsrA m) (s : lsrV m) (z : lsrV n) :=
  k < (P z).L ∧ (P z).A k = A ∧ ∀ i ∈ A, lsrSigns (lsrCC X z (P z) k) i = s i

-- A useful invariant: L vanishes on every input with equal signed
-- correlations on the current face. This gives the trace increment directly.
def annihilates (X : lsrX n m) (A : lsrA m) (s : lsrV m) (L : FitMap n) :=
  ∀ v C, (∀ i ∈ A, s i * lsrCorr X v i = C) → L v = 0

def chart (X : lsrX n m) (P : Field n m) (k : ℕ) (y : lsrV n) :=
  ∃ L, diagSum L = k ∧ (∀ᶠ z in 𝓝 y, history X P k L z) ∧
   (k < m → ∃ A s, A.card = k+1 ∧ annihilates X A s L ∧ ∀ᶠ z in 𝓝 y, node X P k A s z)

theorem cleanAt (field : lsrField X P) (y : lsrV n) : lsrClean X y (P y) :=
  lsrCleanOfRun (field y) (by decide) (fun k hk => ((field y).1.2.2 k hk).1.2.2.2.2)

theorem hasNode (field : lsrField X P) (hl : k ≤ (P y).L) {c : lsrV m}
    (corr : lsrCC X y (P y) k = c) (hc : lsrInitial c C A)
    (hs : ∀ j ∈ A, lsrSigns c j = s j) : node X P k A s y := by
  have hk : k < (P y).L := by
    by_contra! h
    have he := le_antisymm hl h
    obtain ⟨j,hj⟩ := hc.2.1.2
    rw [←corr,he,lsrCC,(field y).2 j,abs_zero] at hj
    exact hc.1.ne hj
  have step := ((cleanAt field y).2.2 k hk).1.1
  change lsrInitial (lsrCC X y (P y) k) _ _ at step
  rw [corr] at step
  exact ⟨hk,by rw [step.2.2,lsrSupUnique step.2.1 hc.2.1,hc.2.2.symm],corr.symm ▸ hs⟩

theorem nodeDetails (field : lsrField X P) (prev : history X P k L y) (cur : node X P k A s y) :
    let c := lsrCorr X (y-L y)
    let C := (P y).C k
    let g := (P y).g k
    lsrInitial c C A ∧ lsrFace (lsrFlip X (lsrSigns c)) A g ∧
    (∀ i ∈ A, lsrSigns c i = s i) ∧
    (∀ i ∈ A, |s i| = 1 ∧ s i * c i = C) ∧
    lsrNext X c A C g ((P y).t k) ∧
    lsrFit X ((P y).b (k+1)) = L y + (P y).t k • lsrStepDir X c A g := by
  intro c C g
  obtain ⟨ha,he,hn,jump⟩ := (cleanAt field y).2.2 _ cur.1
  change lsrInitial (lsrCC X y (P y) k) _ _ ∧ lsrFace _ _ _ at ha
  have hc : lsrCC X y (P y) k = c := by unfold lsrCC; rw [prev.2.1]
  have hs := cur.2.2
  rw [hc] at hs
  rw [cur.2.1] at ha
  rw [hc] at hn
  rw [cur.2.1] at hn
  have a₁ : lsrInitial c C A := hc ▸ ha.1
  have a₂ : lsrFace (lsrFlip X (lsrSigns c)) A g := by
    rw [←hc]
    exact ha.2
  refine ⟨a₁,a₂,hs,?_,hn,?_⟩
  · intro i hi
    have hv : |c i| = C := (mem_filter.mp (show i ∈ lsrActive c C from a₁.2.2 ▸ hi)).2
    rw [←hs i hi]
    refine ⟨lsrFaceSign a₂ hi,?_⟩
    change lsrSign (c i) * c i = C
    rcases lt_trichotomy (c i) 0 with h|h|h
    · simpa [lsrSign,h,abs_of_neg h] using hv
    · simpa [lsrSign,h] using hv
    · simpa [lsrSign,h,not_lt.mpr h.le,abs_of_pos h] using hv
  · rw [jump,lsrFitRay,prev.2.1,lsrDrift,he,cur.2.1,hc,lsrFitD]
    rfl

theorem stepFormula (field : lsrField X P) (prev : history X P k L y) (cur : node X P k A s y)
    (eqF : F y = (P y).C k) (align : aligned X A s U) :
    ∃ r, lsrFit X ((P y).b (k+1)) = L y + r • U ∧
     (∀ i ∈ A, |s i| = 1 ∧ s i * lsrCorr X (y - (L y + r • U)) i = F y-r) ∧
     (A ≠ univ → meets X L F U A y r) ∧ (A = univ → r = F y) := by
  let c := lsrCorr X (y-L y)
  let G := lsrGauge A ((P y).g k)
  obtain ⟨init,hf,hs,hc,hn,jump⟩ := nodeDetails field prev cur
  have gp := lsrGaugePos hf
  have eq := aligned_unique (normalized hf hs) align
  have u : lsrStepDir X c A ((P y).g k) = lsrScale G U := by
    rw [←eq,lsrScaleMul,mul_inv_cancel₀ gp.ne']
    funext i
    exact (one_mul _).symm
  refine ⟨(P y).t k * G,?_,?_,?_,?_⟩
  · change lsrFit X ((P y).b (k+1)) = _
    rw [jump]
    change _ + _ • lsrStepDir X c A _ = _
    rw [u,mul_smul]
    rfl
  · intro i hi
    refine ⟨(hc _ hi).1,?_⟩
    rw [expandCorr,mul_sub,mul_left_comm,align.2 i hi,mul_one,(hc i hi).2,eqF]
  · intro proper
    apply nextToMeets proper _ _ u gp (((field y).1.2.2 _ cur.1).2.1)
    · rw [eqF];exact init
    · rw [eqF];exact hn
  · intro full
    rcases hn with ⟨⟨j,hit⟩,_⟩|⟨_,last⟩
    · exact (hit.1 (full.symm ▸ mem_univ _)).elim
    · rw [last,eqF,div_mul_cancel₀ _ gp.ne']

-- The initial competition is the same finite comparison with L=0, F=0,
-- U=0, A=∅; the winning value is the negative maximum correlation.
theorem initialMeet (field : lsrField X P) (y : lsrV n) : ∃ r, meets X 0 0 0 ∅ y r := by
  obtain ⟨M,⟨bound,j,hj⟩,_⟩ := (field y).1.2.1
  have eq : lsrCC X y (P y) 0 = lsrCorr X y := by
    rw [lsrCC,(field y).1.1,lsrZeroFit,sub_zero]
  rw [eq] at bound hj
  refine ⟨-M,?_,?_⟩
  · intro i _
    constructor
    · simp only [LinearMap.zero_apply,smul_zero,add_zero,sub_zero,sub_neg_eq_add,zero_add]
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul,absSg,one_mul]
      exact bound _
    · intro _
      simp [den,lsrDot]
  · rcases le_total 0 (lsrCorr X y j) with h|h
    · refine ⟨(j,true),by simp,?_⟩
      simpa [crosses,sg,abs_of_nonneg h] using hj
    · refine ⟨(j,false),by simp,?_⟩
      simpa [crosses,sg,abs_of_nonpos h] using hj

theorem initialChart (hx : lsrDesign X) (field : lsrField X P) :
    ∀ᵐ y ∂volume, chart X P 0 y := by
  have kill : ∀ v, (∀ j ∈ (∅ : lsrA m), lsrCorr X v j = 0) →
      (0 : FitMap n) v = 0 ∧ (0 : ScalarMap n) v = 0 := by simp
  filter_upwards [noTies hx kill 0] with y nt
  obtain ⟨_,meet⟩ := initialMeet field y
  obtain ⟨i,_,event⟩ := stableWinner nt meet
  refine ⟨0,by simp [diagSum],Eventually.of_forall ?_,?_⟩
  · intro z
    refine ⟨Nat.zero_le _,?_,fun l hl => (Nat.not_lt_zero _ hl).elim,?_⟩
    · rw [(field z).1.1,lsrZeroFit]; rfl
    · intro h
      exact (hx.1.ne h).elim
  · intro _
    let s : lsrV m := 0
    refine ⟨insert i.1 ∅,fun j => if j = i.1 then sg i.2 else s j,by simp,
      fun _ _ _ => rfl,?_⟩
    filter_upwards [event] with z best
    obtain ⟨r,mz⟩ := initialMeet field z
    obtain ⟨init,signs⟩ := nextFace (s:=s) best mz (by simp)
    have corr : lsrCC X z (P z) 0 = lsrCorr X
        (z-((0 : FitMap n) z + r • (0 : lsrV n))) := by
      simp [(field z).1.1,lsrCC,lsrZeroFit]
    exact hasNode field (Nat.zero_le _) corr init signs

theorem moreHistory {N : FitMap n} (past : history X P k L y)
    (cur : node X P k A s y) (card : A.card = k+1)
    (eq : lsrFit X ((P y).b (k+1)) = N y) (last : k+1=m → k+1=(P y).L) :
    history X P (k+1) N y := by
  refine ⟨cur.1,eq,?_,last⟩
  intro l hl
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hl) with lt|rfl
  · exact past.2.2.1 l lt
  · rw [cur.2.1,card]

theorem terminalStep (field : lsrField X P) (past : history X P k L y)
    (cur : node X P k A s y) (card : A.card = k+1)
    (align : aligned X A s U) (eqF : F y = (P y).C k) (full : A = univ) :
    history X P (k+1) (L + F.smulRight U) y := by
  obtain ⟨r,step,h,_,last⟩ := stepFormula field past cur eqF align
  have e := last full
  subst r
  refine moreHistory past cur card step ?_
  intro _
  apply le_antisymm cur.1
  by_contra! lt
  have init := ((cleanAt field y).2.2 _ lt).1.1
  obtain ⟨j,hj⟩ := init.2.1.2
  obtain ⟨hs,eq⟩ := h j (full.symm ▸ mem_univ _)
  have ne : s j ≠ 0 := abs_pos.mp (by rw [hs]; norm_num)
  rw [sub_self] at eq
  rw [step,(mul_eq_zero.mp eq).resolve_left ne,abs_zero] at hj
  exact init.1.ne hj

theorem chartProgress (field : lsrField X P) (tr : diagSum L = k)
    (card : A.card = k+1) (kill : annihilates X A s L)
    (align : aligned X A s U) (unit : F U = 1)
    (ctrl : ∀ v D, (∀ j ∈ A, s j * lsrCorr X v j = D) → F v = D)
    (near : ∀ᶠ z in 𝓝 y, history X P k L z ∧ node X P k A s z ∧ F z = (P z).C k)
    (nt : ∀ i j : Bid m, admissible X A U i → admissible X A U j → i ≠ j →
      bidMap X L F U i y ≠ bidMap X L F U j y) :
    chart X P (k+1) y := by
  by_cases full : A = univ
  · refine ⟨L + F.smulRight U,?_,?_,?_⟩
    · rw [traceStep _ _ _ unit,tr,Nat.cast_add,Nat.cast_one]
    · filter_upwards [near] with z hz
      exact terminalStep field hz.1 hz.2.1 card align hz.2.2 full
    · rw [full,card_univ,Fintype.card_fin] at card
      exact fun lt => (lt.ne card.symm).elim
  have below : k+1 < m := by
    rw [←card]
    exact lt_of_le_of_ne (card_finset_fin_le _) (fun eq => full (eq_univ_of_card _ (by simpa)))
  obtain ⟨old,cur,eqF⟩ := near.self_of_nhds
  obtain ⟨_,_,_,meet,_⟩ := stepFormula field old cur eqF align
  obtain ⟨i,valid,win⟩ := stableWinner nt (meet full)
  let q := bidMap X L F U i
  let N := L + q.smulRight U
  let s' := fun j => if j = i.1 then sg i.2 else s j
  have qu : q U = 1 := by
    have zero : L U = 0 := kill U 1 align.2
    rw [show q = bidMap X L F U i from rfl,bidAt,unit,zero,sub_zero]
    exact div_self valid.2.ne'
  have reg : ∀ᶠ z in 𝓝 y, history X P (k+1) N z ∧ node X P (k+1) (insert i.1 A) s' z := by
    filter_upwards [near,win] with z hz best
    obtain ⟨r,hjump,hc,hmeet,_⟩ := stepFormula field hz.1 hz.2.1 hz.2.2 align
    have eq := (winnerEq best (hmeet full)).1
    have next : lsrFit X ((P z).b (k+1)) = N z := by rw [hjump,eq]; rfl
    obtain ⟨init,signs⟩ := nextFace best (hmeet full) hc
    have corr : lsrCC X z (P z) (k+1) = lsrCorr X (z-(L z+r • U)) := by
      rw [lsrCC,hjump]
    exact ⟨moreHistory hz.1 hz.2.1 card next (fun e => (below.ne e).elim),
      hasNode field hz.2.1.1 corr init signs⟩
  refine ⟨N,?_,reg.mono (fun _ h => h.1),fun _ => ⟨insert i.1 A,s',?_,?_,
    reg.mono (fun _ h => h.2)⟩⟩
  · unfold N
    rw [traceStep _ _ _ qu,tr,Nat.cast_add,Nat.cast_one]
  · rw [card_insert_of_notMem valid.1,card]
  · intro v D h
    have holds (j) (hj : j ∈ A) : s j * lsrCorr X v j = D := by
      have ne : j ≠ i.1 := fun e => valid.1 (e ▸ hj)
      simpa [s',ne] using h j (mem_insert_of_mem hj)
    have hi : sg i.2 * lsrCorr X v i.1 = D := by
      simpa [s'] using h i.1 (mem_insert_self _ _)
    have hv := kill v D holds
    have qv : q v = 0 := by
      unfold q
      rw [bidAt,ctrl _ _ holds,hv,sub_zero,hi,sub_self,zero_div]
    simp [N,hv,qv]

theorem aeStep (hx : lsrDesign X) (field : lsrField X P) (hk : k < m)
    (old : ∀ᵐ y ∂volume, chart X P k y) :
    ∀ᵐ y ∂volume, chart X P (k+1) y := by
  apply localAE old
  rintro y ⟨L,tr,hist,more⟩
  obtain ⟨A,s,card,kill,cur⟩ := more hk
  obtain ⟨_,hf,hs,_⟩ := nodeDetails field hist.self_of_nhds cur.self_of_nhds
  obtain ⟨U,align⟩ : ∃ U, aligned X A s U := ⟨_,normalized hf hs⟩
  obtain ⟨i,hi⟩ := hf.ne
  let F := s i • post X L i
  have ctrl (v : lsrV n) (D : ℝ) (h : ∀ j ∈ A, s j * lsrCorr X v j = D) : F v = D := by
    change s i * lsrCorr X (v-L v) i = D
    rw [kill v D h,sub_zero,h i hi]
  have annihil : ∀ v, (∀ j ∈ A, lsrCorr X v j = 0) → L v = 0 ∧ F v = 0 := by
    intro v h
    have h0 (j) (hj : j ∈ A) : s j * lsrCorr X v j = 0 := by rw [h j hj,mul_zero]
    exact ⟨kill v 0 h0,ctrl v 0 h0⟩
  let B := fun z => history X P k L z ∧ node X P k A s z ∧ F z = (P z).C k
  have eve : ∀ᶠ z in 𝓝 y, B z := by
    filter_upwards [hist,cur] with z hz hcur
    exact ⟨hz,hcur,((nodeDetails field hz hcur).2.2.2.1 i hi).2⟩
  refine ⟨{z | ∀ᶠ t in 𝓝 z, B t},eventually_eventually_nhds.mpr eve,?_⟩
  filter_upwards [noTies hx annihil U] with z nt
  exact fun mem => chartProgress field tr card kill align (ctrl U 1 align.2) ctrl mem nt

theorem aeChart (hx : lsrDesign X) (field : lsrField X P) (k : ℕ) (hk : k ≤ m) :
    ∀ᵐ y ∂volume, chart X P k y := by
  induction k with
  | zero => exact initialChart hx field
  | succ k ih => exact aeStep hx field hk (ih (Nat.le_of_succ_le hk))

theorem regularCut {p : lsrTrack n m} (len : m = p.L)
    (counts : ∀ l, l < m → (p.A l).card = l+1) (hk : k ≤ m) :
    lsrCut p k = k := by
  unfold lsrCut
  rw [←len,show ((range m).filter fun i => (p.A i).card ≤ k) = range k from ?_,card_range]
  ext i
  rw [mem_filter,mem_range,mem_range]
  constructor
  · rintro ⟨lt,card⟩
    rw [counts _ lt] at card
    omega
  · intro lt
    have hi := lt.trans_le hk
    exact ⟨hi,by rw [counts _ hi];omega⟩

theorem prove_claim_6 : Audit.A3271.claim_6 := by
  intro n m X hx k hk f hf
  choose P hp using hf
  have field : lsrField X P := fun y => (hp y).1
  have output (z) : f z = lsrFit X ((P z).b (lsrCut (P z) k)) := by
    obtain ⟨l,he,eq⟩ := (hp z).2
    change l = lsrCut (P z) k at he
    rwa [he] at eq
  let G := {y : lsrV n | ∃ L : FitMap n, diagSum L = k ∧ ∀ᶠ z in 𝓝 y, f z = L z}
  refine ⟨G,⟨?_,?_⟩,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨L,tr,fit⟩
    filter_upwards [eventually_eventually_nhds.mpr fit] with z hz
    exact ⟨L,tr,hz⟩
  · filter_upwards [aeChart hx field k hk,aeChart hx field m le_rfl] with y a b
    obtain ⟨L,tr,h,_⟩ := a
    obtain ⟨_,_,full,_⟩ := b
    refine ⟨L,tr,?_⟩
    filter_upwards [h,full] with z hz hfull
    rw [output z,regularCut (hfull.2.2.2 rfl) hfull.2.2.1 hk,hz.2.1]
  · rintro y ⟨L,tr,fit⟩
    exact ⟨⟨L,fit⟩,(divEq fit).trans tr⟩

end Sub.S7723
