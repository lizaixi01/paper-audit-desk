import Mathlib
import Audit.A7309

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8202

open Audit.A7309

open Finset

theorem stirlingIdentity (n m : ℕ) :
    Nat.stirlingFirst (n+1) (m+1) =
      ∑ j ∈ range (n+1), Nat.stirlingFirst j m * (n.factorial / j.factorial) := by
  induction n with
  | zero => simp [Nat.stirlingFirst_succ_succ]
  | succ n ih =>
    rw [sum_range_succ,Nat.div_self (Nat.factorial_pos _),mul_one,
      Nat.stirlingFirst_succ_succ,ih,mul_sum]
    refine congrArg₂ (·+·) (sum_congr rfl ?_) rfl
    intro j hj
    have hd := Nat.factorial_dvd_factorial (Nat.le_of_lt_succ (mem_range.mp hj))
    rw [Nat.factorial_succ,Nat.mul_div_assoc _ hd,mul_left_comm]

theorem prove_claim_8 : Audit.A7309.claim_8 := by
  intro m n _ _
  exact stirlingIdentity n m

open Polynomial

noncomputable def stepPoly (t : ℕ) : ℤ[X] := ∑ i ∈ range (t+1), X^i
noncomputable def boxCoeff (d t r : ℕ) := ((stepPoly t)^d).coeff r

theorem chooseNat (n k : ℕ) : schubertChoose n k = (n.choose k:ℤ) := by
  unfold schubertChoose
  split
  next h => rw [Nat.choose_eq_zero_of_lt (by omega : n < k),Nat.cast_zero]
  next => simp

theorem starsBars {d n s : ℕ} (hd : 0 < d) :
    schubertChoose ((d:ℤ)-1+n-s) ((d:ℤ)-1) =
      PowerSeries.coeff n ((PowerSeries.invOneSubPow ℤ d).val * PowerSeries.X^s) := by
  rw [PowerSeries.coeff_mul_X_pow',PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ hd]
  split
  next hs =>
    rw [PowerSeries.coeff_mk,show (d:ℤ)-1+n-s = ((d-1+(n-s):ℕ):ℤ) by omega,
      show (d:ℤ)-1 = ((d-1:ℕ):ℤ) by omega,chooseNat]
  next hs =>
    unfold schubertChoose
    rw [ite_eq_left (by omega)]

theorem boxSeries (d t : ℕ) :
    ((stepPoly t ^ d:ℤ[X]):PowerSeries ℤ) =
      (PowerSeries.invOneSubPow ℤ d).val * (1-PowerSeries.X^(t+1))^d := by
  have h : (stepPoly t : PowerSeries ℤ)*(1-PowerSeries.X) = 1-PowerSeries.X^(t+1) := by
    have he := congrArg (fun q : ℤ[X] => (q:PowerSeries ℤ)) (geom_sum_mul_neg (X:ℤ[X]) (t+1))
    simpa only [stepPoly,Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_one,
      Polynomial.coe_pow,Polynomial.coe_X] using he
  rw [← h,mul_pow,mul_left_comm,← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
    Units.val_inv,mul_one,Polynomial.coe_pow]

theorem binomialTerm (d t j : ℕ) (φ : PowerSeries ℤ) :
    φ * ((-(PowerSeries.X^(t+1)))^j * 1^(d-j) * (d.choose j:PowerSeries ℤ)) =
      PowerSeries.C ((-1:ℤ)^j*(d.choose j:ℤ)) * (φ*PowerSeries.X^((t+1)*j)) := by
  rw [map_mul,map_pow,map_neg,map_one,map_natCast,neg_eq_neg_one_mul,mul_pow,pow_mul]
  ring

-- The alternating binomial sum is the coefficient in a power of
-- 1 + X + ... + X^t. The zero convention handles the omitted terms.
theorem Fcoeff (a b t n : ℕ) (c : ℤ) (hd : 0 < a+b) (hn : (b:ℤ)*t+c=n) :
    F a b c t = boxCoeff (a+b) t n := by
  rw [boxCoeff,← Polynomial.coeff_coe,boxSeries,
    show (1-PowerSeries.X^(t+1):PowerSeries ℤ) = -PowerSeries.X^(t+1)+1 by ring,
    add_pow,mul_sum,map_sum,F]
  refine sum_congr rfl ?_
  intro j _
  rw [binomialTerm,PowerSeries.coeff_C_mul,
    show (a:ℤ)+b = ((a+b:ℕ):ℤ) by omega,chooseNat]
  rw [show ((t:ℤ)+1)*(b-j)+a+c-1 = ((a+b:ℕ):ℤ)-1+n-((t+1)*j:ℕ) by
    push_cast; linear_combination hn]
  rw [starsBars hd]

theorem stepCoeff (t i : ℕ) : (stepPoly t).coeff i = if i ≤ t then 1 else 0 := by
  rw [stepPoly,finsetSum_coeff]
  simp [coeff_X_pow]

theorem stepDegree (t : ℕ) : (stepPoly t).natDegree = t := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ (mem_range.mp hi)
  · simp [stepCoeff]

theorem stepReverse (t : ℕ) : (stepPoly t).reverse = stepPoly t := by
  ext i
  rw [coeff_reverse,stepDegree,stepCoeff,stepCoeff]
  by_cases hi : i ≤ t
  · rw [revAt_le hi,ite_eq_left hi,ite_eq_left (Nat.sub_le _ _)]
  · rw [revAt_eq_self_of_lt (lt_of_not_ge hi)]

theorem reverseBox (d t : ℕ) : (stepPoly t ^ d).reverse = stepPoly t ^ d := by
  induction d with
  | zero => rw [pow_zero,← C_1,reverse_C]
  | succ d ih => rw [pow_succ,reverse_mul_of_domain,ih,stepReverse]

theorem boxSymm {i j : ℕ} (d t : ℕ) (h : i+j=d*t) :
    boxCoeff d t i = boxCoeff d t j := by
  have hi := coeff_reverse (stepPoly t ^ d) i
  rw [reverseBox,natDegree_pow,stepDegree,revAt_le (by omega : i ≤ d*t),
    show d*t-i=j by omega] at hi
  exact hi

theorem boxOver {d t i : ℕ} (h : d*t < i) : boxCoeff d t i = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  rwa [natDegree_pow,stepDegree]

theorem boxLow (d t i : ℕ) (hi : i ≤ t) : boxCoeff d (t+1) i = boxCoeff d t i := by
  have hd : (X:ℤ[X])^(t+1) ∣ stepPoly (t+1)^d - stepPoly t^d := by
    apply dvd_trans _ (sub_dvd_pow_sub_pow (stepPoly (t+1)) (stepPoly t) d)
    rw [stepPoly,stepPoly,sum_range_succ,add_sub_cancel_left]
  obtain ⟨q,hq⟩ := hd
  rw [boxCoeff,boxCoeff,← sub_eq_zero,← coeff_sub,hq,mul_comm,coeff_mul_X_pow',
    ite_eq_right (by omega : ¬t+1 ≤ i)]

noncomputable def overlap (u v t i : ℕ) : ℤ :=
  boxCoeff (u+1) t i * boxCoeff (v+1) t i

-- The two Schubert expressions select the high and low portions of the
-- same coefficient convolution.
theorem upperSchubert (u v t : ℕ) :
    iS u 1 1 v t = ∑ j ∈ range (t * min u v + 1), overlap u v t (t+j) := by
  unfold iS
  apply sum_congr rfl
  intro j hj
  have hv : j ≤ v*t := (Nat.le_of_lt_succ (mem_range.mp hj)).trans
    (by rw [mul_comm v]; exact Nat.mul_le_mul_left _ (min_le_right _ _))
  rw [Fcoeff u 1 t (t+j) j (by omega) (by push_cast;ring),
    Fcoeff 1 v t (v*t-j) (-(j:ℤ)) (by omega) (by rw [Nat.cast_sub hv,Nat.cast_mul]; ring),
    add_comm 1 v,boxSymm (j:=t+j) (v+1) t (by rw [Nat.add_mul];omega)]
  rfl

theorem swapSchubert (u v t : ℕ) : iS u 1 1 v t = iS v 1 1 u t := by
  rw [upperSchubert,upperSchubert,min_comm u v]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

theorem lowerSchubert (u v t : ℕ) :
    iS 1 u v 1 t = ∑ j ∈ range (t+1), overlap u v (t+1) j := by
  rw [iS,min_self,mul_one,← sum_range_reflect (overlap u v (t+1)) (t+1)]
  apply sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Fcoeff 1 u t (u*t+j) j (by omega) (by push_cast;ring),
    Fcoeff v 1 t (t-j) (-(j:ℤ)) (by omega) (by rw [Nat.cast_sub hj'];push_cast;ring),
    add_comm 1 u,boxSymm (j:=t-j) (u+1) t (by rw [Nat.add_mul];omega),
    overlap,Nat.add_sub_cancel,boxLow _ _ _ (Nat.sub_le _ _),boxLow _ _ _ (Nat.sub_le _ _)]

theorem wholeUniform (u v t : ℕ) :
    iU (u+1) ((u+1)+(v+1)) t =
      ∑ j ∈ range (t+(t*min u v+1)), overlap u v t j := by
  rw [iU,Nat.add_sub_cancel_left,Fcoeff (v+1) (u+1) t ((u+1)*t) 0 (by omega)
    (by push_cast;ring),boxCoeff,pow_add,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (stepPoly t ^ (v+1)).coeff i * (stepPoly t ^ (u+1)).coeff j)]
  have he : t+(t*min u v+1) = min ((u+1)*t) ((v+1)*t) + 1 := by
    rw [← Nat.mul_min_mul_left,Nat.add_mul,Nat.add_mul,mul_comm t u,mul_comm t v]
    omega
  rw [he]
  apply Eq.trans (b:=∑ j ∈ range ((u+1)*t+1), overlap u v t j)
  · apply sum_congr rfl
    intro i hi
    change boxCoeff (v+1) t i * boxCoeff (u+1) t ((u+1)*t-i) = _
    rw [boxSymm (j:=i) (u+1) t (by rw [mem_range] at hi;omega),overlap,mul_comm]
  · symm
    apply sum_subset (range_mono (by omega))
    intro j hj hj'
    rw [mem_range] at hj hj'
    rw [overlap,boxOver (by omega : (v+1)*t<j),mul_zero]

theorem prove_claim_6 : Audit.A7309.claim_6 := by
  intro k n t hk hn ht
  obtain ⟨u,rfl⟩ : ∃ u, k=u+1 := ⟨k-1,by omega⟩
  obtain ⟨v,rfl⟩ : ∃ v, n=(u+1)+(v+1) := ⟨n-(u+1)-1,by omega⟩
  obtain ⟨w,rfl⟩ : ∃ w, t=w+1 := ⟨t-1,by omega⟩
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel,Nat.add_sub_cancel]
  refine ⟨swapSchubert _ _ _,?_⟩
  rw [swapSchubert v u,upperSchubert,wholeUniform,lowerSchubert,Nat.add_sub_cancel,
    sum_range_add (overlap u v (w+1)) (w+1) ((w+1)*min u v+1),add_sub_cancel_left]

variable {a b t m n : ℕ} {x y c : List ℤ} {σ τ : List ℕ}

def stepsOK (a b t : ℕ) (x : List ℤ) : Prop :=
  ∀ z ∈ x, -((b:ℤ)*t) ≤ z ∧ z ≤ (a:ℤ)*t

structure Piece (a b t : ℕ) (x : List ℤ) : Prop where
  ne : x ≠ []
  sum : x.sum = 0
  nn : listCumulNonneg x
  last : x.getLast? ≠ some 0
  steps : stepsOK a b t x

theorem Piece.size (h : Piece a b t x) : 2 ≤ x.length := by
  rcases x with _|⟨u,_|⟨v,z⟩⟩
  · exact (h.ne rfl).elim
  · have e := h.sum
    simp only [List.sum_singleton] at e
    exact (h.last (by simp [e])).elim
  · simp

theorem stepsSum (h : stepsOK a b t x) :
    -((x.length:ℤ)*b*t) ≤ x.sum ∧ x.sum ≤ (x.length:ℤ)*a*t := by
  induction x with
  | nil => simp
  | cons v x ih =>
    have hv := h v List.mem_cons_self
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [List.sum_cons,List.length_cons]
    push_cast
    constructor <;> linarith

theorem cumulPath (h : IsSchubertPathF n a b t x) (hc : listCumulNonneg x) :
    IsSchubertPathC n a b t x := by
  refine ⟨h.1,h.2.1,hc,?_⟩
  intro i z hz
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hz
  have hval := h.2.2 _ (List.getElem_mem hi)
  have hpre := (stepsSum (a:=a) (b:=b) (t:=t) (x:=x.take i)
    (fun _ hv => h.2.2 _ (List.mem_of_mem_take hv))).2
  have hpost := (stepsSum (a:=a) (b:=b) (t:=t) (x:=x.drop (i+1))
    (fun _ hv => h.2.2 _ (List.mem_of_mem_drop hv))).1
  rw [List.length_take,min_eq_left hi.le] at hpre
  rw [List.length_drop,h.1] at hpost
  have hp := hc (i+1)
  have hs := x.sum_take_add_sum_drop (i+1)
  rw [List.take_succ_eq_append_getElem hi,List.sum_append,List.sum_singleton] at hp hs
  rw [h.2.1] at hs
  constructor
  · rcases le_total b (i*a) with h'|h'
    · rw [min_eq_left h',mul_comm];exact hval.1
    · rw [min_eq_right h',Nat.cast_mul];linarith
  · rcases le_total a ((n-(i+1))*b) with h'|h'
    · rw [min_eq_left h',mul_comm];exact hval.2
    · rw [min_eq_right h',Nat.cast_mul];linarith [hc i]

theorem pieceIff (hm : 0 < m) :
    x ∈ CbarList a b t m ↔ x.length=m ∧ Piece a b t x := by
  classical
  rw [CbarList,mem_filter]
  constructor
  · rintro ⟨he,hx,hl⟩
    refine ⟨hx.1,⟨List.length_pos_iff.mp (hx.1.symm ▸ hm),hx.2.1,hx.2.2.1,hl,?_⟩⟩
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    intro z hz
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    have h := mem_Icc.mp (Fintype.mem_piFinset.mp hf j)
    rw [mul_comm (t:ℤ),mul_comm (t:ℤ)] at h
    exact h
  · rintro ⟨rfl,hx⟩
    refine ⟨mem_image.mpr ⟨x.get,?_,List.ofFn_get _⟩,
      cumulPath ⟨rfl,hx.sum,hx.steps⟩ hx.nn,hx.last⟩
    apply Fintype.mem_piFinset.mpr
    intro j
    rw [mem_Icc,mul_comm (t:ℤ),mul_comm (t:ℤ)]
    exact hx.steps _ (List.get_mem _ _)

theorem Piece.join (hx : Piece a b t x) (hy : Piece a b t y) : Piece a b t (x++y) := by
  refine ⟨by simp [hx.ne],by rw [List.sum_append,hx.sum,hy.sum,add_zero],?_,
    by rw [List.getLast?_append_of_ne_nil _ hy.ne];exact hy.last,?_⟩
  · intro j
    by_cases h : j ≤ x.length
    · rw [List.take_append_of_le_length h];exact hx.nn j
    rw [List.take_append,List.take_of_length_le (by omega : x.length ≤ j),
      List.sum_append,hx.sum,zero_add]
    exact hy.nn _
  · intro z hz
    exact (List.mem_append.mp hz).elim (hx.steps z) (hy.steps z)

open scoped Classical

def decomposed (a b t : ℕ) (σ : List ℕ) (L : List (List ℤ)) : Prop :=
  L.map List.length = σ ∧ ∀ x ∈ L, Piece a b t x

def matchesPath (a b t : ℕ) (c : List ℤ) (σ : List ℕ) (j : ℕ) : Prop :=
  ∃ L, decomposed a b t σ L ∧ L.flatten.rotate j = c

theorem piecesUnique {L M : List (List ℤ)} (h : L.map List.length = M.map List.length)
    (hf : L.flatten = M.flatten) : L=M := by
  induction L generalizing M with
  | nil => simpa using h.symm
  | cons x xs ih =>
    cases M with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at h
      obtain ⟨hx,hy⟩ := List.append_inj (by simpa only [List.flatten_cons] using hf :
        x ++ xs.flatten = y ++ ys.flatten) h.1
      exact congrArg₂ List.cons hx (ih h.2 hy)

theorem tuplePieces (hσ : ∀ r ∈ σ, 2 ≤ r) (w : Fin σ.length → List ℤ) :
    w ∈ CbarTuple a b t σ ↔ decomposed a b t σ (List.ofFn w) := by
  rw [CbarTuple,Fintype.mem_piFinset]
  have ht (i : Fin σ.length) : 0 < σ.get i :=
    lt_of_lt_of_le (by decide : 0 < 2) (hσ _ (List.get_mem _ _))
  constructor
  · intro h
    have he (i) := (pieceIff (ht i)).mp (h i)
    constructor
    · rw [List.map_ofFn,show List.length ∘ w = σ.get from funext (fun i => (he i).1)]
      exact List.ofFn_get _
    · intro z hz
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      exact (he i).2
  · rintro ⟨h₁,h₂⟩ i
    apply (pieceIff (ht i)).mpr
    rw [List.map_ofFn] at h₁
    have he := List.ofFn_injective (h₁.trans (List.ofFn_get σ).symm)
    exact ⟨congrFun he i,h₂ _ (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩

theorem matchTuple (hσ : ∀ r ∈ σ, 2 ≤ r) (j : ℕ) :
    matchesPath a b t c σ j ↔ ∃ w ∈ CbarTuple a b t σ, (tuplePath w).rotate j = c := by
  constructor
  · rintro ⟨L,hL,e⟩
    have hl : L.length = σ.length := by simpa using congrArg List.length hL.1
    let w (i : Fin σ.length) := L.get (Fin.cast hl.symm i)
    have hw : List.ofFn w = L := by
      apply List.ext_getElem
      · simp [hl]
      · intro i h h'
        rw [List.getElem_ofFn]
        rfl
    refine ⟨w,(tuplePieces hσ w).mpr (by rwa [hw]),?_⟩
    rwa [tuplePath,hw]
  · rintro ⟨w,hw,e⟩
    exact ⟨_,(tuplePieces hσ w).mp hw,e⟩

noncomputable def indicatorHit (a b t : ℕ) (c : List ℤ) (σ : List ℕ) (j : ℕ) : ℤ :=
  if matchesPath a b t c σ j then 1 else 0

theorem appearancesEq (hσ : ∀ r ∈ σ, 2 ≤ r) (m : ℕ) :
    appearancesIn m (CbarTuple a b t σ) c =
      ∑ j ∈ range m, indicatorHit a b t c σ j := by
  rw [appearancesIn,sum_comm]
  apply sum_congr rfl
  intro j _
  rw [indicatorHit]
  split
  next h =>
    obtain ⟨w,hw,e⟩ := (matchTuple hσ j).mp h
    rw [sum_eq_single_of_mem w hw,ite_eq_left e]
    intro v hv hn
    apply ite_eq_right
    intro he
    apply hn
    apply List.ofFn_injective
    exact piecesUnique (((tuplePieces hσ v).mp hv).1.trans ((tuplePieces hσ w).mp hw).1.symm)
      (List.rotate_injective j (he.trans e.symm))
  next h =>
    apply sum_eq_zero
    intro w hw
    exact ite_eq_right fun he => h ((matchTuple hσ j).mpr ⟨w,hw,he⟩)

def orbitShapes (σ : List ℕ) := (range (leastPeriod σ)).image (fun i => σ.rotate i)

theorem leastFacts (h : σ ≠ []) :
    0 < leastPeriod σ ∧ leastPeriod σ ≤ σ.length ∧ σ.rotate (leastPeriod σ) = σ ∧
    ∀ p, 0 < p → p ≤ σ.length → σ.rotate p = σ → leastPeriod σ ≤ p := by
  let s := (List.range (σ.length+1)).filter (fun p => decide (1 ≤ p ∧ σ.rotate p = σ))
  have hm (i : ℕ) : i ∈ s ↔ i ≤ σ.length ∧ 0 < i ∧ σ.rotate i = σ := by
    simp only [s,List.mem_filter,List.mem_range,decide_eq_true_eq,Nat.lt_succ_iff]
    rfl
  have hl : σ.length ∈ s := (hm _).mpr ⟨le_rfl,List.length_pos_iff.mpr h,σ.rotate_length⟩
  have hs : s.Pairwise (· ≤ ·) := List.pairwise_le_range.filter _
  change 0 < s.headD 0 ∧ s.headD 0 ≤ σ.length ∧ σ.rotate (s.headD 0) = σ ∧
    ∀ p, 0 < p → p ≤ σ.length → σ.rotate p = σ → s.headD 0 ≤ p
  have ht : s.headD 0 ∈ s := by
    cases he : s with
    | nil => simp [he] at hl
    | cons => simp
  obtain ⟨hb,hp,he⟩ := (hm _).mp ht
  refine ⟨hp,hb,he,?_⟩
  intro i hi hi' hr
  have hx := (hm i).mpr ⟨hi',hi,hr⟩
  cases eq : s with
  | nil => simp [eq] at hx
  | cons j js =>
    rw [eq,List.mem_cons] at hx
    rw [eq,List.pairwise_cons] at hs
    exact hx.elim (fun h => h.ge) (hs.1 _)

theorem rotationInjective (h : σ ≠ []) :
    Set.InjOn (fun i => σ.rotate i) ↑(range (leastPeriod σ)) := by
  obtain ⟨_,hl,_,hm⟩ := leastFacts h
  have aux (i j : ℕ) (hh : i < j) (hj : j < leastPeriod σ) (he : σ.rotate i = σ.rotate j) :
      False := by
    have ht : σ.rotate (j-i) = σ := by
      apply List.rotate_injective i
      simp only [List.rotate_rotate,Nat.sub_add_cancel hh.le]
      exact he.symm
    have := hm (j-i) (by omega) (by omega) ht
    omega
  intro i hi j hj he
  rw [mem_coe,mem_range] at hi hj
  exact le_antisymm (le_of_not_gt (fun h => aux j i h hi he.symm))
    (le_of_not_gt fun h => aux i j h hj he)

theorem orbitMember (h : σ ≠ []) (j : ℕ) : σ.rotate j ∈ orbitShapes σ := by
  obtain ⟨hp,_,he,_⟩ := leastFacts h
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j < leastPeriod σ
    · exact mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩
    have hx := ih (j-leastPeriod σ) (by omega)
    have hh := List.rotate_rotate σ (leastPeriod σ) (j-leastPeriod σ)
    rw [he,Nat.add_sub_of_le (by omega : leastPeriod σ ≤ j)] at hh
    rwa [hh] at hx

theorem flattenShift (L : List (List ℤ)) {i : ℕ} (hi : i ≤ L.length) :
    (L.rotate i).flatten = L.flatten.rotate ((L.map List.length).take i).sum := by
  have ht : L.flatten = (L.take i).flatten ++ (L.drop i).flatten :=
    (List.flatten_append.symm.trans (congrArg List.flatten (List.take_append_drop i L))).symm
  rw [List.rotate_eq_drop_append_take hi,List.flatten_append,ht,
    ← List.map_take,← List.length_flatten,List.rotate_append_length_eq]

theorem matchShift {i : ℕ} (hi : i ≤ σ.length) (j : ℕ) :
    matchesPath a b t c σ ((σ.take i).sum+j) ↔ matchesPath a b t c (σ.rotate i) j := by
  constructor
  · rintro ⟨L,⟨hl,hp⟩,he⟩
    have hL : i ≤ L.length := by rw [← hl,List.length_map] at hi;exact hi
    refine ⟨L.rotate i,⟨by rw [List.map_rotate,hl],fun _ hz => hp _ (List.mem_rotate.mp hz)⟩,?_⟩
    rwa [flattenShift L hL,hl,List.rotate_rotate]
  · rintro ⟨L,⟨hl,hp⟩,he⟩
    let M := L.rotate (L.length-i%L.length)
    have hm : M.rotate i = L := List.rotate_eq_iff.mpr rfl
    have hm' : M.map List.length = σ := by
      apply List.rotate_injective i
      change (M.map List.length).rotate i = σ.rotate i
      rw [← List.map_rotate,hm,hl]
    refine ⟨M,⟨hm',fun _ hz => hp _ (List.mem_rotate.mp hz)⟩,?_⟩
    have hv : i ≤ M.length := by rw [← hm',List.length_map] at hi;exact hi
    rwa [← hm',← List.rotate_rotate,← flattenShift M hv,hm]

noncomputable def offsetCount (a b t : ℕ) (c : List ℤ) (σ : List ℕ) :=
  ∑ j ∈ range (σ.headD 0), indicatorHit a b t c σ j

theorem shiftsByPart {i : ℕ} (hi : i ≤ σ.length) :
    (∑ j ∈ range (σ.take i).sum, indicatorHit a b t c σ j) =
      ∑ k ∈ range i, offsetCount a b t c (σ.rotate k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : i < σ.length := hi
    rw [List.take_succ_eq_append_getElem h,List.sum_append,List.sum_singleton,
      sum_range_add,ih h.le,sum_range_succ]
    refine congrArg₂ (·+·) rfl ?_
    rw [offsetCount,List.headD_eq_head?_getD,List.head?_rotate h,List.getElem?_eq_getElem h]
    apply sum_congr rfl
    intro j _
    simp only [indicatorHit,matchShift h.le]

variable {Γ : Finset (List ℕ)}

def allShapes (n : ℕ) (Γ : Finset (List ℕ)) := insert [n] (Γ.biUnion orbitShapes)
def altSign (σ : List ℕ) : ℤ := (-1)^(σ.length-1)

theorem gammaLarge (h : IsGammaSet n Γ) (hs : σ ∈ Γ.biUnion orbitShapes) :
    σ.sum=n ∧ 2 ≤ σ.length ∧ ∀ x ∈ σ, 2 ≤ x := by
  obtain ⟨τ,ht,he⟩ := mem_biUnion.mp hs
  obtain ⟨k,_,rfl⟩ := mem_image.mp he
  rw [List.length_rotate,List.sum_rotate]
  exact ⟨(h.1 τ ht).1,(h.1 τ ht).2.1,fun _ hx => (h.1 τ ht).2.2 _ (List.mem_rotate.mp hx)⟩

theorem shapeMem (hn : 2 ≤ n) (h : IsGammaSet n Γ) :
    σ ∈ allShapes n Γ ↔ σ.sum=n ∧ σ ≠ [] ∧ ∀ x ∈ σ, 2 ≤ x := by
  rw [allShapes,mem_insert]
  constructor
  · rintro (h'|h')
    · subst σ; simp [hn]
    obtain ⟨ha,hb,hc⟩ := gammaLarge h h'
    exact ⟨ha,List.length_pos_iff.mp (by omega),hc⟩
  · rintro ⟨ha,hb,hc⟩
    by_cases hl : 2 ≤ σ.length
    · obtain ⟨τ,ht,k,rfl⟩ := h.2.2 σ ha hl hc
      have he : τ ≠ [] := List.length_pos_iff.mp (by have := (h.1 τ ht).2.1;omega)
      exact Or.inr (mem_biUnion.mpr ⟨τ,ht,orbitMember he k⟩)
    left
    rcases σ with _|⟨u,_|⟨v,l⟩⟩
    · contradiction
    · simpa using ha
    · simp at hl

theorem disjointShapes (h : IsGammaSet n Γ) :
    (↑Γ : Set (List ℕ)).PairwiseDisjoint orbitShapes := by
  intro σ hs τ ht hne
  apply disjoint_left.mpr
  intro l hl hl'
  obtain ⟨i,_,rfl⟩ := mem_image.mp hl
  obtain ⟨j,_,he⟩ := mem_image.mp hl'
  apply hne
  apply h.2.1 _ hs _ ht
  have e := List.rotate_eq_iff.mp he
  rw [List.rotate_rotate] at e
  exact ⟨_,e.symm⟩

theorem normalizeCount (hn : 2 ≤ n) (h : IsGammaSet n Γ) :
    jiheCount a b t n Γ c =
      ∑ σ ∈ allShapes n Γ, altSign σ * offsetCount a b t c σ := by
  have hl : [n] ∉ Γ.biUnion orbitShapes := by
    intro h'
    have := (gammaLarge h h').2.1
    simp at this
  rw [jiheCount,allShapes,sum_insert hl,sum_biUnion (disjointShapes h)]
  refine congrArg₂ (·+·) ?_ (sum_congr rfl ?_)
  · rw [appearancesEq (σ:=[n]) (by simp [hn])]
    simp [altSign,offsetCount]
  · intro σ hs
    obtain ⟨_,h₁,h₂⟩ := h.1 σ hs
    have he : σ ≠ [] := List.length_pos_iff.mp (by omega)
    rw [appearancesEq h₂,periodSum,shiftsByPart (leastFacts he).2.1,orbitShapes,
      sum_image (rotationInjective he),mul_sum]
    exact sum_congr rfl fun i _ => by simp only [altSign,List.length_rotate]

noncomputable def properOffsets (a b t : ℕ) (c : List ℤ) (σ : List ℕ) :=
  (range (σ.headD 0)).filter (fun j => 0 < j ∧ matchesPath a b t c σ j)

theorem splitOffsets (h : 0 < σ.headD 0) :
    altSign σ * offsetCount a b t c σ =
    (if matchesPath a b t c σ 0 then altSign σ else 0) +
      ∑ _j ∈ properOffsets a b t c σ, altSign σ := by
  rw [offsetCount,mul_sum,← add_sum_erase _ _ (mem_range.mpr h),
    properOffsets,sum_filter]
  have hz : (if 0 < 0 ∧ matchesPath a b t c σ 0 then altSign σ else 0) = 0 := by simp
  rw [← add_sum_erase _ (fun j => if 0 < j ∧ matchesPath a b t c σ j then altSign σ else 0)
    (mem_range.mpr h),hz,zero_add]
  refine congrArg₂ (·+·) (by simp [indicatorHit]) (sum_congr rfl ?_)
  intro j hj
  have hh : 0 < j := Nat.pos_of_ne_zero (mem_erase.mp hj).1
  simp [indicatorHit,hh]

theorem cumulLeft (h : listCumulNonneg (x++y)) : listCumulNonneg x := by
  intro j
  have hh := h (min j x.length)
  rw [List.take_append_of_le_length (min_le_right _ _)] at hh
  by_cases hj : j ≤ x.length
  · rwa [min_eq_left hj] at hh
  rw [min_eq_right (by omega : x.length ≤ j),List.take_length] at hh
  rwa [List.take_of_length_le (by omega : x.length ≤ j)]

theorem cutPieces {v : List ℤ} (hx : x ≠ []) (hy : y ≠ [])
    (h : Piece a b t (x++y)) (h' : Piece a b t (y++v++x)) :
    Piece a b t x ∧ Piece a b t y := by
  have h₁ := cumulLeft h.nn
  have h₂ := cumulLeft (cumulLeft h'.nn)
  have hx' := h₁ x.length
  have hy' := h₂ y.length
  rw [List.take_length] at hx' hy'
  have hs := h.sum
  rw [List.sum_append] at hs
  have hm := h'.last
  rw [List.getLast?_append_of_ne_nil _ hx] at hm
  have hn := h.last
  rw [List.getLast?_append_of_ne_nil _ hy] at hn
  exact ⟨⟨hx,by omega,h₁,hm,fun z hz => h.steps z (List.mem_append_left _ hz)⟩,
    ⟨hy,by omega,h₂,hn,fun z hz => h.steps z (List.mem_append_right _ hz)⟩⟩

theorem unsnoc {U : Type} {l : List U} (h : l ≠ []) : ∃ s x, l = s ++ [x] :=
  ⟨l.dropLast,l.getLast h,(List.dropLast_append_getLast h).symm⟩

-- A positive offset cuts the first block into the last and first
-- pieces of a linear decomposition. Both are genuine return paths.
theorem cutMatch {r j : ℕ} (hc : Piece a b t c) (hj : 0<j) (hr : j<r)
    (hm : matchesPath a b t c (r::σ) j) :
    matchesPath a b t c ((r-j)::(σ++[j])) 0 := by
  obtain ⟨L,⟨he,hp⟩,hf⟩ := hm
  rcases L with _|⟨x,L⟩
  · simp at he
  obtain ⟨hx,hs⟩ := List.cons.inj he
  have hl : (x.take j).length = j := by rw [List.length_take,min_eq_left (by omega)]
  have hl' : (x.drop j).length = r-j := by rw [List.length_drop,hx]
  have he' : (x.drop j ++ L.flatten) ++ x.take j = c := by
    have hh : (x.take j ++ (x.drop j ++ L.flatten)) = (x::L).flatten := by
      rw [← List.append_assoc,List.take_append_drop,List.flatten_cons]
    rw [← hl,← hh,List.rotate_append_length_eq] at hf
    exact hf
  have hcut := cutPieces (x:=x.take j) (y:=x.drop j) (v:=L.flatten)
    (List.length_pos_iff.mp (by omega)) (List.length_pos_iff.mp (by omega))
    (by rw [List.take_append_drop];exact hp x List.mem_cons_self) (he' ▸ hc : Piece a b t _)
  refine ⟨x.drop j :: (L ++ [x.take j]),⟨?_,?_⟩,?_⟩
  · simp [hs,hl,hl']
  · intro z hz
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|hz|rfl
    · exact hcut.2
    · exact hp _ (List.mem_cons_of_mem _ hz)
    · exact hcut.1
  · simpa [List.flatten_append,List.append_assoc] using he'

theorem glueMatch {r j : ℕ} (hm : matchesPath a b t c (r::(σ++[j])) 0) :
    matchesPath a b t c ((r+j)::σ) j := by
  obtain ⟨L,⟨he,hp⟩,hf⟩ := hm
  rcases L with _|⟨y,L⟩
  · simp at he
  obtain ⟨hy,hs⟩ := List.cons.inj he
  obtain ⟨M,x,rfl⟩ := unsnoc (show L ≠ [] by intro h; simp [h] at hs)
  rw [List.map_append,List.map_singleton,List.append_singleton_inj] at hs
  have hx := hp x (by simp)
  have hy' := hp y List.mem_cons_self
  refine ⟨(x++y)::M,⟨?_,?_⟩,?_⟩
  · simp [hs.1,hs.2,hy,Nat.add_comm]
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hx.join hy'
    · exact hp _ (by simp [hz])
  · rw [List.flatten_cons,List.append_assoc,← hs.2,List.rotate_append_length_eq]
    simpa [List.flatten_append,List.append_assoc] using hf

theorem matchedShape {j : ℕ} (h : matchesPath a b t c σ j) :
    σ.sum=c.length ∧ ∀ i ∈ σ, 2 ≤ i := by
  obtain ⟨L,⟨rfl,hL⟩,rfl⟩ := h
  refine ⟨by rw [List.length_rotate,List.length_flatten],?_⟩
  intro i hi
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
  exact (hL _ hz).size

def splitShape (σ : List ℕ) (j : ℕ) : List ℕ :=
  match σ with
  | [] => []
  | r::τ => (r-j)::(τ++[j])

noncomputable def straight (a b t : ℕ) (c : List ℤ) (S : Finset (List ℕ)) :=
  S.filter (fun σ => matchesPath a b t c σ 0)

theorem fromMatch (hn : 2 ≤ n) (h : IsGammaSet n Γ) (hc : c.length=n)
    {j : ℕ} (he : σ ≠ []) (hm : matchesPath a b t c σ j) : σ ∈ allShapes n Γ := by
  obtain ⟨h₁,h₂⟩ := matchedShape hm
  exact (shapeMem hn h).mpr ⟨h₁.trans hc,he,h₂⟩

theorem properInfo {S : Finset (List ℕ)} {j : ℕ}
    (h : (⟨σ,j⟩ : Σ _ : List ℕ, ℕ) ∈ S.sigma (properOffsets a b t c)) :
    0 < j ∧ j < σ.headD 0 ∧ matchesPath a b t c σ j := by
  obtain ⟨hj,hp,hm⟩ := mem_filter.mp (mem_sigma.mp h).2
  exact ⟨hp,mem_range.mp hj,hm⟩

-- Pair a positive offset with its split linear composition. The inverse
-- glues the last and first pieces. The number of parts changes by one.
theorem offsetCancel (hn : 2 ≤ n) (h : IsGammaSet n Γ) (hc : c.length=n)
    (hp : Piece a b t c) :
    (∑ z ∈ (allShapes n Γ).sigma (properOffsets a b t c), altSign z.1) =
      ∑ σ ∈ (straight a b t c (allShapes n Γ)).erase [n], -altSign σ := by
  apply sum_bij (fun z _ => splitShape z.1 z.2)
  · rintro ⟨σ,j⟩ hz
    obtain ⟨hj,hr,hm⟩ := properInfo hz
    rcases σ with _|⟨r,τ⟩
    · simp at hr
    have hh := cutMatch hp hj hr hm
    exact mem_erase.mpr ⟨by simp [splitShape],mem_filter.mpr ⟨fromMatch hn h hc (by simp [splitShape]) hh,hh⟩⟩
  · rintro ⟨σ,i⟩ hs ⟨τ,j⟩ ht he
    obtain ⟨_,hi,_⟩ := properInfo hs
    obtain ⟨_,hj,_⟩ := properInfo ht
    rcases σ with _|⟨r,σ⟩
    · simp at hi
    rcases τ with _|⟨s,τ⟩
    · simp at hj
    simp only [splitShape,List.cons.injEq,List.append_singleton_inj] at he
    simp only [List.headD_cons] at hi hj
    obtain ⟨he,rfl,rfl⟩ := he
    have : r=s := by omega
    subst s
    rfl
  · intro τ ht
    obtain ⟨hne,ht⟩ := mem_erase.mp ht
    obtain ⟨hs,hm⟩ := mem_filter.mp ht
    obtain ⟨he,hn',hh⟩ := (shapeMem hn h).mp hs
    obtain ⟨r,L,rfl⟩ := List.exists_cons_of_ne_nil hn'
    have hL : L ≠ [] := by intro hz;subst L;simp at he;exact hne (by rw [he])
    obtain ⟨σ,j,rfl⟩ := unsnoc hL
    have hr : 2 ≤ r := hh _ List.mem_cons_self
    have hj : 2 ≤ j := hh _ (by simp)
    have hg := glueMatch hm
    refine ⟨⟨(r+j)::σ,j⟩,mem_sigma.mpr ⟨fromMatch hn h hc (by simp) hg,?_⟩,?_⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (show j < r+j by omega),show 0 < j by omega,hg⟩
    · simp [splitShape]
  · rintro ⟨σ,j⟩ hz
    have hr := (properInfo hz).2.1
    rcases σ with _|⟨r,τ⟩
    · simp at hr
    simp [splitShape,altSign,pow_succ]

theorem prove_claim_9 : Audit.A7309.claim_9 := by
  intro n a b t Γ c h hΓ hc hnn hl
  have hp : Piece a b t c :=
    ⟨List.length_pos_iff.mp (by rw [hc.1];exact h),hc.2.1,hnn,hl,hc.2.2⟩
  have hn : 2 ≤ n := hp.size.trans_eq hc.1
  let S := allShapes n Γ
  have hpos (σ : List ℕ) (hs : σ ∈ S) : 0 < σ.headD 0 := by
    obtain ⟨_,he,hx⟩ := (shapeMem hn hΓ).mp hs
    obtain ⟨x,y,rfl⟩ := List.exists_cons_of_ne_nil he
    exact lt_of_lt_of_le (by decide : 0 < 2) (hx _ List.mem_cons_self)
  have hsingle : [n] ∈ straight a b t c S := by
    refine mem_filter.mpr ⟨mem_insert_self _ _,[c],⟨by simp [hc.1],?_⟩,by simp⟩
    simpa using hp
  rw [normalizeCount hn hΓ]
  rw [sum_congr rfl (fun σ hs => splitOffsets (a:=a) (b:=b) (t:=t) (c:=c) (hpos σ hs)),
    sum_add_distrib,← sum_filter,sum_sigma',offsetCancel hn hΓ hc.1 hp,sum_neg_distrib]
  change (∑ σ ∈ straight a b t c S, altSign σ) + _ = _
  rw [← add_sum_erase _ altSign hsingle,add_assoc,add_neg_cancel,add_zero]
  simp [altSign]

-- Cut at the first minimum of the sums, including the empty sum.
theorem chooseCut (x : List ℤ) :
    ∃ j ≤ x.length, (∀ i, (x.take j).sum ≤ (x.take i).sum) ∧
      ∀ i < j, (x.take j).sum < (x.take i).sum := by
  let p (j : ℕ) := j ≤ x.length ∧ ∀ i, (x.take j).sum ≤ (x.take i).sum
  have he : ∃ j, p j := by
    obtain ⟨j,hj,hm⟩ := exists_min_image (range (x.length+1)) (fun i => (x.take i).sum)
      ⟨0,mem_range.mpr (by omega)⟩
    refine ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),?_⟩
    intro i
    by_cases hi : i ≤ x.length
    · exact hm i (mem_range.mpr (by omega))
    rw [List.take_of_length_le (le_of_not_ge hi)]
    simpa using hm x.length (mem_range.mpr (by omega))
  obtain ⟨hj,hm⟩ := Nat.find_spec he
  refine ⟨Nat.find he,hj,hm,?_⟩
  intro i hi
  by_contra! hf
  exact (not_le.mpr hi) (Nat.find_min' he ⟨hi.le.trans hj,fun u => hf.trans (hm u)⟩)

theorem nonnegByCut (hs : x.sum = 0) {j : ℕ} (hj : j ≤ x.length)
    (hm : ∀ i, (x.take j).sum ≤ (x.take i).sum) : listCumulNonneg (x.rotate j) := by
  intro i
  rw [List.rotate_eq_drop_append_take hj]
  by_cases hi : i ≤ (x.drop j).length
  · rw [List.take_append_of_le_length hi]
    have hh := hm (j+i)
    rw [List.take_add,List.sum_append] at hh
    linarith
  rw [List.take_append,List.take_of_length_le (le_of_not_ge hi),List.sum_append,List.take_take]
  have h := x.sum_take_add_sum_drop j
  rw [hs] at h
  linarith [hm (min (i-(x.drop j).length) j)]

theorem prove_claim_3 : Audit.A7309.claim_3 := by
  intro n a b t x hx
  obtain ⟨j,hj,hm,_⟩ := chooseCut x
  exact ⟨j,nonnegByCut hx.2.1 hj hm⟩

theorem rotateF (h : IsSchubertPathF n a b t x) (j : ℕ) : IsSchubertPathF n a b t (x.rotate j) :=
  ⟨(List.length_rotate _ _).trans h.1,(List.sum_rotate _ _).trans h.2.1,
    fun _ hz => h.2.2 _ (List.mem_rotate.mp hz)⟩

theorem prove_claim_4 : Audit.A7309.claim_4 := by
  intro n a b t x
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := prove_claim_3 _ _ _ _ _ hx
    exact ⟨_,cumulPath (rotateF hx j) hj,_,List.rotate_eq_iff.mp rfl⟩
  rintro ⟨c,hc,j,rfl⟩
  apply rotateF
  refine ⟨hc.1,hc.2.1,?_⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
  obtain ⟨hl,hu⟩ := hc.2.2.2 i _ (List.getElem?_eq_getElem hi)
  rw [mul_comm (a:ℤ),mul_comm (b:ℤ)]
  constructor
  · exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (min_le_left _ _)) (by positivity))) hl
  · exact hu.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left _ _)) (by positivity))

theorem nonzeroCut (h : ¬ listCumulNonneg x) {j : ℕ} (hj : j ≤ x.length)
    (hm : ∀ i, (x.take j).sum ≤ (x.take i).sum)
    (hl : ∀ i < j, (x.take j).sum < (x.take i).sum) : (x.rotate j).getLast? ≠ some 0 := by
  cases j with
  | zero => exact (h (fun i => by simpa using hm i)).elim
  | succ j =>
    have ha := hl j (Nat.lt_succ_self j)
    have hu : j < x.length := hj
    rw [List.take_succ_eq_append_getElem hu,List.sum_append,List.sum_singleton] at ha
    rw [List.rotate_eq_drop_append_take hj,List.take_succ_eq_append_getElem hu,
      ← List.append_assoc,List.getLast?_concat]
    exact fun e => by have := Option.some.inj e;omega

-- Rotating c translates the hits. Every shape is counted over one full
-- period, so each such translation preserves that shape's contribution.
theorem countRotate (h : σ ≠ []) (hs : ∀ r ∈ σ, 2 ≤ r) (u : ℕ) :
    appearancesIn (periodSum σ) (CbarTuple a b t σ) (c.rotate u) =
      appearancesIn (periodSum σ) (CbarTuple a b t σ) c := by
  let f := indicatorHit a b t (c.rotate u) σ
  have hshift (i : ℕ) : f (u+i) = indicatorHit a b t c σ i := by
    have hi : matchesPath a b t (c.rotate u) σ (u+i) ↔ matchesPath a b t c σ i := by
      rw [add_comm]
      constructor
      · rintro ⟨L,hL,he⟩
        rw [← List.rotate_rotate] at he
        exact ⟨L,hL,List.rotate_injective _ he⟩
      · rintro ⟨L,hL,he⟩
        exact ⟨L,hL,by rw [← List.rotate_rotate,he]⟩
    simp only [f,indicatorHit,hi]
  obtain ⟨_,hl,he,_⟩ := leastFacts h
  have hper (i : ℕ) : f (periodSum σ+i) = f i := by
    simp only [f,indicatorHit,periodSum,matchShift hl,he]
  have hsum := sum_range_add f (periodSum σ) u
  rw [add_comm (periodSum σ) u,sum_range_add,sum_congr rfl (fun i _ => hper i),
    sum_congr rfl (fun i _ => hshift i)] at hsum
  rw [appearancesEq hs,appearancesEq hs]
  exact add_right_cancel ((add_comm _ _).trans hsum).symm

theorem countAllRotate (hn : 2 ≤ n) (h : IsGammaSet n Γ) (u : ℕ) :
    jiheCount a b t n Γ (c.rotate u) = jiheCount a b t n Γ c := by
  rw [jiheCount,jiheCount]
  refine congrArg₂ (·+·) ?_ (sum_congr rfl ?_)
  · have hper : periodSum [n] = n := by
      have hh := leastFacts (by simp : [n] ≠ [])
      have hx : leastPeriod [n] = 1 := by simp at hh;omega
      simp [periodSum,hx]
    simpa only [hper] using countRotate (a:=a) (b:=b) (t:=t) (c:=c)
      (by simp : [n] ≠ []) (by simp [hn]) u
  · intro σ hs
    obtain ⟨_,hl,hp⟩ := h.1 σ hs
    rw [countRotate (List.length_pos_iff.mp (by omega : 0 < σ.length)) hp u]

theorem prove_claim_10 : Audit.A7309.claim_10 := by
  intro n a b t Γ c hn hΓ hc hneg
  obtain ⟨j,hj,hm,hl⟩ := chooseCut c
  have hf := rotateF hc j
  have hp : Piece a b t (c.rotate j) :=
    ⟨List.length_pos_iff.mp (by rw [hf.1];exact hn),hf.2.1,nonnegByCut hc.2.1 hj hm,
      nonzeroCut hneg hj hm hl,hf.2.2⟩
  rw [← countAllRotate (hp.size.trans_eq hf.1) hΓ j]
  exact prove_claim_9 _ _ _ _ _ _ hn hΓ hf hp.nn hp.last

-- For the first block (1,1), the coefficient at t+i has the triangular weight t-i+1.
theorem triangular (t i : ℕ) (hi : i ≤ t) :
    F 1 1 i t = (t:ℤ) - i + 1 := by
  rw [Fcoeff 1 1 t (t+i) i (by decide) (by push_cast;ring),
    boxSymm (j:=t-i) (1+1) t (by omega),boxCoeff,pow_add,pow_one,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => (stepPoly t).coeff j * (stepPoly t).coeff k)]
  apply Eq.trans (b:=∑ _j ∈ range (t-i+1), (1:ℤ))
  · apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [stepCoeff,stepCoeff,ite_eq_left (by omega : j ≤ t),
      ite_eq_left (by omega : t-i-j ≤ t),one_mul]
  · rw [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one,Nat.cast_sub hi]

theorem singleBlock (a b t : ℕ) (hb : 1 ≤ b) :
    iS 1 1 a b t = ∑ i ∈ range (t+1), ((t:ℤ)-i+1)*boxCoeff (a+b) t (b*t-i) := by
  have ht : t ≤ b*t := by simpa using Nat.mul_le_mul_right t hb
  rw [iS,min_eq_left hb,mul_one]
  apply sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [triangular _ _ hi',Fcoeff a b t (b*t-i) (-(i:ℤ)) (by omega)
    (by rw [Nat.cast_sub (hi'.trans ht),Nat.cast_mul];ring)]

theorem lastEntry (a b t : ℕ) (hb : 1 ≤ b) :
    iU b (a+b+1) t = ∑ i ∈ range (t+1), boxCoeff (a+b) t (b*t-i) := by
  have ht : t ≤ b*t := by simpa using Nat.mul_le_mul_right t hb
  rw [iU,Fcoeff (a+b+1-b) b t (b*t) 0 (by omega) (by simp),
    show a+b+1-b+b=1+(a+b) by omega,boxCoeff,pow_add,pow_one,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (stepPoly t).coeff i * (stepPoly t ^ (a+b)).coeff j)]
  apply Eq.trans (b:=∑ i ∈ range (t+1), (stepPoly t).coeff i * (stepPoly t ^ (a+b)).coeff (b*t-i))
  · symm
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    rw [mem_range] at hi
    rw [stepCoeff,ite_eq_right (by omega : ¬i ≤ t),zero_mul]
  · apply sum_congr rfl
    intro i hi
    rw [stepCoeff,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi)),one_mul]
    rfl

theorem prove_claim_2 : Audit.A7309.claim_2 := by
  intro a b t hb
  have ht : t ≤ b*t := by simpa using Nat.mul_le_mul_right t hb
  rw [singleBlock _ _ _ hb,singleBlock _ _ _ (by omega),lastEntry _ _ _ hb,
    ← sum_range_reflect (fun i => ((t:ℤ)-i+1)*boxCoeff (b-1+(a+1)) t ((a+1)*t-i)) (t+1),
    ← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.add_sub_cancel,show b-1+(a+1)=a+b by omega,
    boxSymm (i:=(a+1)*t-(t-i)) (j:=b*t-i) (a+b) t
      (by rw [Nat.add_mul,Nat.add_mul,one_mul];omega),Nat.cast_sub hi']
  ring

variable {S T B U : Finset (Fin n)} {p q : Fin n}

theorem baseMember : T ∈ SchubertBases S ↔ IsSchubertBase S T := by
  simp [SchubertBases]

theorem baseSelf (S : Finset (Fin n)) : S ∈ SchubertBases S :=
  baseMember.mpr ⟨rfl,fun _ => le_rfl⟩

theorem rankBound (S T : Finset (Fin n)) : schubertRank S T ≤ S.card := by
  rw [schubertRank]
  apply Finset.sup_le
  intro B hB
  exact (card_le_card inter_subset_left).trans_eq (baseMember.mp hB).1

theorem inRank (hB : B ∈ SchubertBases S) (T : Finset (Fin n)) :
    (B ∩ T).card ≤ schubertRank S T :=
  le_sup (f:=fun B => (B ∩ T).card) hB

theorem rankIfBase (hB : B ∈ SchubertBases S) (hs : B ⊆ T) :
    schubertRank S T = S.card := by
  have h := inRank hB T
  rw [inter_eq_left.mpr hs,(baseMember.mp hB).1] at h
  exact (rankBound _ _).antisymm h

theorem rankFull (S : Finset (Fin n)) : schubertRank S univ = S.card :=
  rankIfBase (baseSelf S) (subset_univ _)

theorem spanning (h : schubertRank S T = S.card) : ∃ B ∈ SchubertBases S, B ⊆ T := by
  obtain ⟨B,hB,he⟩ := exists_mem_eq_sup _ ⟨S,baseSelf S⟩ (fun B => (B ∩ T).card)
  refine ⟨B,hB,inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left ?_)⟩
  rw [(baseMember.mp hB).1,← h]
  exact he.le

theorem swapBase (hcard : U.card = S.card)
    (hrest : ∀ B : Finset (Fin n), B.card = S.card → B ≠ U → B ∈ SchubertBases S)
    (hq : q ∈ U) (hp : p ∉ U) : insert p (U.erase q) ∈ SchubertBases S := by
  apply hrest
  · rw [card_insert_of_notMem (fun h => hp (mem_of_mem_erase h)),card_erase_add_one hq,hcard]
  · exact fun h => hp (h ▸ mem_insert_self p (U.erase q))

-- If U is the only missing set of full size, replacing any of its elements
-- gives a basis. This establishes both the circuit and flat requirements.
theorem oneMissing (hcard : U.card = S.card) (hu : U ∉ SchubertBases S)
    (hrest : ∀ B : Finset (Fin n), B.card = S.card → B ≠ U → B ∈ SchubertBases S)
    (hq : q ∈ U) (hp : p ∉ U) : IsSparsePaving S := by
  intro T ht
  rw [rankFull] at ht
  by_cases hne : T = U
  · subst T
    right
    have low : schubertRank S U < S.card := by
      by_contra! h
      obtain ⟨B,hB,hs⟩ := spanning (h.antisymm (rankBound _ _)).symm
      have e := eq_of_subset_of_card_le hs (hcard.trans (baseMember.mp hB).1.symm).le
      exact hu (e ▸ hB)
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · rintro ⟨B,hB,hs⟩
      have e := eq_of_subset_of_card_le hs ((baseMember.mp hB).1.trans hcard.symm).le
      exact hu (e.symm ▸ hB)
    · intro i hi
      exact ⟨_,swapBase hcard hrest hi hp,subset_insert _ _⟩
    · intro i hi
      rw [rankIfBase (swapBase hcard hrest hq hi) (insert_subset (mem_insert_self _ _)
        ((erase_subset _ _).trans (subset_insert _ _)))]
      exact low
    · have hl : (U.erase q).card ≤ schubertRank S U :=
        (card_le_card (subset_inter (subset_insert _ _) (erase_subset _ _))).trans
          (inRank (swapBase hcard hrest hq hp) _)
      have hh := card_erase_add_one hq
      rw [rankFull]
      omega
  exact Or.inl (hrest _ ht hne)

theorem smallCut {j : Fin n} (h : ∀ x ∈ S, j < x) :
    (S.filter (· ≤ j)).card = 0 :=
  card_eq_zero.mpr (filter_eq_empty_iff.mpr fun _ hx => not_le.mpr (h _ hx))

theorem largeCut {j : Fin n} (h : ∀ x : Fin n, j < x → x ∈ S) (ht : T.card = S.card) :
    (S.filter (· ≤ j)).card ≤ (T.filter (· ≤ j)).card := by
  have hs : T.filter (fun x => ¬x ≤ j) ⊆ S.filter (fun x => ¬x ≤ j) := by
    intro x hx
    have hu := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨h _ (lt_of_not_ge hu),hu⟩
  have h₁ := card_filter_add_card_filter_not (s:=S) (· ≤ j)
  have h₂ := card_filter_add_card_filter_not (s:=T) (· ≤ j)
  have h₃ := card_le_card hs
  omega

theorem inheritance (h : B ∈ SchubertBases S) (hb : B ⊆ Ici q) : S ⊆ Ici q := by
  intro j hj
  rw [mem_Ici]
  by_contra! hi
  have hh := (baseMember.mp h).2 j
  rw [smallCut (fun _ hx => hi.trans_le (mem_Ici.mp (hb hx)))] at hh
  exact (not_lt.mpr hh) (card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,le_rfl⟩⟩)

theorem tailIsBase (h : Ici q ∈ SchubertBases S) : S = Ici q :=
  eq_of_subset_of_card_le (inheritance h (Subset.refl _)) (baseMember.mp h).1.le

theorem tailUniform (h : (Ici q).card = S.card) :
    IsUniformSchubert S ↔ S = Ici q := by
  constructor
  · intro hu
    exact tailIsBase (hu _ h)
  rintro rfl T ht
  apply baseMember.mpr
  refine ⟨ht,?_⟩
  intro j
  rcases lt_or_ge j q with hj|hj
  · rw [smallCut (fun _ hx => hj.trans_le (mem_Ici.mp hx))]
    exact Nat.zero_le _
  exact largeCut (fun _ hx => mem_Ici.mpr (hj.trans hx.le)) ht

def nextTail (p q : Fin n) := insert p ((Ici q).erase q)

theorem nextMem {x : Fin n} : x ∈ nextTail p q ↔ x=p ∨ q<x := by
  rw [nextTail,mem_insert,mem_erase,mem_Ici]
  omega

theorem nextCard (hp : p<q) : (nextTail p q).card = (Ici q).card := by
  rw [nextTail,card_insert_of_notMem (fun h => (not_le.mpr hp)
    (mem_Ici.mp (mem_of_mem_erase h))),card_erase_add_one (mem_Ici.mpr le_rfl)]

theorem nextSparse (h : p.val+1=q.val) : IsSparsePaving (nextTail p q) := by
  have hp : p<q := by omega
  have hcard := nextCard hp
  apply oneMissing (U:=Ici q) hcard.symm _ _ (mem_Ici.mpr le_rfl) (p:=p) (by simpa using hp)
  · intro hu
    have he := tailIsBase hu
    have hm : p ∈ nextTail p q := nextMem.mpr (.inl rfl)
    rw [he,mem_Ici] at hm
    omega
  intro T ht hne
  apply baseMember.mpr
  refine ⟨ht,?_⟩
  intro j
  by_cases hj : q ≤ j
  · apply largeCut _ ht
    intro x hx
    exact nextMem.mpr (.inr (hj.trans_lt hx))
  by_cases hj' : j < p
  · rw [smallCut (by intro x hx;rw [nextMem] at hx;omega)]
    exact Nat.zero_le _
  have hnot : ¬ T ⊆ Ici q := fun hs => hne (eq_of_subset_of_card_le hs (ht.trans hcard).ge)
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hnot
  rw [mem_Ici] at hx'
  have hlow : 0 < (T.filter (· ≤ j)).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by omega⟩⟩
  apply le_trans _ (show 1 ≤ (T.filter (· ≤ j)).card from hlow)
  apply card_le_one.mpr
  intro x hx y hy
  rw [mem_filter,nextMem] at hx hy
  omega

-- Flatness forces every label of S to be at least p. Independence after
-- erasing q forces at most one of those labels to be at most q.
theorem nearTail (hp : p<q) (hu : (Ici q).card = S.card)
    (hc : IsSchubertCircuit S (Ici q)) (hh : IsSchubertHyperplane S (Ici q)) :
    S ⊆ Ici p ∧ (S.filter (· ≤ q)).card ≤ 1 := by
  constructor
  · have h := hh.1 p (by simpa using hp)
    have hd := hh.2
    rw [rankFull] at hd
    have he : schubertRank S (insert p (Ici q)) = S.card :=
      le_antisymm (rankBound _ _) (by omega)
    obtain ⟨B,hB,hs⟩ := spanning he
    refine inheritance hB (hs.trans ?_)
    intro i hi
    rw [mem_insert,mem_Ici] at hi
    rw [mem_Ici]
    omega
  obtain ⟨B,hB,hs⟩ := hc.2 q (mem_Ici.mpr le_rfl)
  have ht : (Ici q).erase q ⊆ B.filter (fun i => ¬i ≤ q) := by
    intro i hi
    refine mem_filter.mpr ⟨hs hi,?_⟩
    rw [mem_erase,mem_Ici] at hi
    omega
  have h₁ := card_le_card ht
  have h₂ := card_erase_add_one (mem_Ici.mpr (le_refl q))
  have h₃ := card_filter_add_card_filter_not (s:=B) (· ≤ q)
  have h₄ := baseMember.mp hB
  apply (h₄.2 q).trans
  have := h₄.1
  omega

theorem sparseClass (hp : p.val+1=q.val) (hu : (Ici q).card = S.card) :
    IsSparsePaving S ↔ IsUniformSchubert S ∨ S = nextTail p q := by
  have hl : p<q := by omega
  constructor
  · intro h
    rcases h (Ici q) (hu.trans (rankFull _).symm) with hb|⟨hc,hh⟩
    · exact Or.inl ((tailUniform hu).mpr (tailIsBase hb))
    obtain ⟨hs,he⟩ := nearTail hl hu hc hh
    by_cases hm : p ∈ S
    · right
      apply eq_of_subset_of_card_le _ ((nextCard hl).trans hu).le
      intro i hi
      rw [nextMem]
      rcases le_or_gt i q with hi'|hi'
      · left
        exact card_le_one.mp he i (mem_filter.mpr ⟨hi,hi'⟩) p (mem_filter.mpr ⟨hm,hl.le⟩)
      exact Or.inr hi'
    left
    apply (tailUniform hu).mpr
    apply eq_of_subset_of_card_le _ hu.le
    intro i hi
    have hi' : p ≤ i := mem_Ici.mp (hs hi)
    have hn : i ≠ p := fun e => hm (e ▸ hi)
    rw [mem_Ici]
    omega
  rintro (h|h)
  · intro T ht
    rw [rankFull] at ht
    exact Or.inl (h T ht)
  rw [h]
  exact nextSparse hp

theorem prove_claim_5 : Audit.A7309.claim_5 := by
  intro n k hk hn S hs
  let q : Fin n := ⟨k,hn⟩
  let p : Fin n := ⟨k-1,by omega⟩
  have hq : q.val = k := rfl
  have hp : p.val = k-1 := rfl
  have ha : (Ici q).card = S.card := by rw [Fin.card_Ici,hq,hs]
  have hb : univ.filter (fun i : Fin n => k ≤ i.val) = Ici q := by
    ext i
    simp [Fin.le_def,hq]
  have hc : univ.filter (fun i : Fin n => k-1 ≤ i.val ∧ i.val ≠ k) = nextTail p q := by
    ext i
    rw [mem_filter,nextMem]
    simp only [mem_univ,true_and]
    omega
  rw [hb,hc]
  exact ⟨sparseClass (by omega) ha,tailUniform ha⟩

end Sub.S8202
