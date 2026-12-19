import Mathlib
import Audit.A4082

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7917

open Audit.A4082 MeasureTheory Finset Filter
open scoped Classical
variable {n : ℕ} {q p δ γ η : ℝ}
abbrev Mask (n : ℕ) := Fin n → Bool

-- Independent Bernoulli masks. A coordinate is absent with probability q.
noncomputable def bit (b : Bool) : ℝ := if b then 1 else 0
noncomputable def coin (q : ℝ) (b : Bool) := if b then 1-q else q
noncomputable def wt (q : ℝ) (a : Mask n) := ∏ i, coin q (a i)
noncomputable def av (q : ℝ) (f : Mask n → ℝ) := ∑ a, wt q a * f a
noncomputable def pairAv (q : ℝ) (g : Mask n → Mask n → ℝ) :=
  av q fun a => av q (g a)

theorem bitNonneg (b : Bool) : 0 ≤ bit b := by cases b <;> norm_num [bit]
theorem wtNonneg (lo : 0 ≤ q) (hi : q ≤ 1) (a : Mask n) : 0 ≤ wt q a := by
  apply prod_nonneg
  intro i _
  unfold coin
  split <;> linarith

theorem avProduct (q : ℝ) (f : Fin n → Bool → ℝ) :
    av q (fun a => ∏ i, f i (a i)) =
      ∏ i, ((1-q)*f i true + q*f i false) := by
  unfold av wt
  simp_rw [←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun i b => coin q b * f i b)]
  exact prod_congr rfl fun i _ => by simp [Fintype.sum_bool,coin,add_comm]

theorem total (q : ℝ) (n : ℕ) : ∑ a : Mask n, wt q a = 1 := by
  simpa [av] using avProduct (n:=n) q (fun _ _ => 1)

theorem avConst (q : ℝ) (n : ℕ) (c : ℝ) : av q (fun _ : Mask n => c) = c := by
  rw [av,←sum_mul,total,one_mul]

theorem avRestricted (q : ℝ) (S : Finset (Fin n)) (f : Bool → ℝ) :
    av q (fun a => ∏ i ∈ S, f (a i)) =
      ((1-q)*f true + q*f false)^S.card := by
  have h := avProduct q (fun i b => if i ∈ S then f b else 1)
  have e (i) : (1-q)*(if i ∈ S then f true else 1) + q*(if i ∈ S then f false else 1) =
      if i ∈ S then (1-q)*f true + q*f false else 1 := by split <;> ring
  simp_rw [e,Finset.prod_ite_mem_eq] at h
  simpa using h

theorem avBit (q : ℝ) (i : Fin n) : av q (fun a => bit (a i)) = 1-q := by
  simpa [bit] using avRestricted q {i} bit

theorem avTwo (q : ℝ) (i j : Fin n) :
    av q (fun a => bit (a i)*bit (a j)) = if i=j then 1-q else (1-q)^2 := by
  by_cases eq : i=j
  · subst j
    have e (b) : bit b * bit b = bit b := by cases b <;> norm_num [bit]
    simp only [e,avBit,ite_true]
  · simpa [bit,eq] using avRestricted q {i,j} bit

theorem avSum (q : ℝ) {ι : Type} (s : Finset ι) (f : Mask n → ι → ℝ) :
    av q (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, av q (fun a => f a i) := by
  unfold av
  simp_rw [mul_sum]
  rw [sum_comm]

theorem avSub (q : ℝ) (f g : Mask n → ℝ) :
    av q (fun a => f a - g a) = av q f - av q g := by
  simp [av,mul_sub,sum_sub_distrib]

theorem avMono (lo : 0 ≤ q) (hi : q ≤ 1) {f g : Mask n → ℝ} (h : ∀ a, f a ≤ g a) :
    av q f ≤ av q g :=
  sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h _) (wtNonneg lo hi a))

theorem pairSum (q : ℝ) {ι : Type} (s : Finset ι) (f : Mask n → Mask n → ι → ℝ) :
    pairAv q (fun a b => ∑ i ∈ s, f a b i) = ∑ i ∈ s, pairAv q (fun a b => f a b i) := by
  simp only [pairAv,avSum]

theorem pairMono (lo : 0 ≤ q) (hi : q ≤ 1) {f g : Mask n → Mask n → ℝ}
    (h : ∀ a b, f a b ≤ g a b) : pairAv q f ≤ pairAv q g :=
  avMono lo hi (fun a => avMono lo hi (h a))

theorem pairProd (q : ℝ) (f g : Mask n → ℝ) :
    pairAv q (fun a b => f a * g b) = av q f * av q g := by
  have h (a) : av q (fun b => f a * g b) = f a * av q g := by
    rw [av,av,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  unfold pairAv
  simp_rw [h]
  unfold av
  rw [sum_mul]
  exact sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)

theorem pairConst (q c : ℝ) (n : ℕ) : pairAv q (fun _ _ : Mask n => c) = c := by
  simp [pairAv,avConst]

theorem pairAdd (q : ℝ) (f g : Mask n → Mask n → ℝ) :
    pairAv q (fun a b => f a b + g a b) = pairAv q f + pairAv q g := by
  simp [pairAv,av,mul_add,sum_add_distrib]

theorem pairSub (q : ℝ) (f g : Mask n → Mask n → ℝ) :
    pairAv q (fun a b => f a b - g a b) = pairAv q f - pairAv q g := by
  simp [pairAv,av,mul_sub,sum_sub_distrib]

theorem pairScale (q r : ℝ) (f : Mask n → Mask n → ℝ) :
    pairAv q (fun a b => r*f a b) = r*pairAv q f := by
  unfold pairAv av
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

noncomputable def count (a : Mask n) := ∑ i, bit (a i)
noncomputable def common (a b : Mask n) := ∑ i, bit (a i)*bit (b i)

-- Pairwise moments suffice; we only need a vanishing exceptional probability.
theorem secondMoment (f : Mask n → Mask n → Fin n → ℝ)
    (one : ∀ i, pairAv q (fun a b => f a b i) = p)
    (two : ∀ i j, pairAv q (fun a b => f a b i * f a b j) = if i=j then p else p^2) :
    pairAv q (fun a b => ((∑ i, f a b i) - n*p)^2) ≤ n := by
  let g := fun a b i => f a b i-p
  have expand (a b) : ((∑ i, f a b i)-n*p)^2 = ∑ i, ∑ j, g a b i*g a b j := by
    rw [←sum_mul_sum]
    simp [g,sum_sub_distrib,sq]
  have entry (i j) : pairAv q (fun a b => g a b i*g a b j) =
      if i=j then p-p^2 else 0 := by
    have e (a b) : g a b i*g a b j =
        f a b i * f a b j - p*(f a b i + f a b j) + p^2 := by unfold g;ring
    simp_rw [e]
    rw [pairAdd,pairSub,pairScale,pairAdd,pairConst,one,one,two]
    split <;> ring
  simp_rw [expand]
  rw [pairSum]
  simp_rw [pairSum,entry]
  simp only [sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by nlinarith [sq_nonneg (p-1/2)])

theorem sizeMoment (q : ℝ) (n : ℕ) :
    pairAv q (fun a (_ : Mask n) => (count a - n*(1-q))^2) ≤ n := by
  apply secondMoment (fun a _ i => bit (a i))
  · intro i; simp [pairAv,avConst,avBit]
  · intro i j; simp [pairAv,avConst,avTwo]

theorem sizeMoment' (q : ℝ) (n : ℕ) :
    pairAv q (fun (_ : Mask n) b => (count b - n*(1-q))^2) ≤ n := by
  apply secondMoment (fun _ b i => bit (b i))
  · intro i; simp [pairAv,avConst,avBit]
  · intro i j; simp [pairAv,avConst,avTwo]

theorem overlapMoment (q : ℝ) (n : ℕ) :
    pairAv q (fun a b : Mask n => (common a b - n*(1-q)^2)^2) ≤ n := by
  apply secondMoment (fun a b i => bit (a i)*bit (b i))
  · intro i
    rw [pairProd q (fun a : Mask n => bit (a i)) (fun b => bit (b i)),avBit,sq]
  · intro i j
    have swap (a b : Mask n) : bit (a i)*bit (b i)*(bit (a j)*bit (b j)) =
        bit (a i)*bit (a j)*(bit (b i)*bit (b j)) := by ring
    simp_rw [swap]
    rw [pairProd q (fun a : Mask n => bit (a i)*bit (a j)) (fun b => bit (b i)*bit (b j)),avTwo]
    split <;> ring

noncomputable def slack (q η : ℝ) (a b : Mask n) :=
  ((count a - n*(1-q))^2 + (count b - n*(1-q))^2 +
    (common a b - n*(1-q)^2)^2) / (n*η)^2

theorem slackNonneg (q η : ℝ) (a b : Mask n) : 0 ≤ slack q η a b := by
  unfold slack;positivity

theorem slackBound (q η : ℝ) (n : ℕ) :
    pairAv (n:=n) q (slack q η) ≤ 3*n / (n*η)^2 := by
  unfold slack
  simp_rw [div_eq_inv_mul]
  rw [pairScale,pairAdd,pairAdd]
  exact mul_le_mul_of_nonneg_left (by linarith [sizeMoment q n,sizeMoment' q n,overlapMoment q n])
    (by positivity)

-- The output mass of any k labels cannot exceed the chance that at least
-- one of those labels was included. Empty masks contribute no mass.
noncomputable def picks (f : Mask n → Fin n) (a : Mask n) (i : Fin n) : ℝ :=
  if f a = i then bit (a i) else 0
noncomputable def mass (q : ℝ) (f : Mask n → Fin n) (i : Fin n) :=
  av q (fun a => picks f a i)

theorem cap (lo : 0 ≤ q) (hi : q ≤ 1) (f : Mask n → Fin n) (S : Finset (Fin n)) :
    ∑ i ∈ S, mass q f i ≤ 1-q^S.card := by
  let miss := fun b : Bool => if b then (0:ℝ) else 1
  have h (a : Mask n) : ∑ i ∈ S, picks f a i ≤ 1 - ∏ i ∈ S, miss (a i) := by
    have bd : ∏ i ∈ S, miss (a i) ≤ 1 := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S hi ih =>
        rw [prod_insert hi]
        by_cases e : a i = true
        · simp [miss,e]
        · simpa [miss,e] using ih
    unfold picks
    rw [sum_ite_eq]
    split
    · rename_i inside
      cases he : a (f a)
      · simpa [bit] using sub_nonneg.mpr bd
      · have z : ∏ i ∈ S, miss (a i) = 0 := prod_eq_zero inside (by simp [miss,he])
        simp [bit,z]
    · exact sub_nonneg.mpr bd
  have e := avMono lo hi h
  rw [avSum,avSub,avConst,avRestricted] at e
  simpa [miss,mass] using e

theorem geomTotal (q : ℝ) (n : ℕ) : (∑ i ∈ range n, (1-q)*q^i) = 1-q^n := by
  have eq (i : ℕ) : (1-q)*q^i = q^i - q^(i+1) := by ring
  simp_rw [eq]
  simpa using sum_range_sub' (fun i => q^i) n

theorem geomSquare (lo : 0 ≤ q) (hi : q < 1) (n : ℕ) :
    (∑ i ∈ range n, ((1-q)*q^i)^2) ≤ (1-q)/(1+q) := by
  have scale (i : ℕ) : ((1-q)*q^i)^2 * (1+q) = (1-q)*((1-q^2)*(q^2)^i) := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    ring
  rw [le_div_iff₀ (by positivity),sum_mul]
  simp_rw [scale]
  rw [←mul_sum,geomTotal]
  exact mul_le_of_le_one_right (sub_nonneg.mpr hi.le)
    (sub_le_self _ (pow_nonneg (sq_nonneg _) _))

theorem byParts (x g : ℕ → ℝ)
    (pre : ∀ k ≤ n, ∑ i ∈ range k, x i ≤ ∑ i ∈ range k, g i)
    (nn : ∀ i, 0 ≤ x i) (down : ∀ i, i+1 < n → x (i+1) ≤ x i) :
    (∑ i ∈ range n, x i ^ 2) ≤ ∑ i ∈ range n, g i ^ 2 := by
  have cmp : ∑ i ∈ range n, x i • x i ≤ ∑ i ∈ range n, x i • g i := by
    rw [sum_range_by_parts,sum_range_by_parts x g]
    simp only [smul_eq_mul]
    apply sub_le_sub (mul_le_mul_of_nonneg_left (pre _ le_rfl) (nn _))
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    exact mul_le_mul_of_nonpos_left (pre (i+1) (by omega)) (sub_nonpos.mpr (down _ (by omega)))
  simp only [smul_eq_mul] at cmp
  have sq : ∑ i ∈ range n, 2 * (x i*g i) ≤ ∑ i ∈ range n, (x i*x i + g i*g i) :=
    sum_le_sum (fun i _ => by nlinarith [sq_nonneg (x i-g i)])
  rw [←mul_sum,sum_add_distrib] at sq
  simp only [pow_two]
  linarith

theorem massSquare (lo : 0 ≤ q) (hi : q < 1) (f : Mask n → Fin n) :
    (∑ i, mass q f i ^ 2) ≤ (1-q)/(1+q) := by
  let σ := Tuple.sortDesc (mass q f)
  let x := fun j : ℕ => if h : j < n then mass q f (σ ⟨j,h⟩) else 0
  have pre (k : ℕ) (hk : k ≤ n) : (∑ i ∈ range k, x i) ≤ ∑ i ∈ range k, (1-q)*q^i := by
    let e : Fin k ↪ Fin n := (Fin.castLEEmb hk).trans σ.toEmbedding
    have b := cap lo hi.le f (univ.map e)
    rw [sum_map,card_map,card_univ,Fintype.card_fin] at b
    rw [geomTotal,←Fin.sum_univ_eq_sum_range]
    apply le_trans _ b
    exact sum_le_sum fun i _ => le_of_eq (by simp only [x,dite_eq_left (i.isLt.trans_le hk)];rfl)
  have nn (i : ℕ) : 0 ≤ x i := by
    unfold x
    split
    · unfold mass av
      exact sum_nonneg fun _ _ => mul_nonneg (wtNonneg lo hi.le _)
        (by simp only [picks];split;exact bitNonneg _;exact le_rfl)
    · exact le_rfl
  have down (i : ℕ) (h : i+1 < n) : x (i+1) ≤ x i := by
    rw [show x (i+1) = _ from dite_eq_left h,show x i = _ from dite_eq_left (show i<n by omega)]
    exact Tuple.antitone_sortDesc (mass q f) (show (⟨i,by omega⟩ : Fin n) ≤ ⟨i+1,h⟩ by simp)
  have eq : (∑ i ∈ range n, x i ^ 2) = ∑ i, mass q f i ^ 2 := by
    rw [←Fin.sum_univ_eq_sum_range]
    apply Fintype.sum_equiv σ
    intro i
    simp [x]
  rw [←eq]
  exact (byParts x _ pre nn down).trans (geomSquare lo hi n)

noncomputable def collide (a b : Mask n) (i j : Fin n) : ℝ :=
  if i=j ∧ a i = true ∧ b j = true then 1 else 0

theorem collideSum (f g : Mask n → Fin n) (a b : Mask n) :
    collide a b (f a) (g b) = ∑ i, picks f a i * picks g b i := by
  rw [sum_eq_single (f a)]
  · by_cases eq : f a=g b
    · cases h1 : a (g b) <;> cases h2 : b (g b) <;> simp [collide,picks,eq,bit,h1,h2]
    · simp [collide,picks,eq,Ne.symm eq]
  · intro j _ ne;simp [picks,ne.symm]
  · simp

theorem deterministicBound (lo : 0 ≤ q) (hi : q < 1) (f g : Mask n → Fin n) :
    pairAv q (fun a b => collide a b (f a) (g b)) ≤ (1-q)/(1+q) := by
  simp_rw [collideSum f g]
  rw [pairSum]
  have term (i) : pairAv q (fun a b => picks f a i * picks g b i) =
      mass q f i * mass q g i :=
    pairProd q (fun a => picks f a i) (fun b => picks g b i)
  simp_rw [term]
  have aux : (∑ i, 2 * (mass q f i * mass q g i)) ≤
      ∑ i, (mass q f i ^ 2 + mass q g i ^ 2) :=
    sum_le_sum (fun i _ => by nlinarith [sq_nonneg (mass q f i - mass q g i)])
  rw [←mul_sum,sum_add_distrib] at aux
  linarith [massSquare lo hi f,massSquare lo hi g]

noncomputable def flat (a : Mask n) (i : Fin n) := bit (a i) / count a

theorem flatProb {a : Mask n} (ha : 0 < count a) : IsProb n (flat a) := by
  refine ⟨fun i => div_nonneg (bitNonneg _) ha.le,?_⟩
  unfold flat
  rw [←sum_div]
  exact div_self ha.ne'

theorem commonPos {a b : Mask n} (h : 0 < common a b) :
    0 < count a ∧ 0 < count b := by
  constructor
  · refine h.trans_le (sum_le_sum (fun i _ => ?_))
    cases e : b i <;> simp [bit,e] <;> split <;> norm_num
  · refine h.trans_le (sum_le_sum (fun i _ => ?_))
    cases e : a i <;> simp [bit,e] <;> split <;> norm_num

theorem flatClose {a b : Mask n} {B : ℝ} (ha : 0 < count a) (hb : 0 < count b)
    (la : count a ≤ B) (lb : count b ≤ B) (good : (1-δ)*B ≤ common a b) :
    tvDistR n (flat a) (flat b) ≤ δ := by
  have pos := ha.trans_le la
  have sub (i) : |flat a i - flat b i| ≤
      flat a i + flat b i - 2*(bit (a i)*bit (b i)/B) := by
    have fa := (flatProb ha).1 i
    have fb := (flatProb hb).1 i
    have e1 : bit (a i)*bit (b i)/B ≤ flat a i := by
      cases e : b i
      · simpa [bit] using fa
      · simpa [bit,flat] using div_le_div_of_nonneg_left (bitNonneg (a i)) ha la
    have e2 : bit (a i)*bit (b i)/B ≤ flat b i := by
      cases e : a i
      · simpa [bit] using fb
      · simpa [bit,flat] using div_le_div_of_nonneg_left (bitNonneg (b i)) hb lb
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have all := sum_le_sum (s:=univ) (fun i _ => sub i)
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_div,(flatProb ha).2,(flatProb hb).2] at all
  have ge := (le_div_iff₀ pos).mpr good
  unfold common at ge
  unfold tvDistR
  linarith

theorem goodMasks {a b : Mask n} (hn : 0<n) (low : 0<η) (hq : 0<q) (hq' : q<δ)
    (hd : δ<1) (space : η=(1-q)*(δ-q)/4) (ok : slack q η a b < 1) :
    IsProb n (flat a) ∧ IsProb n (flat b) ∧ tvDistR n (flat a) (flat b) ≤ δ := by
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [slack,div_lt_iff₀ (by positivity),one_mul] at ok
  let M := (n:ℝ)*((1-q)+η)
  have la : count a ≤ M := by
    unfold M
    nlinarith [sq_nonneg (count b - n*(1-q)),sq_nonneg (common a b - n*(1-q)^2),
      mul_pos pos low]
  have lb : count b ≤ M := by
    unfold M
    nlinarith [sq_nonneg (count a - n*(1-q)),sq_nonneg (common a b - n*(1-q)^2),
      mul_pos pos low]
  have lc : (n:ℝ)*((1-q)^2-η) ≤ common a b := by
    nlinarith [sq_nonneg (count a - n*(1-q)),sq_nonneg (count b - n*(1-q)),mul_pos pos low]
  have gap : (1-δ)*M ≤ common a b := by
    apply le_trans _ lc
    unfold M
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ pos.le
    linarith [mul_pos (hq.trans hq') low]
  have h : 0 < common a b :=
    lt_of_lt_of_le (mul_pos (sub_pos.mpr hd) (mul_pos pos (add_pos
      (sub_pos.mpr (hq'.trans hd)) low))) gap
  obtain ⟨ha,hb⟩ := commonPos h
  exact ⟨flatProb ha,flatProb hb,flatClose ha hb la lb gap⟩

variable {R : Type} [MeasurableSpace R] {μ : Measure R} [IsProbabilityMeasure μ]
  {f g : (Fin n → ℝ) → R → Fin n} {ε : ℝ → ℝ}

theorem supported {a : Mask n} {F : R → Fin n}
    (marg : ∀ i, μ.real {r | F r = i} = flat a i) :
    ∀ᵐ r ∂μ, a (F r) = true := by
  have ev : ∀ᵐ r ∂μ, ∀ i, F r=i → a i=true := by
    apply ae_all_iff.mpr
    intro i
    by_cases h : a i=true
    · exact Eventually.of_forall fun _ _ => h
    have z : μ.real {r | F r=i} = 0 := by rw [marg];simp [flat,bit,h]
    rw [ae_iff]
    simpa [h] using (measureReal_eq_zero_iff (by finiteness)).mp z
  exact ev.mono fun r hr => hr (F r) rfl

theorem collideInt {F G : R → Fin n} (a b : Mask n) (mf : Measurable F) (mg : Measurable G) :
    Integrable (fun r => collide a b (F r) (G r)) μ := by
  have m : MeasurableSet {r | F r=G r ∧ a (F r)=true ∧ b (G r)=true} :=
    (measurableSet_eq_fun mf mg).inter
      ((measurableSet_eq_fun ((measurable_of_finite a).comp mf) measurable_const).inter
       (measurableSet_eq_fun ((measurable_of_finite b).comp mg) measurable_const))
  convert (integrable_const (μ:=μ) (1:ℝ)).indicator m using 1
  funext r
  simp [collide,Set.indicator]

theorem success {a b : Mask n}
    (cs : IsCorrSampling n R μ f g ε) (hd : 0 < δ) (hd' : δ<1)
    (ha : IsProb n (flat a)) (hb : IsProb n (flat b))
    (tv : tvDistR n (flat a) (flat b) ≤ δ) :
    1 - ε δ ≤ ∫ r, collide a b (f (flat a) r) (g (flat b) r) ∂μ := by
  obtain ⟨mf,mg,h⟩ := cs
  obtain ⟨af,bg,bd⟩ := h δ hd.le hd'.le _ _ ha hb tv
  let E := {r | f (flat a) r = g (flat b) r}
  have meas : MeasurableSet E := measurableSet_eq_fun (mf _) (mg _)
  have agree : (fun r => collide a b (f (flat a) r) (g (flat b) r)) =ᵐ[μ]
      E.indicator (1 : R → ℝ) := by
    filter_upwards [supported af,supported bg] with r ar br
    simp [collide,ar,br,E,Set.indicator]
  rw [integral_congr_ae agree,integral_indicator_one meas]
  change μ.real Eᶜ ≤ ε δ at bd
  rw [measureReal_compl meas,probReal_univ] at bd
  linarith

theorem commuteAv (q : ℝ) (F : Mask n → R → ℝ)
    (int : ∀ a, Integrable (F a) μ) :
    Integrable (fun r => av q (fun a => F a r)) μ ∧
    (∫ r, av q (fun a => F a r) ∂μ) = av q (fun a => ∫ r, F a r ∂μ) := by
  have h (a) (_ : a ∈ (univ : Finset (Mask n))) :
      Integrable (fun r => wt q a * F a r) μ := (int a).const_mul _
  exact ⟨integrable_finsetSum _ h,(integral_finsetSum _ h).trans
    (sum_congr rfl fun _ _ => integral_const_mul _ _)⟩

theorem averageBound (cs : IsCorrSampling n R μ f g ε) (lo : 0 ≤ q) (hi : q < 1) :
    pairAv q (fun a b => ∫ r, collide a b (f (flat a) r) (g (flat b) r) ∂μ) ≤
      (1-q)/(1+q) := by
  let W := fun a b r => collide a b (f (flat a) r) (g (flat b) r)
  have int (a b) : Integrable (W a b) μ := collideInt _ _ (cs.1 _) (cs.2.1 _)
  have h := commuteAv q (fun a r => av q (fun b => W a b r))
    (fun a => (commuteAv q (W a) (int a)).1)
  have eq (a) := (commuteAv q (W a) (int a)).2
  simp_rw [eq] at h
  rw [pairAv,←h.2]
  have le := integral_mono h.1 (integrable_const ((1-q)/(1+q))) (fun r =>
    deterministicBound lo hi (fun a => f (flat a) r) (fun b => g (flat b) r))
  simpa using le

theorem comparison (hn : 0<n) (lo : 0<q) (hi : q<δ) (hd : δ<1)
    (he : 0<η) (space : η=(1-q)*(δ-q)/4)
    (cs : IsCorrSampling n R μ f g ε) (nn : 0 ≤ ε δ) :
    2*q/(1+q) - 3*n/(n*η)^2 ≤ ε δ := by
  have pointwise (a b : Mask n) :
      1-ε δ-slack q η a b ≤ ∫ r, collide a b (f (flat a) r) (g (flat b) r) ∂μ := by
    rcases lt_or_ge (slack q η a b) 1 with ok|bad
    · obtain ⟨ha,hb,tv⟩ := goodMasks hn he lo hi hd space ok
      exact (sub_le_self _ (slackNonneg _ _ _ _)).trans (success cs (lo.trans hi) hd ha hb tv)
    · refine le_trans (by linarith : 1-ε δ-slack q η a b ≤ 0) (integral_nonneg ?_)
      intro r
      simp only [collide,Pi.zero_apply]
      split <;> norm_num
  have h := (pairMono lo.le (hi.trans hd).le pointwise).trans (averageBound cs lo.le (hi.trans hd))
  rw [pairSub,pairConst] at h
  have identity : 2*q/(1+q) = 1-(1-q)/(1+q) := by field_simp;ring
  linarith [slackBound q η n]

theorem prove_claim_3 : Audit.A4082.claim_3 := by
  intro δ γ d1 d2 g1 g2
  let q := δ-δ*γ/4
  have lo : 0<q := by unfold q;nlinarith
  have hi : q<δ := by unfold q;nlinarith
  let η := (1-q)*(δ-q)/4
  have he : 0<η := div_pos (mul_pos (sub_pos.mpr (hi.trans d2)) (sub_pos.mpr hi)) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (6/(γ*η^2))
  refine ⟨N,?_⟩
  intro n hn R inst μ prob ε range f g cs
  have big : 6/(γ*η^2) < n := hN.trans_le (Nat.cast_le.mpr hn)
  have pos : 0 < (n:ℝ) := lt_trans (by positivity) big
  have small : 3*n/(n*η)^2 ≤ γ/2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at big
    linarith [mul_lt_mul_of_pos_left big pos]
  have gap : 2*δ/(1+δ) - 2*q/(1+q) ≤ γ/2 := by
    have eq : 2*δ/(1+δ) - 2*q/(1+q) = 2*(δ-q) / ((1+δ)*(1+q)) := by
      field_simp; ring
    rw [eq,div_le_iff₀ (by positivity)]
    have le : 1 ≤ (1+δ)*(1+q) := by nlinarith
    have target : 2*(δ-q) ≤ γ/2 := by unfold q;nlinarith
    exact target.trans (le_mul_of_one_le_right (by positivity) le)
  have bd := comparison (Nat.cast_pos.mp pos) lo hi d2 he rfl cs (range δ d1.le d2.le).1
  linarith

end Sub.S7917
