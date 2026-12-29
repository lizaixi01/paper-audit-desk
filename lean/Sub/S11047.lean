import Mathlib
import Audit.A2606

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11047

open Audit.A2606 Finset Matrix
open scoped Classical Matrix

abbrev jxWeIndex (n : ℕ) := Fin n × Fin n × Fin n × Fin n

def jxWeQ {n : ℕ} (x : Fin n → ℤ) (p : jxWeIndex n) : ℤ :=
  x p.1 * x p.2.1 * x p.2.2.1 * x p.2.2.2

def jxWeD (n : ℕ) (p : jxWeIndex n) : ℤ :=
  (if p.2.2.2 = p.2.2.1 then if p.2.1 = p.1 then 1 else 0 else 0) +
  (if p.2.2.2 = p.2.1 then if p.2.2.1 = p.1 then 1 else 0 else 0) +
  (if p.2.2.2 = p.1 then if p.2.2.1 = p.2.1 then 1 else 0 else 0)

theorem jxWeQQ {n : ℕ} (x y : Fin n → ℤ) :
    dotProduct (jxWeQ x) (jxWeQ y) = dotProduct x y ^ 4 := by
  simp only [dotProduct, Fintype.sum_prod_type, jxWeQ]
  calc
    _ = ∑ i, ∑ j, ∑ k, ∑ l, (x i * y i)*(x j * y j)*(x k * y k)*(x l * y l) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      ring
    _ = _ := by simp only [← sum_mul, ← mul_sum]; ring

theorem jxWeContract {n : ℕ} (f : jxWeIndex n → ℤ) :
    dotProduct f (jxWeD n) =
      (∑ i, ∑ j, f (i,i,j,j)) + (∑ i, ∑ j, f (i,j,i,j)) + (∑ i, ∑ j, f (i,j,j,i)) := by
  simp only [dotProduct, Fintype.sum_prod_type, jxWeD, mul_add, sum_add_distrib,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  refine congrArg (· + _) (congrArg (· + _) (sum_congr rfl fun i _ => ?_))
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true]

theorem jxWeQD {n : ℕ} (x : Fin n → ℤ) :
    dotProduct (jxWeQ x) (jxWeD n) = 3 * dotProduct x x ^ 2 := by
  rw [jxWeContract]
  calc
    _ = 3 * ∑ i, ∑ j, (x i * x i) * (x j * x j) := by
      rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      dsimp [jxWeQ]
      ring
    _ = _ := by simp only [← mul_sum, ← sum_mul, dotProduct, sq]

theorem jxWeDD (n : ℕ) :
    dotProduct (jxWeD n) (jxWeD n) = 3 * (n : ℤ) * (n+2) := by
  rw [jxWeContract]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ((3 : ℤ) + if j = i then 6 else 0) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases hij : j = i
      · subst j; norm_num [jxWeD]
      · norm_num [jxWeD, hij, Ne.symm hij]
    _ = _ := by simp [sum_add_distrib]; ring

theorem jxWelch {R : Type} [Fintype R] (n : ℕ) (x : R → Fin n → ℤ)
    (h : ∀ a, dotProduct (x a) (x a) = 9) :
    3*81^2*(Fintype.card R : ℤ)^2 ≤
      (n:ℤ)*(n+2)*(∑ a, ∑ b, dotProduct (x a) (x b) ^ 4) := by
  let T := ∑ a, jxWeQ (x a)
  have htt : dotProduct T T = ∑ a, ∑ b, dotProduct (x a) (x b) ^ 4 := by
    unfold T
    rw [sum_dotProduct]
    simp only [dotProduct_sum, jxWeQQ]
  have htd : dotProduct T (jxWeD n) = 3 * 81 * (Fintype.card R : ℤ) := by
    simp only [T, sum_dotProduct, jxWeQD, h, sum_const, card_univ, nsmul_eq_mul]
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ T (jxWeD n)
  simp only [sq] at hcs
  change dotProduct T (jxWeD n) * dotProduct T (jxWeD n) ≤
    dotProduct T T * dotProduct (jxWeD n) (jxWeD n) at hcs
  rw [htd, htt, jxWeDD] at hcs
  linarith only [hcs]

def jxUpMom {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  ∑ i, ∑ j, dotProduct (A i) (B j)^4

theorem jxUpSymm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    jxUpMom A B = jxUpMom B A := by
  unfold jxUpMom
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    congrArg (fun t : ℤ => t^4) (dotProduct_comm _ _)

theorem jxUpSelf {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : A * Aᵀ = (9:ℤ) • 1) (i j : Fin n) :
    dotProduct (A i) (A j) = if i = j then 9 else 0 := by
  change (A * Aᵀ) i j = _
  rw [hA, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split <;> simp

theorem jxUpPair {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (h : Unb9 n A B) :
    jxUpMom A B = (n:ℤ) * (81*9) := by
  obtain ⟨U, hU, hAB⟩ := h
  have hrow (i : Fin n) : (∑ j, dotProduct (A i) (B j)^4) = 81*9 := by
    calc
      _ = ∑ j, 81 * (U i j * U i j) := by
        refine sum_congr rfl fun j _ => ?_
        change ((A * Bᵀ) i j)^4 = _
        rw [hAB, Matrix.smul_apply, smul_eq_mul]
        rcases hU.1 i j with he | he | he <;> rw [he] <;> norm_num
      _ = 81 * dotProduct (U i) (U i) := (mul_sum _ _ _).symm
      _ = _ := by rw [jxUpSelf U hU.2, ite_eq_left rfl]
  simp only [jxUpMom, hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem jxUpper (n m : ℕ) (hn : 0 < n) (h : HasSet9 n m) :
    (25:ℤ)*m ≤ (n:ℤ)*m + 9*((n:ℤ)-1) := by
  obtain ⟨S, hm, hS⟩ := h
  let W : Option (↥S) → Matrix (Fin n) (Fin n) ℤ
    | none => (3:ℤ) • 1
    | some A => A.val
  have hself (t) : W t * (W t)ᵀ = (9:ℤ) • 1 := by
    cases t with
    | none =>
      simp only [W, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul]
      norm_num
    | some A => exact (hS.1 _ A.property).2
  have hstd (A : ↥S) : Unb9 n (W (some A)) (W none) := by
    refine ⟨A.val, hS.1 _ A.property, ?_⟩
    simp only [W, transpose_smul, transpose_one, Matrix.mul_smul, Matrix.mul_one]
  have hcross (t s) (hne : t ≠ s) : jxUpMom (W t) (W s) = (n:ℤ) * (81*9) := by
    cases t with
    | none =>
      cases s with
      | none => exact (hne rfl).elim
      | some B => rw [jxUpSymm, jxUpPair _ _ (hstd B)]
    | some A =>
      cases s with
      | none => exact jxUpPair _ _ (hstd A)
      | some B =>
        have hab : A.val ≠ B.val := fun h => hne (congrArg some (Subtype.ext h))
        exact jxUpPair _ _ (hS.2 _ A.property _ B.property hab)
  have hrow (t) : (∑ s, jxUpMom (W t) (W s)) =
      (n:ℤ) * 9^4 + (m:ℤ) * (n * (81*9) : ℤ) := by
    calc
      _ = ∑ s, ((if t = s then (n:ℤ)*9^4 - (n:ℤ)*(81*9) else 0) + (n:ℤ)*(81*9)) := by
        refine sum_congr rfl fun s _ => ?_
        by_cases he : t = s
        · subst s
          rw [ite_eq_left rfl, sub_add_cancel]
          simp [jxUpMom, jxUpSelf _ (hself t)]
        · rw [ite_eq_right he, zero_add, hcross t s he]
      _ = _ := by
        rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ t)]
        simp [hm]
        ring
  let x := fun a : Option (↥S) × Fin n => W a.1 a.2
  have hnorm (a) : dotProduct (x a) (x a) = 9 := by
    simp only [x, jxUpSelf _ (hself _), ite_true]
  have htotal : (∑ a, ∑ b, dotProduct (x a) (x b)^4) =
      ((m:ℤ)+1) * (n*9^4 + (m:ℤ) * (n * (81*9) : ℤ)) := by
    calc
      _ = ∑ t, ∑ s, jxUpMom (W t) (W s) := by
        simp only [Fintype.sum_prod_type, x, jxUpMom]
        exact sum_congr rfl fun t _ => sum_comm
      _ = _ := by simp [hrow, hm]
  have hw := jxWelch n x hnorm
  rw [htotal] at hw
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_coe, hm,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hw
  apply (mul_le_mul_iff_right₀ (show (0:ℤ) < 729 * (m+1:ℤ) * (n:ℤ)^2 by positivity)).mp
  linarith only [hw]

theorem jxLoRev {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (ha : A * A.transpose = (9 : ℤ) • 1) :
    A.transpose * A = (9 : ℤ) • 1 := by
  have hdet : A.det ≠ 0 := by
    intro hz
    have h := congrArg Matrix.det ha
    rw [det_mul, hz, zero_mul, det_smul, det_one, mul_one] at h
    exact (pow_ne_zero _ (by norm_num : (9 : ℤ) ≠ 0)) h.symm
  have hreg : IsLeftRegular A.det := fun _ _ => mul_left_cancel₀ hdet
  apply (Matrix.isRegular_of_isLeftRegular_det hreg).left
  dsimp only
  rw [← Matrix.mul_assoc, ha, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

theorem jxLoUnb {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ)
    (ha : IsW9 n A) (hb : IsW9 n B)
    (hab : ∀ i j, let t := dotProduct (A i) (B j)
      t = 0 ∨ t = 3 ∨ t = -3) : Unb9 n A B := by
  let U := Matrix.of fun i j => (A * B.transpose) i j / 3
  have hentry : ∀ i j, (A * B.transpose) i j = 0 ∨ (A * B.transpose) i j = 3 ∨
      (A * B.transpose) i j = -3 := hab
  have hu : A * B.transpose = (3 : ℤ) • U := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul]
    unfold U
    rw [Matrix.of_apply]
    rcases hentry i j with h | h | h <;> rw [h] <;> norm_num
  refine ⟨U, ⟨?_, ?_⟩, hu⟩
  · intro i j
    unfold U
    rw [Matrix.of_apply]
    rcases hentry i j with h | h | h <;> rw [h] <;> norm_num
  · have hprod : (A * B.transpose) * (A * B.transpose).transpose =
        (9 : ℤ) • ((9 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc B.transpose, jxLoRev hb.2, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, ha.2]
    rw [hu, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul] at hprod
    ext i j
    have hij := congrArg (fun X => X i j) hprod
    simp only [Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linarith only [hij]

theorem jxLower (n m : ℕ) (hn : 0 < n) (W : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (he : ∀ a i j, W a i j = -1 ∨ W a i j = 0 ∨ W a i j = 1)
    (hd : ∀ a b i j, let t := dotProduct (W a i) (W b j)
      if a = b then (if i = j then t = 9 else t = 0) else (t = 0 ∨ t = 3 ∨ t = -3)) :
    HasSet9 n m := by
  have hw : ∀ a, IsW9 n (W a) := by
    intro a
    refine ⟨he a, ?_⟩
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    change dotProduct (W a i) (W a j) = _
    by_cases hij : i = j <;> simpa [hij] using hd a a i j
  have hinj : Function.Injective W := by
    intro a b hab
    by_contra hne
    let i : Fin n := ⟨0, hn⟩
    have hii : dotProduct (W b i) (W b i) = 9 := by simpa using hd b b i i
    have h := hd a b i i
    simp [hne, hab, hii] at h
  refine ⟨univ.image W, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · intro A hA
    obtain ⟨a, _, rfl⟩ := mem_image.mp hA
    exact hw a
  · intro A hA B hB hne
    obtain ⟨a, _, rfl⟩ := mem_image.mp hA
    obtain ⟨b, _, rfl⟩ := mem_image.mp hB
    have hab : a ≠ b := fun heq => hne (congrArg W heq)
    apply jxLoUnb _ _ (hw a) (hw b)
    intro i j
    simpa only [ite_eq_right hab] using hd a b i j

def jxDigit (x : ℕ) : ℤ := if x%4 = 1 then 1 else if x%4 = 2 then -1 else 0

def jxDot : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | n+1, x, y => jxDigit x * jxDigit y + jxDot n (x/4) (y/4)

def jxAll : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, p => p n && jxAll n p

def jxRow (n code a i : ℕ) : ℕ := code / 4^(n*(n*a+i)) % 4^n

def jxVerify (n m code : ℕ) : Bool :=
  jxAll m fun a => jxAll m fun b => jxAll n fun i => jxAll n fun j =>
    let t := jxDot n (jxRow n code a i) (jxRow n code b j)
    if a = b then (if i = j then t == 9 else t == 0) else (t == 0 || t == 3 || t == -3)

theorem jxDigitMem (x : ℕ) : jxDigit x = -1 ∨ jxDigit x = 0 ∨ jxDigit x = 1 := by
  unfold jxDigit; split_ifs <;> simp

theorem jxAllTrue (n : ℕ) (p : ℕ → Bool) (h : jxAll n p = true) :
    ∀ i : ℕ, i < n → p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [jxAll, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi
    · exact h.1
    exact ih h.2 i hi

theorem jxDotEq (n x y : ℕ) :
    jxDot n x y = ∑ i : Fin n, jxDigit (x/4^i.val) * jxDigit (y/4^i.val) := by
  induction n generalizing x y with
  | zero => simp [jxDot]
  | succ n ih =>
    rw [jxDot, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, Nat.div_div_eq_div_mul,
      pow_succ']

theorem jxRead (n m code : ℕ) (hn : 0 < n) (h : jxVerify n m code = true) :
    HasSet9 n m := by
  let W := fun a : Fin m => Matrix.of fun i j : Fin n =>
    jxDigit (jxRow n code a.val i.val / 4^j.val)
  refine jxLower n m hn W (fun _ _ _ => jxDigitMem _) ?_
  intro a b i j
  unfold jxVerify at h
  have ht := jxAllTrue _ _ (jxAllTrue _ _ (jxAllTrue _ _ (jxAllTrue _ _ h a.val a.isLt)
    b.val b.isLt) i.val i.isLt) j.val j.isLt
  simp only [jxDotEq, ← Fin.ext_iff, Bool.or_eq_true, beq_iff_eq, apply_ite
    (fun b : Bool => b = true), or_assoc] at ht
  simpa only [W, Matrix.of_apply, dotProduct] using ht

def jxCode17 : ℕ := 9380446357954212233565700699885700982521734891603314146406324487984310784302317099741832149801542838781560547139293795120473549626214951550669077824608521949678364211879476161435695120277934129059496134638780718962822843954684171596980679824816700515398013550690552979631090454122573018343140809228404622609058337208921669685326105290171452583323166637931777571010936231020716969489070310106681359765107720210039937686617687746610391987518707412964897975091188590422930307288251801409380345912116367204850055807122547904435387554318960854558174026523805665105463478977658717857365945137408490779079917521528422479253154294250501027495303819118134764525311860639128613101932484907711003774963617850193767546134714703516424421457768652535734573819047940983560244091893914031175069604736382214208268400599800431564049888664497143034609228434436251203067870420020752320648

theorem jxDone17 : jxVerify 17 5 jxCode17 = true := by decide +kernel

def jxCode18 : ℕ := 934142817237631651409456941600390364373895996669368163370730285960531865994755947369344588770137598289855339268122343497040978352942342966658990736006429934625947377810481053803513855084507330111003690080178383139824238761793438918656883441063358854974445052807186710707651505438572551280380926955338641421992261412991708543043219012709731823402653930342920859327371395654280395314486504186753031212719771025831053705681766196359218271938809485319386655383544430531457440346151693972686343226059666402953753213786330635325434274699970327078855978979442903001348155065196688308007572716712328559308072960936457407639393590929550411568075007875483484803600061848115195460269808137255286584782631151155760536427411976365297943809266977826001194115319318520069771000435386905283545408

theorem jxDone18 : jxVerify 18 4 jxCode18 = true := by decide +kernel

def jxCode19 : ℕ := 14643244890273350286368311732956414849601755273582807257074770208877555499278889866686076004409856130379007414956662468114627279015386869595212165322132558934520713086328371909157341365992603653839944391531599699331887590008816552279149518062749550229512007882555557440388392986225938035386691068801743236749379040220565511662866118953027015100959806735012992395665999800474195291892477878980074256920653608706257434707650648368700673431795488497916486903803781982579705939638701303724019589914075455578603133907105295121386424533370982681038753051156028066850891997036925784526597903302683318554017982850670600036114601744357467198794251845941136885903692378095400197646997566064849796039047922276056865010435322101811067331364865850813629287476732385554564095552368434385472806418506690459264418107488875667190101841566940585259101996493667383416525977787226951715933463777683258018527302829723794615938517816960248977028212473390191578374036593527333861859286798531273084754363189585596814080012325320157805883731725946424575525084032612237721568413961687245355750806949145802022596403549074444643476348345451974517922181644044218368216054669428623099576290236987969215222792176085097202191956836904867652905789357912748140098339509288422378548846717889365113523110061144728472253550852839514170327556

theorem jxDone19 : jxVerify 19 6 jxCode19 = true := by decide +kernel

-- [NOTE] Each base-four numeral above packs the entries of the indicated appendix tables in row-major order, least significant digit first. Digit 2 denotes -1. All dot products are checked in the kernel.
-- The upper bounds use a fourth moment inequality with the coordinate basis adjoined. No general bound from Proposition 4.3 is assumed.
theorem prove_claim_21 : claim_21 := by
  refine ⟨⟨jxRead 17 5 jxCode17 (by decide) jxDone17, ?_⟩,
    ⟨jxRead 18 4 jxCode18 (by decide) jxDone18, ?_⟩⟩
  · intro h
    have hu := jxUpper 17 19 (by decide) h
    norm_num at hu
  · intro h
    have hu := jxUpper 18 22 (by decide) h
    norm_num at hu

theorem prove_claim_22 : claim_22 := by
  refine ⟨jxRead 19 6 jxCode19 (by decide) jxDone19, ?_⟩
  intro h
  have hu := jxUpper 19 28 (by decide) h
  norm_num at hu

end Sub.S11047
