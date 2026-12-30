import Mathlib
import Audit.A2606

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11049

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

abbrev JyI := Fin 24
abbrev JyFour := JyI → JyI → JyI → JyI → ℤ
abbrev JySix := JyI → JyI → JyI → JyI → JyI → JyI → ℤ

def jyK (a b : JyI) : ℤ := if a = b then 1 else 0

def jyD : JyFour := fun a b c d => jyK a b * jyK c d + jyK a c * jyK b d + jyK a d * jyK b c

def jyQ {R : Type} [Fintype R] (x : R → JyI → ℤ) : JyFour :=
  fun a b c d => ∑ t, x t a * x t b * x t c * x t d

def jyT {R : Type} [Fintype R] (x : R → JyI → ℤ) : JySix :=
  fun a b c d e f => ∑ t, x t a * x t b * x t c * x t d * x t e * x t f

def jyLift (F : JyFour) : JySix := fun a b c d e f =>
  (jyK a b * F c d e f) +
  (jyK a c * F b d e f) +
  (jyK a d * F b c e f) +
  (jyK a e * F b c d f) +
  (jyK a f * F b c d e) +
  (jyK b c * F a d e f) +
  (jyK b d * F a c e f) +
  (jyK b e * F a c d f) +
  (jyK b f * F a c d e) +
  (jyK c d * F a b e f) +
  (jyK c e * F a b d f) +
  (jyK c f * F a b d e) +
  (jyK d e * F a b c f) +
  (jyK d f * F a b c e) +
  (jyK e f * F a b c d)

def jySym (T : JySix) : Prop :=
  ∀ a b c d e f, T a b c d e f = T b a c d e f ∧ T a b c d e f = T b c d e f a

def jyTr (T : JySix) : JyFour := fun a b c d => ∑ i, T i i a b c d

def jyIP (S T : JySix) : ℤ :=
  ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, S a b c d e f * T a b c d e f

def jyIP4 (S T : JyFour) : ℤ :=
  ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * T a b c d

def jyF {R : Type} [Fintype R] (x : R → JyI → ℤ) (p : ℤ) : JyFour :=
  fun a b c d => 126 * jyQ x a b c d - 243*p*jyD a b c d

theorem jyAdRot (S : JySix) (hs : jySym S) (T : JySix) :
    jyIP S T = jyIP S (fun a b c d e f => T f a b c d e) := by
  unfold jyIP
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
  rw [(hs f a b c d e).2]

theorem jyAdSwap (S : JySix) (hs : jySym S) (T : JySix) :
    jyIP S T = jyIP S (fun a b c d e f => T b a c d e f) := by
  unfold jyIP
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
  rw [(hs b a c d e f).1]

theorem jyAdFirst (S : JySix) (F : JyFour) (hs : jySym S) :
    jyIP S (fun a b c d e f => jyK a b * F c d e f) = jyIP4 (jyTr S) F := by
  rw [jyAdRot S hs, jyAdRot S hs]
  unfold jyIP jyIP4 jyTr
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun e _ => ?_
  simp only [jyK, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [(hs e e a b c d).2, (hs e a b c d e).2]

theorem jyAdAdd (S T U : JySix) :
    jyIP S (T + U) = jyIP S T + jyIP S U := by
  simp only [jyIP, Pi.add_apply, mul_add, sum_add_distrib]

theorem jyAd2 (S : JySix) (hs : jySym S) (T : JySix) :
    jyIP S T = jyIP S (fun a b c d e f => T a c b d e f) := by
  rw [jyAdRot S hs, jyAdSwap S hs]
  iterate 5 rw [jyAdRot S hs]

theorem jyAd3 (S : JySix) (hs : jySym S) (T : JySix) :
    jyIP S T = jyIP S (fun a b c d e f => T a b d c e f) := by
  rw [jyAdRot S hs, jyAd2 S hs]
  iterate 5 rw [jyAdRot S hs]

theorem jyAd4 (S : JySix) (hs : jySym S) (T : JySix) :
    jyIP S T = jyIP S (fun a b c d e f => T a b c e d f) := by
  rw [jyAdRot S hs, jyAd3 S hs]
  iterate 5 rw [jyAdRot S hs]

theorem jyAd5 (S : JySix) (hs : jySym S) (T : JySix) :
    jyIP S T = jyIP S (fun a b c d e f => T a b c d f e) := by
  rw [jyAdRot S hs, jyAd4 S hs]
  iterate 5 rw [jyAdRot S hs]

theorem jyAdj (S : JySix) (F : JyFour) (hs : jySym S) :
    jyIP S (jyLift F) = 15 * jyIP4 (jyTr S) F := by
  let tab : JySix := fun a b c d e f => jyK a b * F c d e f
  let tac : JySix := fun a b c d e f => jyK a c * F b d e f
  let tad : JySix := fun a b c d e f => jyK a d * F b c e f
  let tae : JySix := fun a b c d e f => jyK a e * F b c d f
  let taf : JySix := fun a b c d e f => jyK a f * F b c d e
  let tbc : JySix := fun a b c d e f => jyK b c * F a d e f
  let tbd : JySix := fun a b c d e f => jyK b d * F a c e f
  let tbe : JySix := fun a b c d e f => jyK b e * F a c d f
  let tbf : JySix := fun a b c d e f => jyK b f * F a c d e
  let tcd : JySix := fun a b c d e f => jyK c d * F a b e f
  let tce : JySix := fun a b c d e f => jyK c e * F a b d f
  let tcf : JySix := fun a b c d e f => jyK c f * F a b d e
  let tde : JySix := fun a b c d e f => jyK d e * F a b c f
  let tdf : JySix := fun a b c d e f => jyK d f * F a b c e
  let tef : JySix := fun a b c d e f => jyK e f * F a b c d
  have hab : jyIP S tab = jyIP4 (jyTr S) F := jyAdFirst S F hs
  have hac : jyIP S tac = jyIP4 (jyTr S) F := (jyAd2 S hs tab).symm.trans hab
  have had : jyIP S tad = jyIP4 (jyTr S) F := (jyAd3 S hs tac).symm.trans hac
  have hae : jyIP S tae = jyIP4 (jyTr S) F := (jyAd4 S hs tad).symm.trans had
  have haf : jyIP S taf = jyIP4 (jyTr S) F := (jyAd5 S hs tae).symm.trans hae
  have hbc : jyIP S tbc = jyIP4 (jyTr S) F := (jyAdSwap S hs tac).symm.trans hac
  have hbd : jyIP S tbd = jyIP4 (jyTr S) F := (jyAd3 S hs tbc).symm.trans hbc
  have hbe : jyIP S tbe = jyIP4 (jyTr S) F := (jyAd4 S hs tbd).symm.trans hbd
  have hbf : jyIP S tbf = jyIP4 (jyTr S) F := (jyAd5 S hs tbe).symm.trans hbe
  have hcd : jyIP S tcd = jyIP4 (jyTr S) F := (jyAd2 S hs tbd).symm.trans hbd
  have hce : jyIP S tce = jyIP4 (jyTr S) F := (jyAd4 S hs tcd).symm.trans hcd
  have hcf : jyIP S tcf = jyIP4 (jyTr S) F := (jyAd5 S hs tce).symm.trans hce
  have hde : jyIP S tde = jyIP4 (jyTr S) F := (jyAd3 S hs tce).symm.trans hce
  have hdf : jyIP S tdf = jyIP4 (jyTr S) F := (jyAd5 S hs tde).symm.trans hde
  have hef : jyIP S tef = jyIP4 (jyTr S) F := (jyAd4 S hs tdf).symm.trans hdf
  have hl : jyLift F =
      tab + tac + tad + tae + taf + tbc + tbd + tbe + tbf + tcd + tce + tcf + tde + tdf + tef := rfl
  rw [hl]
  simp only [jyAdAdd, hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef]
  ring

theorem jySmK (a b : JyI) : jyK a b = jyK b a := by
  simp only [jyK, eq_comm]

theorem jySmKSelf (a : JyI) : jyK a a = 1 := by simp [jyK]

theorem jySmSum (a : JyI) (g : JyI → ℤ) : (∑ i, jyK i a * g i) = g a := by
  simp [jyK, ite_mul]

theorem jySmSwap {R : Type} [Fintype R] (x : R → JyI → ℤ) (p : ℤ) (a b c d : JyI) :
    jyF x p a b c d = jyF x p b a c d := by
  have hq : jyQ x a b c d = jyQ x b a c d :=
    sum_congr rfl fun r _ => by ring
  have hd : jyD a b c d = jyD b a c d := by
    unfold jyD
    rw [jySmK b a]
    ring
  rw [jyF, jyF, hq, hd]

theorem jySmMid {R : Type} [Fintype R] (x : R → JyI → ℤ) (p : ℤ) (a b c d : JyI) :
    jyF x p a b c d = jyF x p a c b d := by
  have hq : jyQ x a b c d = jyQ x a c b d :=
    sum_congr rfl fun r _ => by ring
  have hd : jyD a b c d = jyD a c b d := by
    unfold jyD
    rw [jySmK c b]
    ring
  rw [jyF, jyF, hq, hd]

theorem jySmRot {R : Type} [Fintype R] (x : R → JyI → ℤ) (p : ℤ) (a b c d : JyI) :
    jyF x p a b c d = jyF x p b c d a := by
  have hq : jyQ x a b c d = jyQ x b c d a :=
    sum_congr rfl fun r _ => by ring
  have hd : jyD a b c d = jyD b c d a := by
    unfold jyD
    rw [jySmK d a, jySmK c a, jySmK b a]
    ring
  rw [jyF, jyF, hq, hd]

theorem jySmLift (F : JyFour)
    (hs : ∀ a b c d, F a b c d = F b a c d)
    (hr : ∀ a b c d, F a b c d = F b c d a) : jySym (jyLift F) := by
  intro a b c d e f
  constructor
  · unfold jyLift
    rw [jySmK b a, hs b a e f, hs b a d f, hs b a d e, hs b a c f, hs b a c e, hs b a c d]
    ac_rfl
  · unfold jyLift
    rw [jySmK b a, jySmK c a, jySmK d a, jySmK e a, jySmK f a,
      hr a b c d, hr a b c e, hr a b c f, hr a b d e, hr a b d f,
      hr a b e f, hr a c d e, hr a c d f, hr a c e f, hr a d e f]
    ac_rfl

theorem jySmT {R : Type} [Fintype R] (x : R → JyI → ℤ) : jySym (jyT x) := by
  intro a b c d e f
  constructor <;> unfold jyT <;> refine sum_congr rfl fun r _ => ?_ <;> ring

theorem jySmTrT {R : Type} [Fintype R] (x : R → JyI → ℤ)
    (h : ∀ r, dotProduct (x r) (x r) = 9) :
    jyTr (jyT x) = (fun a b c d => 9 * jyQ x a b c d) := by
  funext a b c d
  unfold dotProduct at h
  unfold jyTr jyT jyQ
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [← sum_mul, h]
  ring

theorem jySmTrQ {R : Type} [Fintype R] (x : R → JyI → ℤ) (p : ℤ)
    (h : ∀ r, dotProduct (x r) (x r) = 9)
    (h2 : ∀ a b, (∑ r, x r a * x r b) = 9*p*jyK a b) (a b : JyI) :
    (∑ i, jyQ x i i a b) = 81*p*jyK a b := by
  unfold dotProduct at h
  unfold jyQ
  rw [sum_comm]
  simp only [← sum_mul, h]
  simp only [mul_assoc, ← mul_sum, h2]
  ring

theorem jySmTrD (a b : JyI) : (∑ i, jyD i i a b) = 26 * jyK a b := by
  simp only [jyD, sum_add_distrib, jySmKSelf, one_mul, jySmSum, sum_const, card_univ,
    JyI, Fintype.card_fin, nsmul_eq_mul]
  rw [jySmK b a]
  norm_num
  ring

theorem jySmTrF {R : Type} [Fintype R] (x : R → JyI → ℤ) (p : ℤ)
    (h : ∀ r, dotProduct (x r) (x r) = 9)
    (h2 : ∀ a b, (∑ r, x r a * x r b) = 9*p*jyK a b) (a b : JyI) :
    (∑ i, jyF x p i i a b) = 3888*p*jyK a b := by
  simp only [jyF, sum_sub_distrib, ← mul_sum, jySmTrQ x p h h2, jySmTrD]
  ring

theorem jySmTrLift (F : JyFour) (A : ℤ)
    (hs : ∀ a b c d, F a b c d = F b a c d)
    (hm : ∀ a b c d, F a b c d = F a c b d)
    (hr : ∀ a b c d, F a b c d = F b c d a)
    (ht : ∀ a b, (∑ i, F i i a b) = A * jyK a b) (a b c d : JyI) :
    jyTr (jyLift F) a b c d = 32 * F a b c d + 2 * A * jyD a b c d := by
  simp only [jyTr, jyLift, sum_add_distrib, ← mul_sum, ht, jySmKSelf, one_mul, jySmSum,
    sum_const, card_univ, JyI, Fintype.card_fin, nsmul_eq_mul]
  rw [hs b a c d, hs c a b d, hm a c b d, hr d a b c]
  unfold jyD
  norm_num
  ring

theorem jySymm {R : Type} [Fintype R] (x : R → JyI → ℤ) (p : ℤ)
    (h : ∀ r, dotProduct (x r) (x r) = 9)
    (h2 : ∀ a b, (∑ r, x r a * x r b) = 9*p*jyK a b) :
    jySym (jyT x) ∧ jySym (jyLift (jyF x p)) ∧
      jyTr (jyT x) = (fun a b c d => 9 * jyQ x a b c d) ∧
      jyTr (jyLift (jyF x p)) = (fun a b c d => 448 * (9 * jyQ x a b c d)) := by
  refine ⟨jySmT x, jySmLift _ (jySmSwap x p) (jySmRot x p), jySmTrT x h, ?_⟩
  funext a b c d
  rw [jySmTrLift _ _ (jySmSwap x p) (jySmMid x p) (jySmRot x p) (jySmTrF x p h h2)]
  unfold jyF
  ring

theorem jySwap (S T : JySix) : jyIP S T = jyIP T S := by
  simp only [jyIP, mul_comm]

theorem jySplit {R : Type} [Fintype R] (x : R → JyI → ℤ) (S : JySix) :
    jyIP (jyT x) S = ∑ t, jyIP (fun a b c d e f =>
      x t a*x t b*x t c*x t d*x t e*x t f) S := by
  simp only [jyIP, jyT, sum_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun t : R => fun a =>
    ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, x t a*x t b*x t c*x t d*x t e*x t f * S a b c d e f)]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun e _ => sum_comm

theorem jySquare {R : Type} [Fintype R] (x : R → JyI → ℤ) :
    jyIP (jyT x) (jyT x) = ∑ a, ∑ b, dotProduct (x a) (x b)^6 := by
  rw [jySplit]
  refine sum_congr rfl fun a _ => ?_
  rw [jySwap,jySplit]
  refine sum_congr rfl fun b _ => ?_
  calc
    _ = ∑ i, ∑ j, ∑ k, ∑ l, ∑ u, ∑ v, (x a i*x b i)*(x a j*x b j)*(x a k*x b k)*
        (x a l*x b l)*(x a u*x b u)*(x a v*x b v) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
        sum_congr rfl fun l _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      ring
    _ = _ := by simp only [← sum_mul, ← mul_sum, dotProduct]; ring

theorem jyExpand (S T : JySix) :
    0 ≤ 448^2 * jyIP S S - 896 * jyIP S T + jyIP T T := by
  have h : 0 ≤ ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, (448*S a b c d e f - T a b c d e f)^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  simpa only [show ∀ x y : ℤ, (448*x-y)^2 = 448^2*(x*x)-896*(x*y)+y*y from
    fun x y => by ring, sum_add_distrib,sum_sub_distrib, ← mul_sum, jyIP] using h

theorem jyFour {R : Type} [Fintype R] (x : R → JyI → ℤ) (p : ℤ)
    (h : ∀ r, dotProduct (x r) (x r) = 9) :
    jyIP4 (jyQ x) (jyF x p) =
      126*(∑ a, ∑ b, dotProduct (x a) (x b)^4) - 243*p*3*81*(Fintype.card R:ℤ) := by
  let Q := ∑ r, jxWeQ (x r)
  have hq : jyIP4 (jyQ x) (jyQ x) = dotProduct Q Q := by
    simp only [jyIP4, dotProduct, Fintype.sum_prod_type, Q, Finset.sum_apply, jxWeQ, jyQ, JyI]
  have hd : jyIP4 (jyQ x) jyD = dotProduct Q (jxWeD 24) := by
    have hk (i j : JyI) : jyK i j = if j = i then 1 else 0 := by simp [jyK,eq_comm]
    have hd' (a b c d : JyI) : jyD a b c d = jxWeD 24 (a,b,c,d) := by
      unfold jyD
      rw [mul_comm (jyK a b),mul_comm (jyK a c)]
      simp only [hk, ite_mul, zero_mul, one_mul, jxWeD]
    simp only [jyIP4, dotProduct, Fintype.sum_prod_type, Q, Finset.sum_apply, jxWeQ, jyQ, hd']
  have he : jyIP4 (jyQ x) (jyF x p) =
      126 * jyIP4 (jyQ x) (jyQ x) - 243*p * jyIP4 (jyQ x) jyD := by
    simp only [jyIP4, jyF, mul_sub, show ∀ a b c : ℤ, a * (b*c) = b*(a*c) from mul_left_comm,
      sum_sub_distrib, ← mul_sum]
  rw [he,hq,hd]
  unfold Q
  rw [sum_dotProduct, sum_dotProduct]
  simp only [dotProduct_sum, jxWeQQ, jxWeQD, h, sum_const,
    card_univ, nsmul_eq_mul]
  ring

theorem jySix {R : Type} [Fintype R] (x : R → JyI → ℤ) (p : ℤ)
    (h : ∀ r, dotProduct (x r) (x r) = 9)
    (h2 : ∀ a b, (∑ r, x r a * x r b) = 9*p*jyK a b) :
    15*9*(126*(∑ a, ∑ b, dotProduct (x a) (x b) ^ 4) -
      243*p*3*81*(Fintype.card R:ℤ)) ≤ 448*(∑ a, ∑ b, dotProduct (x a) (x b)^6) := by
  obtain ⟨ht,hl,he,hf⟩ := jySymm x p h h2
  have hm := jyExpand (jyT x) (jyLift (jyF x p))
  rw [jySquare, jyAdj _ _ ht, jyAdj _ _ hl, he, hf] at hm
  have e1 : jyIP4 (fun a b c d => 9 * jyQ x a b c d) (jyF x p) =
      9 * jyIP4 (jyQ x) (jyF x p) := by simp only [jyIP4,mul_assoc,← mul_sum]
  have e2 : jyIP4 (fun a b c d => 448 * (9 * jyQ x a b c d)) (jyF x p) =
      448 * jyIP4 (fun a b c d => 9 * jyQ x a b c d) (jyF x p) := by
    simp only [jyIP4,mul_assoc,← mul_sum]
  rw [e2,e1,jyFour x p h] at hm
  linarith only [hm]

theorem jyHiPair {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ} (h : Unb9 n A B)
    (k : ℕ) (hk : k = 4 ∨ k = 6) (i : Fin n) :
    (∑ j, dotProduct (A i) (B j)^k) = 3^k * 9 := by
  obtain ⟨U, hU, hAB⟩ := h
  calc
    _ = ∑ j, 3^k * (U i j * U i j) := by
      refine sum_congr rfl fun j _ => ?_
      change ((A * Bᵀ) i j)^k = _
      rw [hAB, Matrix.smul_apply, smul_eq_mul]
      rcases hU.1 i j with he | he | he <;> rw [he] <;> rcases hk with rfl | rfl <;> norm_num
    _ = 3^k * dotProduct (U i) (U i) := (mul_sum _ _ _).symm
    _ = _ := by rw [jxUpSelf U hU.2, ite_eq_left rfl]

theorem jyHiMoment {n m : ℕ} {J : Type} [Fintype J] (hJ : Fintype.card J = m+1)
    (W : J → Matrix (Fin n) (Fin n) ℤ)
    (hself : ∀ t, W t * (W t)ᵀ = (9:ℤ) • 1)
    (hcross : ∀ t s, t ≠ s → Unb9 n (W t) (W s)) (k : ℕ) (hk : k = 4 ∨ k = 6) :
    let x := fun a : J × Fin n => W a.1 a.2
    (∑ a, ∑ b, dotProduct (x a) (x b)^k) =
      (Fintype.card (J × Fin n) : ℤ) * (9^k + (m:ℤ) * (3^k * 9)) := by
  intro x
  have hrow (a) : (∑ b, dotProduct (x a) (x b)^k) = 9^k + (m:ℤ) * (3^k * 9) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ s, ((if a.1 = s then (9:ℤ)^k - 3^k * 9 else 0) + 3^k * 9) := by
        refine sum_congr rfl fun s _ => ?_
        by_cases he : a.1 = s
        · subst s
          rw [ite_eq_left rfl, sub_add_cancel]
          simp [x, jxUpSelf _ (hself _), show k ≠ 0 by omega]
        · rw [ite_eq_right he, zero_add]
          exact jyHiPair (hcross _ _ he) k hk a.2
      _ = _ := by
        rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ a.1), sum_const, card_univ,
          hJ, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
  simp only [hrow, sum_const, card_univ, nsmul_eq_mul]

theorem jyHigh (m : ℕ) (h : HasSet9 24 m) : m ≤ 90 := by
  obtain ⟨S, hm, hS⟩ := h
  let W : Option (↥S) → Matrix JyI JyI ℤ
    | none => (3:ℤ) • 1
    | some A => A.val
  have hself (t) : W t * (W t)ᵀ = (9:ℤ) • 1 := by
    cases t with
    | none =>
      simp only [W, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul]
      norm_num
    | some A => exact (hS.1 _ A.property).2
  have hcross (t s) (hne : t ≠ s) : Unb9 24 (W t) (W s) := by
    cases t with
    | none =>
      cases s with
      | none => exact (hne rfl).elim
      | some B =>
        have hB := hS.1 _ B.property
        refine ⟨B.valᵀ, ⟨fun i j => hB.1 j i, ?_⟩, ?_⟩
        · rw [transpose_transpose]
          exact jxLoRev hB.2
        · simp only [W, Matrix.smul_mul, Matrix.one_mul]
    | some A =>
      cases s with
      | none =>
        refine ⟨A.val, hS.1 _ A.property, ?_⟩
        simp only [W, transpose_smul, transpose_one, Matrix.mul_smul, Matrix.mul_one]
      | some B =>
        exact hS.2 _ A.property _ B.property (fun e => hne (congrArg some (Subtype.ext e)))
  let x := fun a : Option (↥S) × JyI => W a.1 a.2
  have hJ : Fintype.card (Option (↥S)) = m+1 := by simp [hm]
  have hnorm (a) : dotProduct (x a) (x a) = 9 := by
    simp only [x, jxUpSelf _ (hself _), ite_true]
  have h2 (a b : JyI) : (∑ r, x r a * x r b) = 9*((m:ℤ)+1)*jyK a b := by
    have he (t) : (∑ i, W t i a * W t i b) = 9*jyK a b := by
      change ((W t)ᵀ * W t) a b = _
      rw [jxLoRev (hself t), Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      rfl
    simp only [Fintype.sum_prod_type, x, he, sum_const, card_univ, hJ, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    ring
  have h6 := jySix x ((m:ℤ)+1) hnorm h2
  have h4m := jyHiMoment hJ W hself hcross 4 (Or.inl rfl)
  have h6m := jyHiMoment hJ W hself hcross 6 (Or.inr rfl)
  dsimp only [x] at h6 h4m h6m
  rw [h4m, h6m] at h6
  simp only [Fintype.card_prod, hJ, JyI, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat] at h6
  by_contra! hlarge
  have h91 : (91:ℤ) ≤ m := by omega
  have hm1 : (0:ℤ) < (m:ℤ)+1 := by positivity
  linarith only [h6, hm1, mul_le_mul_of_nonneg_left h91 hm1.le]

def jxDigit (x : ℕ) : ℤ := if x%4 = 1 then 1 else if x%4 = 2 then -1 else 0

def jxDot : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | n+1, x, y => jxDigit x * jxDigit y + jxDot n (x/4) (y/4)

def jxAll : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, p => p n && jxAll n p

def jxRow (n code a i : ℕ) : ℕ := (code >>> (2*n*(n*a+i))) % 4^n

def jxBlock (n code a b : ℕ) : Bool :=
  jxAll n fun i => jxAll n fun j =>
    let t := jxDot n (jxRow n code a i) (jxRow n code b j)
    if a = b then (if i = j then t == 9 else t == 0) else (t == 0 || t == 3 || t == -3)

def jxVerify (n m code : ℕ) : Bool :=
  jxAll m fun a => jxAll (a+1) (jxBlock n code a)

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
  have hv (a b : Fin m) (i j : Fin n) (hab : b.val ≤ a.val) :
      let t := dotProduct (W a i) (W b j)
      if a = b then (if i = j then t = 9 else t = 0) else (t = 0 ∨ t = 3 ∨ t = -3) := by
    unfold jxVerify jxBlock at h
    have ht := jxAllTrue _ _ (jxAllTrue _ _ (jxAllTrue _ _ (jxAllTrue _ _ h a.val a.isLt)
      b.val (Nat.lt_succ_of_le hab)) i.val i.isLt) j.val j.isLt
    simp only [jxDotEq, ← Fin.ext_iff, Bool.or_eq_true, beq_iff_eq, apply_ite
      (fun b : Bool => b = true), or_assoc] at ht
    simpa only [W, Matrix.of_apply, dotProduct] using ht
  intro a b i j
  rcases le_total b.val a.val with hab | hab
  · exact hv a b i j hab
  · have hh := hv b a j i hab
    rw [dotProduct_comm] at hh
    simpa only [eq_comm] using hh

def jyCode21 : ℕ := 8422680637326207512762543245195538404258278632438715151064336657576831433509135799026506862164038158617720562100681546852228788234890392910735148736071328630050596069668614161376500345921751068109905240455490004247651837696445228678228135801212040880734165787134526504432341679435466131584153995799954053451323005747195640185112916390984440703406433706906803132258159925517752830375684275969252792597202677850733425050432115518987213751918958004242048515236538312031052302990070420370565375738091856180695155542239620232136579161767782450483768097179130625038684035431786634544349620827886470514774814763770461641682811598044531438330427468161997285144918959314779360952660783723360425866532554393000218311009271847534985138021654635290198103507448809259038257258593989364381829733598350697566277

theorem jyB21_0_0 : jxBlock 21 jyCode21 0 0 = true := by decide +kernel
theorem jyB21_1_0 : jxBlock 21 jyCode21 1 0 = true := by decide +kernel
theorem jyB21_1_1 : jxBlock 21 jyCode21 1 1 = true := by decide +kernel
theorem jyB21_2_0 : jxBlock 21 jyCode21 2 0 = true := by decide +kernel
theorem jyB21_2_1 : jxBlock 21 jyCode21 2 1 = true := by decide +kernel
theorem jyB21_2_2 : jxBlock 21 jyCode21 2 2 = true := by decide +kernel

theorem jyDone21 : jxVerify 21 3 jyCode21 = true := by
  simp only [jxVerify, jxAll, jyB21_0_0, jyB21_1_0, jyB21_1_1, jyB21_2_0, jyB21_2_1, jyB21_2_2, Bool.and_self]

def jyCode22 : ℕ := 30498357526154481515819594095877328192208869416957428176585389888035747810027183737978025095354554354222235473657532449195607117964539041648105245106481373034344316667067479060097316157190319486837703988880705444634682666071443932708251447539733332806436730787361864576899775065420871618941486465731281892714446363938449773488871728087345767202637678648117753899534850587368820720257652426018741468077478563958433923462774892475635266698015938907558509433282808213387387284390361779620253486787323735533924805528412341198811833430105381292491716247772925227515085881699866916782096

theorem jyB22_0_0 : jxBlock 22 jyCode22 0 0 = true := by decide +kernel
theorem jyB22_1_0 : jxBlock 22 jyCode22 1 0 = true := by decide +kernel
theorem jyB22_1_1 : jxBlock 22 jyCode22 1 1 = true := by decide +kernel

theorem jyDone22 : jxVerify 22 2 jyCode22 = true := by
  simp only [jxVerify, jxAll, jyB22_0_0, jyB22_1_0, jyB22_1_1, Bool.and_self]

def jyCode23 : ℕ := 1699132488904678104631351693025743109333684006532966326796550991671933230567779607231219626342543664784994548807328191590395570005431407751671301070174838616715940791787247132440354610416263279294529890090039620676658349655908330945151567144629102912313677940312286357902088806302912772610063867173437445249173163628895566219083400850693601858101239322187822991839000958498400726596801173624360608814901190169735513244534703323245155810019497519412054848377911419057365044217245519616853434619742478633591374155673844626743709005638631720996320560838537010656245747443892753035057752834535873478117702443375536326474316558880918660767649997132698736376440962175874409379235983551458480096474873589569861791657757892867780164270922615809229355960638415353115507369299131326304603036922047309655817271187623458741569893440613264674049989401461922340863132889149449994550710366236346261904324055739789335103629737950769576626156151544699890914267359124355505675249550490954564824897322859258046822542761169433254946203857288946912862301911223914259809734932039857845941570166004832494046636511210643841027097953087187244891543640886932525628973136021650066480486707722823561841351312187416434222646002906733394034132621819569819679144220821828833900723612029272940398018069408104763842483863886853426032592274389393868274302226464319995706377835895711714168497684040665341147616974061042076660022256207076168250866704086147567696099281180489255587744226908514429949126305213607832768954030995325825309498977356545198866892984968486666057567354059335700120570129398937291458728527121743447327342335248292457660858469337449919872704388219456789968313382890760872346458210190577614581245271612097045081651154884317107062127046058394570612930700748136510015305995832899031971133744490536230033046912864738411273109153812717158190999109571342157063182527167521329431721500932228606465258216891819409417589611855332351641589404685215228748683112811967157694580714134971325116439979946723174465172183306904146660935476329165719046266782796052977753621378773986489450115661568530581998384334912605405535170942231824021500449026465385113245424883900950342253550430833231590654803017265835953930301031324997483100165169716626209023975031191722604396408042013291464471638002404127209016124618535601222621542530147565520680988732121045174777443870006533753351714115654369574892268274815535725644748765237562255894961978356680364733246597548165421115177261262936883374484491202904325393233284544431758419759354301941944511158454754914638861502280225581259216860709307238635491075902475621736902036851793905626087977045549933269757676554658500686792178246759620420034101762843484290224439686215942674514385507950033376668850126478964785717676810172718886227127788860633109089236092004968652902922670989311346833955586935936983084816987302331317449625305098707079161744812086155805697

theorem jyB23_0_0 : jxBlock 23 jyCode23 0 0 = true := by decide +kernel
theorem jyB23_1_0 : jxBlock 23 jyCode23 1 0 = true := by decide +kernel
theorem jyB23_1_1 : jxBlock 23 jyCode23 1 1 = true := by decide +kernel
theorem jyB23_2_0 : jxBlock 23 jyCode23 2 0 = true := by decide +kernel
theorem jyB23_2_1 : jxBlock 23 jyCode23 2 1 = true := by decide +kernel
theorem jyB23_2_2 : jxBlock 23 jyCode23 2 2 = true := by decide +kernel
theorem jyB23_3_0 : jxBlock 23 jyCode23 3 0 = true := by decide +kernel
theorem jyB23_3_1 : jxBlock 23 jyCode23 3 1 = true := by decide +kernel
theorem jyB23_3_2 : jxBlock 23 jyCode23 3 2 = true := by decide +kernel
theorem jyB23_3_3 : jxBlock 23 jyCode23 3 3 = true := by decide +kernel
theorem jyB23_4_0 : jxBlock 23 jyCode23 4 0 = true := by decide +kernel
theorem jyB23_4_1 : jxBlock 23 jyCode23 4 1 = true := by decide +kernel
theorem jyB23_4_2 : jxBlock 23 jyCode23 4 2 = true := by decide +kernel
theorem jyB23_4_3 : jxBlock 23 jyCode23 4 3 = true := by decide +kernel
theorem jyB23_4_4 : jxBlock 23 jyCode23 4 4 = true := by decide +kernel
theorem jyB23_5_0 : jxBlock 23 jyCode23 5 0 = true := by decide +kernel
theorem jyB23_5_1 : jxBlock 23 jyCode23 5 1 = true := by decide +kernel
theorem jyB23_5_2 : jxBlock 23 jyCode23 5 2 = true := by decide +kernel
theorem jyB23_5_3 : jxBlock 23 jyCode23 5 3 = true := by decide +kernel
theorem jyB23_5_4 : jxBlock 23 jyCode23 5 4 = true := by decide +kernel
theorem jyB23_5_5 : jxBlock 23 jyCode23 5 5 = true := by decide +kernel
theorem jyB23_6_0 : jxBlock 23 jyCode23 6 0 = true := by decide +kernel
theorem jyB23_6_1 : jxBlock 23 jyCode23 6 1 = true := by decide +kernel
theorem jyB23_6_2 : jxBlock 23 jyCode23 6 2 = true := by decide +kernel
theorem jyB23_6_3 : jxBlock 23 jyCode23 6 3 = true := by decide +kernel
theorem jyB23_6_4 : jxBlock 23 jyCode23 6 4 = true := by decide +kernel
theorem jyB23_6_5 : jxBlock 23 jyCode23 6 5 = true := by decide +kernel
theorem jyB23_6_6 : jxBlock 23 jyCode23 6 6 = true := by decide +kernel
theorem jyB23_7_0 : jxBlock 23 jyCode23 7 0 = true := by decide +kernel
theorem jyB23_7_1 : jxBlock 23 jyCode23 7 1 = true := by decide +kernel
theorem jyB23_7_2 : jxBlock 23 jyCode23 7 2 = true := by decide +kernel
theorem jyB23_7_3 : jxBlock 23 jyCode23 7 3 = true := by decide +kernel
theorem jyB23_7_4 : jxBlock 23 jyCode23 7 4 = true := by decide +kernel
theorem jyB23_7_5 : jxBlock 23 jyCode23 7 5 = true := by decide +kernel
theorem jyB23_7_6 : jxBlock 23 jyCode23 7 6 = true := by decide +kernel
theorem jyB23_7_7 : jxBlock 23 jyCode23 7 7 = true := by decide +kernel
theorem jyB23_8_0 : jxBlock 23 jyCode23 8 0 = true := by decide +kernel
theorem jyB23_8_1 : jxBlock 23 jyCode23 8 1 = true := by decide +kernel
theorem jyB23_8_2 : jxBlock 23 jyCode23 8 2 = true := by decide +kernel
theorem jyB23_8_3 : jxBlock 23 jyCode23 8 3 = true := by decide +kernel
theorem jyB23_8_4 : jxBlock 23 jyCode23 8 4 = true := by decide +kernel
theorem jyB23_8_5 : jxBlock 23 jyCode23 8 5 = true := by decide +kernel
theorem jyB23_8_6 : jxBlock 23 jyCode23 8 6 = true := by decide +kernel
theorem jyB23_8_7 : jxBlock 23 jyCode23 8 7 = true := by decide +kernel
theorem jyB23_8_8 : jxBlock 23 jyCode23 8 8 = true := by decide +kernel

theorem jyDone23 : jxVerify 23 9 jyCode23 = true := by
  simp only [jxVerify, jxAll, jyB23_0_0, jyB23_1_0, jyB23_1_1, jyB23_2_0, jyB23_2_1, jyB23_2_2, jyB23_3_0, jyB23_3_1, jyB23_3_2, jyB23_3_3, jyB23_4_0, jyB23_4_1, jyB23_4_2, jyB23_4_3, jyB23_4_4, jyB23_5_0, jyB23_5_1, jyB23_5_2, jyB23_5_3, jyB23_5_4, jyB23_5_5, jyB23_6_0, jyB23_6_1, jyB23_6_2, jyB23_6_3, jyB23_6_4, jyB23_6_5, jyB23_6_6, jyB23_7_0, jyB23_7_1, jyB23_7_2, jyB23_7_3, jyB23_7_4, jyB23_7_5, jyB23_7_6, jyB23_7_7, jyB23_8_0, jyB23_8_1, jyB23_8_2, jyB23_8_3, jyB23_8_4, jyB23_8_5, jyB23_8_6, jyB23_8_7, jyB23_8_8, Bool.and_self]

def jyCode24 : ℕ := 514923359764567346742317071597044972539852919755675675796156545902077202272682526274897008541542735864198572839775743981150373825067368321036724681453787112641670459674359770474893734899019571403319038214596425641342251642930061129139218929246583059124240344519805613674834290743218050808245311859114824765475007536716623535623748007582441198363033615358362440478210906886023662699335488329040104817591857782917698738446190701273581860827753495253378105907202838213252901442249813658011524315193831304863579731794301711256035410488521073449581601809307583158596026558230056531582726180163200825895919067808099124338939434861370502051924656765192701517356249559895889951228190926193008195084955857368166942956921047654300435245168733466498365490852801848130620437425310889681686913970676187256970264783412442644311310657023539749405620213376441535793788071647467070737484338345374145730281010578346996529959557745835063953328265734895269408919922513083412570233257947249321615426718398737832171022703628387158660560449019111647482415139047187424294701303891901283882810434879512426654213235340503826166328176606957877644713277275597384629222684928846982651434106005998337803412519240053788195713615240187572659421031212991879208927898186189773636988216435475785900057195923655358740759585612803077035914455850651782794331347938406002827756111272453257113973669886465315958767598551379016695913218867340577811881098078301306878818633885937795582883659277330906252196738353585365361822080774835110431694309234964718468707567569954805432781909412733326131134227456383943631301824269706316102719696563527959435506507697611956336928696965235008339178517061102631794970089036912830304871763546075857256719820953466921361329276811938141568086380991249306961369256322643730061224723376712217935847667887169382296637179738674271937560597127170876225750933455697806601646926591037487305130688417068289243626064436328758235692017343492147535875182075418942315631728174380376208642743411289080149015168741264798361046411467266209835796950670276212573599181265932837007933511631778022420972676

theorem jyB24_0_0 : jxBlock 24 jyCode24 0 0 = true := by decide +kernel
theorem jyB24_1_0 : jxBlock 24 jyCode24 1 0 = true := by decide +kernel
theorem jyB24_1_1 : jxBlock 24 jyCode24 1 1 = true := by decide +kernel
theorem jyB24_2_0 : jxBlock 24 jyCode24 2 0 = true := by decide +kernel
theorem jyB24_2_1 : jxBlock 24 jyCode24 2 1 = true := by decide +kernel
theorem jyB24_2_2 : jxBlock 24 jyCode24 2 2 = true := by decide +kernel
theorem jyB24_3_0 : jxBlock 24 jyCode24 3 0 = true := by decide +kernel
theorem jyB24_3_1 : jxBlock 24 jyCode24 3 1 = true := by decide +kernel
theorem jyB24_3_2 : jxBlock 24 jyCode24 3 2 = true := by decide +kernel
theorem jyB24_3_3 : jxBlock 24 jyCode24 3 3 = true := by decide +kernel
theorem jyB24_4_0 : jxBlock 24 jyCode24 4 0 = true := by decide +kernel
theorem jyB24_4_1 : jxBlock 24 jyCode24 4 1 = true := by decide +kernel
theorem jyB24_4_2 : jxBlock 24 jyCode24 4 2 = true := by decide +kernel
theorem jyB24_4_3 : jxBlock 24 jyCode24 4 3 = true := by decide +kernel
theorem jyB24_4_4 : jxBlock 24 jyCode24 4 4 = true := by decide +kernel
theorem jyB24_5_0 : jxBlock 24 jyCode24 5 0 = true := by decide +kernel
theorem jyB24_5_1 : jxBlock 24 jyCode24 5 1 = true := by decide +kernel
theorem jyB24_5_2 : jxBlock 24 jyCode24 5 2 = true := by decide +kernel
theorem jyB24_5_3 : jxBlock 24 jyCode24 5 3 = true := by decide +kernel
theorem jyB24_5_4 : jxBlock 24 jyCode24 5 4 = true := by decide +kernel
theorem jyB24_5_5 : jxBlock 24 jyCode24 5 5 = true := by decide +kernel

theorem jyDone24 : jxVerify 24 6 jyCode24 = true := by
  simp only [jxVerify, jxAll, jyB24_0_0, jyB24_1_0, jyB24_1_1, jyB24_2_0, jyB24_2_1, jyB24_2_2, jyB24_3_0, jyB24_3_1, jyB24_3_2, jyB24_3_3, jyB24_4_0, jyB24_4_1, jyB24_4_2, jyB24_4_3, jyB24_4_4, jyB24_5_0, jyB24_5_1, jyB24_5_2, jyB24_5_3, jyB24_5_4, jyB24_5_5, Bool.and_self]

-- [NOTE] Proposition 6.13, L1670-1677. The lower bounds use explicit matrices checked entry by entry. The four numerals store successive rows, two bits per entry starting at the least significant bits, with 2 denoting -1.
-- [REPAIR] L1657-1661: the appendix supplies nine order-22 matrices but only two order-23 matrices. We use two of the former and prove the stated order-23 lower bound by independent witnesses, not by interchanging the conclusions.
-- For order 23 take B with rows i=0,...,22 and column labels (22,15,2,7,1,18,12,13,8,3,4,9,0,11,16,20,5,14,17,19,10,6,21,23). Entry (i,j) is 1 for label 23 or for a nonzero quadratic residue label-i modulo 23, and -1 otherwise.
-- The stored matrices are shifts by 1 through 9 of the first 23 columns of B, times B transposed, divided by 8. Only the verified integer matrices enter the proof.
-- The degree-six tensor estimate gives the stronger upper bound 90 at order 24. We do not use any numerical semidefinite solver.
theorem prove_claim_24 : claim_24 := by
  refine ⟨⟨jxRead 21 3 jyCode21 (by decide) jyDone21, ?_⟩,
    ⟨jxRead 22 2 jyCode22 (by decide) jyDone22, ?_⟩,
    ⟨jxRead 23 9 jyCode23 (by decide) jyDone23, ?_⟩,
    ⟨jxRead 24 6 jyCode24 (by decide) jyDone24, ?_⟩⟩
  · intro h
    have hu := jxUpper 21 46 (by decide) h
    norm_num at hu
  · intro h
    have hu := jxUpper 22 64 (by decide) h
    norm_num at hu
  · intro h
    have hu := jxUpper 23 100 (by decide) h
    norm_num at hu
  · intro h
    have hu := jyHigh 97 h
    omega

end Sub.S11049
