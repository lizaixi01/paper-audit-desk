import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11130

open Finset
open scoped Classical

abbrev moneDigits {r : ℕ} (n : Fin r → ℕ) := ∀ t, Fin (n t)

-- The first digit is least significant. At each step, combine the
-- label of the remaining digits and the first digit by (q,a) ↦ a+n₁*q.
def moneLabel : ∀ {r : ℕ} (n : Fin r → ℕ), moneDigits n ≃ Fin (∏ i, n i)
  | 0, n => (Equiv.ofUnique (moneDigits n) (Fin 1)).trans (finCongr (by simp))
  | _+1, n =>
    (Fin.consEquiv (fun i => Fin (n i))).symm.trans <|
      (Equiv.prodComm _ _).trans <|
      (Equiv.prodCongr (moneLabel (fun i => n i.succ)) (Equiv.refl _)).trans <|
      finProdFinEquiv.trans (finCongr (by rw [Fin.prod_univ_succ n, mul_comm]))

theorem moneLabel_value {r : ℕ} (n : Fin r → ℕ) (a : moneDigits n) :
    (moneLabel n a).val = ∑ i, (a i).val * ∏ j, if j < i then n j else 1 := by
  induction r with
  | zero =>
    have h := (moneLabel n a).isLt
    simp only [Fintype.prod_empty] at h
    simp only [Fintype.sum_empty]
    omega
  | succ r ih =>
    have step : (moneLabel n a).val =
        (a 0).val + n 0 * (moneLabel (fun i => n i.succ) (fun i => a i.succ)).val := by
      rw [moneLabel]
      rfl
    rw [step, ih, Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    · simp
    · apply Finset.sum_congr rfl
      intro i _
      rw [Fin.prod_univ_succ (fun j => if j < i.succ then n j else 1)]
      simp [Fin.succ_lt_succ_iff, mul_left_comm]

-- Tuples of digits parametrize the elements of the direct sum.
def moneElement {r : ℕ} (n : Fin r → ℕ) (hp : ∀ t, 0 < n t) :
    moneDigits n ≃ (∀ t, ZMod (n t)) where
  toFun a t := ((a t).val : ZMod (n t))
  invFun g t := ⟨(g t).val, by
    have : NeZero (n t) := ⟨(hp t).ne'⟩
    exact ZMod.val_lt _⟩
  left_inv a := funext fun t => Fin.ext (ZMod.val_natCast_of_lt (a t).isLt)
  right_inv g := funext fun t => by
    have : NeZero (n t) := ⟨(hp t).ne'⟩
    exact ZMod.natCast_zmod_val (g t)

-- [REPAIR] Remark 2.1 uses the word positive, but the displayed index ranges in that remark and Lemma 4.1 include zero. Multiplicities of absent elements are zero. The proof also covers trivial factors and the empty product.
def claim_1 : Prop :=
  ∀ (r : ℕ) (n : Fin r → ℕ) (hp : ∀ t, 0 < n t),
    (∀ i j, i < j → n i ∣ n j) →
    ∀ y : Fin (∏ i, n i) → ℕ,
      (∑ a : moneDigits n, y (moneLabel n a) • moneElement n hp a) = 0 ↔
        ∀ t : Fin r,
          (∑ k : Fin (n t), k.val * ∑ a : moneDigits n with a t = k, y (moneLabel n a))
            ≡ 0 [MOD n t]

theorem moneGroupSum {r : ℕ} (n : Fin r → ℕ) (y : Fin (∏ i, n i) → ℕ) (t : Fin r) :
    (∑ k : Fin (n t), k.val * ∑ a : moneDigits n with a t = k, y (moneLabel n a)) =
      ∑ a : moneDigits n, (a t).val * y (moneLabel n a) := by
  rw [← Finset.sum_fiberwise univ (fun a : moneDigits n => a t)
    (fun a => (a t).val * y (moneLabel n a))]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [(Finset.mem_filter.mp ha).2]

theorem prove_claim_1 : claim_1 := by
  intro r n hp _chain y
  rw [funext_iff]
  apply forall_congr'
  intro t
  rw [moneGroupSum, Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff,
      Finset.sum_apply, Pi.zero_apply, Nat.cast_sum]
  apply iff_of_eq
  apply congrArg (fun z : ZMod (n t) => z = 0)
  apply Finset.sum_congr rfl
  intro a _
  rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_mul, mul_comm]
  rfl


-- Work in the invariant factor coordinates supplied in Section 2.
-- In particular there are no factors of order one, and every factor
-- divides the next one. The trivial group has r = 0.
def claim_2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (r : ℕ) (n : Fin r → ℕ),
    Nonempty (G ≃+ (∀ i, ZMod (n i))) →
    (∀ i, 1 < n i) → (∀ i j : Fin r, i ≤ j → n i ∣ n j) →
    ((∑ x : G, x) = 0 ↔ Odd (Fintype.card G) ∨
      (2 ≤ r ∧ ∃ i : Fin r, i.val + 2 = r ∧ 2 ∣ n i))

theorem mbResidue (m a : ℕ) [NeZero m] :
    a • (∑ j : ZMod m, j) = 0 ↔ Odd m ∨ Even a := by
  have eq : (∑ j : ZMod m, j) = ((∑ j ∈ range m, j : ℕ) : ZMod m) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => j) m, Nat.cast_sum]
    let bij : ZMod m ≃ Fin m := ⟨fun x => ⟨x.val,x.val_lt⟩,fun j => (j.val : ZMod m),
      fun x => ZMod.natCast_zmod_val x,fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt)⟩
    exact Fintype.sum_equiv bij _ _ (fun x => by
      change x = (x.val : ZMod m)
      rw [ZMod.natCast_zmod_val])
  rw [eq,nsmul_eq_mul,←Nat.cast_mul,ZMod.natCast_eq_zero_iff]
  have h : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [←Nat.mul_dvd_mul_iff_right (show 0 < 2 by decide),mul_assoc,
    sum_range_id_mul_two,mul_left_comm a m, Nat.mul_dvd_mul_iff_left h,
    ←even_iff_two_dvd,Nat.even_mul,Nat.even_sub h]
  simp [Nat.odd_iff, Nat.even_iff]
  omega

theorem mbCoord {G : Type} [AddCommGroup G] [Fintype G] {r : ℕ} (n : Fin r → ℕ)
    (e : G ≃+ (∀ i, ZMod (n i))) (hn : ∀ i, 1 < n i) (i : Fin r) :
    e (∑ x : G, x) i = 0 ↔ Odd (n i) ∨ Even (∏ j : {j // j ≠ i}, n j) := by
  let : ∀ j, NeZero (n j) := fun j => ⟨(zero_lt_one.trans (hn j)).ne'⟩
  let T := (j : {j // j ≠ i}) → ZMod (n j)
  let u : G ≃ (ZMod (n i) × T) := e.toEquiv.trans (Equiv.piSplitAt i (fun j => ZMod (n j)))
  have card : Fintype.card T = ∏ j : {j // j ≠ i}, n j := by
    unfold T
    rw [Fintype.card_pi]
    exact prod_congr rfl fun j _ => ZMod.card _
  rw [map_sum,Finset.sum_apply (M:=fun j => ZMod (n j)) i univ (fun x => e x),Fintype.sum_equiv u (fun x => e x i) Prod.fst (fun _ => rfl),
    Fintype.sum_prod_type]
  simp only [sum_const,card_univ,card]
  simpa only [Finset.smul_sum] using mbResidue (n i) (∏ j : {j // j ≠ i}, n j)

theorem mbHasEven {ι : Type} [Fintype ι] (f : ι → ℕ) (h : ¬ Odd (∏ j, f j)) :
    ∃ j, 2 ∣ f j := by
  by_contra! no
  apply h
  refine prod_induction _ Odd (fun _ _ a b => Nat.odd_mul.mpr ⟨a,b⟩) (by simp) ?_
  intro j _
  exact Nat.not_even_iff_odd.mp (fun u => no j (even_iff_two_dvd.mp u))

theorem prove_claim_2 : claim_2 := by
  intro G _ _ r n he hn hd
  obtain ⟨e⟩ := he
  have card : Fintype.card G = ∏ j, n j := by
    let : ∀ j, NeZero (n j) := fun j => ⟨(zero_lt_one.trans (hn j)).ne'⟩
    rw [Fintype.card_congr e.toEquiv,Fintype.card_pi]
    exact prod_congr rfl fun j _ => ZMod.card _
  rw [card]
  constructor
  · intro eq
    by_cases h : Odd (∏ j, n j)
    · exact Or.inl h
    obtain ⟨i,hi⟩ := mbHasEven n h
    have a := (mbCoord n e hn i).mp (by rw [eq,map_zero];rfl)
    have b := a.resolve_left (fun u => Nat.not_even_iff_odd.mpr u (even_iff_two_dvd.mpr hi))
    obtain ⟨⟨j,ne⟩,hj⟩ := mbHasEven (fun j : {j // j ≠ i} => n j)
      (fun u => Nat.not_even_iff_odd.mpr u b)
    have hr : 2 ≤ r := by omega
    let z : Fin r := ⟨r-2,by omega⟩
    refine Or.inr ⟨hr,z,by simp [z];omega,?_⟩
    have zl : z.val = r-2 := rfl
    by_cases le : i ≤ z
    · exact hi.trans (hd _ _ le)
    exact hj.trans (hd j z (by omega))
  intro v
  apply e.injective
  rw [map_zero]
  funext i
  apply (mbCoord n e hn i).mpr
  rcases v with odd | ⟨hr,j,pos,even⟩
  · apply Or.inl
    exact Nat.not_even_iff_odd.mp fun bad =>
      Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr
        ((even_iff_two_dvd.mp bad).trans (dvd_prod_of_mem n (mem_univ i))))
  apply Or.inr
  apply even_iff_two_dvd.mpr
  have alt : ∃ t : {j // j ≠ i}, 2 ∣ n t := by
    by_cases ne : j = i
    · let l : Fin r := ⟨r-1,by omega⟩
      have ll : l.val = r-1 := rfl
      exact ⟨⟨l,by omega⟩,even.trans (hd j l (by omega))⟩
    exact ⟨⟨j,ne⟩,even⟩
  obtain ⟨t,w⟩ := alt
  exact w.trans (dvd_prod_of_mem (fun j : {j // j ≠ i} => n j) (mem_univ t))

end Audit.A11130
