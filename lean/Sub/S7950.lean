import Mathlib
import Audit.A3110

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7950

open Audit.A3110

open Finset
open scoped Classical

-- Count linearly independent columns constrained to a nested family of
-- subspaces. At step k the preceding span has exactly q^k elements.
noncomputable def frames {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    {n : ℕ} (U : Fin n → Submodule K V) :=
  (univ : Finset (Fin n → V)).filter fun v => LinearIndependent K v ∧ ∀ i, v i ∈ U i

theorem frameMem {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    {n : ℕ} {U : Fin n → Submodule K V} {v : Fin n → V} :
    v ∈ frames U ↔ LinearIndependent K v ∧ ∀ i, v i ∈ U i := by
  rw [frames, mem_filter, and_iff_right (mem_univ _)]

noncomputable def subspaceSet {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    (W : Submodule K V) := univ.filter fun x => x ∈ W

theorem subspaceMem {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    {W : Submodule K V} {x : V} : x ∈ subspaceSet W ↔ x ∈ W := by simp [subspaceSet]

theorem subspaceCard {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    (W : Submodule K V) : (subspaceSet W).card = Nat.card W := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem frameNumber {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
    {n : ℕ} (U : Fin n → Submodule K V) (hu : Monotone U) :
    (frames U).card = ∏ i, (Nat.card (U i) - Nat.card K ^ i.val) := by
  induction n with
  | zero =>
    have h : frames U = univ := by
      ext x
      rw [frameMem, iff_true_intro (mem_univ _)]
      exact iff_true_intro ⟨linearIndependent_empty_type, fun i => Fin.elim0 i⟩
    rw [h,card_univ]
    simp
  | succ k ih =>
    let L (i : Fin k) := U i.castSucc
    let D (v : Fin k → V) :=
      subspaceSet (U (Fin.last k)) \ subspaceSet (Submodule.span K (Set.range v))
    let E : V × (Fin k → V) ≃ (Fin (k+1) → V) := Fin.snocEquiv (fun _ => V)
    have mem (v : Fin k → V) (x : V) :
        E (x,v) ∈ frames U ↔ v ∈ frames L ∧ x ∈ D v := by
      rw [frameMem,frameMem]
      change (LinearIndependent K (Fin.snoc v x : Fin (k+1) → V) ∧
        ∀ i, (Fin.snoc v x : Fin (k+1) → V) i ∈ U i) ↔ _
      rw [linearIndependent_finSnoc, Fin.forall_fin_succ']
      simp only [D,L,Fin.snoc_last,Fin.snoc_castSucc,mem_sdiff,subspaceMem]
      tauto
    have count (v : Fin k → V) (hv : v ∈ frames L) :
        (D v).card = Nat.card (U (Fin.last k)) - Nat.card K ^ k := by
      obtain ⟨hi,hv⟩ := frameMem.mp hv
      have hl : Submodule.span K (Set.range v) ≤ U (Fin.last k) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact hu (Fin.le_last i.castSucc) (hv i)
      unfold D
      have hsub : subspaceSet (Submodule.span K (Set.range v)) ⊆ subspaceSet (U (Fin.last k)) :=
        fun _ h => subspaceMem.mpr (hl (subspaceMem.mp h))
      rw [card_sdiff_of_subset hsub, subspaceCard, subspaceCard,
        Module.natCard_eq_pow_finrank (K := K) (V := Submodule.span K (Set.range v)),
        finrank_span_eq_card hi, Fintype.card_fin]
    have hc : (frames U).card = ((frames L).sigma D).card := by
      symm
      apply card_bij (fun u _ => E (u.2,u.1))
      · exact fun u h => (mem _ _).mpr (mem_sigma.mp h)
      · rintro ⟨v,x⟩ _ ⟨w,y⟩ _ he
        have he' : (x,v) = (y,w) := E.injective he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he'
        rfl
      · intro z hz
        obtain ⟨⟨x,v⟩,rfl⟩ := E.surjective z
        exact ⟨⟨v,x⟩,mem_sigma.mpr ((mem _ _).mp hz), rfl⟩
    rw [hc,card_sigma, sum_congr rfl count, sum_const,smul_eq_mul, Fin.prod_univ_castSucc,
      ih L (fun _ _ h => hu (Fin.castSucc_le_castSucc_iff.mpr h))]
    rfl

def window {n : ℕ} (p : ℕ) [Fact p.Prime] (e : Fin n → ℕ) (j : Fin n) :
    Submodule (ZMod p) (Fin n → ZMod p) where
  carrier := {v | ∀ i, e j < e i → v i = 0}
  add_mem' := by
    intro v w hv hw i h
    rw [Pi.add_apply, hv _ h, hw _ h, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro a v hv i h
    rw [Pi.smul_apply,hv _ h,smul_zero]

def activeRows {n : ℕ} (e : Fin n → ℕ) (j : Fin n) := univ.filter fun i => e i ≤ e j

theorem windowSize {n : ℕ} (p : ℕ) [Fact p.Prime] (e : Fin n → ℕ) (j : Fin n) :
    Nat.card (window p e j) = p ^ (activeRows e j).card := by
  let E : window p e j ≃ (↥(activeRows e j) → ZMod p) :=
    { toFun := fun v i => v.val i
      invFun := fun w => ⟨fun i => if h : i ∈ activeRows e j then w ⟨i,h⟩ else 0, by
        intro i hi
        exact dite_eq_right (show i ∉ activeRows e j from fun h => hi.not_ge (mem_filter.mp h).2)⟩
      left_inv := by
        intro v
        apply Subtype.ext
        funext i
        by_cases h : i ∈ activeRows e j
        · exact dite_eq_left h
        · have hi : e j < e i := lt_of_not_ge (fun he => h (mem_filter.mpr ⟨mem_univ _,he⟩))
          exact (dite_eq_right h).trans (v.property i hi).symm
      right_inv := fun w => funext fun i => dite_eq_left i.property }
  rw [Nat.card_congr E, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ZMod.card, Fintype.card_coe]

theorem windowMonotone {n : ℕ} (p : ℕ) [Fact p.Prime] {e : Fin n → ℕ} (he : Monotone e) :
    Monotone (window p e) := by
  intro i j hij v hv k hk
  exact hv k ((he hij).trans_lt hk)

abbrev Columns {n : ℕ} (p : ℕ) [Fact p.Prime] (e : Fin n → ℕ) :=
  ↥(frames (window p e))

def tailSize {n : ℕ} (p : ℕ) (e : Fin n → ℕ) (i j : Fin n) :=
  if e i ≤ e j then p^(e i-1) else p^e j

abbrev Tails {n : ℕ} (p : ℕ) (e : Fin n → ℕ) :=
  (i j : Fin n) → Fin (tailSize p e i j)

theorem columnsCard {n : ℕ} (p : ℕ) [Fact p.Prime] {e : Fin n → ℕ} (he : Monotone e) :
    Nat.card (Columns p e) = ∏ k, (p^(activeRows e k).card - p^k.val) := by
  unfold Columns
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,frameNumber _ (windowMonotone p he)]
  simp only [windowSize]
  rw [Nat.card_eq_fintype_card, ZMod.card]

theorem tailCard {n : ℕ} (p : ℕ) (e : Fin n → ℕ) :
    Nat.card (Tails p e) =
      (∏ j, (p ^ e j) ^ (n - (activeRows e j).card)) *
      ∏ i, (p ^ (e i - 1)) ^ (n + 1 - ((univ.filter fun j => e j < e i).card+1)) := by
  have h (i j : Fin n) :
      tailSize p e i j = (if e j < e i then p^e j else 1) *
        (if e i ≤ e j then p^(e i-1) else 1) := by
    unfold tailSize
    rcases le_or_gt (e i) (e j) with he|he
    · simp [he,he.not_gt]
    · simp [he,he.not_ge]
  unfold Tails
  rw [Nat.card_pi]
  simp only [Nat.card_pi,Nat.card_fin,h,prod_mul_distrib]
  apply congrArg₂ (· * ·)
  · rw [prod_comm]
    apply prod_congr rfl
    intro j _
    rw [← prod_filter,prod_const]
    have hc := card_filter_add_card_filter_not (s := univ) (fun i => e i ≤ e j)
    simp only [not_le, card_univ, Fintype.card_fin] at hc
    unfold activeRows
    rw [show n - (univ.filter fun i => e i ≤ e j).card =
      (univ.filter fun i => e j < e i).card by omega]
  · apply prod_congr rfl
    intro i _
    rw [← prod_filter,prod_const]
    have hc := card_filter_add_card_filter_not (s := univ) (fun j => e j < e i)
    simp only [not_lt, card_univ, Fintype.card_fin] at hc
    rw [show n + 1 - ((univ.filter fun j => e j < e i).card + 1) =
      (univ.filter fun j => e i ≤ e j).card by omega]

def liftDigit (p r s : ℕ) (x : ZMod p) (t : ℕ) : ℕ :=
  if r ≤ s then x.val + p*t else p^(r-s)*t

theorem digitDvd (p r s : ℕ) (x : ZMod p) (t : ℕ) :
    (p:ℤ)^(r-s) ∣ (liftDigit p r s x t:ℤ) := by
  unfold liftDigit
  split
  · next h => simp [Nat.sub_eq_zero_of_le h]
  · push_cast; exact dvd_mul_right _ _

theorem digitSmall {p r s t : ℕ} [Fact p.Prime] (hr : 0 < r) (x : ZMod p)
    (ht : t < if r ≤ s then p^(r-1) else p^s) : liftDigit p r s x t < p^r := by
  have hp := (Fact.out : p.Prime).pos
  unfold liftDigit
  split
  · next h =>
    rw [ite_eq_left h] at ht
    have hw := Nat.mul_le_mul_left p ht
    change p*(t+1) ≤ _ at hw
    rw [Nat.mul_succ, mul_comm p (p^(r-1)), ← pow_succ, Nat.sub_add_cancel hr] at hw
    have hx := ZMod.val_lt x
    omega
  · next h =>
    rw [ite_eq_right h] at ht
    have hw := Nat.mul_lt_mul_of_pos_left ht (pow_pos hp (r-s))
    rwa [Nat.pow_sub_mul_pow p (le_of_not_ge h)] at hw

theorem digitMod {p r s : ℕ} [Fact p.Prime] (x : ZMod p) (t : ℕ) (hx : s < r → x = 0) :
    (liftDigit p r s x t : ZMod p) = x := by
  unfold liftDigit
  split
  · rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  · next h =>
    have hs : s < r := lt_of_not_ge h
    rw [hx hs]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr
      (dvd_mul_of_dvd_left (dvd_pow_self p (Nat.sub_pos_of_lt hs).ne') _)

theorem digitUnique {p r s : ℕ} [Fact p.Prime] {x y : ZMod p} {u v : ℕ}
    (hx : s < r → x = 0) (hy : s < r → y = 0)
    (he : liftDigit p r s x u = liftDigit p r s y v) : x = y ∧ u = v := by
  have hp := (Fact.out : p.Prime).pos
  have heq : x = y := by
    rw [← digitMod x u hx, ← digitMod y v hy, he]
  subst y
  refine ⟨rfl, ?_⟩
  unfold liftDigit at he
  split at he
  · exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel he)
  · exact Nat.eq_of_mul_eq_mul_left (pow_pos hp _) he

theorem digitExists {p r s : ℕ} [Fact p.Prime] (hr : 0 < r)
    (a : ℤ) (ha : (p:ℤ)^(r-s) ∣ a) :
    ∃ t : ℕ, t < (if r ≤ s then p^(r-1) else p^s) ∧
      ((p^r:ℕ):ℤ) ∣ a - (liftDigit p r s (a:ZMod p) t:ℤ) := by
  let w := (a : ZMod (p^r)).val
  have hp := (Fact.out : p.Prime).pos
  have hmod : ((p^r:ℕ):ℤ) ∣ a - (w:ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast]
    simp [w]
  have hw : w < p^r := ZMod.val_lt _
  have hcast : (a:ZMod p) = (w:ZMod p) := by
    have hd : (p:ℤ) ∣ a - w := by
      rw [Nat.cast_pow] at hmod
      exact dvd_trans (dvd_pow_self _ hr.ne') hmod
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, sub_eq_zero] at hd
    exact hd
  by_cases h : r ≤ s
  · refine ⟨w/p,?_,?_⟩
    · rw [ite_eq_left h, Nat.div_lt_iff_lt_mul hp, ← pow_succ, Nat.sub_add_cancel hr]
      exact hw
    · rw [liftDigit,ite_eq_left h,hcast,ZMod.val_natCast,Nat.mod_add_div]
      exact hmod
  · have hdiv : p^(r-s) ∣ w := by
      have hd : (p:ℤ)^(r-s) ∣ a-w := by
        rw [Nat.cast_pow] at hmod
        exact dvd_trans (pow_dvd_pow _ (Nat.sub_le r s)) hmod
      have ht := dvd_sub ha hd
      rw [sub_sub_cancel, ← Nat.cast_pow, Int.natCast_dvd_natCast] at ht
      exact ht
    refine ⟨w/p^(r-s),?_,?_⟩
    · rw [ite_eq_right h, Nat.div_lt_iff_lt_mul (pow_pos hp _), mul_comm, Nat.pow_sub_mul_pow p (le_of_not_ge h)]
      exact hw
    · rw [liftDigit,ite_eq_right h,Nat.mul_div_cancel' hdiv]
      exact hmod

abbrev LiftData {n : ℕ} (p : ℕ) [Fact p.Prime] (e : Fin n → ℕ) := Columns p e × Tails p e

def chosenMatrix {n p : ℕ} [Fact p.Prime] {e : Fin n → ℕ} (he : Monotone e)
    (z : LiftData p e) : rpRing p e he :=
  ⟨Matrix.of (fun i j => (liftDigit p (e i) (e j) (z.1.val j i) (z.2 i j).val : ℤ)),
    fun i j _ => digitDvd p (e i) (e j) _ _⟩

theorem forcedZero {n p : ℕ} [Fact p.Prime] {e : Fin n → ℕ}
    (z : LiftData p e) (i j : Fin n) : e j < e i → z.1.val j i = 0 :=
  (frameMem.mp z.1.property).2 j i

theorem chosenColumns {n p : ℕ} [Fact p.Prime] {e : Fin n → ℕ} (he : Monotone e)
    (z : LiftData p e) :
    ((Int.castRingHom (ZMod p)).mapMatrix (chosenMatrix he z).val).col = z.1.val := by
  funext j i
  change (((liftDigit p (e i) (e j) (z.1.val j i) (z.2 i j).val:ℤ):ZMod p)) = _
  rw [Int.cast_natCast]
  exact digitMod _ _ (forcedZero z i j)

noncomputable def chosenAuto {n p : ℕ} [hp : Fact p.Prime] {e : Fin n → ℕ}
    (hpos : ∀ i, 0 < e i) (he : Monotone e) (z : LiftData p e) :
    hpGroup p e ≃+ hpGroup p e :=
  AddEquiv.ofBijective (psiHP he (chosenMatrix he z)) (by
    rw [prove_claim_7 p n e hp.out hpos he, ← Matrix.linearIndependent_col_iff_isUnit,
      chosenColumns]
    exact (frameMem.mp z.1.property).1)

theorem sameAction {n p : ℕ} [hp : Fact p.Prime] {e : Fin n → ℕ}
    (hpos : ∀ i, 0 < e i) (he : Monotone e) (A B : rpRing p e he) :
    psiHP he A = psiHP he B ↔ ∀ i j, ((p^e i:ℕ):ℤ) ∣ A.val i j - B.val i j := by
  rw [← sub_eq_zero, ← map_sub, prove_claim_5 p n e hp.out hpos he]
  simp only [Nat.cast_pow]
  rfl

theorem chosenInjective {n p : ℕ} [Fact p.Prime] {e : Fin n → ℕ}
    (hpos : ∀ i, 0 < e i) (he : Monotone e) :
    Function.Injective (chosenAuto (p := p) hpos he) := by
  intro z w hz
  have h : psiHP he (chosenMatrix he z) = psiHP he (chosenMatrix he w) :=
    AddMonoidHom.ext fun x => DFunLike.congr_fun hz x
  have hall (i j : Fin n) :
      z.1.val j i = w.1.val j i ∧ (z.2 i j).val = (w.2 i j).val := by
    have ht := (sameAction hpos he _ _).mp h i j
    change ((p^e i:ℕ):ℤ) ∣ (liftDigit p (e i) (e j) (z.1.val j i) (z.2 i j).val:ℤ) -
      (liftDigit p (e i) (e j) (w.1.val j i) (w.2 i j).val:ℤ) at ht
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast, sub_eq_zero, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (digitSmall (hpos i) _ (z.2 i j).isLt),
      Nat.mod_eq_of_lt (digitSmall (hpos i) _ (w.2 i j).isLt)] at ht
    exact digitUnique (forcedZero z i j) (forcedZero w i j) ht
  exact Prod.ext (Subtype.ext (funext fun j => funext fun i => (hall i j).1))
    (funext fun i => funext fun j => Fin.ext (hall i j).2)

theorem chosenSurjective {n p : ℕ} [hp : Fact p.Prime] {e : Fin n → ℕ}
    (hpos : ∀ i, 0 < e i) (he : Monotone e) :
    Function.Surjective (chosenAuto (p := p) hpos he) := by
  intro f
  obtain ⟨A,hA⟩ := (prove_claim_4 p n e hp.out hpos he).1 f.toAddMonoidHom
  have hdiv (i j : Fin n) : (p:ℤ) ^ (e i - e j) ∣ A.val i j := by
    rcases le_total j i with hji|hij
    · exact A.property i j hji
    · simp [Nat.sub_eq_zero_of_le (he hij)]
  let v (j i : Fin n) := (A.val i j : ZMod p)
  have hv : v ∈ frames (window p e) := by
    apply frameMem.mpr
    constructor
    · change LinearIndependent (ZMod p) ((Int.castRingHom (ZMod p)).mapMatrix A.val).col
      rw [Matrix.linearIndependent_col_iff_isUnit, ← prove_claim_7 p n e hp.out hpos he, hA]
      exact f.bijective
    · intro j i hij
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
        (dvd_trans (dvd_pow_self _ (Nat.sub_pos_of_lt hij).ne') (hdiv i j))
  choose t ht hd using fun i j => digitExists (hpos i) (A.val i j) (hdiv i j)
  let z : LiftData p e := (⟨v,hv⟩, fun i j => ⟨t i j, ht i j⟩)
  have hz : psiHP he A = psiHP he (chosenMatrix he z) :=
    (sameAction hpos he _ _).mpr hd
  exact ⟨z, AddEquiv.ext fun x => DFunLike.congr_fun (hz.symm.trans hA) x⟩

theorem prove_claim_8 : Audit.A3110.claim_8 := by
  intro p n e hp hpos he
  have _ : Fact p.Prime := ⟨hp⟩
  let E := Equiv.ofBijective (chosenAuto (p := p) hpos he)
    ⟨chosenInjective hpos he, chosenSurjective hpos he⟩
  dsimp only
  rw [← Nat.card_congr E, Nat.card_prod, columnsCard p he, tailCard, ← mul_assoc]
  rfl

end Sub.S7950
