import Mathlib
import Audit.A3489

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7371

open Audit.A3489

def qPow {G : Type*} [Monoid G] (x : G) (b : Bool) : G :=
  if b then x else 1

def qElem (N : ℕ) (b c a : Bool) : Equiv.Perm (Fin N → Bool) :=
  qPow (permC N) b * qPow (permA N) c * qPow (permR N) a

lemma qElem_apply (N : ℕ) (b c a : Bool) (s : Fin N → Bool) (i : Fin N) :
    qElem N b c a s i =
      let base := if a then s ⟨N - 1 - i.1, by omega⟩ else s i
      let afterA := if c ∧ i.1 % 2 = 0 then !base else base
      if b then !afterA else afterA := by
  unfold qElem qPow
  cases b <;> cases c <;> cases a <;>
    simp [permC, permA, permR, opC, opA, opR]

lemma qElem_R_apply (N : ℕ) (s : Fin N → Bool) (i : Fin N) :
    qElem N false false true s i = s ⟨N - 1 - i.1, by omega⟩ := by
  rw [qElem_apply]
  simp

lemma qElem_RC_apply (N : ℕ) (s : Fin N → Bool) (i : Fin N) :
    qElem N true false true s i = !s ⟨N - 1 - i.1, by omega⟩ := by
  rw [qElem_apply]
  simp

lemma qElem_mem (N : ℕ) (b c a : Bool) : qElem N b c a ∈ symGroup N := by
  have hC : qPow (permC N) b ∈ symGroup N := by
    cases b
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (by simp [qPow])
  have hA : qPow (permA N) c ∈ symGroup N := by
    cases c
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (by simp [qPow])
  have hR : qPow (permR N) a ∈ symGroup N := by
    cases a
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (by simp [qPow])
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hC hA) hR

lemma qPermR_sq (N : ℕ) : permR N * permR N = 1 := by
  ext s i; simp [permR, opR]; congr 1; exact Fin.ext (by dsimp; omega)

lemma qPermC_sq (N : ℕ) : permC N * permC N = 1 := by
  ext s i; simp [permC, opC]

lemma qPermA_sq (N : ℕ) : permA N * permA N = 1 := by
  ext s i; simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, permA, opA, Equiv.coe_fn_mk]
  split_ifs <;> simp

lemma qPermR_mul_qPermC (N : ℕ) : permR N * permC N = permC N * permR N := by
  ext s i; rfl

lemma qPermC_mul_qPermA (N : ℕ) : permC N * permA N = permA N * permC N := by
  ext s i; simp only [Equiv.Perm.mul_apply, permC, permA, opC, opA, Equiv.coe_fn_mk]
  split_ifs <;> simp

lemma qPermR_mul_qPermA_odd {N : ℕ} (hodd : Odd N) :
    permR N * permA N = permA N * permR N := by
  ext s i
  simp only [Equiv.Perm.mul_apply, permR, permA, opR, opA, Equiv.coe_fn_mk]
  rcases hodd with ⟨t, rfl⟩
  have hpar : (2 * t + 1 - 1 - i.1) % 2 = i.1 % 2 := by omega
  rw [hpar]

lemma qPermR_mul_qPermA_even {N : ℕ} (heven : Even N) :
    permR N * permA N = permC N * permA N * permR N := by
  ext s i
  simp only [Equiv.Perm.mul_apply, permR, permA, permC, opR, opA, opC, Equiv.coe_fn_mk]
  rcases heven with ⟨t, rfl⟩
  by_cases hi : i.1 % 2 = 0
  · have hi' : (t + t - 1 - i.1) % 2 ≠ 0 := by omega
    simp [hi, hi']
  · have hi' : (t + t - 1 - i.1) % 2 = 0 := by omega
    simp [hi, hi']

lemma qPow_mul_self {G : Type*} [Monoid G] {x : G} (hx : x * x = 1) (a b : Bool) :
    qPow x a * qPow x b = qPow x (xor a b) := by
  cases a <;> cases b <;> simp [qPow, hx]

lemma qPow_comm {G : Type*} [Monoid G] {x y : G} (h : x * y = y * x) (a b : Bool) :
    qPow x a * qPow y b = qPow y b * qPow x a := by
  cases a <;> cases b <;> simp [qPow, h]

lemma qElem_mul_odd {N : ℕ} (hodd : Odd N) (b1 c1 a1 b2 c2 a2 : Bool) :
    qElem N b1 c1 a1 * qElem N b2 c2 a2 =
      qElem N (xor b1 b2) (xor c1 c2) (xor a1 a2) := by
  unfold qElem
  have hRC := qPow_comm (qPermR_mul_qPermC N) a1 b2
  have hRA := qPow_comm (qPermR_mul_qPermA_odd hodd) a1 c2
  have hCA := qPow_comm (qPermC_mul_qPermA N).symm c1 b2
  calc
    (qPow (permC N) b1 * qPow (permA N) c1 * qPow (permR N) a1) *
        (qPow (permC N) b2 * qPow (permA N) c2 * qPow (permR N) a2)
      = qPow (permC N) b1 * qPow (permA N) c1 * (qPow (permR N) a1 * qPow (permC N) b2) *
          qPow (permA N) c2 * qPow (permR N) a2 := by simp only [mul_assoc]
    _ = qPow (permC N) b1 * (qPow (permA N) c1 * qPow (permC N) b2) *
          (qPow (permR N) a1 * qPow (permA N) c2) * qPow (permR N) a2 := by
        rw [hRC]; simp only [mul_assoc]
    _ = (qPow (permC N) b1 * qPow (permC N) b2) *
          (qPow (permA N) c1 * qPow (permA N) c2) *
          (qPow (permR N) a1 * qPow (permR N) a2) := by
        rw [hCA, hRA]; simp only [mul_assoc]
    _ = qPow (permC N) (xor b1 b2) * qPow (permA N) (xor c1 c2) *
          qPow (permR N) (xor a1 a2) := by
        rw [qPow_mul_self (qPermC_sq N), qPow_mul_self (qPermA_sq N),
            qPow_mul_self (qPermR_sq N)]

lemma qElem_mul_even {N : ℕ} (heven : Even N) (b1 c1 a1 b2 c2 a2 : Bool) :
    qElem N b1 c1 a1 * qElem N b2 c2 a2 =
      qElem N (xor (xor b1 b2) (a1 && c2)) (xor c1 c2) (xor a1 a2) := by
  unfold qElem
  have hRC := qPow_comm (qPermR_mul_qPermC N) a1 b2
  have hCA := qPow_comm (qPermC_mul_qPermA N).symm c1 b2
  have hRA : qPow (permR N) a1 * qPow (permA N) c2 =
      qPow (permC N) (a1 && c2) * qPow (permA N) c2 * qPow (permR N) a1 := by
    cases a1 <;> cases c2 <;> simp [qPow, qPermR_mul_qPermA_even heven]
  have hCA2 := qPow_comm (qPermC_mul_qPermA N).symm c1 (a1 && c2)
  calc
    (qPow (permC N) b1 * qPow (permA N) c1 * qPow (permR N) a1) *
        (qPow (permC N) b2 * qPow (permA N) c2 * qPow (permR N) a2)
      = qPow (permC N) b1 * qPow (permA N) c1 * (qPow (permR N) a1 * qPow (permC N) b2) *
          qPow (permA N) c2 * qPow (permR N) a2 := by simp only [mul_assoc]
    _ = qPow (permC N) b1 * (qPow (permA N) c1 * qPow (permC N) b2) *
          (qPow (permR N) a1 * qPow (permA N) c2) * qPow (permR N) a2 := by
        rw [hRC]; simp only [mul_assoc]
    _ = (qPow (permC N) b1 * qPow (permC N) b2) *
          (qPow (permA N) c1 * qPow (permC N) (a1 && c2)) *
          qPow (permA N) c2 * (qPow (permR N) a1 * qPow (permR N) a2) := by
        rw [hCA, hRA]; simp only [mul_assoc]
    _ = (qPow (permC N) b1 * qPow (permC N) b2 * qPow (permC N) (a1 && c2)) *
          (qPow (permA N) c1 * qPow (permA N) c2) *
          (qPow (permR N) a1 * qPow (permR N) a2) := by
        rw [hCA2]; simp only [mul_assoc]
    _ = qPow (permC N) (xor (xor b1 b2) (a1 && c2)) * qPow (permA N) (xor c1 c2) *
          qPow (permR N) (xor a1 a2) := by
        rw [qPow_mul_self (qPermC_sq N), qPow_mul_self (qPermC_sq N),
            qPow_mul_self (qPermA_sq N), qPow_mul_self (qPermR_sq N)]
lemma qGroup_mem_range (N : ℕ) (g : Equiv.Perm (Fin N → Bool)) (hg : g ∈ symGroup N) :
    ∃ b c a : Bool, g = qElem N b c a := by
  let H : Subgroup (Equiv.Perm (Fin N → Bool)) :=
    { carrier := {x | ∃ b c a : Bool, x = qElem N b c a}
      one_mem' := ⟨false, false, false, by simp [qElem, qPow]⟩
      mul_mem' := by
        rintro _ _ ⟨b1, c1, a1, rfl⟩ ⟨b2, c2, a2, rfl⟩
        rcases Nat.even_or_odd N with hev | hodd
        · exact ⟨_, _, _, qElem_mul_even hev b1 c1 a1 b2 c2 a2⟩
        · exact ⟨_, _, _, qElem_mul_odd hodd b1 c1 a1 b2 c2 a2⟩
      inv_mem' := by
        rintro _ ⟨b, c, a, rfl⟩
        rcases Nat.even_or_odd N with hev | hodd
        · refine ⟨xor b (a && c), c, a, ?_⟩
          apply inv_eq_of_mul_eq_one_right
          rw [qElem_mul_even hev]
          cases b <;> cases c <;> cases a <;> simp [qElem, qPow]
        · refine ⟨b, c, a, ?_⟩
          apply inv_eq_of_mul_eq_one_right
          rw [qElem_mul_odd hodd]
          cases b <;> cases c <;> cases a <;> simp [qElem, qPow] }
  have hle : symGroup N ≤ H := by
    unfold symGroup
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact ⟨false, false, true, by simp [qElem, qPow]⟩
    · exact ⟨true, false, false, by simp [qElem, qPow]⟩
    · exact ⟨false, true, false, by simp [qElem, qPow]⟩
  exact hle hg

lemma qElem_inj {N : ℕ} (hN : 2 ≤ N) :
    Function.Injective (fun p : Bool × Bool × Bool => qElem N p.1 p.2.1 p.2.2) := by
  rintro ⟨b1, c1, a1⟩ ⟨b2, c2, a2⟩ heq
  have htrue1 : qElem N b1 c1 a1 (fun _ => true) ⟨1, by omega⟩ =
      qElem N b2 c2 a2 (fun _ => true) ⟨1, by omega⟩ :=
    congrFun (congrArg (fun g : Equiv.Perm _ => g (fun _ => true)) heq) ⟨1, by omega⟩
  rw [qElem_apply, qElem_apply] at htrue1
  have hb : b1 = b2 := by
    cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> cases a1 <;> cases a2 <;> simp_all
  subst hb
  have htrue0 : qElem N b1 c1 a1 (fun _ => true) ⟨0, by omega⟩ =
      qElem N b1 c2 a2 (fun _ => true) ⟨0, by omega⟩ :=
    congrFun (congrArg (fun g : Equiv.Perm _ => g (fun _ => true)) heq) ⟨0, by omega⟩
  rw [qElem_apply, qElem_apply] at htrue0
  have hc : c1 = c2 := by
    cases b1 <;> cases c1 <;> cases c2 <;> cases a1 <;> cases a2 <;> simp_all
  subst hc
  let s0 : Fin N → Bool := fun i => decide (i.1 = 0)
  have hs0 : qElem N b1 c1 a1 s0 ⟨0, by omega⟩ = qElem N b1 c1 a2 s0 ⟨0, by omega⟩ :=
    congrFun (congrArg (fun g : Equiv.Perm _ => g s0) heq) ⟨0, by omega⟩
  rw [qElem_apply, qElem_apply] at hs0
  have hne0 : N - 1 ≠ 0 := by omega
  have ha : a1 = a2 := by
    cases b1 <;> cases c1 <;> cases a1 <;> cases a2 <;> simp [s0, hne0] at hs0 <;> rfl
  subst ha
  rfl

noncomputable def qEquiv (N : ℕ) (hN : 2 ≤ N) : Bool × Bool × Bool ≃ symGroup N :=
  Equiv.ofBijective
    (fun p => (⟨qElem N p.1 p.2.1 p.2.2, qElem_mem N p.1 p.2.1 p.2.2⟩ : symGroup N))
    ⟨fun p q h => qElem_inj hN (congrArg Subtype.val h),
     fun ⟨g, hg⟩ => by
       rcases qGroup_mem_range N g hg with ⟨b, c, a, rfl⟩
       exact ⟨(b, c, a), rfl⟩⟩
lemma qBurnside (N : ℕ) (hN : 2 ≤ N) :
    8 * numSymClasses N =
      ∑ p : Bool × Bool × Bool,
        Nat.card {s : Fin N → Bool // qElem N p.1 p.2.1 p.2.2 s = s} := by
  classical
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (symGroup N) (Fin N → Bool)
  have hcardG : Fintype.card (symGroup N) = 8 := by
    rw [← Fintype.card_congr (qEquiv N hN)]
    decide
  have horb : Fintype.card (Quotient (MulAction.orbitRel (symGroup N) (Fin N → Bool))) =
      numSymClasses N := (Nat.card_eq_fintype_card).symm
  rw [hcardG, horb, mul_comm] at hburn
  rw [← hburn]
  rw [← Fintype.sum_equiv (qEquiv N hN)
    (fun p => Nat.card {s : Fin N → Bool // qElem N p.1 p.2.1 p.2.2 s = s})
    (fun g => Fintype.card (MulAction.fixedBy (Fin N → Bool) g))]
  intro p
  rw [Nat.card_eq_fintype_card]
  rfl

lemma qFixed_id (N : ℕ) :
    Nat.card {s : Fin N → Bool // qElem N false false false s = s} = 2 ^ N := by
  have he : {s : Fin N → Bool // qElem N false false false s = s} ≃ (Fin N → Bool) :=
    { toFun := fun p => p.1
      invFun := fun s => ⟨s, by simp [qElem, qPow]⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_fun]
  simp
lemma qFixed_R (k : ℕ) :
    Nat.card {s : Fin (2 * k) → Bool // qElem (2 * k) false false true s = s} = 2 ^ k := by
  let recFn : (Fin k → Bool) → Fin (2 * k) → Bool :=
    fun f i => if h : i.1 < k then f ⟨i.1, h⟩ else f ⟨2 * k - 1 - i.1, by omega⟩
  have recFn_rev : ∀ (f : Fin k → Bool) (i : Fin (2 * k)),
      recFn f ⟨2 * k - 1 - i.1, by omega⟩ = recFn f i := by
    intro f i
    dsimp only [recFn]
    by_cases hi : i.1 < k
    · have h2 : ¬ (2 * k - 1 - i.1) < k := by omega
      simp [hi, h2, show 2 * k - 1 - (2 * k - 1 - i.1) = i.1 by omega]
    · have h2 : (2 * k - 1 - i.1) < k := by omega
      simp [hi, h2]
  let e : {s : Fin (2 * k) → Bool // qElem (2 * k) false false true s = s} ≃ (Fin k → Bool) :=
    { toFun := fun p i => p.1 ⟨i.1, by omega⟩
      invFun := fun f => ⟨recFn f, by
        funext i
        rw [qElem_R_apply]
        exact recFn_rev f i⟩
      left_inv := by
        rintro ⟨s, hs⟩
        apply Subtype.ext
        funext i
        dsimp only [recFn]
        by_cases hi : i.1 < k
        · simp [hi]
        · have h2 : (2 * k - 1 - i.1) < k := by omega
          have hsi := congrFun hs i
          rw [qElem_R_apply] at hsi
          simp only [h2, dif_pos, hi, dif_neg, not_false_eq_true]
          exact hsi
      right_inv := by
        intro f
        funext i
        dsimp only [recFn]
        have hi : i.1 < k := by omega
        simp [hi] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun]
  simp
lemma qFixed_RC (k : ℕ) :
    Nat.card {s : Fin (2 * k) → Bool // qElem (2 * k) true false true s = s} = 2 ^ k := by
  let recFn : (Fin k → Bool) → Fin (2 * k) → Bool :=
    fun f i => if h : i.1 < k then f ⟨i.1, h⟩ else !f ⟨2 * k - 1 - i.1, by omega⟩
  have recFn_rev : ∀ (f : Fin k → Bool) (i : Fin (2 * k)),
      recFn f ⟨2 * k - 1 - i.1, by omega⟩ = !recFn f i := by
    intro f i
    dsimp only [recFn]
    by_cases hi : i.1 < k
    · have h2 : ¬ (2 * k - 1 - i.1) < k := by omega
      simp [hi, h2, show 2 * k - 1 - (2 * k - 1 - i.1) = i.1 by omega]
    · have h2 : (2 * k - 1 - i.1) < k := by omega
      simp [hi, h2]
  let e : {s : Fin (2 * k) → Bool // qElem (2 * k) true false true s = s} ≃ (Fin k → Bool) :=
    { toFun := fun p i => p.1 ⟨i.1, by omega⟩
      invFun := fun f => ⟨recFn f, by
        funext i
        rw [qElem_RC_apply]
        rw [recFn_rev]
        simp⟩
      left_inv := by
        rintro ⟨s, hs⟩
        apply Subtype.ext
        funext i
        dsimp only [recFn]
        by_cases hi : i.1 < k
        · simp [hi]
        · have h2 : (2 * k - 1 - i.1) < k := by omega
          have hsi := congrFun hs i
          rw [qElem_RC_apply] at hsi
          simp only [h2, dif_pos, hi, dif_neg, not_false_eq_true]
          exact hsi
      right_inv := by
        intro f
        funext i
        dsimp only [recFn]
        have hi : i.1 < k := by omega
        simp [hi] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun]
  simp
lemma qFixed_C (k : ℕ) (hk : 1 ≤ k) :
    Nat.card {s : Fin (2 * k) → Bool // qElem (2 * k) true false false s = s} = 0 := by
  haveI : IsEmpty {s : Fin (2 * k) → Bool // qElem (2 * k) true false false s = s} :=
    ⟨fun p => by
      have h0 := congrFun p.2 ⟨0, by omega⟩
      rw [qElem_apply] at h0
      cases hx : p.1 ⟨0, by omega⟩ <;> simp [hx] at h0⟩
  simp

lemma qFixed_A (k : ℕ) (hk : 1 ≤ k) :
    Nat.card {s : Fin (2 * k) → Bool // qElem (2 * k) false true false s = s} = 0 := by
  haveI : IsEmpty {s : Fin (2 * k) → Bool // qElem (2 * k) false true false s = s} :=
    ⟨fun p => by
      have h0 := congrFun p.2 ⟨0, by omega⟩
      rw [qElem_apply] at h0
      cases hx : p.1 ⟨0, by omega⟩ <;> simp [hx] at h0⟩
  simp

lemma qFixed_CA (k : ℕ) (hk : 1 ≤ k) :
    Nat.card {s : Fin (2 * k) → Bool // qElem (2 * k) true true false s = s} = 0 := by
  haveI : IsEmpty {s : Fin (2 * k) → Bool // qElem (2 * k) true true false s = s} :=
    ⟨fun p => by
      have h1 := congrFun p.2 ⟨1, by omega⟩
      rw [qElem_apply] at h1
      cases hx : p.1 ⟨1, by omega⟩ <;> simp [hx] at h1⟩
  simp

lemma qFixed_AR (k : ℕ) (hk : 1 ≤ k) :
    Nat.card {s : Fin (2 * k) → Bool // qElem (2 * k) false true true s = s} = 0 := by
  haveI : IsEmpty {s : Fin (2 * k) → Bool // qElem (2 * k) false true true s = s} :=
    ⟨fun p => by
      have h0 := congrFun p.2 ⟨0, by omega⟩
      have h1 := congrFun p.2 ⟨2 * k - 1, by omega⟩
      rw [qElem_apply] at h0 h1
      have hp : (2 * k - 1) % 2 = 1 := by omega
      cases hx : p.1 ⟨2 * k - 1, by omega⟩ <;> cases hy : p.1 ⟨0, by omega⟩ <;>
        simp_all [hp]⟩
  simp

lemma qFixed_CAR (k : ℕ) (hk : 1 ≤ k) :
    Nat.card {s : Fin (2 * k) → Bool // qElem (2 * k) true true true s = s} = 0 := by
  haveI : IsEmpty {s : Fin (2 * k) → Bool // qElem (2 * k) true true true s = s} :=
    ⟨fun p => by
      have h0 := congrFun p.2 ⟨0, by omega⟩
      have h1 := congrFun p.2 ⟨2 * k - 1, by omega⟩
      rw [qElem_apply] at h0 h1
      have hp : (2 * k - 1) % 2 = 1 := by omega
      cases hx : p.1 ⟨2 * k - 1, by omega⟩ <;> cases hy : p.1 ⟨0, by omega⟩ <;>
        simp_all [hp]⟩
  simp
lemma prove21 : Audit.A3489.claim_21 := by
  intro N hN hev
  obtain ⟨k, hk⟩ := hev
  have hk2 : N = 2 * k := by omega
  subst hk2
  have hk : 1 ≤ k := by omega
  have hN2 : 2 ≤ 2 * k := by omega
  have hburn := qBurnside (2 * k) hN2
  have hsum8 :
      (∑ p : Bool × Bool × Bool,
        Nat.card {s : Fin (2 * k) → Bool // qElem (2 * k) p.1 p.2.1 p.2.2 s = s}) =
      2 ^ (2 * k) + 2 ^ k + 2 ^ k := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [qFixed_id, qFixed_C k hk, qFixed_A k hk, qFixed_CA k hk, qFixed_AR k hk,
        qFixed_R k, qFixed_RC k, qFixed_CAR k hk]
    ring
  rw [hsum8] at hburn
  have hcast : (8 : ℝ) * (numSymClasses (2 * k) : ℝ) = (2 : ℝ) ^ (2 * k) + 2 * (2 : ℝ) ^ k := by
    have hnat : ((8 * numSymClasses (2 * k) : ℕ) : ℝ) = ((2 ^ (2 * k) + 2 ^ k + 2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast hburn
    push_cast at hnat
    linarith
  have hp1 : (2 : ℝ) ^ (((2 * k : ℕ) : ℤ) - 3) = (2 : ℝ) ^ (2 * k) / 8 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    norm_num
  have hp2 : (2 : ℝ) ^ ((k : ℤ) - 2) = (2 : ℝ) ^ k / 4 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    norm_num
  have hdiv : (2 * k) / 2 = k := by omega
  rw [hdiv, hp1, hp2]
  linarith
def eBFun (m : ℕ) (p : BoundaryCfg m) : Fin (2 * m) → Bool :=
  fun i => if h : i.1 < m then p.1 ⟨i.1, h⟩ else p.2 ⟨2 * m - 1 - i.1, by omega⟩

def eBInv (m : ℕ) (t : Fin (2 * m) → Bool) : BoundaryCfg m :=
  (fun i => t ⟨i.1, by omega⟩, fun i => t ⟨2 * m - 1 - i.1, by omega⟩)

lemma eBFun_fst (m : ℕ) (p : BoundaryCfg m) (i : Fin m) :
    eBFun m p ⟨i.1, by omega⟩ = p.1 i := by
  simp [eBFun, i.2]

lemma eBFun_snd (m : ℕ) (p : BoundaryCfg m) (i : Fin m) :
    eBFun m p ⟨2 * m - 1 - i.1, by omega⟩ = p.2 i := by
  have h : ¬ (2 * m - 1 - i.1) < m := by omega
  simp [eBFun, h, show 2 * m - 1 - (2 * m - 1 - i.1) = i.1 by omega]

noncomputable def eB (m : ℕ) : BoundaryCfg m ≃ (Fin (2 * m) → Bool) where
  toFun := eBFun m
  invFun := eBInv m
  left_inv := by
    intro p
    apply Prod.ext <;> funext i
    · exact eBFun_fst m p i
    · exact eBFun_snd m p i
  right_inv := by
    intro t
    funext i
    by_cases hi : i.1 < m
    · simp [eBFun, eBInv, hi]
    · have h2 : 2 * m - 1 - i.1 < m := by omega
      simp [eBFun, eBInv, hi, h2, show 2 * m - 1 - (2 * m - 1 - i.1) = i.1 by omega]
lemma eB_bPermR (m : ℕ) (p : BoundaryCfg m) :
    eB m (bPermR m p) = permR (2 * m) (eB m p) := by
  funext i
  by_cases hi : i.1 < m
  · have h2 : ¬ (2 * m - 1 - i.1) < m := by omega
    change eBFun m (bOpR p) i = eBFun m p ⟨2 * m - 1 - i.1, by omega⟩
    simp [eBFun, bOpR, hi, h2, show 2 * m - 1 - (2 * m - 1 - i.1) = i.1 by omega]
  · have h2 : 2 * m - 1 - i.1 < m := by omega
    change eBFun m (bOpR p) i = eBFun m p ⟨2 * m - 1 - i.1, by omega⟩
    simp [eBFun, bOpR, hi, h2]

lemma eB_bPermC (m : ℕ) (p : BoundaryCfg m) :
    eB m (bPermC m p) = permC (2 * m) (eB m p) := by
  funext i
  by_cases hi : i.1 < m
  · change eBFun m (bOpC p) i = !eBFun m p i
    simp [eBFun, bOpC, hi]
  · have h2 : 2 * m - 1 - i.1 < m := by omega
    change eBFun m (bOpC p) i = !eBFun m p i
    simp [eBFun, bOpC, hi, h2]

lemma eB_bPermA {N m : ℕ} (hN : Even N) (h2m : 2 * m ≤ N) (p : BoundaryCfg m) :
    eB m (bPermA N m p) = permA (2 * m) (eB m p) := by
  funext i
  by_cases hi : i.1 < m
  · change eBFun m (bOpA N p) i =
      if i.1 % 2 = 0 then !eBFun m p i else eBFun m p i
    simp [eBFun, bOpA, hi]
  · have h2 : 2 * m - 1 - i.1 < m := by omega
    have hi2 : i.1 < 2 * m := i.2
    have hj : 2 * m - 1 - i.1 ≤ N - 1 := by omega
    have hp : (N - 1 - (2 * m - 1 - i.1)) % 2 = i.1 % 2 := by
      obtain ⟨t, rfl⟩ := hN
      omega
    change eBFun m (bOpA N p) i =
      if i.1 % 2 = 0 then !eBFun m p i else eBFun m p i
    simp [eBFun, bOpA, hi, h2, hp]
lemma eB_orbit_forward {N m : ℕ} (hN : Even N) (h2m : 2 * m ≤ N) (g : bSymGroup N m) :
    ∀ p : BoundaryCfg m, ∃ h : symGroup (2 * m), eB m (g • p) = h • eB m p := by
  refine Subgroup.closure_induction (p := fun g _ => ∀ p : BoundaryCfg m,
      ∃ h : symGroup (2 * m), eB m (g • p) = h • eB m p) ?_ ?_ ?_ ?_ g.2
  · rintro x (rfl | rfl | rfl) p
    · exact ⟨⟨permR (2 * m), Subgroup.subset_closure (by simp)⟩, by
        change eB m (bPermR m p) = permR (2 * m) (eB m p)
        exact eB_bPermR m p⟩
    · exact ⟨⟨permC (2 * m), Subgroup.subset_closure (by simp)⟩, by
        change eB m (bPermC m p) = permC (2 * m) (eB m p)
        exact eB_bPermC m p⟩
    · exact ⟨⟨permA (2 * m), Subgroup.subset_closure (by simp)⟩, by
        change eB m (bPermA N m p) = permA (2 * m) (eB m p)
        exact eB_bPermA hN h2m p⟩
  · intro p
    exact ⟨1, by simp⟩
  · intro x y hx hy hpx hpy p
    rcases hpy p with ⟨h2, h2e⟩
    rcases hpx (y • p) with ⟨h1, h1e⟩
    exact ⟨h1 * h2, by rw [mul_smul, h1e, h2e, mul_smul]⟩
  · intro x hx hpx p
    rcases hpx (x⁻¹ • p) with ⟨h, he⟩
    rw [smul_inv_smul] at he
    exact ⟨h⁻¹, by rw [he, ← mul_smul]; simp⟩
lemma eB_symm_permR (m : ℕ) (t : Fin (2 * m) → Bool) :
    (eB m).symm (permR (2 * m) t) = bPermR m ((eB m).symm t) := by
  rw [Equiv.symm_apply_eq, eB_bPermR]
  simp

lemma eB_symm_permC (m : ℕ) (t : Fin (2 * m) → Bool) :
    (eB m).symm (permC (2 * m) t) = bPermC m ((eB m).symm t) := by
  rw [Equiv.symm_apply_eq, eB_bPermC]
  simp

lemma eB_symm_permA {N m : ℕ} (hN : Even N) (h2m : 2 * m ≤ N) (t : Fin (2 * m) → Bool) :
    (eB m).symm (permA (2 * m) t) = bPermA N m ((eB m).symm t) := by
  rw [Equiv.symm_apply_eq, eB_bPermA hN h2m]
  simp

lemma eB_orbit_backward {N m : ℕ} (hN : Even N) (h2m : 2 * m ≤ N) (h : symGroup (2 * m)) :
    ∀ t : Fin (2 * m) → Bool,
      ∃ g : bSymGroup N m, (eB m).symm (h • t) = g • (eB m).symm t := by
  refine Subgroup.closure_induction (p := fun h _ => ∀ t : Fin (2 * m) → Bool,
      ∃ g : bSymGroup N m, (eB m).symm (h • t) = g • (eB m).symm t) ?_ ?_ ?_ ?_ h.2
  · rintro x (rfl | rfl | rfl) t
    · exact ⟨⟨bPermR m, Subgroup.subset_closure (by simp)⟩, by
        change (eB m).symm (permR (2 * m) t) = bPermR m ((eB m).symm t)
        exact eB_symm_permR m t⟩
    · exact ⟨⟨bPermC m, Subgroup.subset_closure (by simp)⟩, by
        change (eB m).symm (permC (2 * m) t) = bPermC m ((eB m).symm t)
        exact eB_symm_permC m t⟩
    · exact ⟨⟨bPermA N m, Subgroup.subset_closure (by simp)⟩, by
        change (eB m).symm (permA (2 * m) t) = bPermA N m ((eB m).symm t)
        exact eB_symm_permA hN h2m t⟩
  · intro t
    exact ⟨1, by simp⟩
  · intro x y hx hy hpx hpy t
    rcases hpy t with ⟨g2, h2e⟩
    rcases hpx (y • t) with ⟨g1, h1e⟩
    exact ⟨g1 * g2, by rw [mul_smul, h1e, h2e, mul_smul]⟩
  · intro x hx hpx t
    rcases hpx (x⁻¹ • t) with ⟨g, he⟩
    rw [smul_inv_smul] at he
    exact ⟨g⁻¹, by rw [he, ← mul_smul]; simp⟩
lemma eB_orbitRel {N m : ℕ} (hN : Even N) (h2m : 2 * m ≤ N) (p q : BoundaryCfg m) :
    MulAction.orbitRel (bSymGroup N m) (BoundaryCfg m) p q ↔
      MulAction.orbitRel (symGroup (2 * m)) (Fin (2 * m) → Bool) (eB m p) (eB m q) := by
  rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    rcases eB_orbit_forward hN h2m g q with ⟨h, he⟩
    exact ⟨h, by rw [← he, hg]⟩
  · rintro ⟨h, hh⟩
    rcases eB_orbit_backward hN h2m h (eB m q) with ⟨g, hg⟩
    simp only [Equiv.symm_apply_apply] at hg
    exact ⟨g, by rw [← hg, hh]; simp⟩

noncomputable def quotientEquivB {N m : ℕ} (hN : Even N) (h2m : 2 * m ≤ N) :
    Quotient (MulAction.orbitRel (bSymGroup N m) (BoundaryCfg m)) ≃
      Quotient (MulAction.orbitRel (symGroup (2 * m)) (Fin (2 * m) → Bool)) where
  toFun := Quotient.map (eB m) (fun p q h => (eB_orbitRel hN h2m p q).mp h)
  invFun := Quotient.map (eB m).symm (fun p q h => (eB_orbitRel hN h2m ((eB m).symm p) ((eB m).symm q)).mpr (by simpa using h))
  left_inv := by
    intro x
    induction x using Quotient.inductionOn
    apply Quotient.sound
    rw [Equiv.symm_apply_apply] <;> exact MulAction.orbitRel_refl _ _
  right_inv := by
    intro x
    induction x using Quotient.inductionOn
    apply Quotient.sound
    rw [Equiv.apply_symm_apply] <;> exact MulAction.orbitRel_refl _ _
theorem solution : Audit.A3489.claim_24 := by
  intro N m hN hev hm h2m
  have hcard : numBoundaryClasses N m = numSymClasses (2 * m) := by
    unfold numBoundaryClasses
    exact Nat.card_congr (quotientEquivB hev h2m)
  rw [hcard]
  have h := prove21 (2 * m) (by omega) ⟨m, by ring⟩
  have hdiv : (2 * m) / 2 = m := by omega
  rw [hdiv] at h
  have hcast : (2 : ℝ) ^ (((2 * m : ℕ) : ℤ) - 3) = (2 : ℝ) ^ ((2 * m : ℤ) - 3) := by
    push_cast <;> ring
  rw [hcast] at h
  exact h

end Sub.S7371
