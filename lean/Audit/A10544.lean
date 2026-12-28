import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.SuccPred
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10544

open Polynomial Finset

noncomputable def enc50 {K : Type} [Field K] {r m : ℕ}
    (g : Polynomial K) (a : Fin r × Fin m → K) : Polynomial K :=
  ∑ t : Fin r × Fin m, C (a t) * (g ^ t.2.val * X ^ t.1.val)

noncomputable def code50 {K : Type} [Field K] {r m b : ℕ}
    (g : Polynomial K) (x : Fin b × Fin (r+1) → K)
    (a : Fin r × Fin m → K) (t : Fin b × Fin (r+1)) : K :=
  (enc50 g a).eval (x t)

def local50 {K : Type} {r m b : ℕ}
    (E : (Fin r × Fin m → K) → (Fin b × Fin (r+1) → K)) : Prop :=
  ∀ (i : Fin b) (j : Fin (r+1)) (a a' : Fin r × Fin m → K),
    (∀ l, l ≠ j → E a (i,l) = E a' (i,l)) → E a (i,j) = E a' (i,j)
theorem locality50 {K : Type} [Field K] [DecidableEq K] {r m b : ℕ}
    (hr : 0 < r) (g : Polynomial K) (x : Fin b × Fin (r+1) → K)
    (hx : Function.Injective x)
    (hc : ∀ i j l, g.eval (x (i,j)) = g.eval (x (i,l))) :
    local50 (code50 (m := m) g x) := by
  intro i j a a' hagree
  -- On this block, freeze g at its common value to obtain a polynomial of degree < r.
  let D (u : Fin r × Fin m → K) : Polynomial K :=
    ∑ t : Fin r × Fin m, C (u t * g.eval (x (i,j)) ^ t.2.val) * X ^ t.1.val
  have hdeg (u : Fin r × Fin m → K) : (D u).natDegree < r := by
    refine lt_of_le_of_lt ?_ (Nat.sub_lt hr Nat.one_pos)
    unfold D
    refine natDegree_sum_le_of_forall_le _ _ ?_
    intro t _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt t.1.isLt)
  have heval (u : Fin r × Fin m → K) (l : Fin (r+1)) :
      (D u).eval (x (i,l)) = code50 g x u (i,l) := by
    simp only [D, code50, enc50, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      hc i l j, mul_assoc]
  -- Skipping j leaves r distinct evaluation points, which determine D uniquely.
  have hinj : Function.Injective (fun l : Fin r => x (i, j.succAbove l)) := by
    intro l l' h
    exact Fin.succAbove_right_injective (congrArg Prod.snd (hx h))
  have heq : D a = D a' := by
    refine eq_of_natDegree_lt_card_of_eval_eq _ _ hinj ?_ ?_
    · intro l
      rw [heval, heval]
      exact hagree _ (Fin.succAbove_ne j l)
    · rw [Fintype.card_fin]
      exact max_lt (hdeg a) (hdeg a')
  rw [← heval a j, ← heval a' j, heq]
theorem necessary50 {K : Type} [Field K] [Fintype K] {r m b : ℕ}
    (hr : 0 < r)
    (E : (Fin r × Fin m → K) → (Fin b × Fin (r+1) → K))
    (hl : local50 E) (hi : Function.Injective E) : m ≤ b := by
  -- The first r symbols of every group determine its last symbol.
  let observe : (Fin r × Fin m → K) → (Fin r × Fin b → K) :=
    fun a t => E a (t.2, t.1.castSucc)
  have hinj : Function.Injective observe := by
    intro a a' he
    apply hi
    funext t
    obtain ⟨i, j⟩ := t
    rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
    · exact congrFun he (k, i)
    · apply hl i (Fin.last r) a a'
      intro l hne
      obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last hne
      exact congrFun he (k, i)
  have hcard := Fintype.card_le_of_injective observe hinj
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin] at hcard
  by_contra hmb
  have hlt : r * b < r * m := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hmb) hr
  have hpow : Fintype.card K ^ (r * b) < Fintype.card K ^ (r * m) :=
    Nat.pow_lt_pow_right Fintype.one_lt_card hlt
  exact Nat.not_le_of_gt hpow hcard
-- [REPAIR] Only the dimension assertion of Theorem 3.1 is tested here.
-- Omitting distance optimality and locality weakens the conclusion for disproof.
-- Read the target parameters of Construction 1 literally. The displayed rate
-- bound for a code of dimension k is used in the proof, but not listed among
-- the inputs. With it imposed as an extra feasibility condition this objection
-- does not apply.
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (r m b : ℕ),
    0 < r → 0 < m → 0 < b →
    ∀ (g : Polynomial K) (x : Fin b × Fin (r+1) → K),
    g.natDegree = r+1 → Function.Injective x →
    (∀ i j l, g.eval (x (i,j)) = g.eval (x (i,l))) →
    ∃ L : (Fin r × Fin m → K) →ₗ[K] (Fin b × Fin (r+1) → K),
      (∀ a, L a = code50 g x a) ∧ Module.finrank K (LinearMap.range L) = r*m

def points50 (t : Fin 3 × Fin 3) : ZMod 13 :=
  match t.1.val, t.2.val with
  | 0, 0 => 1
  | 0, 1 => 3
  | 0, _ => 9
  | 1, 0 => 2
  | 1, 1 => 6
  | 1, _ => 5
  | _, 0 => 4
  | _, 1 => 12
  | _, _ => 10

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  letI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hx : Function.Injective points50 := by
    have hpair : ∀ i j k l : Fin 3, points50 (i,j) = points50 (k,l) → i = k ∧ j = l := by decide
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    exact Prod.ext (hpair i j k l he).1 (hpair i j k l he).2
  have hc : ∀ i j l, (X ^ 3 : Polynomial (ZMod 13)).eval (points50 (i,j)) =
      (X ^ 3 : Polynomial (ZMod 13)).eval (points50 (i,l)) := by
    simp only [eval_pow, eval_X]
    decide
  obtain ⟨L, hL, hd⟩ := h (ZMod 13) 2 4 3 (by decide) (by decide) (by decide)
    (X ^ 3) points50 (by rw [natDegree_X_pow]) hx hc
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have hh := L.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hh
    omega
  have hcode : Function.Injective (code50 (m := 4) (r := 2) (X ^ 3) points50) := by
    intro a a' he
    apply hi
    rw [hL, hL]
    exact he
  have hbad : 4 ≤ 3 := necessary50 (by decide : 0 < 2) _
    (locality50 (m := 4) (by decide : 0 < 2) (X^3) points50 hx hc) hcode
  omega

end Audit.A10544
