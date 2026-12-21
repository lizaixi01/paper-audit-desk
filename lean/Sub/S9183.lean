import Audit.A8665
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9183

theorem div36 (G : Type) [AddCommGroup G] [Fintype G] (m : ℕ)
    (h : Nat.Coprime (Fintype.card G) m) (x : G) : ∃ y : G, m • y = x := by
  have hc : Nat.Coprime (Nat.card G) m := by rwa [Nat.card_eq_fintype_card]
  exact (hc.nsmul_right_bijective (G := G)).surjective x

open Audit.A8665

theorem fiber36 (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (m : ℕ) (h : Nat.Coprime (Fintype.card G) m) :
    Fintype.card G * zeroSumSeqCount G m =
      ((Finset.univ : Finset G).finsuppAntidiag m).card := by
  let D := (Finset.univ : Finset G).finsuppAntidiag m
  let w := fun l : G →₀ ℕ => ∑ g : G, l g • g
  have fibers (x : G) : zeroSumSeqCount G m = (D.filter (fun l => w l = x)).card := by
    obtain ⟨y, hy⟩ := div36 G m h x
    let e : G ≃ G := Equiv.addRight y
    let E : (G →₀ ℕ) ≃ (G →₀ ℕ) := Finsupp.equivCongrLeft e
    change (D.filter (fun l => w l = 0)).card = _
    apply Finset.card_equiv E
    intro l
    have ev (g : G) : E l (e g) = l g := by
      change l (e.symm (e g)) = l g
      rw [e.symm_apply_apply]
    have len : (∑ g : G, E l g) = ∑ g : G, l g :=
      (Fintype.sum_equiv e (fun g => l g) (fun g => E l g) (fun g => (ev g).symm)).symm
    have wt : w (E l) = w l + (∑ g : G, l g) • y := by
      unfold w
      rw [Finset.sum_smul, ← Finset.sum_add_distrib]
      symm
      refine Fintype.sum_equiv e _ _ (fun g => ?_)
      change l g • g + l g • y = E l (e g) • e g
      rw [ev g, ← smul_add]
      rfl
    simp only [Finset.mem_filter, D, Finset.mem_finsuppAntidiag,
      Finset.subset_univ, and_true, len]
    exact and_congr_right fun hl => by rw [wt, hl, hy, add_eq_right]
  calc
    _ = ∑ _x : G, zeroSumSeqCount G m := by simp
    _ = ∑ x : G, (D.filter (fun l => w l = x)).card :=
      Finset.sum_congr rfl (fun x _ => fibers x)
    _ = D.card := (Finset.card_eq_sum_card_fiberwise (f := w) (s := D)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm

theorem mult36 (G : Type) [Fintype G] [DecidableEq G] (m : ℕ) :
    ((Finset.univ : Finset G).finsuppAntidiag m).card = Nat.multichoose (Fintype.card G) m := by
  rw [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]

open Audit.A8665

theorem catCount36 (n m z : ℕ) (hn : 0 < n) (hz : n * z = Nat.multichoose n m) :
    (z : ℚ) = rationalCatalan n m := by
  rw [Nat.multichoose_eq, Nat.choose_symm_of_eq_add
    (show n + m - 1 = m + (n - 1) by omega)] at hz
  have step := Nat.add_one_mul_choose_eq (n + m - 1) (n - 1)
  rw [show n + m - 1 + 1 = n + m by omega, show n - 1 + 1 = n by omega, ← hz] at step
  have total : z * (n + m) = (n + m).choose n := by
    apply Nat.mul_left_cancel hn
    calc
      n * (z * (n + m)) = (n + m) * (n * z) := by rw [← Nat.mul_assoc, Nat.mul_comm]
      _ = (n + m).choose n * n := step
      _ = _ := Nat.mul_comm _ _
  have pos : 0 < (n : ℚ) := by exact_mod_cast hn
  unfold rationalCatalan
  apply (eq_div_iff (by positivity)).mpr
  rw [← Nat.cast_add, ← Nat.cast_mul, total]

theorem seqCount36 (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (m : ℕ) (h : Nat.Coprime (Fintype.card G) m) :
    (zeroSumSeqCount G m : ℚ) = rationalCatalan (Fintype.card G) m :=
  catCount36 _ _ _ Fintype.card_pos ((fiber36 G m h).trans (mult36 G m))

theorem prove_claim_1 : Audit.A8665.claim_1 := by
  intro G H _ _ _ _ _ _ h
  have hg := seqCount36 G (Fintype.card H) h
  refine ⟨?_, hg⟩
  rw [hg, seqCount36 H (Fintype.card G) h.symm]
  unfold rationalCatalan
  rw [Nat.add_comm (Fintype.card H), Nat.choose_symm_add, add_comm (Fintype.card H : ℚ)]

open Audit.A8665

theorem subFiber36 (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) (h : Nat.Coprime (Fintype.card G) k) :
    Fintype.card G * zeroSumSubsetCount G k = (Fintype.card G).choose k := by
  let D := Finset.powersetCard k (Finset.univ : Finset G)
  let w := fun S : Finset G => ∑ g ∈ S, g
  have fibers (x : G) : zeroSumSubsetCount G k = (D.filter (fun S => w S = x)).card := by
    obtain ⟨y, hy⟩ := div36 G k h x
    let e : G ≃ G := Equiv.addRight y
    change (D.filter (fun S => w S = 0)).card = _
    apply Finset.card_equiv e.finsetCongr
    intro S
    have wt : w (S.map e.toEmbedding) = w S + S.card • y := by
      unfold w
      rw [Finset.sum_map]
      change (∑ g ∈ S, (g + y)) = _
      rw [Finset.sum_add_distrib, Finset.sum_const]
    simp only [Finset.mem_filter, D, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Equiv.finsetCongr_apply, Finset.card_map]
    exact and_congr_right fun hs => by rw [wt, hs, hy, add_eq_right]
  calc
    _ = ∑ _x : G, zeroSumSubsetCount G k := by simp
    _ = ∑ x : G, (D.filter (fun S => w S = x)).card :=
      Finset.sum_congr rfl (fun x _ => fibers x)
    _ = D.card := (Finset.card_eq_sum_card_fiberwise (f := w) (s := D)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    _ = _ := by simp only [D, Finset.card_powersetCard, Finset.card_univ]

open Audit.A8665

theorem prove_claim_3 : Audit.A8665.claim_3 := by
  intro G _ _ _ k _ hk h
  have pos : 0 < Fintype.card G := Fintype.card_pos
  have hc := subFiber36 G k h.symm
  have hd := subFiber36 G (Fintype.card G - k)
    ((Nat.coprime_self_sub_right hk.le).mpr h.symm)
  have frac : (zeroSumSubsetCount G k : ℚ) =
      (Nat.choose (Fintype.card G) k : ℚ) / Fintype.card G := by
    have hp : 0 < (Fintype.card G : ℚ) := by exact_mod_cast pos
    apply (eq_div_iff hp.ne').mpr
    rw [mul_comm, ← Nat.cast_mul, hc]
  refine ⟨?_, frac, ?_⟩
  · apply Nat.mul_left_cancel pos
    rw [hc, hd, Nat.choose_symm hk.le]
  · unfold rationalCatalan
    rw [← Nat.cast_add, Nat.add_sub_of_le hk.le]
    exact frac

end Sub.S9183
