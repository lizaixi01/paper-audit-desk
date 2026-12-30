import Mathlib.Data.List.Permutation
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11308

open scoped Classical
open Finset

-- Each list enumerates the labels 1 through n exactly once.
def grPerm (n : ℕ) : Finset (List ℕ) :=
  ((List.range' 1 n).permutations).toFinset

def grAfter (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest =>
    (if a < x ∧ y < x then 1 else 0) + grAfter x (y :: rest)

def grWeight (l : List ℕ) : ℕ := 2 * grAfter 0 l + 1

-- The parent of label i+1 has label in 0,...,i. The root is 0.
abbrev GrTree (n : ℕ) := (i : Fin n) → Fin (i.val + 1)

def grDegree {n : ℕ} (T : GrTree n) (v : Fin (n+1)) : ℕ :=
  (Finset.univ.filter fun i : Fin n => (T i).val = v.val).card

def grEven {n : ℕ} (T : GrTree n) : ℕ :=
  (Finset.univ.filter fun v : Fin (n+1) => grDegree T v % 2 = 0).card

def claim_1 : Prop :=
  ∀ n k : ℕ, ((grPerm n).filter fun l => grAfter 0 l = k).card =
    (Finset.univ.filter fun T : GrTree n => grEven T = 2 * k + 1).card

-- Arguments of permutations and trees have their sizes inferred locally.

theorem grIMem {n : ℕ} {l : List ℕ} :
    l ∈ grPerm n ↔ l.Perm (List.range' 1 n) := by
  rw [grPerm, List.mem_toFinset, List.mem_permutations]

theorem grIRange (n : ℕ) :
    (List.range' 1 (n+1)).Perm ((n+1) :: List.range' 1 n) := by
  rw [List.range'_1_concat, Nat.add_comm 1 n]
  exact List.perm_append_singleton _ _

theorem grInsert (n : ℕ) (F : List ℕ → ℕ) :
    (∑ l ∈ grPerm (n+1), F l) =
      ∑ l ∈ grPerm n, ∑ i ∈ Finset.range (n+1), F (l.insertIdx i (n+1)) := by
  have ins (p : List ℕ × ℕ) (hp : p ∈ grPerm n ×ˢ Finset.range (n+1)) :
      (p.1.insertIdx p.2 (n+1)).Perm (List.range' 1 (n+1)) := by
    obtain ⟨hl, hi⟩ := Finset.mem_product.mp hp
    have h := grIMem.mp hl
    have hle : p.2 ≤ p.1.length := by
      rw [h.length_eq, List.length_range']
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact (List.perm_insertIdx _ _ hle).trans ((h.cons _).trans (grIRange n).symm)
  have pos (l : List ℕ) (hl : l ∈ grPerm (n+1)) : l.idxOf (n+1) < l.length := by
    apply List.idxOf_lt_length_iff.mpr
    exact ((grIMem.mp hl).trans (grIRange n)).mem_iff.mpr List.mem_cons_self
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun p _ => p.1.insertIdx p.2 (n+1))
    (fun l _ => (l.eraseIdx (l.idxOf (n+1)), l.idxOf (n+1)))
    (fun p hp => grIMem.mpr (ins p hp)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro l hl
    have h := pos l hl
    refine Finset.mem_product.mpr ⟨grIMem.mpr ?_, Finset.mem_range.mpr ?_⟩
    · have hp := List.getElem_cons_eraseIdx_perm h
      rw [List.getElem_idxOf h] at hp
      exact (hp.trans ((grIMem.mp hl).trans (grIRange n))).cons_inv
    · simpa only [(grIMem.mp hl).length_eq, List.length_range'] using h
  · intro p hp
    have h := ins p hp
    have hi : p.2 < (p.1.insertIdx p.2 (n+1)).length := by
      rw [h.length_eq, List.length_range']
      exact Finset.mem_range.mp (Finset.mem_product.mp hp).2
    have hidx := (h.symm.nodup List.nodup_range').idxOf_getElem p.2 hi
    rw [List.getElem_insertIdx_self hi] at hidx
    rw [hidx, List.eraseIdx_insertIdx_self]
  · intro l hl
    have h := pos l hl
    have he := List.insertIdx_eraseIdx_getElem h
    rw [List.getElem_idxOf h] at he
    exact he

-- Attach the new largest label to v. The inverse forgets the final parent entry.
def grTExt (n : ℕ) : Fin (n+1) × GrTree n ≃ GrTree (n+1) :=
  Fin.snocEquiv (fun i : Fin (n+1) => Fin (i.val + 1))

theorem grTCount {k : ℕ} (p : Fin k → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ i, if p i then 1 else 0 := by
  simp

theorem grTDeg {n : ℕ} (T : GrTree n) (v w : Fin (n+1)) :
    grDegree (grTExt n (v,T)) w.castSucc =
      grDegree T w + (if v = w then 1 else 0) := by
  unfold grDegree
  rw [grTCount, Fin.sum_univ_castSucc, grTCount]
  simp only [grTExt, Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_inj]

theorem grTDegLast {n : ℕ} (T : GrTree n) :
    grDegree T (Fin.last n) = 0 := by
  rw [grDegree, grTCount]
  refine sum_eq_zero fun i _ => ite_eq_right ?_
  have hi := (T i).isLt
  rw [Fin.val_last]
  omega

-- The new leaf is even. Only the parent flips parity among the old vertices.
theorem grTEven {n : ℕ} (T : GrTree n) (v : Fin (n+1)) :
    grEven (grTExt n (v,T)) =
      if grDegree T v % 2 = 0 then grEven T else grEven T + 2 := by
  let a := fun w : Fin (n+1) => if grDegree T w % 2 = 0 then 1 else 0
  let b := fun w : Fin (n+1) => if grDegree (grTExt n (v,T)) w.castSucc % 2 = 0 then 1 else 0
  have h : ∑ w ∈ univ.erase v, b w = ∑ w ∈ univ.erase v, a w := by
    refine sum_congr rfl fun w hw => ?_
    simp only [b, a, grTDeg, ite_eq_right (mem_erase.mp hw).1.symm, Nat.add_zero]
  have ha : grEven T = ∑ w, a w := grTCount _
  have hb : grEven (grTExt n (v,T)) = (∑ w, b w) + 1 := by
    rw [grEven, grTCount, Fin.sum_univ_castSucc, grTDegLast]
    rfl
  rw [hb, ha, ← sum_erase_add _ b (mem_univ v), ← sum_erase_add _ a (mem_univ v), h]
  simp only [a, b, grTDeg, ite_true]
  split_ifs <;> omega

theorem grTreeRec (n : ℕ) (f : ℕ → ℕ) :
    (∑ T : GrTree (n+1), f (grEven T)) =
      ∑ T : GrTree n, (grEven T * f (grEven T) + (n+1-grEven T) * f (grEven T+2)) := by
  rw [← (grTExt n).sum_comp (fun T => f (grEven T)), Fintype.sum_prod_type_right]
  refine sum_congr rfl fun T _ => ?_
  have hc := card_filter_add_card_filter_not (s := univ)
    (fun v : Fin (n+1) => grDegree T v % 2 = 0)
  rw [card_univ, Fintype.card_fin] at hc
  have ho : (univ.filter fun v : Fin (n+1) => ¬ grDegree T v % 2 = 0).card =
      n+1-grEven T := by
    unfold grEven
    omega
  simp_rw [grTEven, apply_ite f]
  rw [sum_ite, sum_const, sum_const, ho, smul_eq_mul, smul_eq_mul]
  rfl

-- A large predecessor prevents the first entry from being a peak.
theorem grPdrop (b x : ℕ) (l : List ℕ) (hx : x ≤ b) :
    grAfter b (x :: l) = grAfter x l := by
  cases l <;> simp [grAfter, Nat.not_lt.mpr hx]

-- Balance the two sides without subtracting in ℕ.  The first two slots
-- need special treatment only when the first entry is already a peak.
theorem grPbalance (m : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < m)
    (a : ℕ) (ha : a < m) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range (l.length + 1), f (grAfter a (l.insertIdx i m))) +
        2 * grAfter a l * f (1 + grAfter a l) =
      (2 * grAfter a l + 1) * f (grAfter a l) + l.length * f (1 + grAfter a l) := by
  induction l generalizing a f with
  | nil => simp [grAfter]
  | cons x l ih =>
    have hx := hl x (by simp)
    have ht : ∀ y ∈ l, y < m := fun y hy => hl y (List.mem_cons_of_mem x hy)
    cases l with
    | nil =>
      simp [Finset.sum_range_succ', grAfter, ha, hx, Nat.not_lt.mpr hx.le, add_comm]
    | cons y t =>
      have hy := ht y (by simp)
      have step := ih ht x hx (fun k => f ((if a < x ∧ y < x then 1 else 0) + k))
      rw [Finset.sum_range_succ'] at step
      rw [List.length_cons, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [List.insertIdx_succ_cons, List.insertIdx_zero, grAfter, ha, hx, hy,
        Nat.not_lt.mpr hx.le, grPdrop m y t hy.le, true_and, false_and, and_false,
        ite_true, ite_false, zero_add] at step ⊢
      by_cases hp : a < x ∧ y < x
      · simp only [hp, true_and, ite_true, grPdrop x y t hp.2.le, List.length_cons, Nat.add_mul,
          Nat.mul_add, Nat.mul_one, Nat.one_mul] at step ⊢
        omega
      · simp only [hp, ite_false, zero_add, List.length_cons, Nat.add_mul, Nat.one_mul] at step ⊢
        omega

theorem grPeak (n : ℕ) (l : List ℕ) (hl : l ∈ grPerm n) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range (n+1), f (grWeight (l.insertIdx i (n+1)))) =
      grWeight l * f (grWeight l) + (n+1-grWeight l) * f (grWeight l+2) := by
  have perm : l.Perm (List.range' 1 n) :=
    List.mem_permutations.mp (List.mem_toFinset.mp hl)
  have len : l.length = n := by simpa using perm.length_eq
  have small : ∀ x ∈ l, x < n+1 := by
    intro x hx
    obtain ⟨i, hi, he⟩ := List.mem_range'.mp (perm.mem_iff.mp hx)
    simp at he
    omega
  have bal := grPbalance (n+1) l small 0 (Nat.succ_pos n)
  have bound := bal (fun k => if k = grAfter 0 l then 0 else 1)
  simp only [len, ite_true, ite_false, show 1 + grAfter 0 l ≠ grAfter 0 l by omega,
    Nat.mul_one, Nat.mul_zero, zero_add] at bound
  have hle : 2 * grAfter 0 l ≤ n := by omega
  have step := bal (fun k => f (2*k+1))
  rw [len, show 2 * (1 + grAfter 0 l) + 1 = 2 * grAfter 0 l + 1 + 2 by omega] at step
  unfold grWeight
  rw [show n+1-(2*grAfter 0 l+1) = n - 2*grAfter 0 l by omega]
  rw [Nat.sub_mul, ← Nat.add_sub_assoc (Nat.mul_le_mul_right _ hle)]
  omega

theorem grDist (n : ℕ) (f : ℕ → ℕ) :
    (∑ l ∈ grPerm n, f (grWeight l)) =
    ∑ T : GrTree n, f (grEven T) := by
  induction n generalizing f with
  | zero =>
    have hp : grPerm 0 = {[]} := by
      ext l
      rw [grIMem]
      simp
    have ht : ∀ T : GrTree 0, grEven T = 1 := by
      intro T
      simp [grEven, grDegree]
    rw [hp, Finset.sum_singleton]
    simp [grWeight, grAfter, ht, GrTree]
  | succ n ih =>
    rw [grInsert n (fun l => f (grWeight l)), grTreeRec n]
    refine Eq.trans ?_ (ih (fun r => r * f r + (n+1-r) * f (r+2)))
    exact Finset.sum_congr rfl fun l hl => grPeak n l hl f

theorem prove_claim_1 : claim_1 := by
  intro n k
  have h := grDist n (fun r => if r = 2*k+1 then 1 else 0)
  simpa only [grWeight, Nat.add_right_cancel_iff,
    Nat.mul_right_inj (show 2 ≠ 0 by decide), ← Finset.sum_filter,
    Finset.sum_const, smul_eq_mul, mul_one] using h

end Audit.A11308
