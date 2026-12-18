import Mathlib.Data.Nat.Basic
import Audit.A1805

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6538

private def countAdm (P : List (Nat × Bool) → Bool) (pref : List (Nat × Bool)) : Nat → Nat → Nat
  | 0, n => if n == 0 then (if P pref then 1 else 0) else 0
  | m + 1, n =>
    ((List.range (n / (m + 1) + 1)).map fun k =>
      if k == 0 then countAdm P pref m n
      else
        countAdm P (pref ++ List.replicate k (m + 1, false)) m (n - k * (m + 1)) +
        countAdm P (pref ++ List.replicate (k - 1) (m + 1, false) ++ [(m + 1, true)]) m (n - k * (m + 1))).sum

private lemma filter_length_flatten {α : Type} (Q : α → Bool) :
    ∀ (L : List (List α)), (L.flatten.filter Q).length = (L.map fun l => (l.filter Q).length).sum
  | [] => rfl
  | a :: as => by
    rw [List.flatten_cons, List.filter_append, List.length_append, filter_length_flatten Q as,
      List.map_cons, List.sum_cons]

private lemma filter_map_length {α β : Type} (f : α → β) (Q : β → Bool) :
    ∀ (L : List α), ((L.map f).filter Q).length = (L.filter fun x => Q (f x)).length
  | [] => rfl
  | a :: as => by
    simp only [List.map_cons, List.filter_cons]
    cases Q (f a) <;> simp [filter_map_length f Q as]

private lemma countAdm_eq (P : List (Nat × Bool) → Bool) :
    ∀ m pref n, countAdm P pref m n = ((Audit.A1805.choices m n).filter fun t => P (pref ++ t)).length
  | 0, pref, n => by
    unfold countAdm Audit.A1805.choices
    cases h : (n == 0)
    · simp
    · simp only [↓reduceIte, List.filter_cons, List.append_nil, List.filter_nil]
      cases P pref <;> rfl
  | m + 1, pref, n => by
    unfold countAdm Audit.A1805.choices
    rw [filter_length_flatten, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    dsimp only [Function.comp_apply]
    cases hk : (k == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_append, List.length_append]
      rw [filter_map_length, filter_map_length]
      have h1 : (fun x => P (pref ++ (List.replicate k (m + 1, false) ++ x))) =
          (fun x => P ((pref ++ List.replicate k (m + 1, false)) ++ x)) := by
        funext x; rw [List.append_assoc]
      have h2 : (fun x => P (pref ++ (List.replicate (k - 1) (m + 1, false) ++ (m + 1, true) :: x))) =
          (fun x => P ((pref ++ List.replicate (k - 1) (m + 1, false) ++ [(m + 1, true)]) ++ x)) := by
        funext x; simp [List.append_assoc]
      rw [h1, h2, ← countAdm_eq P m, ← countAdm_eq P m]
    · simp only [↓reduceIte, beq_iff_eq.mp hk, Nat.zero_mul, Nat.sub_zero]
      exact countAdm_eq P m pref n

private def fastCheck (n k r : Nat) : Bool :=
  let modulus := 2 * k - 1
  let restricted := ((List.range n).map (· + 1)).filter
    (fun j => j % modulus == 0 || j % modulus == r || j % modulus == modulus - r)
  Audit.A1805.counts restricted n n == countAdm (Audit.A1805.admissible k r) [] n n

private lemma check_eq_fast (n k r : Nat) : Audit.A1805.check n k r = fastCheck n k r := by
  unfold Audit.A1805.check fastCheck
  rw [countAdm_eq]
  simp

private lemma a1805_small : ∀ n : Fin 12, ∀ row : Fin 4,
    let (k, r) := ([(3, 1), (3, 2), (4, 2), (4, 3)] : List (Nat × Nat))[row.val]!
    fastCheck n.val k r = true := by
  decide

private lemma a1805_12_0 : fastCheck 12 3 1 = true := by decide
private lemma a1805_12_1 : fastCheck 12 3 2 = true := by decide
private lemma a1805_12_2 : fastCheck 12 4 2 = true := by decide
private lemma a1805_12_3 : fastCheck 12 4 3 = true := by decide

private lemma a1805_13_0 : fastCheck 13 3 1 = true := by decide
private lemma a1805_13_1 : fastCheck 13 3 2 = true := by decide
private lemma a1805_13_2 : fastCheck 13 4 2 = true := by decide
private lemma a1805_13_3 : fastCheck 13 4 3 = true := by decide

private lemma a1805_14_0 : fastCheck 14 3 1 = true := by decide
private lemma a1805_14_1 : fastCheck 14 3 2 = true := by decide
private lemma a1805_14_2 : fastCheck 14 4 2 = true := by decide
private lemma a1805_14_3 : fastCheck 14 4 3 = true := by decide

private lemma a1805_15_0 : fastCheck 15 3 1 = true := by decide
private lemma a1805_15_1 : fastCheck 15 3 2 = true := by decide
private lemma a1805_15_2 : fastCheck 15 4 2 = true := by decide
private lemma a1805_15_3 : fastCheck 15 4 3 = true := by decide

private lemma a1805_16_0 : fastCheck 16 3 1 = true := by decide
private lemma a1805_16_1 : fastCheck 16 3 2 = true := by decide
private lemma a1805_16_2 : fastCheck 16 4 2 = true := by decide
private lemma a1805_16_3 : fastCheck 16 4 3 = true := by decide

theorem solution : Audit.A1805.claim_1 := by
  intro n row
  dsimp only
  rw [check_eq_fast]
  rcases n with ⟨v, hv⟩
  rcases row with ⟨r, hr⟩
  by_cases h : v < 12
  · exact a1805_small ⟨v, h⟩ ⟨r, hr⟩
  · have hcases : (v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 ∨ v = 16) ∧
        (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) := by omega
    rcases hcases with ⟨rfl | rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl⟩
    · exact a1805_12_0
    · exact a1805_12_1
    · exact a1805_12_2
    · exact a1805_12_3
    · exact a1805_13_0
    · exact a1805_13_1
    · exact a1805_13_2
    · exact a1805_13_3
    · exact a1805_14_0
    · exact a1805_14_1
    · exact a1805_14_2
    · exact a1805_14_3
    · exact a1805_15_0
    · exact a1805_15_1
    · exact a1805_15_2
    · exact a1805_15_3
    · exact a1805_16_0
    · exact a1805_16_1
    · exact a1805_16_2
    · exact a1805_16_3

end Sub.S6538
