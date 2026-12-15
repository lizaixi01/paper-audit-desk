import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3800s13

noncomputable def deg {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (v : V) : ℕ :=
  (E.filter (fun e => e.1 = v ∨ e.2 = v)).card

noncomputable def b {V : Type*} [DecidableEq V] (e : V × V) : V → ℝ :=
  fun v => if v = e.2 then 1 else if v = e.1 then -1 else 0

noncomputable def Znormsq {V : Type*} [Fintype V] [DecidableEq V]
    (Z : Matrix (Fin (24 * Nat.log 2 (Fintype.card V) + 1)) V ℝ) (e : V × V) : ℝ :=
  ∑ i : Fin (24 * Nat.log 2 (Fintype.card V) + 1),
    (∑ v : V, Z i v * b e v) ^ 2

noncomputable def pprime {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (w : V × V → ℝ)
    (Z : Matrix (Fin (24 * Nat.log 2 (Fintype.card V) + 1)) V ℝ) (e : V × V) : ℝ :=
  (1 / 2) *
    (Znormsq Z e * w e / (∑ f ∈ E, Znormsq Z f * w f) +
      1 / ((Fintype.card V : ℝ) * (min (deg E e.1) (deg E e.2) : ℝ)))

def claim_1 : Prop :=
  ∀ (V : Type*) (_ : Fintype V) (_ : DecidableEq V)
    (E : Finset (V × V)) (w : V × V → ℝ)
    (Z : Matrix (Fin (24 * Nat.log 2 (Fintype.card V) + 1)) V ℝ)
    (ε : ℝ)
    (hconn : ∀ u v : V, ∃ l : List (V × V), l ≠ [] ∧
      (∀ e ∈ l, e ∈ E) ∧ (l.headD (u, v)).1 = u ∧ (l.getLastD (u, v)).2 = v ∧
      ∀ i : Fin (l.length - 1), (l.get ⟨i.val, by omega⟩).2 =
        (l.get ⟨i.val + 1, by omega⟩).1)
    (hw : ∀ e ∈ E, 0 < w e)
    (hZ : ∀ u v : V, u ≠ v →
      (1 / 2) * (∑ i : Fin (24 * Nat.log 2 (Fintype.card V) + 1),
          (Z i u - Z i v) ^ 2) ≤ Znormsq Z (u, v) ∧
        Znormsq Z (u, v) ≤ (3 / 2) * (∑ i : Fin (24 * Nat.log 2 (Fintype.card V) + 1),
          (Z i u - Z i v) ^ 2)),
    (∀ e ∈ E, Znormsq Z e ≥
        (∑ i : Fin (24 * Nat.log 2 (Fintype.card V) + 1),
          (Z i e.2 - Z i e.1) ^ 2) / 2) ∧
    (∑ e ∈ E, w e * Znormsq Z e ≤ 2 * ∑ e ∈ E, w e *
      (∑ i : Fin (24 * Nat.log 2 (Fintype.card V) + 1), (Z i e.2 - Z i e.1) ^ 2)) ∧
    (∀ e ∈ E, pprime E w Z e ≥
      (1 / 2) / ((Fintype.card V : ℝ) * (min (deg E e.1) (deg E e.2) : ℝ))) ∧
    (∃ (wt : V × V → ℝ),
      (∀ e ∈ E, 0 ≤ wt e) ∧
      (∀ e, e ∉ E → wt e = 0) ∧
      (∀ x : V → ℝ,
        (1 - ε) * ∑ e ∈ E, (x e.1 - x e.2) ^ 2 * w e ≤
          ∑ e ∈ E, (x e.1 - x e.2) ^ 2 * wt e ∧
        ∑ e ∈ E, (x e.1 - x e.2) ^ 2 * wt e ≤
          (1 + ε) * ∑ e ∈ E, (x e.1 - x e.2) ^ 2 * w e) ∧
      (∀ v : V, ∑ e ∈ E.filter (fun e => e.1 = v ∨ e.2 = v), wt e / w e ≤
        2 * (deg E v : ℝ)))

end Audit.A3800s13
