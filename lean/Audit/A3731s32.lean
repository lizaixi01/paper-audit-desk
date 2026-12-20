import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3731s32

open Finset
open scoped Classical RealInnerProductSpace
abbrev V (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Mat (n m : ℕ) := V m →ₗ[ℝ] V n
noncomputable def l1 {m : ℕ} (x : V m) (S : Finset (Fin m)) : ℝ := ∑ i ∈ S, |x i|
noncomputable def cut {m : ℕ} (x : V m) (S : Finset (Fin m)) : V m := WithLp.toLp 2 fun i => if i ∈ S then x i else 0
def rip {m n : ℕ} (A : Mat n m) (S : ℕ) (d : ℝ) : Prop :=
  0 ≤ d ∧ ∀ T : Finset (Fin m), T.card ≤ S → ∀ x : V m,
    (∀ i, i ∉ T → x i = 0) → (1-d)*‖x‖^2 ≤ ‖A x‖^2 ∧ ‖A x‖^2 ≤ (1+d)*‖x‖^2
def leastRip {m n : ℕ} (A : Mat n m) (δ : ℕ → ℝ) : Prop := ∀ S, IsLeast {d | rip A S d} (δ S)
def trial {m n : ℕ} (A : Mat n m) (x h : V m) (e : V n) (eps : ℝ) : Prop :=
  ‖e‖ ≤ eps ∧ (‖A (x+h)-(A x+e)‖ ≤ eps ∧ ∀ z : V m, ‖A z-(A x+e)‖ ≤ eps → l1 (x+h) univ ≤ l1 z univ)
def sorted {m : ℕ} (h : V m) (U : Finset (Fin m)) (f : Fin m → ℕ) : Prop :=
  Set.InjOn f U ∧ U.image f = range U.card ∧ ∀ i ∈ U, ∀ j ∈ U, f i < f j → |h j| ≤ |h i|
noncomputable def block {m : ℕ} (U : Finset (Fin m)) (f : Fin m → ℕ) (M j : ℕ) : Finset (Fin m) :=
  U.filter fun i => f i/M=j
noncomputable def tailSum {m : ℕ} (h : V m) (T : Finset (Fin m)) (f : Fin m → ℕ) (M : ℕ) : ℝ :=
  ∑ j ∈ range m, ‖cut h (block Tᶜ f M (j+1))‖
def claim_1 : Prop := ∀ (n m M : ℕ) (A : Mat n m) (δ : ℕ → ℝ) (x h : V m) (e : V n) (eps : ℝ) (T : Finset (Fin m)) (f : Fin m → ℕ),
  leastRip A δ → δ (3*T.card)+3*δ (4*T.card)<2 → trial A x h e eps →
  (∀ i ∈ T, ∀ j, j ∉ T → |x j| ≤ |x i|) → 0 < M → 0 < T.card → sorted h Tᶜ f →
  let H := T ∪ block Tᶜ f M 0
  let eta := l1 x Tᶜ/Real.sqrt T.card
  let rho := (T.card:ℝ)/M
  tailSum h T f M ≤ l1 h Hᶜ/Real.sqrt M ∧
  l1 h Hᶜ/Real.sqrt M ≤ Real.sqrt rho*(‖cut h T‖+2*eta)

end Audit.A3731s32
