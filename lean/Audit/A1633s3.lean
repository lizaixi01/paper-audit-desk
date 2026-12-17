import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1633s3

open Classical in
noncomputable def delta_fn {F : Type} [Field F] [Fintype F] (f : F → F) (a b : F) : ℕ :=
  (Finset.univ.filter (fun x : F => f (x + a) - f x = b)).card

open Classical in
noncomputable def diff_uniformity {F : Type} [Field F] [Fintype F] (f : F → F) : ℕ :=
  Finset.sup (Finset.univ.filter (fun a : F => a ≠ 0)) (fun a =>
    Finset.sup Finset.univ (fun b => delta_fn f a b))

open Classical in
noncomputable def omega_bar {F : Type} [Field F] [Fintype F] (f : F → F) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun b : F => delta_fn f 1 b = i)).card

open Classical in
noncomputable def diff_spectrum_power {F : Type} [Field F] [Fintype F] (f : F → F) : List ℕ :=
  (List.range (diff_uniformity f + 1)).map (omega_bar f)

def claim_1 : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → Odd p → 0 < n →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = p ^ n →
      let f : F → F := fun x => x ^ (p ^ n - 2)
      (p = 3 → diff_uniformity f = 3) ∧
      (p ^ n % 3 = 2 → diff_uniformity f = 2) ∧
      (p ^ n % 3 = 1 → diff_uniformity f = 4) ∧
      (p = 3 → diff_spectrum_power f = [(3 ^ n - 1) / 2, 0, (3 ^ n - 3) / 2, 1]) ∧
      (p ^ n % 3 = 2 → diff_spectrum_power f = [(p ^ n - 1) / 2, 1, (p ^ n - 1) / 2]) ∧
      (p ^ n % 3 = 1 → diff_spectrum_power f = [(p ^ n + 1) / 2, 1, (p ^ n - 5) / 2, 0, 1])

end Audit.A1633s3
