import Mathlib
import Audit.A2670
import Audit.A2670s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2670s5

open Audit.A2670 Audit.A2670s5

universe u

variable {i j k : ℕ} {α : Type u} [Fintype α]
    (e : Fin i × Fin j × Fin k ≃ α)

private def pack (x : α → ℝ) : Tensor3 i j k := fun a b c => x (e (a,b,c))

private theorem packOnto : Function.Surjective (pack e) := by
  intro t
  refine ⟨fun a => t (e.symm a).1 (e.symm a).2.1 (e.symm a).2.2, ?_⟩
  funext x y z
  simp only [pack,Equiv.symm_apply_apply]

private theorem sums (f : α → ℝ) :
    (∑ a, ∑ b, ∑ c, f (e (a,b,c))) = ∑ x, f x := by
  simpa only [Fintype.sum_prod_type] using e.sum_comp f

private theorem innerMap (x y : α → ℝ) :
    inner3 (pack e x) (pack e y) = innerProd x y :=
  sums e (fun a => x a * y a)

private theorem normMap (x : α → ℝ) : frobNorm3 (pack e x) ^ 2 = frobNormSq x := by
  rw [frobNorm3, innerMap]
  have h : innerProd x x = frobNormSq x := by simp only [innerProd, frobNormSq, pow_two]
  rw [h, Real.sq_sqrt]
  exact Finset.sum_nonneg fun a _ => sq_nonneg (x a)

private theorem lMap (x : α → ℝ) : l1Norm3 (pack e x) = l1Norm x :=
  sums e (fun a => |x a|)

private def scalarOpt (r m : ℝ) (Y X N G S : α → ℝ) : Prop :=
    (S ∈ argminSet (fun T => r * l1Norm T +
      innerProd G (Y - X - T - N) + m / 2 * frobNormSq (Y - X - T - N))) ↔
    (S ∈ argminSet (fun T => r * l1Norm T +
      m / 2 * frobNormSq (T - (Y - X - N + (fun a => G a / m)))))

private def tensorOpt (r m : ℝ) (Y X N G S : Tensor3 i j k) : Prop :=
    let f := fun T => r * l1Norm3 T + inner3 G (Y - X - T - N) +
      m / 2 * frobNorm3 (Y - X - T - N) ^ 2
    let g := fun T => r * l1Norm3 T +
      m / 2 * frobNorm3 (T - (Y - X - N + (1/m) • G)) ^ 2
    (∀ T, f S ≤ f T) ↔ (∀ T, g S ≤ g T)

private theorem transport (r m : ℝ) (Y X N G S : α → ℝ) :
    tensorOpt r m (pack e Y) (pack e X) (pack e N) (pack e G) (pack e S) ↔
    scalarOpt r m Y X N G S := by
  have p (x y : α → ℝ) : pack e x - pack e y = pack e (x - y) := rfl
  have q (x : α → ℝ) : pack e x + (1/m) • pack e G = pack e (x + fun a => G a / m) := by
    funext a b c
    simp only [pack, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, one_mul]
    rw [mul_comm]
  unfold tensorOpt
  dsimp only
  rw [(packOnto e).forall, (packOnto e).forall (p := fun T =>
    r * l1Norm3 (pack e S) + m/2 * frobNorm3 (pack e S - (pack e Y - pack e X - pack e N +
      (1/m) • pack e G)) ^ 2 ≤ r * l1Norm3 T +
      m/2 * frobNorm3 (T - (pack e Y - pack e X - pack e N + (1/m) • pack e G)) ^ 2)]
  simp only [p,q,innerMap,lMap,normMap]
  rfl

theorem solution : Audit.A2670.claim_5 ↔ Audit.A2670s5.claim_1.{u} := by
  constructor
  · intro h A inst Y X N G r m hm t
    let d : Fin (Fintype.card A) × Fin 1 × Fin 1 ≃ A := Fintype.equivOfCardEq (by simp)
    apply Set.ext
    intro S
    exact (transport d r m Y (X (t+1)) (N t) (G t) S).mp
      (h _ _ _ r m hm _ _ _ _ _)
  · intro h a b c r m hm
    let d : Fin a × Fin b × Fin c ≃ ULift.{u} (Fin a × Fin b × Fin c) := Equiv.ulift.symm
    intro Y X N G S
    obtain ⟨y,rfl⟩ := packOnto d Y
    obtain ⟨x,rfl⟩ := packOnto d X
    obtain ⟨n,rfl⟩ := packOnto d N
    obtain ⟨g,rfl⟩ := packOnto d G
    obtain ⟨s,rfl⟩ := packOnto d S
    exact (transport d r m y x n g s).mpr (Set.ext_iff.mp
      (h y (fun _ => x) (fun _ => n) (fun _ => g) r m hm 0) s)

end Sub.S2670s5
