import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s7

def RPlusE {R : Type} [CommRing R]
    (E : Submodule R (Localization (nonZeroDivisors R)))
    (hEE : ∀ e f : Localization (nonZeroDivisors R), e ∈ E → f ∈ E → e * f ∈ E) :
    Subring (Localization (nonZeroDivisors R)) where
  carrier := {z | ∃ r : R, ∃ e : Localization (nonZeroDivisors R), e ∈ E ∧
    z = algebraMap R (Localization (nonZeroDivisors R)) r + e}
  mul_mem' := by
    intro x y hx hy
    obtain ⟨r, e, heE, rfl⟩ := hx
    obtain ⟨s, f, hfE, rfl⟩ := hy
    have h1 : algebraMap R (Localization (nonZeroDivisors R)) r * f ∈ E := by
      have hmem := E.smul_mem r hfE
      simpa [Algebra.smul_def] using hmem
    have h2 : algebraMap R (Localization (nonZeroDivisors R)) s * e ∈ E := by
      have hmem := E.smul_mem s heE
      simpa [Algebra.smul_def] using hmem
    have h3 : e * f ∈ E := hEE e f heE hfE
    refine ⟨r * s, algebraMap R (Localization (nonZeroDivisors R)) r * f +
      algebraMap R (Localization (nonZeroDivisors R)) s * e + e * f,
      E.add_mem (E.add_mem h1 h2) h3, ?_⟩
    simp [map_mul]
    ring
  one_mem' := by
    refine ⟨1, 0, E.zero_mem, ?_⟩
    simp
  add_mem' := by
    intro x y hx hy
    obtain ⟨r, e, heE, rfl⟩ := hx
    obtain ⟨s, f, hfE, rfl⟩ := hy
    refine ⟨r + s, e + f, E.add_mem heE hfE, ?_⟩
    simp [map_add]
    ring
  zero_mem' := by
    refine ⟨0, 0, E.zero_mem, ?_⟩
    simp
  neg_mem' := by
    intro x hx
    obtain ⟨r, e, heE, rfl⟩ := hx
    refine ⟨-r, -e, E.neg_mem heE, ?_⟩
    simp [map_neg]
    ring

def AmalgE {R : Type} [CommRing R]
    (E : Submodule R (Localization (nonZeroDivisors R)))
    (hEE : ∀ e f : Localization (nonZeroDivisors R), e ∈ E → f ∈ E → e * f ∈ E) :
    Subring (R × Localization (nonZeroDivisors R)) where
  carrier := {p | ∃ r : R, ∃ e : Localization (nonZeroDivisors R), e ∈ E ∧
    p = (r, algebraMap R (Localization (nonZeroDivisors R)) r + e)}
  mul_mem' := by
    intro x y hx hy
    obtain ⟨r, e, heE, rfl⟩ := hx
    obtain ⟨s, f, hfE, rfl⟩ := hy
    have h1 : algebraMap R (Localization (nonZeroDivisors R)) r * f ∈ E := by
      have hmem := E.smul_mem r hfE
      simpa [Algebra.smul_def] using hmem
    have h2 : algebraMap R (Localization (nonZeroDivisors R)) s * e ∈ E := by
      have hmem := E.smul_mem s heE
      simpa [Algebra.smul_def] using hmem
    have h3 : e * f ∈ E := hEE e f heE hfE
    refine ⟨r * s, algebraMap R (Localization (nonZeroDivisors R)) r * f +
      algebraMap R (Localization (nonZeroDivisors R)) s * e + e * f,
      E.add_mem (E.add_mem h1 h2) h3, ?_⟩
    ext
    · simp [map_mul]
    · simp [map_mul]
      ring
  one_mem' := by
    refine ⟨1, 0, E.zero_mem, ?_⟩
    ext
    · simp
    · simp
  add_mem' := by
    intro x y hx hy
    obtain ⟨r, e, heE, rfl⟩ := hx
    obtain ⟨s, f, hfE, rfl⟩ := hy
    refine ⟨r + s, e + f, E.add_mem heE hfE, ?_⟩
    ext
    · simp [map_add]
    · simp [map_add]
      ring
  zero_mem' := by
    refine ⟨0, 0, E.zero_mem, ?_⟩
    ext
    · simp
    · simp
  neg_mem' := by
    intro x hx
    obtain ⟨r, e, heE, rfl⟩ := hx
    refine ⟨-r, -e, E.neg_mem heE, ?_⟩
    ext
    · simp [map_neg]
    · simp [map_neg]
      ring

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R]
    (E : Submodule R (Localization (nonZeroDivisors R)))
    (hEE : ∀ e f : Localization (nonZeroDivisors R), e ∈ E → f ∈ E → e * f ∈ E),
    ((IsNoetherianRing R ∧ IsNoetherianRing ↥(RPlusE E hEE)) ↔
      IsNoetherianRing (R × ↥(RPlusE E hEE))) ∧
    (IsNoetherianRing (R × ↥(RPlusE E hEE)) ↔
      IsNoetherianRing ↥(AmalgE E hEE))

end Audit.A3549s7
