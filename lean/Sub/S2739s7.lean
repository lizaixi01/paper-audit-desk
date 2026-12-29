import Mathlib
import Audit.A2739
import Audit.A2739s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2739s7

open Audit.A2739 Audit.A2739s7 Matrix
open scoped MatrixOrder
universe u

private noncomputable def mass (f : Fin 2 → ℝ) : ℝ := f 0 + f 1

-- Keep all three weighted moments. A positive two-by-two Gram matrix can be represented on two points.
private theorem realize {X Y Z : ℝ}
    (h : ∀ s t : ℝ, 0 ≤ s^2*X + t^2*Y + (2*s*t)*Z) :
    ∃ f g : Fin 2 → ℝ, mass (f^2) = X ∧ mass (g^2) = Y ∧ mass (f*g) = Z := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![X,Z;Z,Y]
  have hp : A.PosSemidef := by
    apply posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [A]
    · intro u
      simp [A,dotProduct,mulVec,Fin.sum_univ_two]
      linarith only [h (u 0) (u 1)]
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  have b (i j : Fin 2) : A i j = B 0 i * B 0 j + B 1 i * B 1 j := by
    rw [hB]
    simp [star_eq_conjTranspose,Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨fun i => B i 0, fun i => B i 1,?_,?_,?_⟩
  · simpa [A,mass,sq] using (b 0 0).symm
  · simpa [A,mass,sq] using (b 1 1).symm
  · simpa [A,mass] using (b 0 1).symm

private theorem moments {T : Type u} (L : Submodule ℝ (T → ℝ)) (A : L →ₗ[ℝ] ℝ)
    (ha : Monotone A) (f g h : T → ℝ) (hh : 0 ≤ h)
    (hx : h*f^2 ∈ L) (hy : h*g^2 ∈ L) (hz : h*f*g ∈ L) :
    ∃ u v : Fin 2 → ℝ, mass (u^2) = A ⟨h*f^2,hx⟩ ∧ mass (v^2) = A ⟨h*g^2,hy⟩ ∧
      mass (u*v) = A ⟨h*f*g,hz⟩ := by
  let x : L := ⟨h*f^2,hx⟩
  let y : L := ⟨h*g^2,hy⟩
  let z : L := ⟨h*f*g,hz⟩
  apply realize
  intro s t
  have hn : (0 : L) ≤ (s^2) • x + (t^2) • y + (2*s*t) • z := by
    intro i
    change (0:ℝ) ≤ s^2*(h i * f i ^2)+t^2*(h i * g i ^2)+(2*s*t)*(h i * f i * g i)
    convert mul_nonneg (hh i) (sq_nonneg (s*f i+t*g i)) using 1
    ring
  simpa only [map_zero,map_add,map_smul,smul_eq_mul,x,y,z] using ha hn

private theorem onPair (H : Audit.A2739.claim_7) (f g : Fin 2 → ℝ) (m M : ℝ)
    (cond : 0 ≤ (M+m)*mass (f*g) - m*M*mass (g^2) - mass (f^2)) :
    auditRealBounds (1/4) m M (mass (f^2)) (mass (g^2)) (mass (f*g)) := by
  let E : Submodule ℝ (Fin 2 → ℝ) := ⊤
  let B : E →ₗ[ℝ] ℝ :=
    { toFun := fun x => mass x
      map_add' := by intro x y; change mass (x.val + y.val) = mass x + mass y; simp [mass];ring
      map_smul' := by intro c x; change mass (c • x.val) = c • mass x; simp [mass,mul_add] }
  have hb : Monotone B := by
    intro x y h
    exact add_le_add (h 0) (h 1)
  have p : 0 < B ⟨1,Submodule.mem_top⟩ := by
    change (0:ℝ) < 1 + 1
    norm_num
  have hc : 0 ≤ ((M+m)*mass ((1:Fin 2 → ℝ)*f*g)-m*M*mass (1*g^2)-mass (1*f^2))/mass 1 := by
    apply div_nonneg _ p.le
    simpa only [one_mul] using cond
  have u := H _ E B hb f g 1 Submodule.mem_top p zero_le_one
    Submodule.mem_top Submodule.mem_top Submodule.mem_top m M hc
  change auditRealBounds _ m M (mass (1*f^2)) (mass (1*g^2)) (mass (1*f*g)) at u
  simpa only [one_mul] using u

private theorem onFunctions (H : Audit.A2739s7.claim_1.{u}) (f g : Fin 2 → ℝ) (m M : ℝ)
    (cond : 0 ≤ (M+m)*mass (f*g) - m*M*mass (g^2) - mass (f^2)) :
    auditRealBounds (1/4) m M (mass (f^2)) (mass (g^2)) (mass (f*g)) := by
  have e : 0 ≤ innerAH mass 1 (fun i => M*g i-f i) (fun i => f i-m*g i) := by
    apply div_nonneg
    · convert cond using 1
      simp [mass]
      ring
    · norm_num [mass]
  have lin (a b : ℝ) (u v : Fin 2 → ℝ) :
      mass (a • u + b • v) = a*mass u + b*mass v := by simp [mass];ring
  let P := ULift.{u} (Fin 2)
  let total (w : P → ℝ) := mass (fun i => w (ULift.up i))
  let lift (v : Fin 2 → ℝ) := fun i : P => v i.down
  have r := H P Set.univ total 1 (lift f) (lift g) m M (fun _ _ _ _ => trivial)
    (fun _ _ _ => trivial) (fun a b u _ v _ => lin a b (u ∘ ULift.up) (v ∘ ULift.up))
    (fun _ _ _ _ p => add_le_add (p (ULift.up 0)) (p (ULift.up 1))) (fun _ => zero_le_one)
    (fun _ _ _ _ => ⟨trivial,trivial,trivial⟩) (by trivial) (by trivial) (by trivial)
    (by norm_num [total,mass]) e
  simpa [auditRealBounds,mass,total,lift] using r

-- Each encoding of the linear functional is used on the same two-point realization.
theorem solution : Audit.A2739.claim_7 ↔ Audit.A2739s7.claim_1.{u} := by
  constructor
  · intro H T L A h f g m M ha hs lin mono hn _ hz hx hy ph cond
    have zero : (0 : T → ℝ) ∈ L := by simpa using hs 0 _ hz
    let E : Submodule ℝ (T → ℝ) :=
      { carrier := L
        add_mem' := fun {x y} hx hy => ha x hx y hy
        zero_mem' := zero
        smul_mem' := fun a _ hx => hs a _ hx }
    let B : E →ₗ[ℝ] ℝ :=
      { toFun := fun x => A x
        map_add' := by
          intro x y
          change A (x.val+y.val)=A x + A y
          simpa using lin 1 1 _ x.property _ y.property
        map_smul' := by
          intro a x
          change A (a • x.val) = a * A x
          simpa using lin a 0 _ x.property _ zero }
    have hb : Monotone B := fun x y e => mono _ y.property _ x.property e
    have fx : h*f^2 ∈ E := by
      change h*f^2 ∈ L
      rw [show h*f^2 = (fun t => (f t)^2*h t) by ext t;simp [mul_comm]]
      exact hx
    have gy : h*g^2 ∈ E := by
      change h*g^2 ∈ L
      rw [show h*g^2 = (fun t => (g t)^2*h t) by ext t;simp [mul_comm]]
      exact hy
    have fg : h*f*g ∈ E := by
      change h*f*g ∈ L
      rw [show h*f*g = (fun t => f t*g t*h t) by ext t;simp;ring]
      exact hz
    have cx := (le_div_iff₀ ph).mp (show 0 ≤ A (fun t => (M*g t-f t)*(f t-m*g t)*h t)/A h from cond)
    rw [zero_mul] at cx
    have n : 0 ≤ (M+m)*A (h*f*g)-m*M*A (h*g^2)-A (h*f^2) := by
      let b := (M+m) • (h*f*g) + (-(m*M)) • (h*g^2)
      have lb : b ∈ L := ha _ (hs _ _ fg) _ (hs _ _ gy)
      have ev : (fun t => (M*g t-f t)*(f t-m*g t)*h t) =
          (1:ℝ) • b + (-1:ℝ) • (h*f^2) := by
        funext t
        simp [b]
        ring
      rw [ev,lin 1 (-1) b lb _ fx] at cx
      unfold b at cx
      rw [lin _ _ _ fg _ gy] at cx
      linarith
    obtain ⟨u,v,ux,vy,uv⟩ := moments E B hb f g h hn fx gy fg
    change mass (u^2) = A (h*f^2) at ux
    change mass (v^2) = A (h*g^2) at vy
    change mass (u*v) = A (h*f*g) at uv
    have out := onPair H u v m M (by rwa [ux,vy,uv])
    rw [ux,vy,uv] at out
    exact out
  · intro H T L A ha f g h hh ph hn hx hy hz m M hc
    obtain ⟨u,v,ux,vy,uv⟩ := moments L A ha f g h hn hx hy hz
    rw [← ux,← vy,← uv] at hc ⊢
    apply onFunctions H u v m M
    simpa only [zero_mul] using (le_div_iff₀ ph).mp hc

end Sub.S2739s7
