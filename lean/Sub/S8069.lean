import Mathlib
import Audit.A3521

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8069

open Audit.A3521 Finset
open scoped Classical
variable {α F : Type} [Field F] {m : ℕ}
abbrev Tensor (α F : Type) := α → α → α → F

-- A cyclic relabelling allows the slice chosen as pivot to be written
-- as h x * g y z. Subtracting a scalar multiple of a slice at fixed x
-- preserves each of the three allowed slice forms.
def rot (f : Tensor α F) : Tensor α F := fun x y z => f y z x

theorem rotate {f : Tensor α F} (h : IsSlice3 f) : IsSlice3 (rot f) := by
  rcases h with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩
  · exact Or.inr (Or.inl ⟨u,fun x z => v z x,fun x y z => w y z x⟩)
  · exact Or.inr (Or.inr ⟨u,fun x y => v y x,fun x y z => w y z x⟩)
  · exact Or.inl ⟨u,v,fun x y z => w y z x⟩

def adjust (a : α) (c : α → F) (f : Tensor α F) : Tensor α F :=
  fun x y z => f x y z - c x * f a y z

theorem adjusted (a : α) (c : α → F) {f : Tensor α F} (h : IsSlice3 f) :
    IsSlice3 (adjust a c f) := by
  rcases h with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩
  · refine Or.inl ⟨fun x => u x-c x*u a,v,?_⟩
    intro x y z;rw [adjust,w,w];ring
  · refine Or.inr (Or.inl ⟨u,fun x z => v x z-c x*v a z,?_⟩)
    intro x y z;rw [adjust,w,w];ring
  · refine Or.inr (Or.inr ⟨u,fun x y => v x y-c x*v a y,?_⟩)
    intro x y z;rw [adjust,w,w];ring

def Diag (T : Tensor α F) := ∀ x y z, T x y z ≠ 0 ↔ x=y ∧ y=z

theorem rotateDiag {T : Tensor α F} (h : Diag T) : Diag (rot T) := by
  intro x y z
  rw [rot,h]
  exact ⟨fun ⟨a,b⟩ => ⟨(a.trans b).symm,a⟩,fun ⟨a,b⟩ => ⟨b,(a.trans b).symm⟩⟩

theorem peel (S : Finset α) (T : Tensor α F) (d : Diag T)
    (h : α → F) (g : α → α → F) (s : Fin m → Tensor α F)
    (good : ∀ i, IsSlice3 (s i))
    (eq : ∀ x∈S, ∀ y∈S, ∀ z∈S, T x y z = h x*g y z + ∑ i, s i x y z) :
    ∃ U : Finset α, S.card ≤ U.card+1 ∧ HasSliceDecompOn U T m := by
  by_cases active : ∃ a∈S, h a ≠ 0
  · obtain ⟨a,ha,pa⟩ := active
    let c := fun x => h x/h a
    refine ⟨S.erase a,by rw [card_erase_of_mem ha];omega,fun i => adjust a c (s i),
      fun i => adjusted a c (good i),?_⟩
    intro x hx y hy z hz
    have ny := (mem_erase.mp hy).1
    have zero : T a y z = 0 := by
      by_contra ne
      exact ny ((d a y z).mp ne).1.symm
    have p := eq a ha y (mem_of_mem_erase hy) z (mem_of_mem_erase hz)
    rw [zero] at p
    have cancel : ∑ i, s i a y z = -(h a*g y z) := by
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm,←p])
    change T x y z = ∑ i, (s i x y z - c x*s i a y z)
    rw [sum_sub_distrib,←mul_sum,cancel,eq x (mem_of_mem_erase hx)
      y (mem_of_mem_erase hy) z (mem_of_mem_erase hz)]
    unfold c
    field_simp
    ring
  · push Not at active
    refine ⟨S,by omega,s,good,?_⟩
    intro x hx y hy z hz
    simpa [active x hx] using eq x hx y hy z hz

theorem lower (T : Tensor α F) (d : Diag T) (S : Finset α) (m : ℕ)
    (repr : HasSliceDecompOn S T m) : S.card ≤ m := by
  induction m generalizing S T with
  | zero =>
    obtain ⟨s,_,e⟩ := repr
    by_contra! positive
    obtain ⟨a,ha⟩ := card_pos.mp positive
    exact (d a a a).mpr ⟨rfl,rfl⟩ (by simpa using e a ha a ha a ha)
  | succ m ih =>
    obtain ⟨s,h,e⟩ := repr
    simp_rw [Fin.sum_univ_succ] at e
    rcases h 0 with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩
    · obtain ⟨U,sz,rep⟩ := peel S T d u v (fun i : Fin m => s i.succ)
        (fun i => h i.succ) (fun x hx y hy z hz => by rw [e x hx y hy z hz,w])
      exact sz.trans (Nat.succ_le_succ (ih T d U rep))
    · have d' := rotateDiag (rotateDiag d)
      obtain ⟨U,sz,rep⟩ := peel S _ d' u (fun y z => v z y)
        (fun i : Fin m => rot (rot (s i.succ))) (fun i => rotate (rotate (h i.succ)))
        (fun x hx y hy z hz => by
          change T z x y = u x*v z y + ∑ i : Fin m, s i.succ z x y
          rw [e z hz x hx y hy,w])
      exact sz.trans (Nat.succ_le_succ (ih _ d' U rep))
    · have d' := rotateDiag d
      obtain ⟨U,sz,rep⟩ := peel S _ d' u v (fun i : Fin m => rot (s i.succ))
        (fun i => rotate (h i.succ)) (fun x hx y hy z hz => by
          change T y z x = u x*v y z + ∑ i : Fin m, s i.succ y z x
          rw [e y hy z hz x hx,w])
      exact sz.trans (Nat.succ_le_succ (ih _ d' U rep))

theorem prove_claim_8 : Audit.A3521.claim_8 := by
  intro α af F field T d
  constructor
  · let key := Fintype.equivFin α
    let s := fun (i : Fin (Fintype.card α)) (x y z : α) =>
      (if key x=i then (1:F) else 0) * T (key.symm i) y z
    refine ⟨s,fun i => Or.inl ⟨fun x => if key x=i then 1 else 0,T (key.symm i),
      fun _ _ _ => rfl⟩,?_⟩
    intro x y z
    simp [s]
  · intro m h
    obtain ⟨s,h,e⟩ := h
    simpa using lower T d univ m ⟨s,h,fun x _ y _ z _ => e x y z⟩

end Sub.S8069
