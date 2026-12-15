import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3422s9

structure Sig where
  sym : Type
  arity : sym → Nat
  finiteSym : Finite sym

structure RStructOn (S : Sig) (D : Type) where
  rel : ∀ a : S.sym, (Fin (S.arity a) → D) → Prop

inductive FOForm (S : Sig) : Nat → Type where
  | rel {r : Nat} (a : S.sym) (v : Fin (S.arity a) → Fin r) : FOForm S r
  | eqv {r : Nat} (i j : Fin r) : FOForm S r
  | falsum {r : Nat} : FOForm S r
  | imp {r : Nat} (φ ψ : FOForm S r) : FOForm S r
  | ex {r : Nat} (φ : FOForm S (r + 1)) : FOForm S r

def sat {S : Sig} {D : Type} (M : RStructOn S D) : ∀ {r : Nat}, FOForm S r → (Fin r → D) → Prop
  | _, .rel a v, e => M.rel a (fun i => e (v i))
  | _, .eqv i j, e => e i = e j
  | _, .falsum, _ => False
  | _, .imp φ ψ, e => sat M φ e → sat M ψ e
  | _, .ex φ, e => ∃ d : D, sat M φ (Fin.snoc e d)

def IndEmb {S : Sig} {A B : Type} (MA : RStructOn S A) (MB : RStructOn S B) (f : A → B) : Prop :=
  Function.Injective f ∧ ∀ (a : S.sym) (x : Fin (S.arity a) → A), MB.rel a (f ∘ x) ↔ MA.rel a x

def InAge {S : Sig} {D : Type} (M : RStructOn S D) (A : Type) (MA : RStructOn S A) : Prop :=
  ∃ f : A → D, IndEmb MA M f

def tup2 {S : Sig} {D : Type} {a : S.sym} (ha : S.arity a = 2) (x y : D) : Fin (S.arity a) → D :=
  fun i => if i.val = 0 then x else y

def IsOrdered {S : Sig} {D : Type} (M : RStructOn S D) : Prop :=
  ∃ a : S.sym, ∃ ha : S.arity a = 2, ∀ (F : Finset D) (x y : D), x ∈ F → y ∈ F →
    M.rel a (tup2 ha x x) ∧ (M.rel a (tup2 ha x y) → M.rel a (tup2 ha y x) → x = y) ∧
    (∀ z : D, z ∈ F → M.rel a (tup2 ha x z) → M.rel a (tup2 ha z y) → M.rel a (tup2 ha x y)) ∧
    (M.rel a (tup2 ha x y) ∨ M.rel a (tup2 ha y x))

def IsHomogeneous {S : Sig} {D : Type} (M : RStructOn S D) : Prop :=
  ∀ (F G : Finset D) (e : F ≃ G),
    (∀ (a : S.sym) (x : Fin (S.arity a) → F),
      M.rel a (fun i => ((e (x i) : G) : D)) ↔ M.rel a (fun i => ((x i : F) : D))) →
    ∃ α : D ≃ D,
      (∀ (x : D) (hx : x ∈ F), α x = ((e ⟨x, hx⟩ : G) : D)) ∧
      ∀ (a : S.sym) (x : Fin (S.arity a) → D), M.rel a (α ∘ x) ↔ M.rel a x

def IsRamsey {S : Sig} {D : Type} (M : RStructOn S D) : Prop :=
  ∀ (k : Nat), 1 ≤ k →
    ∀ (H : Type) (_ : Fintype H) (MH : RStructOn S H), InAge M H MH →
      ∀ (P : Type) (_ : Fintype P) (MP : RStructOn S P), InAge M P MP →
        ∃ (Sfin : Type) (_ : Fintype Sfin) (MS : RStructOn S Sfin), InAge M Sfin MS ∧
          ∀ (color : {f : P → Sfin // IndEmb MP MS f} → Fin k),
            ∃ (h : H → Sfin), IndEmb MH MS h ∧ ∃ c : Fin k,
              ∀ p : {f : P → Sfin // IndEmb MP MS f},
                (∀ x : P, ∃ y : H, h y = p.1 x) → color p = c

def IsReduct {SΔ SΘ : Sig} {D : Type} (Δ : RStructOn SΔ D) (Θ : RStructOn SΘ D) : Prop :=
  ∀ a : SΘ.sym, ∃ φ : FOForm SΔ (SΘ.arity a),
    ∀ t : Fin (SΘ.arity a) → D, sat Δ φ t ↔ Θ.rel a t

def EndSet {S : Sig} {D : Type} (Θ : RStructOn S D) : Set (D → D) :=
  {f | ∀ (a : S.sym) (x : Fin (S.arity a) → D), Θ.rel a x → Θ.rel a (f ∘ x)}

def IsClosedMonoid (D : Type) (M : Set (D → D)) : Prop :=
  (fun x : D => x) ∈ M ∧
  (∀ f : D → D, f ∈ M → ∀ g : D → D, g ∈ M → (f ∘ g) ∈ M) ∧
  ∀ f : D → D, (∀ F : Finset D, ∃ g : D → D, g ∈ M ∧ ∀ x : D, x ∈ F → g x = f x) → f ∈ M

def IsMinimalAbove (D : Type) (M N : Set (D → D)) : Prop :=
  IsClosedMonoid D M ∧ IsClosedMonoid D N ∧ M ⊂ N ∧
  ∀ R : Set (D → D), IsClosedMonoid D R → M ⊂ R → R ⊆ N → R = N

def claim_1 : Prop :=
  ∀ (SΔ SΘ : Sig) (D : Type) (Δ : RStructOn SΔ D) (Θ : RStructOn SΘ D),
    IsOrdered Δ → IsHomogeneous Δ → IsRamsey Δ → IsReduct Δ Θ →
    ({N : Set (D → D) | IsMinimalAbove D (EndSet Θ) N}.Finite ∧
      ∀ M : Set (D → D), IsClosedMonoid D M → EndSet Θ ⊆ M →
        ∃ N : Set (D → D), IsMinimalAbove D (EndSet Θ) N ∧ N ⊆ M)

end Audit.A3422s9
