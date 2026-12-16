import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s26

open Finset Filter
open scoped Classical Topology

structure Net (V D : Type) where
  tail : D → V
  rev : D → D
  back : Function.Involutive rev

variable {X Y D E : Type}

def head (G : Net X D) (a : D) := G.tail (G.rev a)

def nextArc (G : Net X D) (a b : D) := head G a = G.tail b ∧ G.rev a ≠ b

def linked (G : Net X D) (keep : D → Prop) (v w : X) : Prop :=
  Relation.ReflTransGen (fun i j => ∃ a, keep a ∧ G.tail a = i ∧ head G a = j) v w

def connectedN (G : Net X D) := Nonempty X ∧ ∀ i j, linked G (fun _ => True) i j

noncomputable def degreeN (G : Net X D) (x : X) := Nat.card {a : D // G.tail a = x}

def boundedDeg (G : Net X D) :=
  ∃ r, ∀ x : X, Finite {a : D // G.tail a = x} ∧ degreeN G x ≤ r

noncomputable def adj (G : Net X D) (f : X → ℝ) (v : X) :=
  ∑' a : {e : D // G.tail e = v}, f (head G a.val)

noncomputable def ltwo (f : X → ℝ) : ℝ := Real.sqrt (∑' v, (f v)^2)

noncomputable def opSup (G : Net X D) : ℝ :=
  sSup {r : ℝ | ∃ f : X → ℝ, Summable (fun v => (f v)^2) ∧ ltwo f = 1 ∧ ltwo (adj G f) = r}

abbrev Grove (G : Net X D) (d : ℕ) :=
  X ⊕ (Σ v : X, Fin (d - degreeN G v) × List (Fin (d-1)))

def upOne {d : ℕ} {v : X} (G : Net X D) (k : Fin (d - degreeN G v)) :
    List (Fin (d-1)) → Grove G d
  | [] => Sum.inl v
  | _::t => Sum.inr ⟨v,k,t⟩

noncomputable def treeOp (G : Net X D) (d : ℕ) (f : Grove G d → ℝ) : Grove G d → ℝ
  | Sum.inl v => adj G (fun x => f (Sum.inl x)) v +
      ∑ j : Fin (d - degreeN G v), f (Sum.inr ⟨v,j,[]⟩)
  | Sum.inr ⟨v,k,t⟩ => f (upOne G k t) +
      ∑ j : Fin (d-1), f (Sum.inr ⟨v,k,j::t⟩)

noncomputable def treeNorm (G : Net X D) (d : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ f : Grove G d → ℝ, Summable (fun v => (f v)^2) ∧ ltwo f = 1 ∧
      ltwo (treeOp G d f) = r}

def includes (G : Net X D) (H : Net Y E) (f : X ↪ Y) (g : D ↪ E) :=
  ∀ a, H.tail (g a) = f (G.tail a) ∧ H.rev (g a) = g (G.rev a)

noncomputable def entry (G : Net X D) (v w : X) : ℝ :=
  Nat.card {a : D // G.tail a = v ∧ head G a = w}

theorem adjHerm (G : Net X D) : (Matrix.of (entry G)).IsHermitian := by
  ext v w
  simp only [Matrix.conjTranspose_apply,Matrix.of_apply,star_trivial,entry]
  congr 1
  exact Nat.card_congr
    ⟨fun a => ⟨G.rev a.val,a.property.2,by simp [head,G.back a.val,a.property.1]⟩,
     fun a => ⟨G.rev a.val,a.property.2,by simp [head,G.back a.val,a.property.1]⟩,
     fun a => Subtype.ext (G.back a.val),fun a => Subtype.ext (G.back a.val)⟩

noncomputable def eigTwo {n : ℕ} (hn : 2 ≤ n) (G : Net (Fin n) D) : ℝ :=
  (adjHerm G).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨1,hn⟩)

def claim_1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ (V A : Type) [Finite V] [Finite A] (T : Net V A),
    connectedN T → (∀ v, degreeN T v ≤ d) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ hn : 2 ≤ n,
    ∀ (B : Type) [Finite B] (G : Net (Fin n) B), (∀ v, degreeN G v = d) →
    ∀ (f : V ↪ Fin n) (g : A ↪ B), includes T G f g →
      treeNorm T d - ε ≤ eigTwo hn G

end Audit.A4292s26
