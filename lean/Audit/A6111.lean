import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6111

abbrev RV3 := ℝ × ℝ × ℝ

def coordR (v : RV3) : ℝ := v.1 + v.2.1 + v.2.2
def innerR (u v : RV3) : ℝ := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2
def turnR (u v w : RV3) : RV3 :=
  (2*(u.1+v.1)-w.1, 2*(u.2.1+v.2.1)-w.2.1, 2*(u.2.2+v.2.2)-w.2.2)

def squareR (v : RV3) : Prop :=
  (∃ k : ℕ, 0 < k ∧ coordR v = (k : ℝ)^2) ∧ innerR v v = coordR v ^ 2
def balanceR (u v w : RV3) : Prop :=
  2*innerR u v - innerR v w - innerR w u =
  2*coordR u*coordR v - coordR v*coordR w - coordR w*coordR u
def tripleR (u v w : RV3) : Prop :=
  squareR u ∧ squareR v ∧ squareR w ∧
  balanceR u v w ∧ balanceR u w v ∧ balanceR v w u
def normMoveR (u v w : RV3) : Prop :=
  innerR (turnR u v w) (turnR u v w) = (2*coordR u + 2*coordR v - coordR w)^2

theorem move_formula_real {u v w : RV3} (hu : squareR u) (hv : squareR v)
    (hw : squareR w) (h : balanceR u v w) : normMoveR u v w := by
  have a := hu.2
  have b := hv.2
  have c := hw.2
  simp only [normMoveR, balanceR, turnR, coordR, innerR] at a b c h ⊢
  linarith only [a,b,c,h]

theorem move_norms_real (u v w : RV3) (h : tripleR u v w) :
    normMoveR u v w ∧ normMoveR w v u ∧ normMoveR w u v := by
  obtain ⟨a,b,c,h₁,h₂,h₃⟩ := h
  refine ⟨move_formula_real a b c h₁, move_formula_real c b a ?_, move_formula_real c a b ?_⟩
  · unfold balanceR innerR coordR at h₃ ⊢
    linarith only [h₃]
  · unfold balanceR innerR coordR at h₂ ⊢
    linarith only [h₂]

def integerCoords (v : RV3) : Prop :=
  ∃ a b c : ℤ, v = ((a : ℝ), (b : ℝ), (c : ℝ))

def fTriple (u v w : RV3) : Prop :=
  tripleR u v w ∧ integerCoords u ∧ integerCoords v ∧ integerCoords w

def claim_1 : Prop :=
  ∀ u v w : RV3, fTriple u v w →
    (fTriple u v (turnR u v w) ∧ fTriple u w (turnR w u v) ∧
     fTriple v w (turnR w v u)) ∧
    (normMoveR u v w ∧ normMoveR w v u ∧ normMoveR w u v)

theorem basis_start : fTriple (1,0,0) (0,1,0) (0,0,1) := by
  refine ⟨?_, ⟨1,0,0,?_⟩, ⟨0,1,0,?_⟩, ⟨0,0,1,?_⟩⟩
  · refine ⟨⟨⟨1, ?_, ?_⟩, ?_⟩, ⟨⟨1, ?_, ?_⟩, ?_⟩, ⟨⟨1, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩ <;>
      norm_num [balanceR, coordR, innerR]
  all_goals norm_num

theorem basis_fails : ¬ tripleR (1,0,0) (0,1,0) (turnR (1,0,0) (0,1,0) (0,0,1)) := by
  intro h
  obtain ⟨k, hkpos, hk⟩ := h.2.2.1.1
  norm_num [coordR, turnR] at hk
  have hn : (3 : ℕ) = k^2 := by exact_mod_cast hk
  by_cases h' : k ≤ 1
  · have hp : k = 1 := by omega
    rw [hp] at hn
    norm_num at hn
  · have hm : 2 ≤ k := by omega
    nlinarith only [hn, hm]

theorem real_closure_fails :
    ¬ (∀ u v w : RV3, tripleR u v w →
      tripleR u v (turnR u v w) ∧ tripleR u w (turnR w u v) ∧
      tripleR v w (turnR w v u)) := by
  intro h
  exact basis_fails (h _ _ _ basis_start.1).1

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  exact basis_fails (h _ _ _ basis_start).1.1.1

end Audit.A6111
