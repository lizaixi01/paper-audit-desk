import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9536

open scoped BigOperators
abbrev Triple := Bool × Bool × Bool
def IsDist (w : Bool → Bool → ℝ) : Prop := (∀ a b, 0 ≤ w a b) ∧ ∑ a, ∑ b, w a b = 1
def NoSig (R : Bool → Bool → Bool → Bool → ℝ) : Prop :=
  (∀ u v v' a, ∑ b, R u v a b = ∑ b, R u v' a b) ∧
  ∀ u u' v b, ∑ a, R u v a b = ∑ a, R u' v a b
def IsBox (R : Bool → Bool → Bool → Bool → ℝ) : Prop := (∀ u v, IsDist (R u v)) ∧ NoSig R
def Succ (W : Bool → Bool → Bool → Bool → ℝ) (f : Bool → Bool → Bool) (u v : Bool) : ℝ :=
  ∑ a, ∑ b, if xor a b = f u v then W u v a b else 0
def Maj3 (u v w : Bool) : Bool := (u && v) || (u && w) || (v && w)
def majFun (s t : Triple) : Bool := Maj3 (xor s.1 t.1) (xor s.2.1 t.2.1) (xor s.2.2 t.2.2)
def xP (s : Triple) : Bool := xor (!s.1) s.2.1
def yP (t : Triple) : Bool := xor t.1 t.2.1
def xQ (s : Triple) : Bool := xor (!s.2.1) s.2.2
def yQ (t : Triple) : Bool := xor t.2.1 t.2.2
def eq3 (s t : Triple) : Bool := decide (xor s.1 t.1 = xor s.2.1 t.2.1 ∧ xor s.2.1 t.2.1 = xor s.2.2 t.2.2)
def eqAlice (s : Triple) (ap app : Bool) : Bool := xor (xor (xP s && xQ s) ap) app
def eqBob (t : Triple) (bp bpp : Bool) : Bool := xor (xor (yP t && yQ t) bp) bpp
def majAlice (s : Triple) (a : Bool) : Bool := xor (xor (xor (!a) s.1) s.2.1) s.2.2
def majBob (t : Triple) (b : Bool) : Bool := xor (xor (xor b t.1) t.2.1) t.2.2
structure TwoCall (X Y : Type) where
  qA1 : X → Bool
  qB1 : Y → Bool
  qA2 : X → Bool
  qB2 : Y → Bool
  postA : X → Bool → Bool → Bool
  postB : Y → Bool → Bool → Bool
def lemma5TwoCall : TwoCall Triple Triple where
  qA1 := xP
  qB1 := yQ
  qA2 := xQ
  qB2 := yP
  postA := fun s ap app => majAlice s (eqAlice s ap app)
  postB := fun t bp bpp => majBob t (eqBob t bp bpp)
def pairMass (R : Bool → Bool → Bool → Bool → ℝ) (u v : Bool) : ℝ := ∑ p : Bool × Bool, R u v p.1 p.2
def twoCallSuccess (R : Bool → Bool → Bool → Bool → ℝ) (P : TwoCall Triple Triple)
    (f : Triple → Triple → Bool) (s t : Triple) : ℝ :=
  ∑ p : Bool × Bool, ∑ q : Bool × Bool,
    if xor (P.postA s p.1 q.1) (P.postB t p.2 q.2) = f s t then
      R (P.qA1 s) (P.qB1 t) p.1 p.2 * R (P.qA2 s) (P.qB2 t) q.1 q.2 else 0
theorem perfect_and_support (R : Bool → Bool → Bool → Bool → ℝ)
    (hd : ∀ u v, IsDist (R u v)) (hp : ∀ u v, Succ R (fun u v => u && v) u v = 1) :
    ∀ u v a b, R u v a b ≠ 0 → xor a b = (u && v) := by
  intro u v a b hne
  rcases hd u v with ⟨hn, ht⟩
  have hpos : 0 < R u v a b := lt_of_le_of_ne (hn a b) (Ne.symm hne)
  have hs := hp u v
  rcases u <;> rcases v <;> rcases a <;> rcases b
  all_goals
    have h00 := hn false false; have h01 := hn false true; have h10 := hn true false; have h11 := hn true true
    simp [Succ, Bool.xor] at hs ht
    first | simpa [Bool.xor] | linarith [hpos, h00, h01, h10, h11, hs, ht]
theorem eqBooleanIdentity (x1 y1 x2 y2 x3 y3 : Bool) :
    ((xor (xor (!x1) x2) (xor y1 y2)) && (xor (xor (!x2) x3) (xor y2 y3))) =
      decide ((xor x1 y1 = xor x2 y2) ∧ (xor x2 y2 = xor x3 y3)) := by
  cases x1 <;> cases y1 <;> cases x2 <;> cases y2 <;> cases x3 <;> cases y3 <;> decide
theorem two_call_parity (x y z w a1 b1 a2 b2 : Bool)
    (h1 : xor a1 b1 = (x && w)) (h2 : xor a2 b2 = (z && y)) :
    xor (xor (xor (x && z) a1) a2) (xor (xor (y && w) b1) b2) = ((xor x y) && (xor z w)) := by
  cases x <;> cases y <;> cases z <;> cases w <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> simp_all [Bool.xor]
theorem twoCallEqStage (x1 x2 x3 y1 y2 y3 ap bp app bpp : Bool)
    (h1 : xor ap bp = (xor (!x1) x2 && xor y2 y3))
    (h2 : xor app bpp = (xor (!x2) x3 && xor y1 y2)) :
    xor (eqAlice (x1,x2,x3) ap app) (eqBob (y1,y2,y3) bp bpp) = eq3 (x1,x2,x3) (y1,y2,y3) := by
  unfold eqAlice eqBob
  rw [two_call_parity (xP (x1,x2,x3)) (yP (y1,y2,y3)) (xQ (x1,x2,x3)) (yQ (y1,y2,y3)) ap bp app bpp h1 h2]
  simpa [xP,yP,xQ,yQ,eq3] using eqBooleanIdentity x1 y1 x2 y2 x3 y3
theorem finalXorMajority (x1 x2 x3 y1 y2 y3 a b : Bool)
    (h : xor a b = eq3 (x1,x2,x3) (y1,y2,y3)) :
    xor (majAlice (x1,x2,x3) a) (majBob (y1,y2,y3) b) = majFun (x1,x2,x3) (y1,y2,y3) := by
  cases x1 <;> cases x2 <;> cases x3 <;> cases y1 <;> cases y2 <;> cases y3 <;> cases a <;> cases b <;>
    simp_all [eq3, majFun, Maj3, majAlice, majBob, Bool.xor]
theorem twoCallLocalMajority (x1 x2 x3 y1 y2 y3 ap bp app bpp : Bool)
    (h1 : xor ap bp = (xor (!x1) x2 && xor y2 y3))
    (h2 : xor app bpp = (xor (!x2) x3 && xor y1 y2)) :
    xor (majAlice (x1,x2,x3) (eqAlice (x1,x2,x3) ap app))
        (majBob (y1,y2,y3) (eqBob (y1,y2,y3) bp bpp)) = majFun (x1,x2,x3) (y1,y2,y3) := by
  exact finalXorMajority x1 x2 x3 y1 y2 y3 (eqAlice (x1,x2,x3) ap app) (eqBob (y1,y2,y3) bp bpp)
    (twoCallEqStage x1 x2 x3 y1 y2 y3 ap bp app bpp h1 h2)
-- [REPAIR] Semantic model correction: represent exactly two nonadaptive perfect NLB calls and their local postprocessing, as printed in Lemma 5; the prior recursive Protocol did not bound box calls.
def claim_5 : Prop :=
  ∀ R : Bool → Bool → Bool → Bool → ℝ, IsBox R →
    (∀ u v, Succ R (fun u v => u && v) u v = 1) →
    ∀ s t, twoCallSuccess R lemma5TwoCall majFun s t = 1
theorem prove_claim_5 : claim_5 := by
  intro R hbox hperfect s t
  have hsupport := perfect_and_support R hbox.1 hperfect
  have hmass1 : pairMass R (xP s) (yQ t) = 1 := by rcases hbox.1 _ _ with ⟨_,h⟩; simpa [pairMass, Fintype.sum_prod_type] using h
  have hmass2 : pairMass R (xQ s) (yP t) = 1 := by rcases hbox.1 _ _ with ⟨_,h⟩; simpa [pairMass, Fintype.sum_prod_type] using h
  have hmass : (∑ p : Bool × Bool, ∑ q : Bool × Bool, R (xP s) (yQ t) p.1 p.2 * R (xQ s) (yP t) q.1 q.2) = 1 := by
    calc
      _ = pairMass R (xP s) (yQ t) * pairMass R (xQ s) (yP t) := by simp only [pairMass]; exact (Fintype.sum_mul_sum _ _).symm
      _ = 1 := by rw [hmass1, hmass2]; norm_num
  have hterm : ∀ p q : Bool × Bool,
      (if xor (majAlice s (eqAlice s p.1 q.1)) (majBob t (eqBob t p.2 q.2)) = majFun s t then R (xP s) (yQ t) p.1 p.2 * R (xQ s) (yP t) q.1 q.2 else 0) = R (xP s) (yQ t) p.1 p.2 * R (xQ s) (yP t) q.1 q.2 := by
    intro p q; by_cases hg : xor (majAlice s (eqAlice s p.1 q.1)) (majBob t (eqBob t p.2 q.2)) = majFun s t
    · simp [hg]
    · have hz : R (xP s) (yQ t) p.1 p.2 * R (xQ s) (yP t) q.1 q.2 = 0 := by
        by_contra hne
        have h1 : R (xP s) (yQ t) p.1 p.2 ≠ 0 := by intro hz; apply hne; simp [hz]
        have h2 : R (xQ s) (yP t) q.1 q.2 ≠ 0 := by intro hz; apply hne; simp [hz]
        apply hg
        exact twoCallLocalMajority s.1 s.2.1 s.2.2 t.1 t.2.1 t.2.2 p.1 p.2 q.1 q.2
          (hsupport (xP s) (yQ t) p.1 p.2 h1)
          (hsupport (xQ s) (yP t) q.1 q.2 h2)
      simp [hg, hz]
  calc
    twoCallSuccess R lemma5TwoCall majFun s t = ∑ p : Bool × Bool, ∑ q : Bool × Bool, R (xP s) (yQ t) p.1 p.2 * R (xQ s) (yP t) q.1 q.2 := by
      dsimp only [twoCallSuccess, lemma5TwoCall]; apply Fintype.sum_congr; intro p; apply Fintype.sum_congr; intro q; exact hterm p q
    _ = 1 := hmass

end Audit.A9536
