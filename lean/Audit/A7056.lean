import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7056

open Filter Topology MeasureTheory
open scoped Interval

noncomputable def SSum : List (ℕ × ℝ) → ℕ → ℝ
  | [], _ => 1
  | (a, x) :: t, n =>
      (Finset.range n).sum (fun j =>
        x ^ (j + 1) / ((j + 1 : ℕ) : ℝ) ^ a * SSum t (j + 1))

noncomputable def absSSum : List (ℕ × ℝ) → ℕ → ℝ
  | [], _ => 1
  | (a, x) :: t, n =>
      (Finset.range n).sum (fun j =>
        |x| ^ (j + 1) / ((j + 1 : ℕ) : ℝ) ^ a * absSSum t (j + 1))

noncomputable def AbsConv : List (ℕ × ℝ) → Prop
  | [] => True
  | (a, x) :: t =>
      Summable (fun j : ℕ => |x| ^ (j + 1) / ((j + 1 : ℕ) : ℝ) ^ a * absSSum t (j + 1))

noncomputable def Conv (l : List (ℕ × ℝ)) : Prop :=
  ∃ L : ℝ, Tendsto (fun n => SSum l n) atTop (𝓝 L)

def weights (l : List (ℕ × ℝ)) : List ℝ := l.map Prod.snd

def cumProdsFrom (p : ℝ) : List ℝ → List ℝ
  | [] => []
  | x :: xs => (p * x) :: cumProdsFrom (p * x) xs

def cumProds (xs : List ℝ) : List ℝ := cumProdsFrom 1 xs

def cond1 : List (ℕ × ℝ) → Prop
  | [] => False
  | (_a1, x1) :: t => |x1| < 1 ∧ ∀ y ∈ cumProds (weights t), |x1 * y| ≤ 1

def cond2 : List (ℕ × ℝ) → Prop
  | [] => False
  | (a1, x1) :: t => 1 < a1 ∧ |x1| = 1 ∧ ∀ y ∈ cumProds (weights t), |y| ≤ 1

def cond3 : List (ℕ × ℝ) → Prop
  | [] => False
  | (a1, x1) :: t => a1 = 1 ∧ x1 = -1 ∧ ∀ y ∈ cumProds (weights t), |y| ≤ 1

def claim_1 : Prop :=
  ∀ l : List (ℕ × ℝ), 1 ≤ l.length →
    (∀ p ∈ l, 1 ≤ p.1) → (∀ p ∈ l, p.2 ≠ 0) →
    (AbsConv l ↔ cond1 l ∨ cond2 l) ∧
    (Conv l ∧ ¬ AbsConv l ↔ cond3 l)

noncomputable def signSum : List (ℕ × ℝ) → ℕ → ℝ
  | [], _ => 1
  | (a, b) :: t, n =>
      (Finset.range n).sum (fun j =>
        (b ^ (j + 1) + (-b) ^ (j + 1)) / ((j + 1 : ℕ) : ℝ) ^ a * signSum t (j + 1))

def sqWeights (l : List (ℕ × ℝ)) : List (ℕ × ℝ) :=
  l.map (fun p => (p.1, p.2 ^ 2))

def claim_2 : Prop :=
  ∀ (l : List (ℕ × ℝ)) (n : ℕ), 1 ≤ n →
    (∀ p ∈ l, 1 ≤ p.1) → (∀ p ∈ l, 0 < p.2) →
    signSum l (2 * n) = (2 : ℝ) ^ ((l.length : ℤ) - ((l.map Prod.fst).sum : ℤ)) * SSum (sqWeights l) n

noncomputable def Hf (a y : ℝ) : ℝ :=
  if a = 0 then 1 / y else if 0 < a then 1 / (a - y) else 1 / (-a + y)

noncomputable def H : List ℝ → ℝ → ℝ
  | [], _ => 1
  | a :: rest, x =>
      if (a :: rest).all (fun m => m == 0) then
        Real.log x ^ (rest.length + 1) / (Nat.factorial (rest.length + 1) : ℝ)
      else
        ∫ y in (0 : ℝ)..x, Hf a y * H rest y

noncomputable def q (m : List ℝ) : ENNReal :=
  m.foldr (fun (a : ℝ) (acc : ENNReal) => if 0 < a then min (ENNReal.ofReal a) acc else acc) ⊤

def HDefined (m : List ℝ) (x : ℝ) : Prop :=
  0 < x ∧ (ENNReal.ofReal x < q m ∨
    (ENNReal.ofReal x = q m ∧ (∀ a ms, m = a :: ms → ENNReal.ofReal a ≠ q m)) ∨
    (∃ p zs, m = p ++ 1 :: zs ∧ (∀ z ∈ zs, z = 0) ∧ ENNReal.ofReal x < q p))

noncomputable def SInf (l : List (ℕ × ℝ)) : ℝ := by
  classical
  exact if h : ∃ L : ℝ, Tendsto (fun n => SSum l n) atTop (𝓝 L) then h.choose else 0

def claim_3 : Prop :=
  ∀ (m : List ℝ) (x k : ℝ), m.getLast? ≠ some 0 → 0 < x → 0 < k → HDefined m (k * x) →
    H m (k * x) = H (m.map (fun a => a / k)) x

def claim_4 : Prop :=
  ∀ (m : List ℝ) (x : ℝ), m.getLast? ≠ some 0 → x < 0 → HDefined m (-x) →
    H m (-x) = (-1 : ℝ) ^ (m.length - (m.filter (fun a => a = 0)).length) * H (m.map (fun a => -a)) x

def claim_5 : Prop :=
  ∀ c : ℝ, 0 < c →
    (c < 1 → H [0] c = - SInf [(1, 1 - c)]) ∧
    (c = 1 → H [0] c = 0) ∧
    (1 < c → c ≤ 2 → H [0] c = - SInf [(1, 1 - c)]) ∧
    (2 < c → H [0] c = H [0] 2 - H [0] (c / 2))

def CType (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f {z : ℂ | 0 ≤ z.re} ∧
  (∃ c C : ℝ, 0 ≤ c ∧ 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ C * Real.exp (c * ‖z‖)) ∧
  (∃ c C : ℝ, 0 ≤ c ∧ c < Real.pi ∧ 0 ≤ C ∧ ∀ y : ℝ, ‖f (y * Complex.I)‖ ≤ C * Real.exp (c * |y|))

def claim_6 : Prop :=
  ∀ f : ℂ → ℂ, CType f → (∀ n : ℕ, 1 ≤ n → f (n : ℂ) = 0) →
    ∀ z : ℂ, 0 ≤ z.re → f z = 0

def claim_7 : Prop :=
  ∀ (f g : ℂ → ℂ) (a : ℝ), CType f → CType g → 0 < a →
    CType (fun z => f z + g z) ∧
    CType (fun z => Complex.exp (z * (Real.log a : ℂ))) ∧
    CType (fun z => Complex.exp (z * (Real.log a : ℂ)) * f z)
def is10s (l : List ℝ) : Prop := l = 1 :: List.replicate (l.length - 1) 0

def claim_8 : Prop :=
  ∀ (m : List ℝ) (x : ℝ), 1 ≤ m.length → (∀ a ∈ m, a ∉ Set.Ioo 0 1) → 0 < x → HDefined m (x + 1) →
    (¬ is10s m →
      H m (x + 1) = (Finset.range m.length).sum (fun j => H ((m.take j).map (fun a => a - 1)) x * H (m.drop j) 1)
        + H (m.map (fun a => a - 1)) x) ∧
    (is10s m →
      H m (x + 1) = H m 1 - H (0 :: List.replicate (m.length - 1) (-1)) x)

def claim_9 : Prop :=
  ∀ (m1 : ℝ) (ms : List ℝ) (b x : ℝ), 0 < b →
    m1 ∉ Set.Ioc 0 b → (∀ a ∈ ms, a ∉ Set.Ioo 0 b) →
    (∀ j : ℕ, ¬ is10s ((m1 :: ms).drop j)) →
    0 < x → HDefined (m1 :: ms) (x + b) →
    H (m1 :: ms) (x + b)
      = (Finset.range (m1 :: ms).length).sum (fun j => H (((m1 :: ms).take j).map (fun a => a - b)) x * H ((m1 :: ms).drop j) b)
        + H ((m1 :: ms).map (fun a => a - b)) x

def claim_10 : Prop :=
  ∀ (l : ℕ) (b x : ℝ), 1 ≤ l → 0 < x → HDefined (1 :: List.replicate (l - 1) 0) (x + b) →
    (0 < b → b < 1 → x < 1 - b →
      H (1 :: List.replicate (l - 1) 0) (x + b)
        = (Finset.range l).sum (fun j => H (((1 :: List.replicate (l - 1) 0).take j).map (fun a => a - b)) x * H ((1 :: List.replicate (l - 1) 0).drop j) b)
          + H ((1 :: List.replicate (l - 1) 0).map (fun a => a - b)) x) ∧
    (1 ≤ b →
      H (1 :: List.replicate (l - 1) 0) (x + b)
        = H (1 :: List.replicate (l - 1) 0) b
          - (Finset.Icc 1 (l - 1)).sum (fun j => H (((1 :: List.replicate (l - 1) 0).take j).map (fun a => a - b)) x * H ((1 :: List.replicate (l - 1) 0).drop j) b)
          - H ((1 :: List.replicate (l - 1) 0).map (fun a => a - b)) x)

def claim_11 : Prop :=
  ∀ (pre zs : List ℝ) (b x : ℝ), 1 ≤ pre.length → 0 < b →
    (∀ z ∈ zs, z = 0) →
    (∀ a ∈ pre, a ∉ Set.Ioo 0 b) → pre.head? ≠ some b →
    HDefined (pre ++ 1 :: zs) (x + b) →
    (0 < b → b < 1 → x < 1 - b →
      H (pre ++ 1 :: zs) (x + b)
        = (Finset.range (pre ++ 1 :: zs).length).sum (fun j => H (((pre ++ 1 :: zs).take j).map (fun a => a - b)) x * H ((pre ++ 1 :: zs).drop j) b)
          + H ((pre ++ 1 :: zs).map (fun a => a - b)) x) ∧
    (1 ≤ b →
      H (pre ++ 1 :: zs) (x + b)
        = H (pre ++ 1 :: zs) b
          + (Finset.Icc 1 pre.length).sum (fun j => H (((pre ++ 1 :: zs).take j).map (fun a => a - b)) x * H ((pre ++ 1 :: zs).drop j) b)
          - ((Finset.Icc (pre.length + 1) ((pre ++ 1 :: zs).length - 1)).sum (fun j => H (((pre ++ 1 :: zs).take j).map (fun a => a - b)) x * H ((pre ++ 1 :: zs).drop j) b)
            - H ((pre ++ 1 :: zs).map (fun a => a - b)) x))

def claim_12 : Prop :=
  ∀ (m : List ℝ) (c : ℝ), (∀ a ∈ m, a ∉ Set.Ioo 0 1) → 1 ≤ |c| →
    AnalyticOn ℝ (fun x => H m x) (Set.Ioc 0 1) ∧
    AnalyticOn ℝ (fun x => H m x / (c + x)) (Set.Ioc 0 1) ∧
    AnalyticOn ℝ (fun x => (H m x - H m 1) / (c - x)) (Set.Ioc 0 1)

def claim_13 : Prop :=
  ∀ (m : List ℝ) (c : ℝ), (∀ a ∈ m, a ∉ (Set.Ioo (-1) 0 ∪ Set.Ioo 0 1)) → m.getLast? ≠ some 0 → 1 ≤ |c| →
    AnalyticOn ℝ (fun x => H m (1 - x) / (c + x)) (Set.Ioc 0 1) ∧
    AnalyticOn ℝ (fun x => H m (1 - x) / (c - x)) (Set.Ioc 0 1)

end Audit.A7056
