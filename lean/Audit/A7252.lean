import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7252

noncomputable def mxEta (z : ℂ) : ℂ :=
  Complex.exp (2*Real.pi*Complex.I*z/24) *
    ∏' n : ℕ, (1-Complex.exp (2*Real.pi*Complex.I*z*(n+1)))

structure MxM where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def mxId : MxM := ⟨1,0,0,1⟩
def mxOpp (A : MxM) : MxM := ⟨-A.a,-A.b,-A.c,-A.d⟩
def mxInv (A : MxM) : MxM := ⟨A.d,-A.b,-A.c,A.a⟩
def mxComp (A B : MxM) : MxM :=
  ⟨A.a*B.a+A.b*B.c, A.a*B.b+A.b*B.d, A.c*B.a+A.d*B.c, A.c*B.b+A.d*B.d⟩
def mxPow (A : MxM) : ℕ → MxM
  | 0 => mxId
  | n+1 => mxComp (mxPow A n) A
def mxSL (A : MxM) : Prop := A.a*A.d-A.b*A.c = 1
def mxGamma (n : ℤ) (A : MxM) : Prop := mxSL A ∧ n ∣ A.c

abbrev mRow := List ℤ
def mam1 : mRow := [46, 0, 14, 0, -2, 0, 10, 0, -2, 0, -2, 0, 6, 0, -2, 0, 6, 0, 2, 0, -2, 0, 4, 0, 4, 0, 2, 0, -2, 0, 2, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, 0, 0, 0, 0]

def maOrders : List ℕ := [1, 2, 2, 3, 3, 4, 4, 4, 5, 6, 6, 7, 7, 8, 10, 11, 12, 12, 14, 14, 15, 15, 21, 21, 23, 23]
def maH : List ℕ := [1, 1, 2, 1, 3, 2, 1, 4, 1, 1, 6, 1, 1, 1, 2, 1, 2, 12, 1, 1, 1, 1, 3, 3, 1, 1]
def maG {α : Type} [Inhabited α] (l : List α) (i : ℕ) := l[i]?.getD default

/- All q-series below use exact integers after a common scaling of 4324320.
For an eta product, remove the q-power first. A positive entry m contributes
the factors (1-q^(jm)); a negative entry -m contributes their inverses.
No factor of degree greater than the requested coefficient is needed. -/
def maScale : ℤ := 4324320
def maShift (k : ℕ) (v : List ℤ) : List ℤ := (List.replicate k 0 ++ v).take v.length
def maPlus (v w : List ℤ) := List.zipWith (· + ·) v w
def maMulFactor (k : ℕ) (inv : Bool) (v : List ℤ) : List ℤ :=
  if inv then (List.range (v.length / k)).foldl (fun w _ => maPlus v (maShift k w)) v
  else List.zipWith (· - ·) v (maShift k v)
def maEuler (xs : List ℤ) (v : List ℤ) : List ℤ :=
  xs.foldl (fun w x => (List.range ((v.length - 1) / x.natAbs)).foldl
      (fun z i => maMulFactor (x.natAbs*(i+1)) (decide (x<0)) z) w) v
def maEta (s : ℕ) (xs : List ℤ) (n : ℕ) : ℤ :=
  if n < s then 0 else (maEuler xs (1 :: List.replicate (n-s) 0)).getLast?.getD 0
def maSig (n : ℕ) : ℤ :=
  ((List.range n).map fun j => if n % (j+1) = 0 then (j:ℤ)+1 else 0).sum
def maE2 (n : ℕ) : ℤ := if n = 0 then 1 else -24 * maSig n
def maDil (d n : ℕ) : ℤ := if n % d = 0 then maE2 (n/d) else 0
/- Numerator before division by d-1; 0 = left of (2.12),
1 = usual normalized series from the references, 2 = right of (2.12). -/
def maEnum (mode d n : ℕ) : ℤ :=
  if mode = 0 then maDil d n - maE2 n
  else if mode = 1 then (d:ℤ) * maDil d n - maE2 n
  else if n = 0 then (d:ℤ)-1 else maDil d n - maE2 n
def maEs (mode d : ℕ) (z : ℤ) (n : ℕ) := z * maEnum mode d n
def maLiteral (mode g n : ℕ) : ℤ :=
  match g with
  | 0 => 0
  | 1 => maEs mode 2 (5765760) n
  | 2 => (8648640) * maEta 0 [1, 1, 1, 1, 1, 1, 1, 1, -2, -2, -2, -2] n
  | 3 => maEs mode 3 (3243240) n
  | 4 => (8648640) * maEta 0 [1, 1, 1, 1, 1, 1, -3, -3] n
  | 5 => (8648640) * maEta 0 [2, 2, 2, 2, 2, 2, 2, 2, -4, -4, -4, -4] n
  | 6 => maEs mode 4 (2882880) n + maEs mode 2 (-1441440) n
  | 7 => (8648640) * maEta 0 [1, 1, 1, 1, 2, 2, -4, -4] n
  | 8 => maEs mode 5 (1801800) n
  | 9 => maEs mode 6 (2162160) n + maEs mode 3 (-1081080) n + maEs mode 2 (-720720) n
  | 10 => (8648640) * maEta 0 [1, 1, 2, 2, 3, 3, -6, -6] n
  | 11 => maEs mode 7 (1261260) n
  | 12 => maEs mode 8 (1441440) n + maEs mode 4 (-720720) n
  | 13 => (8648640) * maEta 0 [1, 1, 1, 2, 5, -10] n
  | 14 => maEs mode 11 (792792) n + (-19027008) * maEta 1 [1, 1, 11, 11] n
  | 15 => (8648640) * maEta 0 [1, 1, 1, 4, 4, 6, 6, 6, -2, -3, -12, -12] n
  | 16 => (8648640) * maEta 0 [1, 1, 1, 1, 4, 6, -2, -12] n
  | 17 => maEs mode 14 (840840) n + maEs mode 7 (-420420) n + maEs mode 2 (-120120) n + (-20180160) * maEta 1 [1, 2, 7, 14] n
  | 18 => maEs mode 15 (675675) n + maEs mode 5 (-225225) n + maEs mode 3 (-135135) n + (-16216200) * maEta 1 [1, 3, 5, 15] n
  | 19 => (10090080) * maEta 0 [1, 1, 1, 7, 7, 7, -3, -21] n + (-1441440) * maEta 0 [1, 1, 1, 1, 1, 1, -3, -3] n
  | 20 => maEs mode 23 (376740) n + (-298378080) * maEta 2 [1, 1, 23, 23] n + (397837440) * maEta 4 [2, 2, 46, 46] n + (397837440) * maEta 3 [1, 2, 23, 46] n + (99459360) * maEta 1 [1, 1, 1, 23, 23, 23, -2, -46] n
  | _ => 0
/- 第 10 页 23AB 行：印出的 η 商常数与同一行印出的 q 展开不一致（审计台第 2892 号已照印记录并证伪）。
   下面把两者分开：maF23ABPrintedEta 是照印的 η 商，maF23ABQuotedSeries 是同行印出的
   23/12 + 23q^3 + 23q^4 + 23q^6 + 46q^8 + 23q^9 + ... 所对应的权 2 形式。 -/
def maF23ABPrintedEta (n : ℕ) : ℤ :=
  maEs 1 23 (376740) n + (-298378080) * maEta 2 [1, 1, 23, 23] n + (397837440) * maEta 4 [2, 2, 46, 46] n + (397837440) * maEta 3 [1, 2, 23, 46] n + (99459360) * maEta 1 [1, 1, 1, 23, 23, 23, -2, -46] n
def maF23ABQuotedSeries (n : ℕ) : ℤ :=
  maEs 1 23 (376740) n + (-54250560) * maEta 2 [1, 1, 23, 23] n + (-36167040) * maEta 4 [2, 2, 46, 46] n + (-36167040) * maEta 3 [1, 2, 23, 46] n + (-9041760) * maEta 1 [1, 1, 1, 23, 23, 23, -2, -46] n
def maF (g n : ℕ) : ℤ := if g = 20 then maF23ABQuotedSeries n else maLiteral 1 g n

def maGid : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,11,12,13,14,15,16,17,17,18,18,19,19,20,20]
def maW (j : ℕ) := 1 + maG mam1 (2*j) / 2

noncomputable def maDenom (A : MxM) (w : ℂ) : ℂ := A.c*w+A.d
noncomputable def maFr (A : MxM) (w : ℂ) : ℂ := (A.a*w+A.b)/maDenom A w
noncomputable def maQe (w : ℂ) := Complex.exp (2*Real.pi*Complex.I*w)
noncomputable def maSum (v : ℕ → ℂ) (N : ℕ) (w : ℂ) :=
  ∑' i : ℕ, v i * maQe (w*(i:ℂ)/N)
def maSub (G : MxM → Prop) : Prop :=
  G mxId ∧ (∀ A, G A → mxSL A) ∧ (∀ A B, G A → G B → G (mxComp A (mxInv B)))
def maMod (G : MxM → Prop) (k : ℚ) (mu : MxM → ℂ) (N : ℕ) (v : ℕ → ℂ) : Prop :=
  (∀ w : ℂ, 0 < w.im → Summable (fun i : ℕ => v i * maQe (w*(i:ℂ)/N))) ∧
  DifferentiableOn ℂ (maSum v N) {w | 0 < w.im} ∧
  (∀ A, G A → ∀ w : ℂ, 0 < w.im →
    maSum v N (maFr A w) = (maDenom A w)^(k:ℂ) * mu A * maSum v N w) ∧
  ∀ A, mxSL A → ∃ B Y : ℝ, 0 < Y ∧ ∀ w : ℂ, Y < w.im →
    ‖maSum v N (maFr A w) / (maDenom A w)^(k:ℂ)‖ ≤ B

noncomputable def maMu (j : ℕ) (A : MxM) := maQe ((A.c:ℂ)*A.d /
    ((maG maOrders j:ℕ)*(maG maH j:ℕ)))

noncomputable def maFQ (j n : ℕ) : ℂ := (maF (maG maGid j) n:ℂ) / maScale
noncomputable def maTheta (i : ℕ) (w z : ℂ) : ℂ :=
  ∑' r : ℤ, let u := (r:ℂ) + (if i = 1 ∨ i = 2 then 1/2 else 0)
            (if i = 1 then -Complex.I * (-1:ℂ)^r else if i = 4 then (-1:ℂ)^r else 1) *
              maQe (w*u^2/2+u*z)
noncomputable def maJac (j : ℕ) (w z : ℂ) : ℂ :=
  (maW j:ℂ)/12 * (4 * (∑ i ∈ Finset.Icc 2 4, (maTheta i w z / maTheta i w 0)^2)) +
  maSum (maFQ j) 1 w * (-(maTheta 1 w z)^2/(mxEta w)^6)
def maJacobi (j : ℕ) (tr : ℂ) : Prop :=
  DifferentiableOn ℂ (fun x : ℂ × ℂ => maJac j x.1 x.2) {x | 0 < x.1.im} ∧
  (∀ w z : ℂ, 0 < w.im → ∀ A, mxGamma (maG maOrders j:ℕ) A →
    maJac j (maFr A w) (z / maDenom A w) = maMu j A *
      maQe (A.c*z^2/maDenom A w) * maJac j w z) ∧
  (∀ w z : ℂ, 0 < w.im → ∀ l r : ℤ, maJac j w (z + l*w + r) =
      maQe (tr*((l:ℂ)^2*w+2*l*z)) * maJac j w z) ∧
  ∃ a : ℕ → ℤ → ℂ, ∀ w z : ℂ, 0 < w.im → HasSum (fun p : ℕ × ℤ =>
    a p.1 p.2 * maQe (p.1*w+p.2*z)) (maJac j w z)
def claim_1 : Prop := ∀ j : Fin 26, maJacobi j.val (-Complex.I) ∧
  maMod (mxGamma (maG maOrders j.val:ℕ)) 2 (maMu j.val) 1 (maFQ j.val)

end Audit.A7252
