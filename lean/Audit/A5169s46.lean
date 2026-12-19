import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5169s46

-- Fig. 2, p. 21. A label is a real index. Read dotted segments as
-- intervals between the displayed extreme labels, preserving each fork.
open scoped Classical
def seg (a b x : ℝ) := a ≤ x ∧ x ≤ b
def routesLo (x : ℝ) : Fin 5 → Prop :=
  let trunk := seg 0 2 x ∨ x=5
  let stem := trunk ∨ x=3 ∨ x=4
  ![stem ∨ seg 2.1 2.2 x, stem ∨ seg 2.3 2.49 x, stem ∨ seg 2.5 2.79 x,
    trunk ∨ seg 2.3 2.4 x ∨ seg 2.91 2.99 x,
    trunk ∨ seg 2.5 2.71 x ∨ seg 2.8 2.9 x]
def routesHi (x : ℝ) : Fin 4 → Prop :=
  let stem := x=5 ∨ seg 6 10 x
  ![stem ∨ seg 5.1 5.49 x ∨ x=5.79, stem ∨ seg 5.61 5.79 x,
    x=5 ∨ seg 5.61 5.7 x ∨ seg 5.8 5.9 x ∨ seg 9 10 x,
    x=5 ∨ seg 5.51 5.6 x ∨ seg 9.9 10 x]
def point (x : ℝ) := (∃ r, routesLo x r) ∨ (∃ s, routesHi x s)
def leD (x y : ℝ) :=
  x ≤ y ∧ ((x ≤ 5 ∧ 5 ≤ y) ∨ (∃ r, routesLo x r ∧ routesLo y r)
    ∨ (∃ r, routesHi x r ∧ routesHi y r))
def inc (x y : ℝ) := ¬leD x y ∧ ¬leD y x
def spanD (a b i : ℝ) := leD a i ∧ leD i b

noncomputable def written (x y : ℝ) :=
  let lo := fun i => leD i 4 ∨ inc i 4
  let pair := fun (p : ℝ → Prop) => p x ∧ p y
  let mixed := fun (p q : ℝ → Prop) => (p x ∧ q y) ∨ (p y ∧ q x)
  if pair lo then max (x+y-4) 0
  else if pair (spanD 4 7) then min (x+y-4) 7
  else if pair (spanD 7 9) ∨ mixed (fun i => leD i 4 ∧ i ≠ 4) (leD 4) then min x y
  else if pair (leD 9) ∨ mixed (fun i => leD 9 i ∧ i ≠ 9)
    (fun i => spanD 7 9 i ∧ i ≠ 7) then max x y
  else 7

def claim_1 : Prop :=
  (∀ x y, point x → point y → point (written x y) ∧ written x y=written y x) ∧
  (∀ x y z, point x → point y → point z →
    written (written x y) z=written x (written y z)) ∧
  (∀ x y z, point x → point y → point z → leD x y →
    leD (written x z) (written y z) ∧ leD (written z x) (written z y)) ∧
  ∀ x, point x → (leD x 7 → written 4 x=x) ∧ (leD 7 x → written 9 x=x)

end Audit.A5169s46
