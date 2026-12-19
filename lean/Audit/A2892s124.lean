import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s124

-- Each entry: dimension, spinorial flag, multiplicities of rho2 and its conjugate.
set_option maxHeartbeats 100000 in
def restrictions45 : List (ℕ × Bool × ℕ × ℕ) :=
  [(1, false, 0, 0), (24, true, 0, 0), (276, false, 0, 0), (299, false, 0, 0), (1771, false, 0, 0), (2024, true, 0, 0), (2576, true, 0, 0), (4576, true, 0, 0), (8855, false, 0, 0), (17250, false, 0, 0), (27300, false, 0, 0), (37674, false, 0, 0), (40480, true, 0, 0), (44275, false, 0, 0), (80730, false, 0, 0), (94875, false, 0, 0), (95680, true, 0, 0), (170016, true, 0, 0), (299000, true, 0, 0), (313950, false, 1, 1), (315744, true, 0, 0), (345345, false, 0, 0), (351624, true, 0, 0), (376740, false, 0, 0), (388080, true, 0, 0), (483000, false, 0, 0), (644644, false, 0, 0), (673750, false, 0, 0), (673750, false, 0, 0), (789360, true, 1, 1), (822250, false, 0, 0), (871884, false, 0, 0)]

set_option maxHeartbeats 100000 in
def containing45 : List (ℕ × Bool) :=
  (restrictions45.filter (fun x => x.2.2.1 > 0 || x.2.2.2 > 0)).map
    (fun x => (x.1,x.2.1))

-- Absolute contributions to the total dimension of the displayed virtual lift of
-- rho2 + conjugate(rho2), using every coefficient and character degree.
set_option maxHeartbeats 100000 in
def virtualTerms : List (ℤ × ℕ) :=
  [(37, 483000), (39, 376740), (28, 351624), (1, 345345), (12, 313950), (23, 299000), (1, 94875), (25, 80730), (2, 17250), (194, 4576), (24, 2576), (18, 1771), (269, 24), (-28, 822250), (-11, 789360), (-42, 315744), (-44, 95680), (-9, 44275), (-100, 40480), (-18, 37674), (-78, 27300), (-144, 299), (-218, 276), (-155, 1)]

set_option maxHeartbeats 100000 in
def totalDim : ℕ := (virtualTerms.map (fun p => p.1.natAbs * p.2)).sum

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  containing45 = [(313950,false),(789360,true)] ∧ 100000000000 < totalDim

end Audit.A2892s124
