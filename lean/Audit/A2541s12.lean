import Mathlib

set_option autoImplicit false

namespace Audit.A2541s12

structure HeuristicRow where
  cubeNo : Nat
  ptnCube : ℚ
  ptnConquer : ℚ
  ptnSum : ℚ
  rndCube : ℚ
  rndConquer : ℚ
  rndSum : ℚ
  binCube : ℚ
  binConquer : ℚ
  binSum : ℚ
  varCube : ℚ
  varConquer : ℚ
  varSum : ℚ
  pureCdcl : ℚ
def claim_1 : Prop :=
  ∃ r1 r2 r3 r4 r5 : HeuristicRow,
    (r1.cubeNo = 104302 ∧
      r1.ptnCube = 152.98 ∧ r1.ptnConquer = 75.50 ∧ r1.ptnSum = 228.48 ∧
      r1.rndCube = 608.46 ∧ r1.rndConquer = 174.94 ∧ r1.rndSum = 783.40 ∧
      r1.binCube = 263.23 ∧ r1.binConquer = 150.71 ∧ r1.binSum = 413.94 ∧
      r1.varCube = 789.43 ∧ r1.varConquer = 263.79 ∧ r1.varSum = 1053.22 ∧
      r1.pureCdcl = 1372.87 ∧
      r1.ptnCube + r1.ptnConquer = r1.ptnSum ∧
      r1.rndCube + r1.rndConquer = r1.rndSum ∧
      r1.binCube + r1.binConquer = r1.binSum ∧
      r1.varCube + r1.varConquer = r1.varSum) ∧
    (r2.cubeNo = 268551 ∧
      r2.ptnCube = 74.03 ∧ r2.ptnConquer = 33.83 ∧ r2.ptnSum = 107.86 ∧
      r2.rndCube = 92.09 ∧ r2.rndConquer = 48.82 ∧ r2.rndSum = 140.91 ∧
      r2.binCube = 98.93 ∧ r2.binConquer = 55.83 ∧ r2.binSum = 154.76 ∧
      r2.varCube = 487.45 ∧ r2.varConquer = 220.27 ∧ r2.varSum = 707.72 ∧
      r2.pureCdcl = 150.06 ∧
      r2.ptnCube + r2.ptnConquer = r2.ptnSum ∧
      r2.rndCube + r2.rndConquer = r2.rndSum ∧
      r2.binCube + r2.binConquer = r2.binSum ∧
      r2.varCube + r2.varConquer = r2.varSum) ∧
    (r3.cubeNo = 934589 ∧
      r3.ptnCube = 136.94 ∧ r3.ptnConquer = 74.44 ∧ r3.ptnSum = 211.38 ∧
      r3.rndCube = 206.28 ∧ r3.rndConquer = 121.99 ∧ r3.rndSum = 328.27 ∧
      r3.binCube = 156.78 ∧ r3.binConquer = 107.16 ∧ r3.binSum = 263.94 ∧
      r3.varCube = 529.21 ∧ r3.varConquer = 235.70 ∧ r3.varSum = 764.91 ∧
      r3.pureCdcl = 631.91 ∧
      r3.ptnCube + r3.ptnConquer = r3.ptnSum ∧
      r3.rndCube + r3.rndConquer = r3.rndSum ∧
      r3.binCube + r3.binConquer = r3.binSum ∧
      r3.varCube + r3.varConquer = r3.varSum) ∧
    (r4.cubeNo = 950025 ∧
      r4.ptnCube = 143.69 ∧ r4.ptnConquer = 74.09 ∧ r4.ptnSum = 217.78 ∧
      r4.rndCube = 152.49 ∧ r4.rndConquer = 99.67 ∧ r4.rndSum = 252.16 ∧
      r4.binCube = 203.18 ∧ r4.binConquer = 138.09 ∧ r4.binSum = 341.27 ∧
      r4.varCube = 550.47 ∧ r4.varConquer = 226.99 ∧ r4.varSum = 777.46 ∧
      r4.pureCdcl = 330.61 ∧
      r4.ptnCube + r4.ptnConquer = r4.ptnSum ∧
      r4.rndCube + r4.rndConquer = r4.rndSum ∧
      r4.binCube + r4.binConquer = r4.binSum ∧
      r4.varCube + r4.varConquer = r4.varSum) ∧
    (r5.cubeNo = 980757 ∧
      r5.ptnCube = 112.22 ∧ r5.ptnConquer = 30.41 ∧ r5.ptnSum = 142.63 ∧
      r5.rndCube = 170.34 ∧ r5.rndConquer = 53.90 ∧ r5.rndSum = 224.24 ∧
      r5.binCube = 181.14 ∧ r5.binConquer = 60.53 ∧ r5.binSum = 241.67 ∧
      r5.varCube = 685.04 ∧ r5.varConquer = 160.93 ∧ r5.varSum = 845.97 ∧
      r5.pureCdcl = 155.57 ∧
      r5.ptnCube + r5.ptnConquer = r5.ptnSum ∧
      r5.rndCube + r5.rndConquer = r5.rndSum ∧
      r5.binCube + r5.binConquer = r5.binSum ∧
      r5.varCube + r5.varConquer = r5.varSum)

end Audit.A2541s12
