import Mathlib

set_option autoImplicit false

namespace Audit.A2535s12

def claim_1 : Prop :=
  (∃ cubeNo : ℕ,
    cubeNo = 104302 ∧
    (∃ ptnCubeTime : ℚ, ∃ ptnConquerTime : ℚ, ∃ ptnSumTime : ℚ,
      ptnCubeTime = 15298 / 100 ∧ ptnConquerTime = 7550 / 100 ∧ ptnSumTime = 22848 / 100 ∧ ptnCubeTime + ptnConquerTime = ptnSumTime) ∧
    (∃ rndCubeTime : ℚ, ∃ rndConquerTime : ℚ, ∃ rndSumTime : ℚ,
      rndCubeTime = 60846 / 100 ∧ rndConquerTime = 17494 / 100 ∧ rndSumTime = 78340 / 100 ∧ rndCubeTime + rndConquerTime = rndSumTime) ∧
    (∃ binCubeTime : ℚ, ∃ binConquerTime : ℚ, ∃ binSumTime : ℚ,
      binCubeTime = 26323 / 100 ∧ binConquerTime = 15071 / 100 ∧ binSumTime = 41394 / 100 ∧ binCubeTime + binConquerTime = binSumTime) ∧
    (∃ varCubeTime : ℚ, ∃ varConquerTime : ℚ, ∃ varSumTime : ℚ,
      varCubeTime = 78943 / 100 ∧ varConquerTime = 26379 / 100 ∧ varSumTime = 105322 / 100 ∧ varCubeTime + varConquerTime = varSumTime) ∧
    (∃ pureCDCLTime : ℚ, pureCDCLTime = 137287 / 100)) ∧
  (∃ cubeNo : ℕ,
    cubeNo = 268551 ∧
    (∃ ptnCubeTime : ℚ, ∃ ptnConquerTime : ℚ, ∃ ptnSumTime : ℚ,
      ptnCubeTime = 7403 / 100 ∧ ptnConquerTime = 3383 / 100 ∧ ptnSumTime = 10786 / 100 ∧ ptnCubeTime + ptnConquerTime = ptnSumTime) ∧
    (∃ rndCubeTime : ℚ, ∃ rndConquerTime : ℚ, ∃ rndSumTime : ℚ,
      rndCubeTime = 9209 / 100 ∧ rndConquerTime = 4882 / 100 ∧ rndSumTime = 14091 / 100 ∧ rndCubeTime + rndConquerTime = rndSumTime) ∧
    (∃ binCubeTime : ℚ, ∃ binConquerTime : ℚ, ∃ binSumTime : ℚ,
      binCubeTime = 9893 / 100 ∧ binConquerTime = 5583 / 100 ∧ binSumTime = 15476 / 100 ∧ binCubeTime + binConquerTime = binSumTime) ∧
    (∃ varCubeTime : ℚ, ∃ varConquerTime : ℚ, ∃ varSumTime : ℚ,
      varCubeTime = 48745 / 100 ∧ varConquerTime = 22027 / 100 ∧ varSumTime = 70772 / 100 ∧ varCubeTime + varConquerTime = varSumTime) ∧
    (∃ pureCDCLTime : ℚ, pureCDCLTime = 15006 / 100)) ∧
  (∃ cubeNo : ℕ,
    cubeNo = 934589 ∧
    (∃ ptnCubeTime : ℚ, ∃ ptnConquerTime : ℚ, ∃ ptnSumTime : ℚ,
      ptnCubeTime = 13694 / 100 ∧ ptnConquerTime = 7444 / 100 ∧ ptnSumTime = 21138 / 100 ∧ ptnCubeTime + ptnConquerTime = ptnSumTime) ∧
    (∃ rndCubeTime : ℚ, ∃ rndConquerTime : ℚ, ∃ rndSumTime : ℚ,
      rndCubeTime = 20628 / 100 ∧ rndConquerTime = 12199 / 100 ∧ rndSumTime = 32827 / 100 ∧ rndCubeTime + rndConquerTime = rndSumTime) ∧
    (∃ binCubeTime : ℚ, ∃ binConquerTime : ℚ, ∃ binSumTime : ℚ,
      binCubeTime = 15678 / 100 ∧ binConquerTime = 10716 / 100 ∧ binSumTime = 26394 / 100 ∧ binCubeTime + binConquerTime = binSumTime) ∧
    (∃ varCubeTime : ℚ, ∃ varConquerTime : ℚ, ∃ varSumTime : ℚ,
      varCubeTime = 52921 / 100 ∧ varConquerTime = 23570 / 100 ∧ varSumTime = 76491 / 100 ∧ varCubeTime + varConquerTime = varSumTime) ∧
    (∃ pureCDCLTime : ℚ, pureCDCLTime = 63191 / 100)) ∧
  (∃ cubeNo : ℕ,
    cubeNo = 950025 ∧
    (∃ ptnCubeTime : ℚ, ∃ ptnConquerTime : ℚ, ∃ ptnSumTime : ℚ,
      ptnCubeTime = 14369 / 100 ∧ ptnConquerTime = 7409 / 100 ∧ ptnSumTime = 21778 / 100 ∧ ptnCubeTime + ptnConquerTime = ptnSumTime) ∧
    (∃ rndCubeTime : ℚ, ∃ rndConquerTime : ℚ, ∃ rndSumTime : ℚ,
      rndCubeTime = 15249 / 100 ∧ rndConquerTime = 9967 / 100 ∧ rndSumTime = 25216 / 100 ∧ rndCubeTime + rndConquerTime = rndSumTime) ∧
    (∃ binCubeTime : ℚ, ∃ binConquerTime : ℚ, ∃ binSumTime : ℚ,
      binCubeTime = 20318 / 100 ∧ binConquerTime = 13809 / 100 ∧ binSumTime = 34127 / 100 ∧ binCubeTime + binConquerTime = binSumTime) ∧
    (∃ varCubeTime : ℚ, ∃ varConquerTime : ℚ, ∃ varSumTime : ℚ,
      varCubeTime = 55047 / 100 ∧ varConquerTime = 22699 / 100 ∧ varSumTime = 77746 / 100 ∧ varCubeTime + varConquerTime = varSumTime) ∧
    (∃ pureCDCLTime : ℚ, pureCDCLTime = 33061 / 100)) ∧
  (∃ cubeNo : ℕ,
    cubeNo = 980757 ∧
    (∃ ptnCubeTime : ℚ, ∃ ptnConquerTime : ℚ, ∃ ptnSumTime : ℚ,
      ptnCubeTime = 11222 / 100 ∧ ptnConquerTime = 3041 / 100 ∧ ptnSumTime = 14263 / 100 ∧ ptnCubeTime + ptnConquerTime = ptnSumTime) ∧
    (∃ rndCubeTime : ℚ, ∃ rndConquerTime : ℚ, ∃ rndSumTime : ℚ,
      rndCubeTime = 17034 / 100 ∧ rndConquerTime = 5390 / 100 ∧ rndSumTime = 22424 / 100 ∧ rndCubeTime + rndConquerTime = rndSumTime) ∧
    (∃ binCubeTime : ℚ, ∃ binConquerTime : ℚ, ∃ binSumTime : ℚ,
      binCubeTime = 18114 / 100 ∧ binConquerTime = 6053 / 100 ∧ binSumTime = 24167 / 100 ∧ binCubeTime + binConquerTime = binSumTime) ∧
    (∃ varCubeTime : ℚ, ∃ varConquerTime : ℚ, ∃ varSumTime : ℚ,
      varCubeTime = 68504 / 100 ∧ varConquerTime = 16093 / 100 ∧ varSumTime = 84597 / 100 ∧ varCubeTime + varConquerTime = varSumTime) ∧
    (∃ pureCDCLTime : ℚ, pureCDCLTime = 15557 / 100))

end Audit.A2535s12
