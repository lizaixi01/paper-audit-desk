import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7416

/-- 定理 4.1（Hasse 界）：设 F 为有限域，W 为 F 上的椭圆曲线，N 为 W 的 F-有理点个数，
则 |N - (#F + 1)| ≤ 2 * sqrt(#F)。 -/
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (W : WeierstrassCurve F) [WeierstrassCurve.IsElliptic W],
    |(Nat.card (WeierstrassCurve.Affine.Point W) : ℝ) - ((Fintype.card F : ℝ) + 1)| ≤
      2 * Real.sqrt (Fintype.card F)

/-- 定理 5.1（好约化判据）：设 R 为离散赋值环（代表素数 p 处的整数环），K 为其分式域，
W 为 K 上椭圆曲线的极小 Weierstrass 模型；则 W 在 R 处好约化当且仅当约化曲线的判别式非零。 -/
def claim_2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [WeierstrassCurve.IsMinimal R W],
    WeierstrassCurve.HasGoodReduction R W ↔ (W.reduction R).Δ ≠ 0

theorem prove_claim_2 : claim_2 := by
  intro R _ _ _ K _ _ _ W _
  rw [WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction, WeierstrassCurve.isElliptic_iff]
  exact isUnit_iff_ne_zero

end Audit.A7416
