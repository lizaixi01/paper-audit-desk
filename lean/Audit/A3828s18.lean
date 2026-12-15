import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s18

structure DensityMatrix (H : Type) where
  trace_one : Prop
  positive : Prop
  entropy : ℝ

structure QuantumChannel (H K : Type) where
  apply : DensityMatrix H → DensityMatrix K
  tensor_power : ℕ → DensityMatrix H → DensityMatrix K
  trace_preserving : Prop
  completely_positive : Prop

structure TypicalData (H : Type) where
  projection : H → H
  normalized_projection : DensityMatrix H
  dimension : ℕ
  frequency_typical : Prop
  normalized_to_unit_trace : Prop

structure CompressionSetting (H K : Type) where
  rho : DensityMatrix H
  channel : QuantumChannel H K
  n : ℕ
  delta1 : ℝ
  epsilon : ℝ
  typical : TypicalData H
  pi : DensityMatrix H
  source_density : DensityMatrix K
  output_typical_dimension : ℕ → ℝ → ℕ
  delta2 : ℝ
  delta3 : ℝ
  rho_has_unit_trace : Prop
  rho_is_positive : Prop
  channel_is_trace_preserving : Prop
  channel_is_completely_positive : Prop
  delta1_positive : Prop
  epsilon_positive : Prop
  pi_is_normalized_projection : Prop
  source_density_eq : source_density = channel.tensor_power n pi
  average_projection_fidelity : Prop
  average_fidelity_at_least_one_minus_epsilon : Prop
  delta2_positive : Prop
  delta3_nonnegative : Prop

def claim_1 : Prop :=
  ∀ (H K : Type) (setting : CompressionSetting H K),
    ∃ L : ℝ,
      Filter.Tendsto
        (fun m =>
          ((setting.output_typical_dimension m setting.delta2 : ℕ) : ℝ) / m)
        Filter.atTop
        (nhds L) ∧
      setting.source_density.entropy ≤ L ∧
      L ≤ (setting.n : ℝ) *
        ((setting.channel.apply setting.rho).entropy + setting.delta3)

end Audit.A3828s18
