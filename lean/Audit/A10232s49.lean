import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s49

def samples_per_radial_line : Nat := 256
def number_of_radial_lines : Nat := 22
def number_of_observations : Nat := 5632
def number_of_coefficients : Nat := 65536
def missing_coefficients : Nat := number_of_coefficients - number_of_observations
def missing_percentage : Rat := (100 : Rat) * (missing_coefficients : Rat) / (number_of_coefficients : Rat)

def claim_1 : Prop :=
  (number_of_radial_lines = 22) ∧
  (samples_per_radial_line = 256) ∧
  (number_of_observations = number_of_radial_lines * samples_per_radial_line) ∧
  (number_of_coefficients = samples_per_radial_line * samples_per_radial_line) ∧
  (number_of_observations = 5632) ∧
  (number_of_coefficients = 65536) ∧
  |missing_percentage - (915 : Rat) / (10 : Rat)| < (1 : Rat) / (10 : Rat)

end Audit.A10232s49
