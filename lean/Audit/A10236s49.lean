import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s49

def leukemia_gene_count : Nat := 7129

def leukemia_sample_count : Nat := 72

def leukemia_all_count : Nat := 47

def leukemia_aml_count : Nat := 25

def leukemia_training_count : Nat := 38

def leukemia_training_all_count : Nat := 27

def leukemia_training_aml_count : Nat := 11

def leukemia_test_count : Nat := 34

def leukemia_test_all_count : Nat := 20

def leukemia_test_aml_count : Nat := 14

def sis_scad_ld_gene_count : Nat := 16

def sis_scad_ld_training_error_count : Nat := 0

def sis_scad_ld_test_error_count : Nat := 1

def sis_scad_nb_gene_count : Nat := 16

def sis_scad_nb_training_error_count : Nat := 4

def sis_scad_nb_test_error_count : Nat := 1

def nearest_shrunken_centroids_gene_count : Nat := 21

def nearest_shrunken_centroids_training_error_count : Nat := 1

def nearest_shrunken_centroids_test_error_count : Nat := 2

def claim_1 : Prop :=
  leukemia_gene_count = 7129 ∧
  leukemia_sample_count = 72 ∧
  leukemia_all_count = 47 ∧
  leukemia_aml_count = 25 ∧
  leukemia_all_count + leukemia_aml_count = leukemia_sample_count ∧
  leukemia_training_count = 38 ∧
  leukemia_training_all_count = 27 ∧
  leukemia_training_aml_count = 11 ∧
  leukemia_training_all_count + leukemia_training_aml_count = leukemia_training_count ∧
  leukemia_test_count = 34 ∧
  leukemia_test_all_count = 20 ∧
  leukemia_test_aml_count = 14 ∧
  leukemia_test_all_count + leukemia_test_aml_count = leukemia_test_count ∧
  leukemia_training_count + leukemia_test_count = leukemia_sample_count ∧
  sis_scad_ld_gene_count = 16 ∧
  sis_scad_ld_training_error_count = 0 ∧
  sis_scad_ld_test_error_count = 1 ∧
  sis_scad_nb_gene_count = 16 ∧
  sis_scad_nb_training_error_count = 4 ∧
  sis_scad_nb_test_error_count = 1 ∧
  nearest_shrunken_centroids_gene_count = 21 ∧
  nearest_shrunken_centroids_training_error_count = 1 ∧
  nearest_shrunken_centroids_test_error_count = 2

end Audit.A10236s49
