import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s47

inductive SimIP : Type where
  | p1000
  | p20000

inductive SimIMethod : Type where
  | ds
  | lasso
  | sis_scad
  | sis_ds
  | sis_ds_scad
  | sis_ds_adalasso

def simI_median_size : SimIP → SimIMethod → Option ℚ
  | SimIP.p1000, SimIMethod.ds => some (1000 : ℚ)
  | SimIP.p1000, SimIMethod.lasso => some ((125 : ℚ) / 2)
  | SimIP.p1000, SimIMethod.sis_scad => some (15 : ℚ)
  | SimIP.p1000, SimIMethod.sis_ds => some (37 : ℚ)
  | SimIP.p1000, SimIMethod.sis_ds_scad => some (27 : ℚ)
  | SimIP.p1000, SimIMethod.sis_ds_adalasso => some (34 : ℚ)
  | SimIP.p20000, SimIMethod.ds => none
  | SimIP.p20000, SimIMethod.lasso => none
  | SimIP.p20000, SimIMethod.sis_scad => some (37 : ℚ)
  | SimIP.p20000, SimIMethod.sis_ds => some (119 : ℚ)
  | SimIP.p20000, SimIMethod.sis_ds_scad => some ((121 : ℚ) / 2)
  | SimIP.p20000, SimIMethod.sis_ds_adalasso => some (99 : ℚ)

def simI_median_error : SimIP → SimIMethod → Option ℚ
  | SimIP.p1000, SimIMethod.ds => some ((1381 : ℚ) / 1000)
  | SimIP.p1000, SimIMethod.lasso => some ((895 : ℚ) / 1000)
  | SimIP.p1000, SimIMethod.sis_scad => some ((374 : ℚ) / 1000)
  | SimIP.p1000, SimIMethod.sis_ds => some ((795 : ℚ) / 1000)
  | SimIP.p1000, SimIMethod.sis_ds_scad => some ((614 : ℚ) / 1000)
  | SimIP.p1000, SimIMethod.sis_ds_adalasso => some ((1269 : ℚ) / 1000)
  | SimIP.p20000, SimIMethod.ds => none
  | SimIP.p20000, SimIMethod.lasso => none
  | SimIP.p20000, SimIMethod.sis_scad => some ((288 : ℚ) / 1000)
  | SimIP.p20000, SimIMethod.sis_ds => some ((732 : ℚ) / 1000)
  | SimIP.p20000, SimIMethod.sis_ds_scad => some ((372 : ℚ) / 1000)
  | SimIP.p20000, SimIMethod.sis_ds_adalasso => some ((1014 : ℚ) / 1000)

def allReportedLargerThan (q : SimIP) (m0 : SimIMethod) : Prop :=
  match simI_median_size q m0, simI_median_error q m0 with
  | some s0, some e0 =>
      ∀ m : SimIMethod,
        m ≠ m0 →
        match simI_median_size q m, simI_median_error q m with
        | some s, some e => s0 < s ∧ e0 < e
        | none, none => True
        | none, some _ => True
        | some _, none => True
  | some _, none => False
  | none, some _ => False
  | none, none => False

def reportedErrorLess (q : SimIP) (m1 m2 : SimIMethod) : Prop :=
  match simI_median_error q m1, simI_median_error q m2 with
  | some e1, some e2 => e1 < e2
  | none, some _ => True
  | some _, none => True
  | none, none => True

def claim_1 : Prop :=
  allReportedLargerThan SimIP.p1000 SimIMethod.sis_scad ∧
  allReportedLargerThan SimIP.p20000 SimIMethod.sis_scad ∧
  (∀ q : SimIP,
      reportedErrorLess q SimIMethod.sis_ds_scad SimIMethod.sis_ds_adalasso) ∧
  (∀ q : SimIP,
      reportedErrorLess q SimIMethod.sis_ds SimIMethod.ds)

end Audit.A10236s47
