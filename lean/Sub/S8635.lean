import Mathlib
import Audit.A5510
import Audit.A5510s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8635

-- 原版用 Res 结构与字段名 mul/imp/comm/assoc/unit/adj；
-- 第二版用 Resid 结构与字段名 mul/imp/comm/assoc/one/adjoint；
-- 两版底层取值格同为 unitInterval，其余谓词逐字相同，故只需在两结构间做字段转换。

def resToResid (r : Audit.A5510.Res Audit.A5510.U52) : Audit.A5510s9.Resid Audit.A5510s9.Val where
  mul := r.mul
  imp := r.imp
  comm := r.comm
  assoc := r.assoc
  one := r.unit
  adjoint := r.adj

def residToRes (r : Audit.A5510s9.Resid Audit.A5510s9.Val) : Audit.A5510.Res Audit.A5510.U52 where
  mul := r.mul
  imp := r.imp
  comm := r.comm
  assoc := r.assoc
  unit := r.one
  adj := r.adjoint

theorem solution : Audit.A5510.claim_9 ↔ Audit.A5510s9.claim_1 := by
  constructor
  · intro H A r h henr hsmy
    have henr' : Audit.A5510.Enr52 (residToRes r) h := by
      exact henr
    have hsmy' : Audit.A5510.Smyth52 h := by
      exact hsmy
    exact H A (residToRes r) h henr' hsmy'
  · intro H A r h henr hsmy
    have henr' : Audit.A5510s9.IsEnriched (resToResid r) h := by
      exact henr
    have hsmy' : Audit.A5510s9.IsSmythComplete h := by
      exact hsmy
    exact H A (resToResid r) h henr' hsmy'

end Sub.S8635
