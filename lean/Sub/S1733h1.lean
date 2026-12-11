import Mathlib
import Audit.A1733

set_option autoImplicit false

namespace Sub.S1733h1

theorem solution : ¬ Audit.A1733.claim_1 := by
  intro h
  have heq := h 1 1 (1 / 2 : ℂ) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Audit.A1733.printedQLeft, Audit.A1733.printedQRight,
    Audit.A1733.gaussian, Audit.A1733.qPochhammer,
    List.range_succ, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil] at heq

end Sub.S1733h1
