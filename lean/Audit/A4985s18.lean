import Mathlib.Data.Fintype.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4985s18

-- Example 3.1. Constructor order follows the printed column labels.
inductive LB11 where
  | zero | q | e | k | c | rho | m | t | s | d | one
  deriving DecidableEq

def row11 (x0 xq xe xk xc xr xm xt xs xd x1 : LB11) : LB11 → LB11
  | .zero => x0
  | .q    => xq
  | .e    => xe
  | .k    => xk
  | .c    => xc
  | .rho  => xr
  | .m    => xm
  | .t    => xt
  | .s    => xs
  | .d    => xd
  | .one  => x1

-- Reflexive transitive closure of the upward edges of Fig. 1.1:
-- 0-q-e-c-rho-d-1, q-t-1, q-k-m-1, k-c, e-s-d.
def le11 : LB11 → LB11 → Bool
  | .zero => fun _ => true
  | .q    => fun y => y != .zero
  | .e    => fun y => y == .e || y == .c || y == .rho || y == .s || y == .d || y == .one
  | .k    => fun y => y == .k || y == .c || y == .rho || y == .m || y == .d || y == .one
  | .c    => fun y => y == .c || y == .rho || y == .d || y == .one
  | .rho  => fun y => y == .rho || y == .d || y == .one
  | .m    => fun y => y == .m || y == .one
  | .t    => fun y => y == .t || y == .one
  | .s    => fun y => y == .s || y == .d || y == .one
  | .d    => fun y => y == .d || y == .one
  | .one  => fun y => y == .one

-- Table 2, with both arguments in printed order.
def table2 : LB11 → LB11 → LB11
  | .zero => row11 .zero .zero .zero .k .c .rho .m   .t   .s   .d   .one
  | .q    => row11 .zero .q    .q    .k .c .rho .m   .t   .s   .d   .one
  | .e    => row11 .zero .q    .e    .k .c .rho .m   .t   .s   .d   .one
  | .k    => row11 .k .k .k .k .c .rho .one .one .one .one .one
  | .c    => row11 .c .c .c .c .c .rho .one .one .one .one .one
  | .rho  => row11 .rho .rho .rho .rho .rho .rho .one .one .one .one .one
  | .m    => row11 .m .m .m .one .one .one .m   .one .one .one .one
  | .t    => row11 .t .t .t .one .one .one .one .t   .one .one .one
  | .s    => row11 .s .s .s .one .one .one .one .one .one .one .one
  | .d    => row11 .d .d .d .one .one .one .one .one .one .one .one
  | .one  => fun _ => .one

-- Definition 2.5 for the operation printed in Table 2.
def claim_1 : Prop :=
  (∀ x y, table2 x y = table2 y x) ∧
  (∀ x y z, table2 (table2 x y) z = table2 x (table2 y z)) ∧
  (∀ x y z, le11 x y → le11 (table2 x z) (table2 y z)) ∧
  (∀ x y z, le11 x y → le11 (table2 z x) (table2 z y)) ∧
  (∀ x, table2 .e x = x ∧ table2 x .e = x)

end Audit.A4985s18
