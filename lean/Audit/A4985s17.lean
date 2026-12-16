import Mathlib.Data.Fintype.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4985s17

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

-- Table 1 is used only on [0,rho]². Values outside that square are padding.
def row6 (x0 xq xe xk xc xr : LB11) :=
  row11 x0 xq xe xk xc xr .zero .zero .zero .zero .zero

def table1 : LB11 → LB11 → LB11
  | .zero => row6 .zero .zero .zero .k .c .rho
  | .q    => row6 .zero .q    .q    .k .c .rho
  | .e    => row6 .zero .q    .e    .k .c .rho
  | .k    => row6 .k .k .k .k .c .rho
  | .c    => row6 .c .c .c .c .c .rho
  | .rho  => row6 .rho .rho .rho .rho .rho .rho
  | _     => fun _ => .zero

def baseUninorm : Prop :=
  (∀ x, le11 x .rho → table1 .e x = x ∧ table1 x .e = x) ∧
  (∀ x y, le11 x .rho → le11 y .rho →
    le11 (table1 x y) .rho ∧ table1 x y = table1 y x ∧
    (le11 (table1 x y) .e → le11 x .e ∧ le11 y .e)) ∧
  (∀ x y z, le11 x .rho → le11 y .rho → le11 z .rho →
    table1 (table1 x y) z = table1 x (table1 y z) ∧
    (le11 x y → le11 (table1 x z) (table1 y z) ∧ le11 (table1 z x) (table1 z y)))

def incomparable11 (x y : LB11) : Bool := !(le11 x y || le11 y x)

def outside11 (x : LB11) : Bool := incomparable11 x .e && incomparable11 x .rho

-- Equation (1). The fourth clause characterizes the join by its upper bounds.
def extensionEntry (x y u : LB11) : Prop :=
  if le11 x .rho && le11 y .rho then u = table1 x y
  else if !(le11 x .rho) && le11 y .e then u = x
  else if le11 x .e && !(le11 y .rho) then u = y
  else if outside11 x && outside11 y then
    ∀ w, le11 u w ↔ le11 x w ∧ le11 y w ∧ le11 .q w
  else u = .one

def claim_1 : Prop :=
  baseUninorm ∧ (∀ x y, extensionEntry x y (table2 x y))

end Audit.A4985s17
