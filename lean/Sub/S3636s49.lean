import Mathlib
import Audit.A3636
import Audit.A3636s49

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s49

open Audit.A3636 Audit.A3636s49

private def nest {K : Type} [Monoid K] (n : ℕ) (x : Fin n → K) := (List.ofFn x).prod

private theorem nestStep {K : Type} [Monoid K] {n : ℕ} (x : Fin (n+1) → K) :
    nest (n+1) x = x 0 * nest n (fun i => x i.succ) := by
  simp [nest,List.ofFn_succ]

private theorem qv49 (n : ℕ) (R C : Fin n → Type) (M : ∀ i, Matrix (R i) (C i) ℂ)
    (u : ∀ i, R i) (v : ∀ i, C i) : qvRect n R C M u v = nest n (fun i => M i (u i) (v i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [qvRect,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,nestStep]
    dsimp only
    rw [ih]

private theorem multi49 (n : ℕ) (R C : Fin n → ℕ)
    (M : ∀ i, Matrix (Fin (R i)) (Fin (C i)) ℝ)
    (u : ∀ i, Fin (R i)) (v : ∀ i, Fin (C i)) :
    multiKron n R C M u v = nest n (fun i => M i.rev (u i.rev) (v i.rev)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [multiKron,nestStep]
    rw [ih,mul_comm]
    let x (j : Fin (n+1)) := M j (u j) (v j)
    change x (Fin.last n) * nest n (fun i => x i.rev.castSucc) =
      x (Fin.rev 0) * nest n (fun i => x i.succ.rev)
    simp only [Fin.rev_succ,Fin.rev_zero]

private theorem real49 (n : ℕ) (x : Fin n → ℝ) :
    nest n (fun i => (x i : ℂ)) = ((nest n x : ℝ) : ℂ) := by
  induction n with
  | zero => simp [nest]
  | succ n ih =>
    rw [nestStep,nestStep,Complex.ofReal_mul,← ih]
    
private noncomputable def part (x : ℂ) (b : Bool) : ℝ := if b then x.re else x.im
private noncomputable def unit49 (b : Bool) : ℂ := if b then 1 else Complex.I

private theorem assemble (x : ℂ) : ∑ b : Bool, (part x b : ℂ) * unit49 b = x := by
  simpa [Fintype.sum_bool,part,unit49] using Complex.re_add_im x

private theorem expand49 (n : ℕ) (x : Fin n → ℂ) :
    nest n x = ∑ b : Fin n → Bool, ((nest n (fun i => part (x i) (b i)) : ℝ) : ℂ) *
        ∏ i, unit49 (b i) := by
  induction n with
  | zero => simp [nest]
  | succ n ih =>
    rw [nestStep,ih,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)),Fintype.sum_prod_type]
    conv_lhs => lhs; rw [← assemble (x 0)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro f _
    rw [nestStep,Fin.prod_univ_succ]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,Complex.ofReal_mul]
    ring

private theorem complex49 (h : ∀ n, ∀ x : Fin n → ℝ, nest n x = ∏ i, x i)
    (n : ℕ) (x : Fin n → ℂ) : nest n x = ∏ i, x i := by
  have a (i : Fin n) : x i = ∑ b : Bool, (part (x i) b : ℂ) * unit49 b := (assemble (x i)).symm
  rw [expand49]
  rw [show (∏ i, x i) = ∏ i, ∑ b : Bool, (part (x i) b : ℂ) * unit49 b
      from Finset.prod_congr rfl fun i _ => a i]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h,Complex.ofReal_prod,Finset.prod_mul_distrib]

private theorem assoc49 (h : ∀ a b c : ℝ, a * b * c = a * (b * c))
    (a b c : ℂ) : a * b * c = a * (b * c) := by
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,add_mul,mul_add,
    sub_mul,mul_sub,h] <;> abel

private theorem rev49 (n : ℕ) (x : Fin n → ℝ) : ∏ i : Fin n, x i.rev = ∏ i, x i :=
  Equiv.prod_comp Fin.revPerm x

theorem solution : Audit.A3636.claim_49 ↔ Audit.A3636s49.claim_1 := by
  constructor
  · rintro ⟨assoc,prod⟩
    have h (a b c : ℝ) : a * b * c = a * (b * c) := by
      let m (v : ℝ) : Matrix Unit Unit ℂ := Matrix.of fun _ _ => v
      have t := assoc Unit Unit Unit Unit Unit Unit (m a) (m b) (m c)
      have q := congrArg (fun M : Matrix (Unit × Unit × Unit) (Unit × Unit × Unit) ℂ =>
        M ((),(),()) ((),(),())) t
      apply Complex.ofReal_inj.mp
      simp only [Complex.ofReal_mul]
      exact q
    refine ⟨fun A B C i j k i' j' k' => h (A i i') (B j j') (C k k'),?_⟩
    intro n _ R C _ _ M u v
    let x (i : Fin n) := M i (u i) (v i)
    let y (i : Fin n) := x i.rev
    let A (i : Fin n) : Matrix Unit Unit ℂ := Matrix.of fun _ _ => y i
    have e := prod n (fun _ => Unit) (fun _ => Unit) A (fun _ => ()) (fun _ => ())
    rw [qv49] at e
    change nest n (fun i => (y i : ℂ)) = ∏ i, (y i : ℂ) at e
    rw [real49,← Complex.ofReal_prod] at e
    rw [multi49]
    exact (Complex.ofReal_inj.mp e).trans (rev49 n x)
  · rintro ⟨assoc,prod⟩
    have h (a b c : ℝ) : a * b * c = a * (b * c) := by
      let m (v : ℝ) : Matrix Unit Unit ℝ := Matrix.of fun _ _ => v
      exact assoc (m a) (m b) (m c) () () () () () ()
    have p (n : ℕ) (x : Fin n → ℝ) : nest n x = ∏ i, x i := by
      by_cases hn : 0 < n
      · let M (i : Fin n) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => x i.rev
        have g := prod n hn (fun _ => 1) (fun _ => 1) (fun _ => by decide)
          (fun _ => by decide) M (fun _ => 0) (fun _ => 0)
        rw [multi49] at g
        change nest n (fun i => x i.rev.rev) = ∏ i : Fin n, x i.rev at g
        simpa only [Fin.rev_rev,rev49 n x] using g
      · obtain rfl : n = 0 := by omega
        simp [nest]
    constructor
    · intro U V W D E F A B C
      ext ⟨i,j,k⟩ ⟨l,m,n⟩
      exact assoc49 h (A i l) (B j m) (C k n)
    · intro n R C M u v
      rw [qv49]
      exact complex49 p n _

end Sub.S3636s49
