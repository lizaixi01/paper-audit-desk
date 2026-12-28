import Mathlib
import Audit.A3636
import Audit.A3636s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s3

open Audit.A3636 Audit.A3636s3 Finset

variable {V : Type} {A : Matrix V V ℝ}

noncomputable def edgeProd (A : Matrix V V ℝ) (u : ℕ → V) (n : ℕ) : ℝ :=
  ∏ r ∈ range n, A (u r) (u (r+1))

theorem prod_split (A : Matrix V V ℝ) (u : ℕ → V) (n m : ℕ) :
    edgeProd A u (n + m) = edgeProd A u n * edgeProd A (fun i => u (n+i)) m := by
  unfold edgeProd
  rw [Finset.prod_range_add]
  simp only [Nat.add_assoc]

theorem prod_congr (A : Matrix V V ℝ) (u v : ℕ → V) (n : ℕ)
    (h : ∀ i ≤ n, u i = v i) : edgeProd A u n = edgeProd A v n := by
  apply Finset.prod_congr rfl
  intro i hi
  have hlt := mem_range.mp hi
  rw [h i (by omega), h (i+1) (by omega)]

theorem walk_coords {x y : V} {n k : ℕ} {t : ℝ} (h : rdWalk A x y n k t) :
    ∃ u : ℕ → V, u 0 = x ∧ u n = y ∧
      (∀ i < n, A (u i) (u (i+1)) ≠ 0) ∧ edgeProd A u n = t := by
  induction h with
  | stop x =>
    exact ⟨fun _ => x, rfl, rfl, by simp, by simp [edgeProd]⟩
  | @step x y z m k t e w ih =>
    obtain ⟨v, hv, endv, hed, ht⟩ := ih
    let u : ℕ → V := fun i => match i with
      | 0 => x
      | i+1 => v i
    refine ⟨u, rfl, endv, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => change A x (v 0) ≠ 0; rwa [hv]
      | succ i => exact hed i (by omega)
    · unfold edgeProd
      rw [Finset.prod_range_succ']
      change edgeProd A v m * A x (v 0) = _
      rw [ht, hv, mul_comm]

theorem coords_walk (u : ℕ → V) (n : ℕ) (e : ∀ i < n, A (u i) (u (i+1)) ≠ 0) :
    ∃ k, rdWalk A (u 0) (u n) n k (edgeProd A u n) := by
  induction n with
  | zero => exact ⟨0, by simpa [edgeProd] using rdWalk.stop (A := A) (u 0)⟩
  | succ n ih =>
    obtain ⟨k, w⟩ := ih (fun i hi => e i (by omega))
    have ext := w.append (rdOne (e n (by omega)))
    unfold edgeProd
    rw [Finset.prod_range_succ]
    rw [Nat.add_comm 1 n] at ext
    exact ⟨_, ext⟩

theorem residue_product {G : Type} [CommMonoid G] (n : ℕ) [NeZero n] (f : ZMod n → G) :
    (∏ i ∈ range n, f (i : ZMod n)) = ∏ i : ZMod n, f i := by
  refine Finset.prod_bij (fun i _ => (i : ZMod n)) (by simp) ?_ ?_ (by simp)
  · intro i hi j hj hij
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt (mem_range.mp hj)]
      using congrArg ZMod.val hij
  · intro a _
    exact ⟨a.val, mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩

theorem all_closed (g : rdGraph A)
    (simple : ∀ n : ℕ, 3 ≤ n → ∀ u : ℕ → V, u n = u 0 →
      (∀ i < n, A (u i) (u (i+1)) ≠ 0) →
      (∀ i < n, ∀ j < n, u i = u j → i = j) → edgeProd A u n = 1)
    (n : ℕ) (u : ℕ → V) (hu : u n = u 0)
    (e : ∀ i < n, A (u i) (u (i+1)) ≠ 0) : edgeProd A u n = 1 := by
  induction n using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    by_cases low : n < 3
    · interval_cases n
      · simp [edgeProd]
      · have bad := e 0 (by decide)
        exact (bad (by change A (u 0) (u 1) = 0; rw [hu, g.diag])).elim
      · have pm := g.sign _ _ (e 0 (by decide))
        change rdPM (A (u 0) (u 1)) at pm
        have ee : edgeProd A u 2 = A (u 0) (u 1) * A (u 1) (u 2) := by
          simp [edgeProd, Finset.prod_range_succ]
        rw [ee, hu, g.sym (u 1) (u 0)]
        rcases pm with h|h <;> norm_num [h]
    by_cases collide : ∃ i j : ℕ, i < j ∧ j < n ∧ u i = u j
    · obtain ⟨i,j,hij,hjn,h⟩ := collide
      let v (r : ℕ) := if r < i then u r else u (j+(r-i))
      have earlier (r : ℕ) (hr : r ≤ i) : v r = u r := by
        unfold v
        split
        · rfl
        · have eq : r = i := by omega
          rw [eq, Nat.sub_self, Nat.add_zero, h]
      have later (r : ℕ) (hr : i ≤ r) : v r = u (j+(r-i)) := by
        exact if_neg (by omega)
      have cut : edgeProd A (fun r => u (i+r)) (j-i) = 1 := by
        refine ih (j-i) (by omega) _ ?_ ?_
        · rw [Nat.add_zero, show i+(j-i) = j by omega, h]
        · intro r hr
          rw [← Nat.add_assoc i r 1]
          exact e _ (by omega)
      have rest : edgeProd A v (i+(n-j)) = 1 := by
        refine ih _ (by omega) v ?_ ?_
        · rw [earlier 0 (by omega), later _ (by omega), show j+(i+(n-j)-i) = n by omega, hu]
        · intro r hr
          by_cases hri : r < i
          · rw [earlier r (by omega), earlier (r+1) (by omega)]
            exact e r (by omega)
          · rw [later r (by omega), later (r+1) (by omega),
                show j+(r+1-i) = j+(r-i)+1 by omega]
            exact e _ (by omega)
      rw [prod_split, prod_congr A v u i earlier] at rest
      have tailEq : edgeProd A (fun r => v (i+r)) (n-j) =
          edgeProd A (fun r => u (j+r)) (n-j) := by
        apply prod_congr
        intro r _
        rw [later _ (by omega), show i+r-i = r by omega]
      rw [tailEq] at rest
      have pre : edgeProd A u j = edgeProd A u i := by
        have aux := prod_split A u i (j-i)
        rw [cut, mul_one, show i+(j-i) = j by omega] at aux
        exact aux
      have aux := prod_split A u j (n-j)
      rw [pre, rest, show j+(n-j) = n by omega] at aux
      exact aux
    · apply simple n (by omega) u hu e
      intro i hi j hj he
      rcases lt_trichotomy i j with h|h|h
      · exact (collide ⟨i,j,h,hj,he⟩).elim
      · exact h
      · exact (collide ⟨j,i,h,hi,he.symm⟩).elim

theorem signed_on (S : PaperSignedGraph V) {x y : V} (h : S.underlying.Adj x y) :
    signedMatrix S x y = (S.signing.sign x y : ℝ) := by
  simp [signedMatrix, h]

theorem signed_off (S : PaperSignedGraph V) {x y : V} (h : ¬S.underlying.Adj x y) :
    signedMatrix S x y = 0 := by
  simp [signedMatrix, h]

theorem signed_pm (S : PaperSignedGraph V) {x y : V} (h : S.underlying.Adj x y) :
    rdPM (signedMatrix S x y) := by
  rw [signed_on S h]
  rcases S.signing.sign_pm h with p | p <;> simp [rdPM, p]

theorem graph_ok (S : PaperSignedGraph V) : rdGraph (signedMatrix S) := by
  constructor
  · intro x
    exact signed_off S (S.underlying.adj_irrefl x)
  · intro x y
    by_cases h : S.underlying.Adj x y
    · rw [signed_on S h, signed_on S (S.underlying.adj_symm h), S.signing.sign_symm h]
    · rw [signed_off S h, signed_off S (fun k => h (S.underlying.adj_symm k))]
  · intro x y h
    exact signed_pm S (by by_contra he; exact h (signed_off S he))

theorem graph_abs (S : PaperSignedGraph V) :
    rdAbs (signedMatrix S) = underlyingMatrix S.underlying := by
  ext x y
  by_cases h : S.underlying.Adj x y
  · simpa [rdAbs, underlyingMatrix, h] using (signed_pm S h).abs
  · simp [rdAbs, underlyingMatrix, h, signed_off S h]

theorem from_matrix (g : rdGraph A) : ∃ S : PaperSignedGraph V, signedMatrix S = A := by
  let E : PaperGraph V := {
    Adj := fun x y => A x y ≠ 0
    adj_symm := fun {x y} h he => h ((g.sym x y).trans he)
    adj_irrefl := fun x h => h (g.diag x) }
  let s : PaperSigning E := {
    sign := fun x y => if A x y = 1 then 1 else -1
    sign_symm := by intro x y _; rw [g.sym x y]
    sign_pm := by intro x y _; split <;> simp }
  let S : PaperSignedGraph V := ⟨E, s⟩
  refine ⟨S, ?_⟩
  ext x y
  by_cases h : A x y ≠ 0
  · rw [signed_on S h]
    change ((if A x y = 1 then 1 else -1 : ℤ) : ℝ) = A x y
    rcases g.sign _ _ h with q|q <;> norm_num [q]
  · rw [signed_off S h]
    exact (not_ne_iff.mp h).symm

theorem loop_product (S : PaperSignedGraph V) (n : ℕ) [NeZero n] (c : ZMod n → V)
    (edges : ∀ i : ZMod n, S.underlying.Adj (c i) (c (i+1))) :
    edgeProd (signedMatrix S) (fun r => c (r : ZMod n)) n =
      ((∏ i : ZMod n, S.signing.sign (c i) (c (i+1)) : ℤ) : ℝ) := by
  rw [Int.cast_prod, ← residue_product n (fun i => (S.signing.sign (c i) (c (i+1)) : ℝ))]
  apply Finset.prod_congr rfl
  intro r _
  simp only [Nat.cast_succ]
  exact signed_on S (edges _)

theorem cycle_balance (S : PaperSignedGraph V) :
    rdBal (signedMatrix S) ↔ Balanced S := by
  constructor
  · intro h n hn _ c _ edges
    let u : ℕ → V := fun r => c (r : ZMod n)
    have he : ∀ i < n, signedMatrix S (u i) (u (i+1)) ≠ 0 := by
      intro i _
      simp only [u, Nat.cast_succ]
      exact (signed_pm S (edges _)).nz
    obtain ⟨k,w⟩ := coords_walk u n he
    have hc : u n = u 0 := by simp [u]
    rw [hc] at w
    have hw := h _ _ k _ w
    change edgeProd (signedMatrix S) (fun r => c (r : ZMod n)) n = 1 at hw
    rw [loop_product S n c edges] at hw
    exact_mod_cast hw
  · intro h x n k t w
    obtain ⟨u,h0,hn,he,ht⟩ := walk_coords w
    rw [← ht]
    apply all_closed (graph_ok S) _ n u (hn.trans h0.symm) he
    intro m hm v hv ha hinj
    haveI : NeZero m := ⟨by omega⟩
    let c : ZMod m → V := fun a => v a.val
    have liftV (i : ℕ) (hi : i ≤ m) : c (i : ZMod m) = v i := by
      rcases lt_or_eq_of_le hi with hh|hh
      · exact congrArg v (ZMod.val_natCast_of_lt hh)
      · subst i
        simp [c, hv]
    have inj : Function.Injective c := by
      intro a b hab
      exact ZMod.val_injective _ (hinj _ a.val_lt _ b.val_lt hab)
    have edges : ∀ a, S.underlying.Adj (c a) (c (a+1)) := by
      intro a
      have hsucc : c (a+1) = v (a.val+1) := by
        simpa only [Nat.cast_succ, ZMod.natCast_zmod_val] using liftV (a.val+1) a.val_lt
      rw [hsucc]
      by_contra hn'
      exact ha a.val a.val_lt (signed_off S hn')
    have pp := h m hm c inj edges
    rw [← prod_congr (signedMatrix S) (fun r => c (r : ZMod m)) v m liftV,
        loop_product S m c edges, pp, Int.cast_one]

theorem solution : Audit.A3636.claim_3 ↔ Audit.A3636s3.claim_1 := by
  constructor
  · intro h V hv hd S
    rw [← cycle_balance, h V (signedMatrix S) (graph_ok S), graph_abs]
    exact eq_comm
  · intro h V hv hd M g
    obtain ⟨S,rfl⟩ := from_matrix g
    rw [cycle_balance, h V S, graph_abs]
    exact eq_comm

end Sub.S3636s3
