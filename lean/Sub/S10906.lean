import Mathlib
import Audit.A3636

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10906

open Audit.A3636

def chainIndexS {n : ℕ} (hn : 0 < n) (k : ℕ) : Fin n :=
  if hk : k < n then ⟨k,hk⟩ else ⟨0,hn⟩

theorem chainIndexValS {n : ℕ} (hn : 0 < n) (i : Fin n) : chainIndexS hn i.val = i := by
  simp [chainIndexS,i.isLt]

-- Along the spanning path take the product of edge signs from the first vertex.
theorem chainFactorS {n : ℕ} {A : SgM (Fin n)} (hn : 0 < n) (g : sgGraph A)
    (step : ∀ i j : Fin n, i.val+1 = j.val → A i j ≠ 0)
    (edges : ∀ i j : Fin n, A i j ≠ 0 →
      i.val+1 = j.val ∨ j.val+1 = i.val ∨
      ((i.val+1 = n ∧ j.val = 0) ∨ (j.val+1 = n ∧ i.val = 0)) ∧ sgProd A n (chainIndexS hn) = 1) :
    ∃ u : Fin n → ℝ, (∀ i, u i * u i = 1) ∧ ∀ i j, A i j ≠ 0 → A i j = u i * u j := by
  let v := chainIndexS hn
  let u : Fin n → ℝ := fun i => sgProd A i.val v
  have unit (i : Fin n) : u i * u i = 1 := by
    unfold u sgProd
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro k hk
    have lt := Finset.mem_range.mp hk
    have nxt : (v k).val + 1 = (v (k+1)).val := by
      simp [v,chainIndexS,show k < n by omega,show k+1 < n by omega]
    rcases (g.2.2 _ _).resolve_left (step _ _ nxt) with z|z <;> rw [z] <;> norm_num
  have next (i j : Fin n) (o : i.val+1 = j.val) : A i j = u i * u j := by
    have h : u j = u i * A i j := by
      unfold u sgProd v
      rw [←o,Finset.prod_range_succ,chainIndexValS,o,chainIndexValS]
    rw [h,←mul_assoc,unit,one_mul]
  have last (i j : Fin n) (h : i.val+1 = n ∧ j.val = 0)
      (p : sgProd A n v = 1) : A i j = u i * u j := by
    have eq : v (i.val+1) = j := by
      apply Fin.ext
      simp [v,chainIndexS,h.1,h.2]
    have m : u i * A i j = 1 := by
      have q : sgProd A (i.val+1) v = 1 := by rw [h.1,p]
      rw [sgProd,Finset.prod_range_succ,eq,show v i.val = i from chainIndexValS hn i] at q
      exact q
    have base : u j = 1 := by simp [u,sgProd,h.2]
    rw [base,←m,←mul_assoc,unit,one_mul]
  refine ⟨u,unit,?_⟩
  intro i j e
  rcases edges i j e with l|l|⟨l|l,p⟩
  · exact next i j l
  · rw [g.2.1,mul_comm]; exact next j i l
  · exact last i j l p
  · rw [g.2.1,mul_comm]; exact last j i l p

theorem pathFactorS {n r : ℕ} {A : SgM (Fin n)} (a : sgPath A r) :
    ∃ u : Fin n → ℝ, (∀ i, u i * u i = 1) ∧ ∀ i j, A i j ≠ 0 → A i j = u i * u j := by
  obtain ⟨hn,_,g,_,e⟩ := a
  apply chainFactorS hn g
  · intro i j o z
    have := e i j
    norm_num [z,sgNext,o,show ¬ j.val+1 = i.val by omega] at this
  intro i j b
  by_cases l : i.val+1 = j.val
  · exact Or.inl l
  by_cases m : j.val+1 = i.val
  · exact Or.inr (Or.inl m)
  exact False.elim (b (abs_eq_zero.mp (by simp [e,sgNext,l,m])))

-- Orient a cycle forward. Each negative edge contributes to exactly one forward
-- count and one reverse count, so the factor 1/2 in sgNegEdges cancels.
theorem forwardProductS {n r : ℕ} {A : SgM (Fin n)} (g : sgGraph A)
    (count : sgNegEdges A = r) (s : Fin n → Fin n)
    (edge : ∀ i j, A i j ≠ 0 ↔ s i = j ∨ s j = i)
    (unique : ∀ i j, s i = j → s j ≠ i) :
    (∏ i, A i (s i)) = (-1:ℝ)^r := by
  let mark (i : Fin n) : ℕ := if A i (s i) = -1 then 1 else 0
  let f (i j : Fin n) : ℝ := if s i = j then (mark i : ℝ) else 0
  have eq (i j : Fin n) : (if A i j = -1 then (1:ℝ) else 0) = f i j + f j i := by
    by_cases a : s i = j
    · have b := unique i j a
      simp [f,mark,a,b]
    by_cases b : s j = i
    · simp [f,mark,a,b,g.2.1 i j]
    have z : A i j = 0 := by by_contra h;exact (edge i j |>.mp h).elim a b
    norm_num [f,a,b,z]
  have total : (∑ i, mark i) = r := by
    unfold sgNegEdges at count
    simp_rw [eq,Finset.sum_add_distrib] at count
    rw [Finset.sum_comm (f := fun i j => f j i)] at count
    have half : (∑ i, ∑ j, f i j) = (r:ℝ) := by linarith
    have convert : (↑(∑ i, mark i) : ℝ) = r := by
      rw [←half,Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [f]
    exact_mod_cast convert
  rw [←total,←Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have nz : A i (s i) ≠ 0 := (edge i _).mpr (Or.inl rfl)
  rcases (g.2.2 _ _).resolve_left nz with o|o <;> norm_num [mark,o]

theorem ringFactorS {n r : ℕ} {A : SgM (Fin n)} (a : sgRing A r) :
    (sgBalanced A → Even r) ∧
    (Even r → ∃ u : Fin n → ℝ, (∀ i, u i * u i = 1) ∧ ∀ i j, A i j ≠ 0 → A i j = u i * u j) := by
  obtain ⟨hn,_,g,count,e⟩ := a
  have hp : 0 < n := by omega
  let v := chainIndexS hp
  let s := fun i : Fin n => v (i.val+1)
  have desc (i j : Fin n) :
      s i = j ↔ i.val+1 = j.val ∨ i.val+1 = n ∧ j.val = 0 := by
    by_cases k : i.val+1 < n
    · simp [s,v,chainIndexS,k,Fin.ext_iff,ne_of_lt k]
    simp [s,v,chainIndexS,k,Fin.ext_iff]
    omega
  have unique (i j : Fin n) : s i = j → s j ≠ i := by
    rw [desc,Ne,desc];omega
  have edge (i j : Fin n) : A i j ≠ 0 ↔ s i = j ∨ s j = i := by
    rw [desc,desc,←abs_ne_zero,e,sgNext,sgNext]
    split_ifs <;> norm_num <;> omega
  have walk (k : ℕ) (hk : k < n) : A (v k) (v (k+1)) ≠ 0 := by
    apply (edge _ _).mpr
    left
    have val : (v k).val = k := by simp [v,chainIndexS,hk]
    simp [s,val]
  have cycle : sgCycle A n v := by
    refine ⟨hn,by simp [v,chainIndexS,hp],?_,walk⟩
    intro i hi j hj
    change i < n at hi
    change j < n at hj
    simp [v,chainIndexS,hi,hj,Fin.ext_iff]
  have prod : sgProd A n v = (-1:ℝ)^r := by
    rw [sgProd,←Fin.prod_univ_eq_prod_range,←forwardProductS g count s edge unique]
    exact Finset.prod_congr rfl fun i _ => by rw [show v i.val = i from chainIndexValS hp i]
  constructor
  · intro bal
    exact (sgEven r).mp (prod.symm.trans (bal n v cycle))
  intro even
  apply chainFactorS hp g
  · exact fun i j eij => (edge _ _).mpr (Or.inl ((desc _ _).mpr (Or.inl eij)))
  intro i j h
  rw [edge,desc,desc] at h
  rcases h with (l|l)|(l|l)
  · exact Or.inl l
  · exact Or.inr (Or.inr ⟨Or.inl l,prod.trans ((sgEven r).mpr even)⟩)
  · exact Or.inr (Or.inl l)
  · exact Or.inr (Or.inr ⟨Or.inr l,prod.trans ((sgEven r).mpr even)⟩)

open Audit.A3636

theorem gridPotential {V : Type} {A : SgM V} (u : V → ℝ)
    (hu : ∀ i, u i * u i = 1)
    (he : ∀ i j, A i j ≠ 0 → A i j = u i * u j) : sgBalanced A := by
  intro n v h
  have seg (k : ℕ) (hk : k ≤ n) : sgProd A k v = u (v 0) * u (v k) := by
    induction k with
    | zero => simp [sgProd, hu]
    | succ k ih =>
      rw [sgProd, Finset.prod_range_succ, ← sgProd, ih (by omega), he _ _ (h.2.2.2 k hk)]
      rw [← mul_assoc, mul_assoc (u (v 0)) (u (v k)) (u (v k)), hu, mul_one]
  rw [seg n le_rfl, h.2.1, hu]

theorem gridFromFactors {V W : Type} [DecidableEq V] [DecidableEq W]
    {A : SgM V} {B : SgM W}
    (a : ∃ u : V → ℝ, (∀ i, u i * u i = 1) ∧ ∀ i j, A i j ≠ 0 → A i j = u i * u j)
    (b : ∃ u : W → ℝ, (∀ i, u i * u i = 1) ∧ ∀ i j, B i j ≠ 0 → B i j = u i * u j) :
    sgBalanced (sgCartesian A B) := by
  obtain ⟨u, hu, ea⟩ := a
  obtain ⟨w, hw, eb⟩ := b
  apply gridPotential (fun i => u i.1 * w i.2)
  · intro i
    rw [mul_mul_mul_comm, hu, hw, one_mul]
  intro i j e
  rw [mul_mul_mul_comm]
  simp only [sgCartesian, Matrix.of_apply] at e ⊢
  by_cases h : i.1 = j.1
  · rw [ite_eq_left h] at e ⊢
    rw [h, hu, one_mul, eb _ _ e]
  rw [ite_eq_right h] at e ⊢
  by_cases t : i.2 = j.2
  · rw [ite_eq_left t] at e ⊢
    rw [t, hw, mul_one, ea _ _ e]
  rw [ite_eq_right t] at e
  exact (e rfl).elim

theorem gridSlice {V W : Type} {A : SgM V} {B : SgM W} (f : V → W)
    (hf : Function.Injective f) (he : ∀ i j, B (f i) (f j) = A i j)
    (h : sgBalanced B) : sgBalanced A := by
  intro n v hv
  have cyc : sgCycle B n (fun j => f (v j)) := by
    refine ⟨hv.1, congrArg f hv.2.1, ?_, ?_⟩
    · exact fun i hi j hj hij => hv.2.2.1 hi hj (hf hij)
    intro i hi
    rw [he]
    exact hv.2.2.2 i hi
  simpa only [sgProd, he] using h n _ cyc

theorem gridFirst {V W : Type} [DecidableEq V] [DecidableEq W]
    {A : SgM V} {B : SgM W} (a : sgGraph A) (b : sgGraph B) (p : W)
    (h : sgBalanced (sgCartesian A B)) : sgBalanced A := by
  refine gridSlice (fun i => (i,p)) (fun i j e => congrArg Prod.fst e) (fun i j => ?_) h
  by_cases e : i = j
  · subst j; simp [sgCartesian, a.1, b.1]
  simp [sgCartesian, e]

-- L586-587, L670-672. Order the vertices along each path or cycle.
-- sgRing starts at order three because a simple cycle needs three vertices.
-- The path is nonempty, including the one-vertex case.
-- [REPAIR] PROOF_COMPLETION L344,L670-676,L712: to see both directions of the parity tests,
-- lift factor cycles and construct vertex signs by successive multiplication along each path.
theorem prove_claim_70 : Audit.A3636.claim_70 := by
  intro m n r s A B a b
  constructor
  · intro h
    exact (ringFactorS a).1 (gridFirst a.2.2.1 b.2.2.1 ⟨0,b.1⟩ h)
  intro e
  exact gridFromFactors ((ringFactorS a).2 e) (pathFactorS b)

-- L586-587, L670-673. Both factors are simple cycles of order at least three.
theorem prove_claim_71 : Audit.A3636.claim_71 := by
  intro m n r s A B a b
  constructor
  · intro h
    have hn := b.1
    have hm := a.1
    refine ⟨(ringFactorS a).1 (gridFirst a.2.2.1 b.2.2.1 ⟨0,by omega⟩ h), (ringFactorS b).1 ?_⟩
    let p : Fin m := ⟨0,by omega⟩
    refine gridSlice (fun j => (p,j)) (fun i j e => congrArg Prod.snd e) (fun i j => ?_) h
    simp [sgCartesian]
  rintro ⟨er,es⟩
  exact gridFromFactors ((ringFactorS a).2 er) ((ringFactorS b).2 es)

noncomputable def gridStep {n : ℕ} (i j : Fin n) := sgNext i j + sgNext j i

theorem gridStepVal {n : ℕ} (i j : Fin n) : gridStep i j = 0 ∨ gridStep i j = 1 := by
  unfold gridStep sgNext
  split_ifs <;> first | omega | norm_num

theorem gridStepAbs {n : ℕ} (i j : Fin n) : |gridStep i j| = sgNext i j + sgNext j i := by
  change |gridStep i j| = gridStep i j
  rcases gridStepVal i j with h | h <;> simp [h]

theorem gridStepSym {n : ℕ} (i j : Fin n) : gridStep i j = gridStep j i := add_comm _ _

-- Give every edge in the first horizontal row a minus sign. All other edges are positive.
noncomputable def gridSigned (m n : ℕ) : SgM (Fin m × Fin n) :=
  Matrix.of fun i j =>
    if i.1 = j.1 then gridStep i.2 j.2
    else if i.2 = j.2 then
      if i.2.val = 0 then -gridStep i.1 j.1 else gridStep i.1 j.1
    else 0

theorem gridSignedGraph (m n : ℕ) : sgGraph (gridSigned m n) := by
  refine ⟨fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · simp [gridSigned, gridStep, sgNext]
  · simp only [gridSigned, Matrix.of_apply]
    by_cases e : i.1 = j.1
    · rw [ite_eq_left e, ite_eq_left e.symm, gridStepSym]
    rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
    by_cases f : i.2 = j.2
    · rw [ite_eq_left f, ite_eq_left f.symm, f, gridStepSym]
    rw [ite_eq_right f, ite_eq_right (Ne.symm f)]
  · unfold sgEntry sgSign
    simp only [gridSigned, Matrix.of_apply]
    rcases gridStepVal i.1 j.1 with a | a <;>
      rcases gridStepVal i.2 j.2 with b | b <;> split_ifs <;> simp [a,b]

theorem gridSignedAbs (m n : ℕ) (i j : Fin m × Fin n) :
    |gridSigned m n i j| = sgNext i.1 j.1 * (if i.2=j.2 then 1 else 0) +
      sgNext j.1 i.1 * (if i.2=j.2 then 1 else 0) +
      (if i.1=j.1 then 1 else 0) * (sgNext i.2 j.2 + sgNext j.2 i.2) := by
  simp only [gridSigned, Matrix.of_apply]
  by_cases e : i.1 = j.1
  · have d : sgNext j.1 j.1 = 0 := by simp [sgNext]
    simp [e, d, gridStepAbs]
  split_ifs <;> simp_all [gridStepAbs]

theorem gridNegativeSquare {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ¬ sgBalanced (gridSigned m n) := by
  let x : Fin m := ⟨0,by omega⟩
  let y : Fin m := ⟨1,hm⟩
  let p : Fin n := ⟨0,by omega⟩
  let q : Fin n := ⟨1,hn⟩
  let v : ℕ → Fin m × Fin n := fun i =>
    if i = 1 then (y,p) else if i = 2 then (y,q) else if i = 3 then (x,q) else (x,p)
  have edges (i : ℕ) (hi : i < 4) :
      gridSigned m n (v i) (v (i+1)) = (if i = 0 then -1 else 1) := by
    interval_cases i <;> norm_num [gridSigned, v, gridStep, sgNext, x, y, p, q, Fin.ext_iff]
  have cycle : sgCycle (gridSigned m n) 4 v := by
    refine ⟨by decide, rfl, ?_, ?_⟩
    · intro i hi j hj e
      change i < 4 at hi
      change j < 4 at hj
      interval_cases i <;> interval_cases j <;> first | rfl | norm_num [v, x, y, p, q, Fin.ext_iff] at e
    · intro i hi
      rw [edges i hi]
      split <;> norm_num
  intro h
  have bad := h _ _ cycle
  have prod : sgProd (gridSigned m n) 4 v = -1 := by
    rw [sgProd, Finset.prod_congr (s₂ := Finset.range 4) (g := fun i => if i = 0 then (-1:ℝ) else 1)
      rfl (fun i hi => edges i (Finset.mem_range.mp hi))]
    norm_num [Finset.prod_range_succ]
  linarith

-- [REPAIR] L626 does not spell out the dimensional restriction for the unbalanced signing.
-- We require m,n at least 2 only for this existence statement, as in claim_68.
-- If either factor is a single vertex there is no square and every signing is balanced.
theorem prove_claim_68 : Audit.A3636.claim_68 := by
  constructor
  · intro m n r s A B a b
    exact gridFromFactors (pathFactorS a) (pathFactorS b)
  intro m n hm hn
  exact ⟨gridSigned m n, gridSignedGraph m n, gridNegativeSquare hm hn, gridSignedAbs m n⟩

end Sub.S10906
