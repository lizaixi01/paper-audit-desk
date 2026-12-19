import Mathlib
import Audit.A3222

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8040

open Audit.A3222

open Finset Matrix
open scoped Matrix Kronecker

variable {p m n r t : ℕ} {V W : Type}

private lemma via_label {A : SgM V} {f : V → ℝ} (hf : rdLabel A f) : sgBalanced A := by
  intro k v hc
  have hp (m : ℕ) (hm : m ≤ k) :
      (∏ i ∈ range m, A (v i) (v (i+1))) = f (v 0) * f (v m) := by
    induction m with
    | zero => simpa using (hf.1 (v 0)).sq.symm
    | succ m ih =>
      rw [prod_range_succ, ih (by omega), hf.2 _ _ (hc.2.2.2 m hm)]
      calc
        _ = f (v 0) * (f (v m) * f (v m)) * f (v (m+1)) := by ring
        _ = _ := by rw [(hf.1 _).sq, mul_one]
  rw [sgProd, hp k le_rfl, hc.2.1, (hf.1 _).sq]

private lemma cart_label [DecidableEq V] [DecidableEq W] {A : SgM V} {B : SgM W}
    {f : V → ℝ} {g : W → ℝ} (hf : rdLabel A f) (hg : rdLabel B g) :
    sgBalanced (sgCartesian A B) := by
  apply via_label (f := fun x => f x.1 * g x.2)
  refine ⟨fun x => (hf.1 _).mul (hg.1 _), ?_⟩
  rintro ⟨i,j⟩ ⟨u,v⟩ he
  simp only [sgCartesian, Matrix.of_apply] at he ⊢
  by_cases h1 : i = u
  · subst u
    rw [ite_eq_left rfl] at he ⊢
    rw [hg.2 j v he]
    linear_combination -(g j * g v) * (hf.1 i).sq
  rw [ite_eq_right h1] at he ⊢
  rcases eq_or_ne j v with rfl|h2
  · rw [ite_eq_left rfl] at he ⊢
    rw [hf.2 i u he]
    linear_combination -(f i * f u) * (hg.1 j).sq
  simp [h2] at he

private lemma restrict_bal {A : SgM V} {B : SgM W} (h : sgBalanced B)
    (f : V → W) (hi : Function.Injective f)
    (he : ∀ i j, A i j = B (f i) (f j)) : sgBalanced A := by
  intro l v hv
  have hc : sgCycle B l (f ∘ v) :=
    ⟨hv.1, congrArg f hv.2.1, fun _ ha _ hb hxy => hv.2.2.1 ha hb (hi hxy),
      fun i hi' => by simpa only [he, Function.comp_apply] using hv.2.2.2 i hi'⟩
  simpa only [sgProd, Function.comp_apply, he] using h l _ hc

private lemma cart_left [DecidableEq V] [DecidableEq W] {A : SgM V} {B : SgM W}
    (hA : sgGraph A) (hB : sgGraph B) (v : W) (h : sgBalanced (sgCartesian A B)) :
    sgBalanced A := by
  refine restrict_bal h (fun i => (i,v)) (fun _ _ he => congrArg Prod.fst he) ?_
  intro i j
  by_cases he : i = j
  · subst j; simp [sgCartesian, hA.1, hB.1]
  simp [sgCartesian, he]

private lemma cart_right [DecidableEq V] [DecidableEq W] {A : SgM V} {B : SgM W}
    (u : V) (h : sgBalanced (sgCartesian A B)) : sgBalanced B := by
  exact restrict_bal h (fun j => (u,j)) (fun _ _ he => congrArg Prod.snd he)
    (by simp [sgCartesian])

variable [NeZero n] {A : SgM (Fin n)}

private def ix (n : ℕ) [NeZero n] (k : ℕ) : Fin n := ⟨k % n, Nat.mod_lt _ (NeZero.pos _)⟩

private lemma ix_small (k : ℕ) (hk : k < n) : (ix n k).val = k := Nat.mod_eq_of_lt hk

private lemma ix_val (i : Fin n) : ix n i.val = i := Fin.ext (ix_small _ i.isLt)

private lemma ix_end (n : ℕ) [NeZero n] : ix n n = ix n 0 := by
  ext
  simp [ix]

private noncomputable def spin (A : SgM (Fin n)) (i : Fin n) : ℝ :=
  sgProd A i.val (ix n)

private def chainEdges (A : SgM (Fin n)) :=
  ∀ i j : Fin n, i.val + 1 = j.val → A i j ≠ 0

private lemma spin_step (A : SgM (Fin n)) (i j : Fin n) (hij : i.val+1 = j.val) :
    spin A j = spin A i * A i j := by
  rw [spin, spin, sgProd, sgProd, ← hij, prod_range_succ, ix_val, hij, ix_val]

private lemma spin_pm (hG : sgGraph A) (h : chainEdges A) (i : Fin n) : rdPM (spin A i) := by
  have hp (l : ℕ) (hl : l < n) : rdPM (sgProd A l (ix n)) := by
    induction l with
    | zero => exact .inl (by simp [sgProd])
    | succ l ih =>
      rw [sgProd, prod_range_succ]
      apply (ih (by omega)).mul
      have he := h (ix n l) (ix n (l+1)) (by rw [ix_small _ (by omega), ix_small _ hl])
      rcases hG.2.2 (ix n l) (ix n (l+1)) with hh|hh|hh
      · exact (he hh).elim
      · exact .inl hh
      · exact .inr hh
  exact hp _ i.isLt

private lemma path_spin (h : sgPath A r) : rdLabel A (spin A) := by
  have hc : chainEdges A := by
    intro i j hij he
    have hh := h.2.2.2.2 i j
    simp [sgNext, hij, he, show j.val + 1 ≠ i.val by omega] at hh
  have hp := spin_pm h.2.2.1 hc
  have aux (i j : Fin n) (hij : i.val + 1 = j.val) : A i j = spin A i * spin A j := by
    rw [spin_step A i j hij, ← mul_assoc, (hp i).sq, one_mul]
  refine ⟨hp, fun i j hij => ?_⟩
  by_cases hf : i.val+1 = j.val
  · exact aux i j hf
  by_cases hg : j.val+1 = i.val
  · rw [h.2.2.1.2.1 i j, aux j i hg, mul_comm]
  have hh := h.2.2.2.2 i j
  simp [sgNext, hf, hg, hij] at hh

private def nxt (i : Fin n) : Fin n := ix n (i.val + 1)

private lemma nxt_iff (i j : Fin n) :
    nxt i = j ↔ i.val + 1 = j.val ∨ i.val + 1 = n ∧ j.val = 0 := by
  unfold nxt
  by_cases h : i.val+1 = n
  · rw [h, ix_end, Fin.ext_iff, ix_small _ (NeZero.pos n)]
    omega
  rw [Fin.ext_iff, ix_small _ (by omega)]
  omega

private lemma nxt_separate (hn : 3 ≤ n) (i j : Fin n) (hi : nxt i = j) : nxt j ≠ i := by
  rw [nxt_iff] at hi
  rw [Ne, nxt_iff]
  omega

private lemma ring_abs (h : sgRing A r) (i j : Fin n) :
    |A i j| = (if nxt i = j then (1:ℝ) else 0) + (if nxt j = i then 1 else 0) := by
  have he (x y : Fin n) : sgNext x y + (if y.val = 0 ∧ x.val + 1 = n then 1 else 0) =
      if nxt x = y then (1:ℝ) else 0 := by
    unfold sgNext
    simp only [nxt_iff]
    split_ifs <;> first | norm_num; done | omega
  rw [h.2.2.2.2, ← he i j, ← he j i]
  ring

private lemma forward_nonzero (h : sgRing A r) (i : Fin n) : A i (nxt i) ≠ 0 := by
  have hx := ring_abs h i (nxt i)
  rw [ite_eq_left rfl, ite_eq_right (nxt_separate h.1 _ _ rfl)] at hx
  intro hz
  simp [hz] at hx

private lemma ring_chain (h : sgRing A r) : chainEdges A := by
  intro i j he
  rw [← (nxt_iff i j).mpr (Or.inl he)]
  exact forward_nonzero h i

private lemma circular (h : sgRing A r) : sgCycle A n (ix n) := by
  refine ⟨h.1, ix_end n, ?_, ?_⟩
  · intro i hi j hj hh
    simpa only [ix_small i hi, ix_small j hj] using congrArg Fin.val hh
  intro i hi
  have hh := forward_nonzero h (ix n i)
  rw [nxt, ix_small i hi] at hh
  exact hh

private lemma ring_neg_count (h : sgRing A r) :
    ((range n).filter (fun i => A (ix n i) (ix n (i+1)) = -1)).card = r := by
  let C (i j : Fin n) := if A i j = -1 then (1:ℝ) else 0
  let F (i j : Fin n) := if nxt i = j then C i j else 0
  have he (i j : Fin n) : C i j = F i j + F j i := by
    by_cases hi : nxt i = j
    · simp [F, hi, nxt_separate h.1 i j hi]
    by_cases hj : nxt j = i
    · simp [F, C, hi, hj, h.2.2.1.2.1 j i]
    have hh := ring_abs h i j
    rw [ite_eq_right hi, ite_eq_right hj, zero_add, abs_eq_zero] at hh
    norm_num [F, C, hi, hj, hh]
  have htot : (∑ i, ∑ j, C i j) = 2 * ∑ i, C i (nxt i) := by
    conv_lhs => simp only [he, sum_add_distrib]
    rw [sum_comm (f := fun i j => F j i)]
    simp [F, two_mul]
  have hs : (∑ i, C i (nxt i)) = (r : ℝ) := by
    have hr : (∑ i, ∑ j, C i j) / 2 = (r : ℝ) := h.2.2.2.1
    rw [htot] at hr
    linarith
  have hfin := Fin.sum_univ_eq_sum_range (fun i =>
    if A (ix n i) (ix n (i+1)) = -1 then (1:ℝ) else 0) n
  conv_rhs at hfin => rw [← sum_filter]
  simp only [ix_val, sum_const, nsmul_eq_mul, mul_one] at hfin
  exact_mod_cast hfin.symm.trans hs

private lemma spin_cycle (h : sgRing A r) : sgProd A n (ix n) = (-1 : ℝ) ^ r := by
  rw [← ring_neg_count h, ← prod_const, prod_filter, sgProd]
  refine prod_congr rfl fun i hi => ?_
  have hne := (circular h).2.2.2 i (mem_range.mp hi)
  rcases h.2.2.1.2.2 (ix n i) (ix n (i+1)) with h'|h'|h'
  · contradiction
  · norm_num [h']
  · simp [h']

private lemma spin_forward (h : sgRing A r) (i : Fin n) :
    spin A i * A i (nxt i) = spin A (nxt i) *
      (if i.val+1 = n then (-1 : ℝ)^r else 1) := by
  change sgProd A i.val (ix n) * A i (ix n (i.val+1)) = _
  have he : sgProd A i.val (ix n) * A i (ix n (i.val+1)) =
      sgProd A (i.val+1) (ix n) := by
    rw [sgProd, sgProd, prod_range_succ, ix_val]
  rw [he]
  by_cases hi : i.val+1 = n
  · rw [hi, spin_cycle h, ite_eq_left rfl, spin, nxt, hi, ix_end]
    simp [ix, sgProd]
  rw [ite_eq_right hi, mul_one, spin, nxt, ix_small _ (by omega)]

private lemma ring_spin (h : sgRing A r) (hr : Even r) : rdLabel A (spin A) := by
  have hp := spin_pm h.2.2.1 (ring_chain h)
  have aux (i : Fin n) : A i (nxt i) = spin A i * spin A (nxt i) := by
    have he := spin_forward h i
    simp only [(sgEven r).mpr hr, ite_self, mul_one] at he
    rw [← he, ← mul_assoc, (hp i).sq, one_mul]
  refine ⟨hp, fun i j hij => ?_⟩
  by_cases he : nxt i = j
  · subst j; exact aux i
  by_cases hf : nxt j = i
  · subst i; rw [h.2.2.1.2.1, aux j, mul_comm]
  have hh := ring_abs h i j
  simp [he, hf, hij] at hh

private lemma balanced_ring_even (h : sgRing A r) (hb : sgBalanced A) : Even r :=
  (sgEven r).mp ((spin_cycle h).symm.trans (hb n (ix n) (circular h)))

private noncomputable def rowWeight {N : ℕ} (i j : Fin N) := sgNext i j + sgNext j i

private lemma row_value {N : ℕ} (i j : Fin N) : rowWeight i j = 0 ∨ rowWeight i j = 1 := by
  unfold rowWeight sgNext
  split_ifs <;> first | norm_num; done | omega

private lemma row_self {N : ℕ} (i : Fin N) : rowWeight i i = 0 := by
  simp [rowWeight, sgNext]

private noncomputable def bottomGrid (m n : ℕ) : SgM (Fin m × Fin n) :=
  Matrix.of fun x y =>
    if x.2 = y.2 then
      (if x.2.val = 0 then -rowWeight x.1 y.1 else rowWeight x.1 y.1)
    else if x.1 = y.1 then rowWeight x.2 y.2 else 0

private lemma bottom_graph (m n : ℕ) : sgGraph (bottomGrid m n) := by
  refine ⟨fun x => by simp [bottomGrid, row_self], ?_, ?_⟩
  · rintro ⟨i,j⟩ ⟨u,v⟩
    rcases eq_or_ne j v with rfl|h
    · simp [bottomGrid, rowWeight, add_comm]
    simp [bottomGrid, rowWeight, h, h.symm, eq_comm, add_comm]
  rintro ⟨i,j⟩ ⟨u,v⟩
  simp only [bottomGrid, Matrix.of_apply]
  rcases row_value i u with h|h <;> rcases row_value j v with k|k <;>
    rw [h,k] <;> split_ifs <;> simp [sgEntry, sgSign]

private lemma bottom_abs (m n : ℕ) (x y : Fin m × Fin n) :
    |bottomGrid m n x y| = sgNext x.1 y.1 * (if x.2 = y.2 then 1 else 0) +
      sgNext y.1 x.1 * (if x.2 = y.2 then 1 else 0) +
      (if x.1 = y.1 then 1 else 0) * (sgNext x.2 y.2 + sgNext y.2 x.2) := by
  have habs {p : ℕ} (i j : Fin p) : |rowWeight i j| = rowWeight i j := by
    rcases row_value i j with h|h <;> simp [h]
  rw [← add_mul]
  change _ = rowWeight x.1 y.1 * _ + _ * rowWeight x.2 y.2
  rcases x with ⟨i,j⟩
  rcases y with ⟨u,v⟩
  rcases eq_or_ne j v with rfl|h
  · by_cases hz : j.val = 0 <;> simp [bottomGrid, row_self, hz, habs]
  by_cases h' : i = u <;> simp [bottomGrid, h, h', habs]

private lemma bottom_bad (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ¬ sgBalanced (bottomGrid m n) := by
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  let c : Fin n := ⟨0, by omega⟩
  let d : Fin n := ⟨1, by omega⟩
  let v (i : ℕ) := if i = 1 then (b,c) else if i = 2 then (b,d)
    else if i = 3 then (a,d) else (a,c)
  have hab : a ≠ b := fun h => by have := congrArg Fin.val h; simp [a,b] at this
  have hcd : c ≠ d := fun h => by have := congrArg Fin.val h; simp [c,d] at this
  have hrow : rowWeight a b = 1 := by norm_num [rowWeight, sgNext, a,b]
  have hrow' : rowWeight b a = 1 := by rw [rowWeight, add_comm]; exact hrow
  have hcol : rowWeight c d = 1 := by norm_num [rowWeight, sgNext, c,d]
  have hcol' : rowWeight d c = 1 := by rw [rowWeight, add_comm]; exact hcol
  have hc : c.val = 0 := rfl
  have hd : d.val = 1 := rfl
  have hcycle : sgCycle (bottomGrid m n) 4 v := by
    refine ⟨by decide, rfl, ?_, ?_⟩
    · intro i hi j hj he
      change i < 4 at hi
      change j < 4 at hj
      interval_cases i <;> interval_cases j <;>
        simp [v, hab, hab.symm, hcd, hcd.symm] at he ⊢
    intro i hi
    interval_cases i <;>
      norm_num [bottomGrid, v, hcd, hcd.symm, hrow, hrow', hcol, hcol', hc, hd]
  intro hbal
  have hh := hbal 4 v hcycle
  norm_num [sgProd, prod_range_succ, bottomGrid, v, hcd, hcd.symm, hrow, hrow', hcol, hcol',
    hc, hd] at hh

theorem prove_claim_68 : Audit.A3222.claim_68 := by
  constructor
  · intro m n r s P Q hP hQ
    let : NeZero m := ⟨hP.1.ne'⟩
    let : NeZero n := ⟨hQ.1.ne'⟩
    exact cart_label (path_spin hP) (path_spin hQ)
  intro m n hm hn
  exact ⟨bottomGrid m n, bottom_graph m n, bottom_bad m n hm hn, bottom_abs m n⟩

theorem prove_claim_70 : Audit.A3222.claim_70 := by
  intro m n r s P Q hP hQ
  let : NeZero m := ⟨by have := hP.1; omega⟩
  let : NeZero n := ⟨hQ.1.ne'⟩
  refine ⟨fun h => balanced_ring_even hP (cart_left hP.2.2.1 hQ.2.2.1 0 h), ?_⟩
  exact fun he => cart_label (ring_spin hP he) (path_spin hQ)

theorem prove_claim_71 : Audit.A3222.claim_71 := by
  intro m n r s P Q hP hQ
  let : NeZero m := ⟨by have := hP.1; omega⟩
  let : NeZero n := ⟨by have := hQ.1; omega⟩
  refine ⟨fun h => ⟨balanced_ring_even hP (cart_left hP.2.2.1 hQ.2.2.1 0 h),
    balanced_ring_even hQ (cart_right 0 h)⟩, ?_⟩
  exact fun he => cart_label (ring_spin hP he.1) (ring_spin hQ he.2)

variable {E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {M : SgM V} {H : Matrix V E ℝ}

private lemma entry_one {x : ℝ} (h : sgEntry x) (hn : x ≠ 0) : |x| = 1 := by
  rcases h.resolve_left hn with h|h <;> norm_num [h]

omit [DecidableEq E] in
private lemma exactly_two (h : sgInc M H) {x y : V} {e : E} (hxy : x ≠ y)
    (hx : H x e ≠ 0) (hy : H y e ≠ 0) {z : V} (hz : H z e ≠ 0) :
    z = x ∨ z = y := by
  classical
  by_contra! hh
  let R := ((univ : Finset V).erase x).erase y
  have h1 := h.2.2.1 e
  rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ (mem_erase.mpr
    ⟨hxy.symm, mem_univ y⟩), entry_one (h.2.1 _ _) hx, entry_one (h.2.1 _ _) hy] at h1
  have hr : z ∈ R := mem_erase.mpr ⟨hh.2, mem_erase.mpr ⟨hh.1, mem_univ _⟩⟩
  have hl := single_le_sum (f := fun u => |H u e|) (fun _ _ => abs_nonneg _) hr
  rw [entry_one (h.2.1 _ _) hz] at hl
  dsimp [R] at hl
  linarith

private lemma shared_unique (h : sgInc M H) {e f : E} (hef : e ≠ f)
    {i : V} (hi : H i e ≠ 0) (hi' : H i f ≠ 0) (j : V) (hj : j ≠ i) :
    H j e = 0 ∨ H j f = 0 := by
  by_contra! hh
  have ht := (h.2.2.2 i j hj.symm).1
  rw [← add_sum_erase _ _ (mem_univ e)] at ht
  have hl := single_le_sum (f := fun g => |H i g| * |H j g|)
    (fun _ _ => by positivity) (mem_erase.mpr ⟨hef.symm, mem_univ f⟩)
  rw [entry_one (h.2.1 _ _) hi, entry_one (h.2.1 _ _) hh.1] at ht
  rw [entry_one (h.2.1 _ _) hi', entry_one (h.2.1 _ _) hh.2] at hl
  have hu : |M i j| ≤ 1 := by
    rcases h.1.2.2 i j with hw|hw|hw <;> norm_num [hw]
  linarith

private lemma line_sign (h : sgInc M H) {e f : E} (hef : e ≠ f)
    {i : V} (hi : H i e ≠ 0) (hi' : H i f ≠ 0) :
    sgLine H e f = -(H i e * H i f) := by
  rw [sgLine, of_apply, ite_eq_right hef]
  congr 1
  apply sum_eq_single i
  · intro j _ hj
    exact mul_eq_zero.mpr (shared_unique h hef hi hi' j hj)
  simp

private lemma line_abs (h : sgInc M H) : sgU (sgLine H) = sgUL H := by
  classical
  ext e f
  rcases eq_or_ne e f with rfl|hef
  · simp [sgU, sgLine, sgUL]
  by_cases hi : ∃ i, H i e ≠ 0 ∧ H i f ≠ 0
  · obtain ⟨i,hie,hif⟩ := hi
    rw [sgU, of_apply, line_sign h hef hie hif, abs_neg, abs_mul, sgUL, of_apply, ite_eq_right hef]
    symm
    apply sum_eq_single i
    · intro j _ hj
      rcases shared_unique h hef hie hif j hj with h'|h' <;> simp [h']
    simp
  have hz (i : V) : H i e * H i f = 0 := by
    by_contra hn
    exact hi ⟨i, left_ne_zero_of_mul hn, right_ne_zero_of_mul hn⟩
  have hz' (i : V) : |H i e| * |H i f| = 0 := by rw [← abs_mul, hz, abs_zero]
  simp [sgU, sgLine, sgUL, hef, hz, hz']

private lemma incident_triangle (h : sgInc M H) {i : V} {e f g : E}
    (hef : e ≠ f) (hfg : f ≠ g) (hge : g ≠ e)
    (he : H i e ≠ 0) (hf : H i f ≠ 0) (hg : H i g ≠ 0) :
    sgLine H e f * sgLine H f g * sgLine H g e = -1 := by
  rw [line_sign h hef he hf, line_sign h hfg hf hg, line_sign h hge hg he]
  calc
    _ = - ((H i e * H i e) * (H i f * H i f) * (H i g * H i g)) := by ring
    _ = _ := by
      rw [(sgAbs (h.2.1 _ _)).1, (sgAbs (h.2.1 i f)).1, (sgAbs (h.2.1 i g)).1,
        entry_one (h.2.1 _ _) he, entry_one (h.2.1 _ _) hf, entry_one (h.2.1 _ _) hg]
      norm_num

omit [DecidableEq E] in
private lemma edges_distinct {n : ℕ} (h : sgInc M H) (v : ℕ → V) (hv : sgCycle M n v)
    (e : ℕ → E) (he : ∀ j < n, H (v j) (e j) ≠ 0 ∧ H (v (j+1)) (e j) ≠ 0) :
    Set.InjOn e (Set.Iio n) := by
  have hsucc (i : ℕ) (hi : i < n) : v i ≠ v (i+1) := by
    intro h'
    exact hv.2.2.2 i hi (by rw [← h', h.1.1])
  have ordered_ne (i j : ℕ) (hi : i < j) (hj : j < n) : e i ≠ e j := by
    intro hij
    have ht := hi.trans hj
    have h1 := (he j hj).1
    have h2 := (he j hj).2
    rw [← hij] at h1 h2
    have hend {z : V} (hz : H z (e i) ≠ 0) := exactly_two h (hsucc i ht) (he i ht).1 (he i ht).2 hz
    have hij' := (hend h1).resolve_left (fun hh => hi.ne (hv.2.2.1 ht hj hh.symm))
    have heq := hv.2.2.1 hj (by change i+1 < n; omega) hij'
    have hback := (hend h2).resolve_right (fun hh => hsucc j hj (hij'.trans hh.symm))
    rcases lt_or_eq_of_le (show j+1 ≤ n by omega) with hl|hl
    · have := hv.2.2.1 hl ht hback
      omega
    · rw [hl, hv.2.1] at hback
      have := hv.2.2.1 (show 0 < n by omega) ht hback
      have := hv.1
      omega
  intro i hi j hj hij
  rcases lt_trichotomy i j with hl|hl|hl
  · exact (ordered_ne i j hl hj hij).elim
  · exact hl
  exact (ordered_ne j i hl hi hij.symm).elim

private lemma rotate_prod {n : ℕ} (g : ℕ → ℝ) (hn : g n = g 0) :
    (∏ i ∈ range n, g (i+1)) = ∏ i ∈ range n, g i := by
  cases n with
  | zero => simp
  | succ n =>
    rw [prod_range_succ, hn]
    exact (prod_range_succ' g n).symm

private lemma cycle_transfer {n : ℕ} (h : sgInc M H) (v : ℕ → V) (hv : sgCycle M n v)
    (e : ℕ → E) (he0 : e n = e 0)
    (he : ∀ j < n, H (v j) (e j) ≠ 0 ∧ H (v (j+1)) (e j) ≠ 0) :
    sgCycle (sgLine H) n e ∧ sgProd (sgLine H) n e = sgProd M n v := by
  have hi := edges_distinct h v hv e he
  have hn := hv.1
  have hs (j : ℕ) (hj : j < n) : e j ≠ e (j+1) ∧ H (v (j+1)) (e (j+1)) ≠ 0 := by
    rcases lt_or_eq_of_le (show j+1 ≤ n by omega) with hlt|heq
    · exact ⟨fun hw => (Nat.ne_of_lt (Nat.lt_succ_self j)) (hi hj hlt hw), (he _ hlt).1⟩
    rw [heq, he0, hv.2.1]
    exact ⟨fun hw => (show j ≠ 0 by omega) (hi hj (show 0 < n by omega) hw),
      (he 0 (by omega)).1⟩
  have hstep (j : ℕ) (hj : j < n) :
      sgLine H (e j) (e (j+1)) = -(H (v (j+1)) (e j) * H (v (j+1)) (e (j+1))) :=
    line_sign h (hs j hj).1 (he j hj).2 (hs j hj).2
  refine ⟨⟨hn, he0, hi, ?_⟩, ?_⟩
  · intro j hj
    rw [hstep j hj]
    exact neg_ne_zero.mpr (mul_ne_zero (he j hj).2 (hs j hj).2)
  let g (j : ℕ) := H (v j) (e j)
  let f (j : ℕ) := - H (v (j+1)) (e j)
  calc
    _ = ∏ j ∈ range n, (f j * g (j+1)) := by
      refine prod_congr rfl fun j hj => ?_
      dsimp [f, g]
      rw [hstep j (mem_range.mp hj), neg_mul]
    _ = ∏ j ∈ range n, (f j * g j) := by
      rw [prod_mul_distrib, prod_mul_distrib, rotate_prod g (by simp [g, he0, hv.2.1])]
    _ = _ := by
      refine prod_congr rfl fun j hj => ?_
      have ht := mem_range.mp hj
      have hne : v j ≠ v (j+1) := fun hh => hv.2.2.2 j ht (by rw [hh, h.1.1])
      dsimp [f, g]
      rw [neg_mul, mul_comm (H (v (j+1)) _), (h.2.2.2 _ _ hne).2 _ (he j ht).1
        (he j ht).2, neg_neg]

theorem prove_claim_60 : Audit.A3222.claim_60 := by
  intro V E v e d A H h
  exact ⟨sgLineId A H h, line_abs h, fun _ => cycle_transfer h,
    fun _ _ _ _ he hf hg h1 h2 h3 => incident_triangle h he hf hg h1 h2 h3⟩

open SimpleGraph

private def underlying {W : Type} {A : SgM W} (h : sgGraph A) : SimpleGraph W where
  Adj i j := A i j ≠ 0
  symm := ⟨by intro i j hij; rw [h.2.1 j i]; exact hij⟩
  loopless := ⟨fun i hij => hij (h.1 i)⟩

private def reachSets (G : SimpleGraph W) : Set (Set W) :=
  {S | ∃ i, S = {j | G.Reachable i j}}

private lemma reach_supp (G : SimpleGraph W) (i : W) :
    (G.connectedComponentMk i).supp = {j | G.Reachable i j} := by
  ext j
  rw [ConnectedComponent.mem_supp_iff, eq_comm, ConnectedComponent.eq]
  rfl

private lemma reach_count (G : SimpleGraph W) :
    Nat.card G.ConnectedComponent = Nat.card (reachSets G) := by
  have hm (C : G.ConnectedComponent) : C.supp ∈ reachSets G := by
    induction C using ConnectedComponent.ind with
    | h i => exact ⟨i, reach_supp G i⟩
  let F : G.ConnectedComponent → reachSets G := fun C => ⟨C.supp, hm C⟩
  apply Nat.card_congr (Equiv.ofBijective F ?_)
  refine ⟨fun a b hab => ConnectedComponent.supp_injective (congrArg Subtype.val hab), ?_⟩
  rintro ⟨S,i,hi⟩
  exact ⟨G.connectedComponentMk i, Subtype.ext ((reach_supp G i).trans hi.symm)⟩

private lemma forest_iff (G : SimpleGraph V) :
    G.edgeSet.ncard + Nat.card G.ConnectedComponent = Nat.card V ↔ G.IsAcyclic := by
  refine ⟨fun h => ?_, fun h => h.ncard_edgeSet_add_card_connectedComponent⟩
  obtain ⟨F, hf, ha, he⟩ := G.exists_isAcyclic_reachable_eq_le
  have ht : Nat.card F.ConnectedComponent = Nat.card G.ConnectedComponent := by
    rw [reach_count F, reach_count G, reachSets, reachSets, he]
  have hp := ha.ncard_edgeSet_add_card_connectedComponent
  rw [ht] at hp
  have hE : F.edgeSet.ncard = G.edgeSet.ncard := Nat.add_right_cancel (hp.trans h.symm)
  have heq := Set.eq_of_subset_of_ncard_le (edgeSet_mono hf) hE.ge
  exact (edgeSet_injective heq) ▸ ha

omit [Fintype V] in
private lemma count_components (h : sgGraph M) : Nat.card (underlying h).ConnectedComponent = sgC M := by
  rw [reach_count, reachSets, sgC]
  have he : (underlying h).Reachable =
      Relation.ReflTransGen (fun i j => M i j ≠ 0) :=
    funext fun i => funext fun j => propext (reachable_iff_reflTransGen i j)
  rw [he]
  rfl

private lemma to_simple_acyclic {W : Type} {A : SgM W} (h : sgGraph A) (ha : sgAcyclic A) :
    (underlying h).IsAcyclic := by
  intro i w hw
  have hn := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hw).2
  refine ha w.length w.getVert ⟨hn, by simp, ?_, ?_⟩
  · intro a ha' b hb hxy
    change a < w.length at ha'
    change b < w.length at hb
    exact hw.getVert_injOn' (show a ≤ w.length - 1 by omega)
      (show b ≤ w.length - 1 by omega) hxy
  · intro a ha'
    exact w.adj_getVert_succ ha'

private lemma no_cycle_in_forest {W : Type} (G : SimpleGraph W) (ha : G.IsAcyclic)
    (n : ℕ) (v : ℕ → W) (hn : 3 ≤ n) (hend : v n = v 0) (hi : Set.InjOn v (Set.Iio n))
    (hadj : ∀ i < n, G.Adj (v i) (v (i+1))) : False := by
  have h0 := hadj 0 (by omega)
  have hb := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ha h0)
  let J := G.deleteEdges {s(v 0,v 1)}
  have hstep (i : ℕ) (hl : 1 ≤ i) (hu : i < n) : J.Adj (v i) (v (i+1)) := by
    refine deleteEdges_adj.mpr ⟨hadj i hu, ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨h1,_⟩|⟨h1,h2⟩)
    · have := hi hu (show 0 < n by omega) h1
      omega
    · have := hi hu (show 1 < n by omega) h1
      have := hi (show i+1 < n by omega) (show 0 < n by omega) h2
      omega
  have hh (i : ℕ) (hl : 1 ≤ i) (hu : i ≤ n) : J.Reachable (v 1) (v i) := by
    induction i, hl using Nat.le_induction with
    | base => exact Reachable.refl _
    | succ i hl ih => exact (ih (by omega)).trans (hstep i hl hu).reachable
  have hr := hh n (by omega) le_rfl
  rw [hend] at hr
  exact hb hr.symm

omit [DecidableEq E] in
private lemma row_inc (h : sgInc M H) (i : V) : (∑ e, |H i e|) = sgDeg M i := by
  classical
  have he := congrArg (fun T : SgM V => T i i) (prove_claim_43 V E M H h)
  simp only [Matrix.mul_apply, transpose_apply, sgL, Matrix.sub_apply,
    sgD, diagonal_apply_eq, h.1.1, sub_zero] at he
  simpa only [fun e => (sgAbs (h.2.1 i e)).1] using he

omit [DecidableEq E] in
private lemma all_degrees (h : sgInc M H) : ∑ i, sgDeg M i = 2 * (Fintype.card E : ℝ) := by
  simp_rw [← row_inc h]
  rw [sum_comm]
  simp [h.2.2.1, mul_comm]

private lemma graph_size (h : sgGraph M) : sgSize M = ((underlying h).edgeSet.ncard : ℝ) := by
  classical
  let G := underlying h
  have hdeg (i : V) : sgDeg M i = (G.degree i : ℝ) := by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    rw [show ((univ.filter (G.Adj i)).card : ℝ) = ∑ _j ∈ univ.filter (G.Adj i), (1:ℝ)
      by simp]
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases he : M i j = 0
    · rw [he, abs_zero, ite_eq_right (by exact not_not.mpr he : ¬ G.Adj i j)]
    rw [ite_eq_left (show G.Adj i j from he), entry_one (h.2.2 i j) he]
  unfold sgSize
  simp_rw [hdeg]
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, edgeFinset_card, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]
  change ((2 * Fintype.card G.edgeSet : ℕ) : ℝ) / 2 = ↑(Fintype.card G.edgeSet)
  push_cast
  ring

omit [DecidableEq E] in
private lemma edge_count_eq (h : sgInc M H) : (underlying h.1).edgeSet.ncard = Fintype.card E := by
  have hh : ((underlying h.1).edgeSet.ncard : ℝ) = Fintype.card E := by
    rw [← graph_size h.1, sgSize, all_degrees h]
    ring
  exact_mod_cast hh

theorem prove_claim_75 : Audit.A3222.claim_75 := by
  intro V E v e A H _ h
  rw [← edge_count_eq h, ← count_components h.1, ← Nat.card_eq_fintype_card (α := V),
    forest_iff]
  refine ⟨fun ha n v hc => ?_, to_simple_acyclic h.1⟩
  exact no_cycle_in_forest _ ha n v hc.1 hc.2.1 hc.2.2.1 hc.2.2.2

private lemma regular_scalar [DecidableEq V] {k : ℝ} (h : sgRegular M k) :
    sgL M = k • (1 : SgM V) - M := by
  have he : sgD M = k • (1 : SgM V) := by
    ext i j
    rcases eq_or_ne i j with rfl|hne <;> simp [sgD, h _, *]
  rw [sgL, he]

private lemma regular_energy [DecidableEq V] {k : ℝ} (h : sgRegular M k) (hm : M.IsHermitian) :
    sgEnergy M = sgLE M := by
  rcases isEmpty_or_nonempty V with h0|hn
  · have hz : sgSpec M = 0 := Multiset.card_eq_zero.mp (by rw [sgCard hm]; simp)
    rw [sgEnergy, sgLE, regular_scalar h, sgRef M hm, hz]
    simp
  have hAvg : sgAvg M = k := by
    simp only [sgAvg, h _, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  rw [sgLE, sgEnergy, regular_scalar h, sgRef M hm, hAvg, Multiset.map_map]
  simp

private lemma line_regular {k : ℝ} (h : sgInc M H) (hr : sgRegular M k) :
    sgRegular (sgLine H) (2*k-2) := by
  intro e
  have had (f : E) : |sgLine H e f| =
      (∑ i, |H i e| * |H i f|) - (if e=f then 2 else 0) := by
    change sgU (sgLine H) e f = _
    rw [line_abs h, sgUL, of_apply]
    rcases eq_or_ne e f with rfl|hne
    · simp_rw [fun i => (sgAbs (h.2.1 i e)).2]
      simp [h.2.2.1]
    simp [hne]
  unfold sgDeg
  simp_rw [had]
  rw [sum_sub_distrib, sum_comm]
  simp_rw [← mul_sum, row_inc h, hr _]
  rw [← sum_mul, h.2.2.1]
  simp

private lemma comp_count_le (h : sgGraph M) : sgC M ≤ Fintype.card V := by
  rw [← count_components h, ← Nat.card_eq_fintype_card (α := V)]
  apply Nat.card_le_card_of_surjective (underlying h).connectedComponentMk
  intro c
  obtain ⟨x, hx⟩ := c.nonempty_supp
  exact ⟨x, (c.mem_supp_iff x).mp hx⟩

private lemma bal_count_le (h : sgGraph M) : sgB M ≤ Fintype.card V := by
  classical
  refine le_trans ?_ (comp_count_le h)
  unfold sgB sgC
  exact Nat.card_le_card_of_injective (fun s => ⟨s.val,s.property.1⟩) (fun x y hxy =>
    Subtype.ext (congrArg (fun s : {s : Set V // sgComp M s} => s.val) hxy))

private lemma bal_count_zero (h : sgRegular M 0) : Fintype.card V ≤ sgB M := by
  classical
  have h0 (i j : V) : M i j = 0 := by
    have he := (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun j _ => abs_nonneg (M i j))).mp (h i) j (mem_univ _)
    exact abs_eq_zero.mp he
  have hc (i : V) : sgComp M {i} := by
    refine ⟨i, ?_⟩
    ext j
    constructor
    · rintro (rfl : j = i)
      exact Relation.ReflTransGen.refl
    change Relation.ReflTransGen (fun x y => M x y ≠ 0) i j → j = i
    intro hh
    cases hh with
    | refl => rfl
    | tail _ he => exact (he (h0 _ _)).elim
  have hb (i : V) : sgBalanced (M.submatrix (Subtype.val : ({i} : Set V) → V) Subtype.val) := by
    intro n v hcycle
    exact (hcycle.2.2.2 0 (by have := hcycle.1; omega) (h0 _ _)).elim
  rw [← Nat.card_eq_fintype_card, sgB]
  exact Nat.card_le_card_of_injective (fun i => ⟨{i},hc i,hb i⟩) fun i j he =>
    Set.singleton_eq_singleton_iff.mp (congrArg Subtype.val he)

private lemma first_card (n b : ℕ) : (sgFirst (n := n) b).card = n-b := by
  calc
    _ = (range (n-b)).card := by
      refine card_bij (fun i _ => i.val) ?_ ?_ ?_
      · exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
      · exact fun _ _ _ _ hh => Fin.ext hh
      intro i hi
      have hi' := mem_range.mp hi
      exact ⟨⟨i,by omega⟩,mem_filter.mpr ⟨mem_univ _, hi'⟩,rfl⟩
    _ = n-b := card_range _

private lemma split_values {n b : ℕ} (hb : b ≤ n) (g : Fin n → ℝ)
    (hg : ∀ i : Fin n, n-b ≤ i.val → g i = 0) :
    sgValues g = (sgFirst b).val.map g + Multiset.replicate b 0 := by
  let U := univ.filter (fun i : Fin n => ¬ i.val < n-b)
  have he : (sgFirst b).val + U.val = (univ : Finset (Fin n)).val := by
    rw [sgFirst, show U = _ from rfl, filter_val, filter_val]
    exact Multiset.filter_add_not _ _
  have hU : U.val.card = b := by
    have hh := congrArg Multiset.card he
    rw [Multiset.card_add] at hh
    simp only [first_card, Finset.card_val, card_univ, Fintype.card_fin] at hh
    change U.card = b
    omega
  have hc : U.val.map g = Multiset.replicate b 0 := by
    have hm : U.val.map g = U.val.map (fun _ => (0:ℝ)) :=
      Multiset.map_congr rfl fun i hi => hg i (le_of_not_gt (mem_filter.mp (show i ∈ U from hi)).2)
    rw [hm, Multiset.map_const', hU]
  rw [sgValues, ← he, Multiset.map_add, hc]

private lemma reg_to_data [DecidableEq V] {k : ℝ} {a b : ℕ}
    {f : Fin (Fintype.card V) → ℝ} (hg : sgGraph M) (hr : sgRegular M k)
    (hd : sgRData M k a b f) (hb : b ≤ Fintype.card V) (hk : 0 < k ∨ Fintype.card V ≤ b) :
    sgLData M b ((sgFirst b).val.map (fun i => k - f i)) := by
  constructor
  · rw [regular_scalar hr, sgRef M (sgHerm hg), hd.1, sgValues, Multiset.map_map]
    exact split_values hb (fun i => k - f i) (fun i hi => sub_eq_zero.mpr ((hd.2 i).2.2 hi).symm)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
  have ht : i.val < Fintype.card V - b := (mem_filter.mp (show i ∈ sgFirst b from hi)).2
  rcases lt_or_ge i.val a with hl|hl
  · rw [(hd.2 i).1 hl]
    have hp : 0 < k := hk.resolve_right (by omega)
    linarith
  exact sub_pos.mpr ((hd.2 i).2.1 hl ht).2

private lemma regular_result [DecidableEq V] {k : ℝ} {a b : ℕ}
    {f : Fin (Fintype.card V) → ℝ} (h : sgInc M H) (hr : sgRegular M k)
    (hd : sgRData M k a b f) (hb : b ≤ Fintype.card V) (hk : 0 < k ∨ Fintype.card V ≤ b) :
    sgRegRes H k a b f := by
  obtain ⟨hle, he, _, henergy⟩ := sgLineSpectrum h (reg_to_data h.1 hr hd hb hk)
  have hreg := line_regular h hr
  have hen := regular_energy hreg (sgLinHerm H)
  rw [Multiset.map_map] at he henergy
  have h1 : (fun x : ℝ => 2-x) ∘ (fun i => k - f i) = fun i => f i - k + 2 := by
    funext i
    simp only [Function.comp_apply]
    ring
  rw [h1] at he
  refine ⟨hle, he, ?_, ?_, ?_, hen, ?_⟩
  · rw [regular_scalar hreg, sgRef _ (sgLinHerm H), he, Multiset.map_add, Multiset.map_map,
      Multiset.map_replicate]
    congr 2
    · funext i
      simp only [Function.comp_apply]
      ring
    · ring
  · intro i hi
    dsimp only
    rw [(hd.2 i).1 hi]
    constructor <;> ring
  · intro i hi
    obtain ⟨hi', hi''⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := (hd.2 i).2.1 hi'' (mem_filter.mp hi').2
    constructor
    · linarith
    refine ⟨by linarith, by linarith, by linarith⟩
  rw [← hen, henergy]
  have h2 : (fun x : ℝ => |x-2|) ∘ (fun i => k - f i) = fun i => |f i - (k-2)| := by
    funext i
    simp only [Function.comp_apply]
    rw [show k-f i-2 = k-2-f i by ring, abs_sub_comm]
  rw [h2]
  rfl

theorem prove_claim_19 : Audit.A3222.claim_19 := by
  intro V E v dv e de M H k h hr f hd
  refine regular_result h hr hd (bal_count_le h.1) ?_
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · right
    apply bal_count_zero
    simpa using hr
  exact .inl (by positivity)

theorem prove_claim_35 : Audit.A3222.claim_35 := by
  intro V E v dv e de M H k hk hp h hr f hd
  have hb := comp_count_le h.1
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨regular_result h hr hd hb (.inl hk'), ?_⟩
  intro ha
  obtain ⟨hle, he, _, _⟩ := sgLineSpectrum h (reg_to_data h.1 hr hd hb (.inl hk'))
  have hne : Fintype.card E + sgC M ≠ Fintype.card V :=
    mt (prove_claim_75 V E M H hp h).mp ha
  rw [he]
  exact Multiset.mem_add.mpr (.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))

private lemma sparse_tree (h : sgGraph M) (hlt : sgSize M < (Fintype.card V : ℝ)) :
    sgTreeComp M := by
  classical
  let G := underlying h
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hh : G.edgeSet.ncard < Nat.card V := by
    rw [graph_size h] at hlt
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast hlt
  rw [← G.sum_connectedComponent_ncard_edgeSet, ← G.sum_connectedComponent_ncard_supp] at hh
  obtain ⟨c, _, hc⟩ := exists_lt_of_sum_lt hh
  have hle := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  have hv : Nat.card ↥c = c.supp.ncard := Nat.card_coe_set_eq _
  have he : Nat.card c.toSimpleGraph.edgeSet = c.toSimpleGraph.edgeSet.ncard :=
    Nat.card_coe_set_eq _
  have ht : c.toSimpleGraph.IsTree :=
    isTree_iff_connected_and_card.mpr ⟨c.connected_toSimpleGraph, by omega⟩
  refine ⟨c.supp, ?_, ?_⟩
  · induction c using ConnectedComponent.ind with
    | h i =>
      refine ⟨i, ?_⟩
      rw [reach_supp]
      exact Set.ext fun j => reachable_iff_reflTransGen i j
  · intro k v hcyc
    exact no_cycle_in_forest _ ht.isAcyclic k v hcyc.1 hcyc.2.1 hcyc.2.2.1 hcyc.2.2.2

private lemma avg_size [Nonempty V] (M : SgM V) :
    sgSize M = (Fintype.card V : ℝ) * sgAvg M / 2 := by
  rw [sgAvg, sgSize, mul_div_cancel₀ _ (by positivity : (Fintype.card V : ℝ) ≠ 0)]

private lemma avg_low [Nonempty V] (M : SgM V) :
    sgSize M < (Fintype.card V : ℝ) ↔ sgAvg M < 2 := by
  rw [avg_size, div_lt_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact mul_lt_mul_iff_right₀ (by positivity : 0 < (Fintype.card V : ℝ))

private lemma no_isolate [Nonempty V] (h : sgGraph M) (hi : ¬sgIsolated M) :
    1 ≤ sgAvg M := by
  have hd (i : V) : 1 ≤ sgDeg M i := by
    obtain ⟨j,hj⟩ := not_forall.mp (show ¬∀ j, M i j = 0 from fun hw => hi ⟨i,hw⟩)
    rw [← entry_one (h.2.2 _ _) hj]
    exact single_le_sum (f := fun j => |M i j|) (fun _ _ => abs_nonneg _) (mem_univ _)
  rw [sgAvg, le_div_iff₀ (by positivity : 0 < (Fintype.card V : ℝ))]
  simpa using sum_le_sum (s := univ) (fun i _ => hd i)

omit [Fintype V] in
private lemma regular_description (h : sgGraph M) : rdGraph M :=
  ⟨h.1,h.2.1,fun i j hn => (h.2.2 i j).resolve_left hn⟩

variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {P : ∀ i, SgM (X i)}

private lemma cart_eq (h : ∀ i, sgGraph (P i)) : sgCP P = rdNE P (rdCart I) := by
  have g := fun i => regular_description (h i)
  rw [rdNE_sum g, rdCart_mat]
  ext u v
  rw [sgCP, Matrix.of_apply, Matrix.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [rdTM, rdTensor, Matrix.of_apply]
  split
  · rename_i he
    rw [prod_eq_single i]
    · simp [rdUnit]
    · intro j _ hj
      simp [rdUnit, hj]
      rw [he j hj, Matrix.one_apply_eq]
    simp
  · rename_i he
    push Not at he
    obtain ⟨j,hj,hne⟩ := he
    symm
    exact prod_eq_zero (mem_univ j) (by simp [rdUnit,hj,hne])

private lemma cart_graph (h : ∀ i, sgGraph (P i)) : sgGraph (sgCP P) := by
  rw [cart_eq h]
  have hg := rdNE_graph (fun i => regular_description (h i)) (rdCart_basis I)
  exact ⟨hg.diag, hg.sym, fun i j => or_iff_not_imp_left.mpr (hg.sign i j)⟩

private lemma cart_avg [∀ i, Nonempty (X i)] (h : ∀ i, sgGraph (P i)) :
    sgAvg (sgCP P) = ∑ i, sgAvg (P i) := by
  rw [cart_eq h]
  exact rdCart_avg fun i => regular_description (h i)

theorem prove_claim_64 : Audit.A3222.claim_64 := by
  intro I iF iN iD X xF xN xD P h G hlt
  have hh := (avg_low G).mp hlt
  change sgAvg (sgCP P) < 2 at hh
  rw [cart_avg h] at hh
  have hn (i : I) : 0 ≤ sgAvg (P i) :=
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have ht (i : I) : sgTreeComp (P i) := by
    apply sparse_tree (h i)
    apply (avg_low _).mpr
    exact lt_of_le_of_lt (single_le_sum (fun i _ => hn i) (mem_univ _)) hh
  refine ⟨sparse_tree (cart_graph h) hlt, ?_⟩
  by_cases hall : ∀ i, sgIsolated (P i)
  · obtain ⟨i⟩ := iN
    exact ⟨i, ht i, fun j _ => hall j⟩
  obtain ⟨i, hi⟩ := not_forall.mp hall
  refine ⟨i, ht i, fun j hj => ?_⟩
  by_contra hni
  rw [← add_sum_erase _ _ (mem_univ i)] at hh
  have hl := single_le_sum (f := fun i => sgAvg (P i)) (fun i _ => hn i)
    (mem_erase.mpr ⟨hj, mem_univ j⟩)
  linarith [no_isolate (h i) hi, no_isolate (h j) hni]

private lemma split_walk {W : Type} (A : SgM W) (a b : ℕ) (v : ℕ → W) :
    sgProd A (a+b) v = sgProd A a v * sgProd A b (fun i => v (a+i)) := by
  simp only [sgProd, prod_range_add, Nat.add_assoc]

private lemma closed_product {W : Type} {A : SgM W} (h : sgGraph A) (hb : sgBalanced A)
    (l : ℕ) (v : ℕ → W) (hc : v l = v 0) (he : ∀ i < l, A (v i) (v (i+1)) ≠ 0) :
    sgProd A l v = 1 := by
  induction l using Nat.strong_induction_on generalizing v with
  | ind l ih =>
    by_cases hin : Set.InjOn v (Set.Iio l)
    · rcases le_or_gt 3 l with hl|hl
      · exact hb l v ⟨hl, hc, hin, he⟩
      interval_cases l
      · simp [sgProd]
      · exact (he 0 (by decide) (by rw [show 0+1=1 from rfl, hc,h.1])).elim
      have h1 := (regular_description h).sign _ _ (he 0 (by decide))
      norm_num [sgProd, prod_range_succ, hc, h.2.1 (v 1) (v 0), h1.sq]
    obtain ⟨i,j,hi,hij,hj,hij'⟩ :
        ∃ i j : ℕ, i < l ∧ i < j ∧ j < l ∧ v i = v j := by
      unfold Set.InjOn at hin
      push Not at hin
      obtain ⟨x,hx,y,hy,heq,hne⟩ := hin
      rcases lt_or_gt_of_ne hne with hlt|hlt
      · exact ⟨x,y,hx,hlt,hy,heq⟩
      exact ⟨y,x,hy,hlt,hx,heq.symm⟩
    let w (k : ℕ) := if k < i then v k else v (j+(k-i))
    have head (k : ℕ) (hk : k ≤ i) : w k = v k := by
      rcases hk.eq_or_lt with rfl|hlt
      · simp [w, hij']
      simp [w, hlt]
    have tail (k : ℕ) : w (i+k) = v (j+k) := by simp [w]
    have hmid : sgProd A (j-i) (fun k => v (i+k)) = 1 := by
      refine ih (j-i) (by omega) _ ?_ ?_
      · simp [Nat.add_sub_of_le hij.le, hij']
      intro k hk
      exact he (i+k) (by omega)
    have hrest : sgProd A (i+(l-j)) w = 1 := by
      refine ih _ (by omega) w ?_ ?_
      · rw [head 0 (Nat.zero_le _), tail, Nat.add_sub_of_le hj.le, hc]
      intro k hk
      rcases lt_or_ge k i with hk'|hk'
      · rw [head k hk'.le, head (k+1) hk']
        exact he k (by omega)
      obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hk'
      rw [tail, Nat.add_assoc, tail]
      exact he (j+s) (by omega)
    have hp : sgProd A i w = sgProd A i v := by
      refine prod_congr rfl fun k hk => ?_
      have hl := mem_range.mp hk
      rw [head k hl.le, head (k+1) hl]
    rw [split_walk, hp, show (fun k => w (i+k)) = (fun k => v (j+k)) from funext tail] at hrest
    have hh : sgProd A j v = sgProd A i v := by
      conv_lhs => rw [← Nat.add_sub_of_le hij.le, split_walk, hmid, mul_one]
    conv_lhs => rw [← Nat.add_sub_of_le hj.le, split_walk, hh]
    exact hrest

private lemma graph_bal {W : Type} {A : SgM W} (h : sgGraph A) (hb : sgBalanced A) :
    rdBal A := by
  have sequence {x y : W} {n k : ℕ} {t : ℝ} (hw : rdWalk A x y n k t) :
      ∃ v : ℕ → W, v 0 = x ∧ v n = y ∧ (∀ i < n, A (v i) (v (i+1)) ≠ 0) ∧
        sgProd A n v = t := by
    induction hw with
    | stop x => exact ⟨fun _ => x, rfl, rfl, by simp, by simp [sgProd]⟩
    | @step x y z m k t e p ih =>
      obtain ⟨u, hu, hend, he, hp⟩ := ih
      let v (i : ℕ) := if i = 0 then x else u (i-1)
      have hv (i : ℕ) : v (i+1) = u i := by simp [v]
      refine ⟨v, by simp [v], (hv m).trans hend, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simpa [v, hu] using e
        | succ i => rw [hv,hv]; exact he i (by omega)
      rw [sgProd, prod_range_succ']
      simp only [hv, show v 0 = x by simp [v], hu]
      rw [mul_comm]
      exact congrArg (A x y * ·) hp
  intro x n k t hw
  obtain ⟨v,h0,hn,he,hp⟩ := sequence hw
  exact hp.symm.trans (closed_product h hb n v (hn.trans h0.symm) he)

omit [Fintype V] in
private lemma reach_eq_walk (M : SgM V) (x : V) :
    {y | Relation.ReflTransGen (fun v w => M v w ≠ 0) x y} = rdComp M x := by
  ext y
  change Relation.ReflTransGen (fun v w => M v w ≠ 0) x y ↔ _
  constructor
  · intro hp
    induction hp with
    | refl => exact rdRefl _ _
    | tail _ he ih =>
      obtain ⟨n,k,t,w⟩ := ih
      exact ⟨_,_,_,w.append (rdOne he)⟩
  rintro ⟨n,k,t,w⟩
  induction w with
  | stop => exact .refl
  | step he _ ih => exact .head he ih

private lemma local_balanced (h : sgGraph M) (x : V) :
    rdLocal M x ↔ sgBalanced (M.submatrix (Subtype.val : rdComp M x → V) Subtype.val) := by
  classical
  let S := rdComp M x
  let B : SgM S := M.submatrix Subtype.val Subtype.val
  have hg : sgGraph B := ⟨fun i => h.1 i.val, fun i j => h.2.1 i.val j.val,
    fun i j => h.2.2 i.val j.val⟩
  have hloc (hl : rdLocal M x) (i : S) : rdLocal M i.val := by
    have hh : Relation.ReflTransGen (fun v w => M v w ≠ 0) x i.val := by
      change i.val ∈ {y | Relation.ReflTransGen (fun v w => M v w ≠ 0) x y}
      rw [reach_eq_walk]
      exact i.property
    generalize i.val = y at hh ⊢
    induction hh with
    | refl => exact hl
    | tail _ he ih => exact ih.advance (regular_description h) he
  constructor
  · intro hl
    have hb : rdBal B := by
      intro i n k t p
      exact hloc hl i _ _ _ (p.embed Subtype.val M (by intros; rfl))
    obtain ⟨f,hf⟩ := hb.labels (regular_description hg)
    exact via_label hf
  intro hb
  have hB : rdBal B := graph_bal hg hb
  have lift {i j : V} {n k : ℕ} {t : ℝ} (p : rdWalk M i j n k t) (hi : i ∈ S) :
      ∃ hj : j ∈ S, rdWalk B ⟨i,hi⟩ ⟨j,hj⟩ n k t := by
    induction p with
    | stop i => exact ⟨hi, rdWalk.stop _⟩
    | @step a b c m k t he p ih =>
      have hm : b ∈ S := by
        obtain ⟨_,_,_,q⟩ := hi
        exact ⟨_,_,_,q.append (rdOne he)⟩
      obtain ⟨hc,wp⟩ := ih hm
      exact ⟨hc, rdWalk.step (x := (⟨a,hi⟩ : S)) he wp⟩
  intro n k t p
  obtain ⟨h',wp⟩ := lift p (rdRefl _ _)
  exact hB _ _ _ _ wp

private lemma same_count (h : sgGraph M) : sgB M = rdB M := by
  have hh : {s : Set V | sgComp M s ∧ sgBalanced
      (M.submatrix (Subtype.val : s → V) Subtype.val)} = rdSets M (rdLocal M) := by
    ext s
    constructor
    · rintro ⟨⟨x,hx⟩,hb⟩
      rw [reach_eq_walk] at hx
      subst s
      exact ⟨x,(local_balanced h x).mpr hb,rfl⟩
    rintro ⟨x,hl,rfl⟩
    exact ⟨⟨x,(reach_eq_walk M x).symm⟩,(local_balanced h x).mp hl⟩
  rw [rdB, ← hh]
  rfl

private lemma spec_similar [DecidableEq V] (h : M.IsHermitian) :
    rdSimilar (diagonal h.eigenvalues) M := by
  let u := h.eigenvectorUnitary
  refine ⟨u.val,star u.val,u.property.2,u.property.1,?_⟩
  have he := h.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at he
  exact he.symm

private lemma values_spec [DecidableEq V] {f : V → ℝ} (h : M.IsHermitian)
    (he : sgSpec M = sgValues f) : rdSpec M f := by
  have hp : M.charpoly = (diagonal f).charpoly := by
    rw [h.splits_charpoly.eq_prod_roots_of_monic M.charpoly_monic, Matrix.charpoly_diagonal]
    unfold sgSpec sgValues at he
    rw [he, Multiset.map_map]
    rfl
  have hh := (h.eigenvalues_eq_eigenvalues_iff (isHermitian_diagonal f)).mpr hp
  have had := spec_similar h
  rw [hh] at had
  exact had.sym.trans (spec_similar (isHermitian_diagonal f))

private lemma spec_values [DecidableEq V] {f : V → ℝ} (he : rdSpec M f) :
    sgSpec M = sgValues f := by
  obtain ⟨U,W,_,hwu,hd⟩ := he
  have hp : M.charpoly = (diagonal f).charpoly := by
    rw [← hd, charpoly_mul_comm, ← Matrix.mul_assoc, hwu, Matrix.one_mul]
  rw [sgSpec, hp, Matrix.charpoly_diagonal]
  have hh := Polynomial.roots_multiset_prod_X_sub_C (univ.val.map f)
  rw [Multiset.map_map] at hh
  exact hh

private lemma cart_spectrum [Nonempty I] [∀ i, Nonempty (X i)]
    (h : ∀ i, sgGraph (P i)) (f : ∀ i, X i → ℝ)
    (he : ∀ i, sgSpec (sgL (P i)) = sgValues (f i)) :
    sgSpec (sgL (sgCP P)) = sgValues (fun v : ∀ i, X i => ∑ i, f i (v i)) := by
  rw [cart_eq h]
  apply spec_values
  exact (prove_claim_16 I X P (fun i => regular_description (h i))).2 f
    (fun i => values_spec (prove_claim_44 _ _ (h i)).1 (he i))

private lemma zero_count [DecidableEq V] (h : sgGraph M) :
    (sgSpec (sgL M)).count 0 = sgB M := by
  classical
  have hg := regular_description h
  obtain ⟨E,inst,l,r,H,hH⟩ := rdFiniteInc hg
  have hr : (sgL M).rank = Fintype.card V - sgB M := by
    rw [same_count h]
    exact (prove_claim_2 V E M l r H hg hH).2.1
  have hs := (prove_claim_44 V M h).1
  let g := hs.eigenvalues
  have ht : (sgSpec (sgL M)).count 0 = (univ.filter fun i => g i = 0).card := by
    have hw : sgSpec (sgL M) = univ.val.map g := hs.roots_charpoly_eq_eigenvalues
    rw [hw, Multiset.count_map]
    simp [eq_comm, filter_val, card_def]
  have hne : (sgL M).rank = (univ.filter fun i => g i ≠ 0).card := by
    rw [hs.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hsum := card_filter_add_card_filter_not (s := univ) (fun i => g i = 0)
  rw [card_univ] at hsum
  have hb := bal_count_le h
  have harg : (sgSpec (sgL M)).count 0 + (sgL M).rank = Fintype.card V := by
    rw [ht, hne]
    exact hsum
  rw [hr] at harg
  omega

private lemma lap_nonneg [DecidableEq V] (h : sgGraph M) {y : V → ℝ}
    (he : sgSpec (sgL M) = sgValues y) (v : V) : 0 ≤ y v := by
  have hh := prove_claim_44 _ _ h
  have hx : y v ∈ sgSpec (sgL M) := by
    rw [he, sgValues]
    exact Multiset.mem_map.mpr ⟨v, mem_univ _, rfl⟩
  have hs : sgSpec (sgL M) = univ.val.map hh.1.eigenvalues :=
    hh.1.roots_charpoly_eq_eigenvalues
  rw [hs] at hx
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp hx
  exact hi ▸ hh.eigenvalues_nonneg i

private lemma gram_values [DecidableEq V] (h : sgInc M H)
    {y : V → ℝ} (hy : sgSpec (sgL M) = sgValues y) :
    Multiset.replicate (Fintype.card E) 2 + sgValues (fun i => 2-y i) =
      Multiset.replicate (Fintype.card V) 2 + sgSpec (sgLine H) := by
  have he := congrArg (Multiset.map (fun x : ℝ => 2-x)) (sgGram M H h)
  rw [hy, Multiset.map_add, Multiset.map_add, Multiset.map_replicate,
    Multiset.map_replicate, sub_zero, ← sgRef _ (sgHt H), ← sgLineId M H h] at he
  simp only [sgValues, Multiset.map_map] at he
  exact he

private lemma trim_extras {A B : Multiset ℝ} {m n : ℕ}
    (h : Multiset.replicate m 2 + A = Multiset.replicate n 2 + B) :
    B + Multiset.replicate (n-m) 2 = A + Multiset.replicate (m-n) 2 := by
  rcases le_total n m with hnm|hmn
  · have he : Multiset.replicate m (2:ℝ) =
        Multiset.replicate n 2 + Multiset.replicate (m-n) 2 := by
      rw [← Multiset.replicate_add, Nat.add_sub_of_le hnm]
    rw [he, add_assoc, add_left_cancel_iff] at h
    rw [Nat.sub_eq_zero_of_le hnm, Multiset.replicate_zero, add_zero, ← h, add_comm]
  have he : Multiset.replicate n (2:ℝ) =
      Multiset.replicate m 2 + Multiset.replicate (n-m) 2 := by
    rw [← Multiset.replicate_add, Nat.add_sub_of_le hmn]
  rw [he, add_assoc, add_left_cancel_iff] at h
  rw [Nat.sub_eq_zero_of_le hmn, Multiset.replicate_zero, add_zero, h, add_comm]

private lemma energy_extras [DecidableEq V] (h : sgInc M H)
    {y : V → ℝ} (hy : sgSpec (sgL M) = sgValues y) :
    sgEnergy (sgLine H) = (∑ v, |y v - 2|) + 2*((Fintype.card E : ℝ) - Fintype.card V) := by
  have he := congrArg (fun s : Multiset ℝ => (s.map (fun x => |x|)).sum) (gram_values h hy)
  have hsum : ((sgValues (fun v => 2-y v)).map (fun x => |x|)).sum = ∑ v, |y v - 2| := by
    rw [sgValues, Multiset.map_map]
    have hf : (fun x : ℝ => |x|) ∘ (fun v => 2-y v) = fun v => |y v-2| :=
      funext fun v => abs_sub_comm _ _
    rw [hf]
    rfl
  simp only [Multiset.map_add, Multiset.sum_add, hsum, Multiset.map_replicate,
    Multiset.sum_replicate, nsmul_eq_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  unfold sgEnergy
  linarith

theorem prove_claim_20 : Audit.A3222.claim_20 := by
  intro I iF iN iD X xF xN xD P f h he G n y
  have hg : sgGraph G := cart_graph h
  have hy : sgSpec (sgL G) = sgValues y := cart_spectrum h f he
  refine ⟨Fintype.card_pi, cart_avg h, avg_size G, ?_, ?_, ?_, ?_⟩
  · rw [same_count hg]
    change rdB (sgCP P) = _
    rw [cart_eq h, prove_claim_14 I X P (fun i => regular_description (h i))]
    exact prod_congr rfl fun i _ => (same_count (h i)).symm
  · rw [← zero_count hg, hy, sgValues, sgValues, Multiset.count_map, Multiset.count_map]
    have hh : (fun u => (2:ℝ) = 2 - y u) = (fun u => 0 = y u) := by
      funext u
      apply propext
      constructor <;> intro h' <;> linarith
    simp only [hh]
  · intro v hv
    have hn := lap_nonneg hg hy v
    exact lt_of_le_of_ne (sub_le_self _ hn) hv
  intro E eF eD H hH m
  refine ⟨?_, trim_extras (gram_values hH hy), energy_extras hH hy⟩
  have hh : (m:ℝ) = n * sgAvg G / 2 := by
    rw [← avg_size, sgSize, all_degrees hH]
    dsimp [m]
    ring
  rw [hh]
  ring

end Sub.S8040
