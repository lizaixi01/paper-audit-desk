import Mathlib
import Audit.A8447

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10348

open Audit.A8447
open MvPolynomial MonomialOrder Finset
open scoped Classical

variable {n t : ℕ} {K : Type} [Field K]
variable {S D : Fin n → Finset K} {P Q : Poly n K}
abbrev Expn (n : ℕ) := Fin n →₀ ℕ
noncomputable def gen (S : Fin n → Finset K) (q : Indices n t) :=
  ∏ j, axis S (q.val j)
noncomputable def part (S : Fin n → Finset K) (e : Expn n) :=
  ∏ i, axis S i ^ e i

theorem axisMonic (S : Fin n → Finset K) (i : Fin n) : degLex.Monic (axis S i) := by
  exact MonomialOrder.Monic.prod fun s _ => degLex.monic_X_sub_C i s

theorem axisDeg (S : Fin n → Finset K) (i : Fin n) :
    degLex.degree (axis S i) = Finsupp.single i (S i).card := by
  unfold axis
  rw [degLex.degree_prod_of_regular]
  · simp [degLex.degree_X_sub_C]
  intro r _
  rw [degLex.monic_X_sub_C]
  exact isRegular_one

theorem axesTotal {ι : Type} (T : Finset ι) (w : ι → Fin n) (S : Fin n → Finset K) :
    (∏ j ∈ T, axis S (w j)).totalDegree = ∑ j ∈ T, (S (w j)).card := by
  rw [← degree_degLexDegree, degLex.degree_prod fun j _ => (axisMonic S (w j)).ne_zero]
  simp [map_sum, axisDeg, Finsupp.degree_single]

theorem axesNonzero {ι : Type} (T : Finset ι) (w : ι → Fin n) (S : Fin n → Finset K) :
    (∏ j ∈ T, axis S (w j)) ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ => (axisMonic S (w j)).ne_zero

theorem groupAxes {l : ℕ} (S : Fin n → Finset K) (w : Fin l → Fin n) :
    ∃ e : Expn n, e.degree = l ∧ part S e = ∏ j, axis S (w j) := by
  induction l with
  | zero => exact ⟨0, by simp [part]⟩
  | succ l ih =>
    obtain ⟨e, he, hp⟩ := ih (fun j => w j.succ)
    refine ⟨Finsupp.single (w 0) 1 + e, by simp [he, add_comm], ?_⟩
    rw [Fin.prod_univ_succ, ← hp]
    simp only [part, Finsupp.add_apply, pow_add, prod_mul_distrib]
    simp [Finsupp.single_apply, apply_ite]

-- The first sum is indexed by sorted words of length t. The second
-- collects shorter words by their exponent vector after division.
def Expansion (S : Fin n → Finset K) (t B : ℕ) (P : Poly n K) : Prop :=
  ∃ (h : Indices n t → Poly n K) (r : Expn n →₀ Poly n K),
    P = (∑ q, gen S q * h q) + Finsupp.linearCombination _ (part S) r ∧
    (∀ q, (gen S q * h q).totalDegree ≤ B) ∧
    (∀ e ∈ r.support, e.degree < t) ∧
    (∀ e i, (r e).degreeOf i < (S i).card)

variable {B : ℕ}

theorem expansionZero (hs : ∀ i, 0 < (S i).card) (t B : ℕ) :
    Expansion S t B 0 := by
  exact ⟨0, 0, by simp [hs]⟩

theorem expansionAdd (p : Expansion S t B P) (q : Expansion S t B Q) :
    Expansion S t B (P + Q) := by
  obtain ⟨h, r, rfl, b, l, d⟩ := p
  obtain ⟨h', r', rfl, b', l', d'⟩ := q
  refine ⟨h+h',r+r',?_,?_,?_,?_⟩
  · simp only [Pi.add_apply, mul_add, sum_add_distrib, map_add]
    exact add_add_add_comm ..
  · intro i
    rw [Pi.add_apply, mul_add]
    exact (totalDegree_add ..).trans (max_le (b i) (b' i))
  · intro e m
    exact (mem_union.mp (Finsupp.support_add m)).elim (l e) (l' e)
  intro e i
  rw [Finsupp.add_apply]
  exact (degreeOf_add_le ..).trans_lt (max_lt (d e i) (d' e i))

theorem expansionSum {ι : Type} {T : Finset ι} {f : ι → Poly n K}
    (hs : ∀ i, 0 < (S i).card) (p : ∀ i ∈ T, Expansion S t B (f i)) :
    Expansion S t B (∑ i ∈ T, f i) := by
  induction T using Finset.induction_on with
  | empty => simpa using expansionZero hs t B
  | @insert i T m ih =>
    rw [sum_insert m]
    exact expansionAdd (p i (mem_insert_self ..))
      (ih fun j hj => p j (mem_insert_of_mem hj))

theorem expandWord (hs : ∀ i, 0 < (S i).card) (k : ℕ) {l : ℕ} (w : Fin l → Fin n)
    (hk : l + k = t) (P : Poly n K)
    (hB : (∏ j, axis S (w j)).totalDegree + P.totalDegree ≤ B) :
    Expansion S t B ((∏ j, axis S (w j)) * P) := by
  induction k generalizing l P with
  | zero =>
    rw [Nat.add_zero] at hk
    subst t
    let q : Indices n l := ⟨w ∘ Tuple.sort w, Tuple.monotone_sort w⟩
    have e : gen S q = ∏ j, axis S (w j) :=
      Equiv.prod_comp (Tuple.sort w) (fun j => axis S (w j))
    refine ⟨fun p => if q=p then P else 0, 0, ?_, ?_, by simp, by simp [hs]⟩
    · simp [mul_ite,e]
    intro p
    by_cases u : q=p
    · subst p
      simp only [ite_true,e]
      exact (totalDegree_mul ..).trans hB
    simp [u]
  | succ k ih =>
    obtain ⟨g, r, hg, b, d⟩ := degLex.div (b:=axis S)
      (fun i => by rw [(axisMonic S i).leadingCoeff_eq_one]; exact isUnit_one) P
    rw [hg, mul_add]
    apply expansionAdd
    · rw [Finsupp.linearCombination_apply,Finsupp.sum,Finset.mul_sum]
      apply expansionSum hs
      intro i _
      by_cases z : g i = 0
      · simpa [z] using expansionZero hs t B
      let v : Fin (l+1) → Fin n := Fin.cons i w
      have e : (∏ j, axis S (v j)) = axis S i * ∏ j, axis S (w j) := by
        rw [Fin.prod_univ_succ]
        simp [v]
      rw [smul_eq_mul, show (∏ j, axis S (w j)) * (g i * axis S i) =
          (∏ j, axis S (v j)) * g i by rw [e]; ring]
      apply ih v (by omega)
      have b' := degLex_totalDegree_monotone (b i)
      rw [totalDegree_mul_of_isDomain (axisMonic S i).ne_zero z] at b'
      rw [e, totalDegree_mul_of_isDomain (axisMonic S i).ne_zero (axesNonzero _ _ S)]
      omega
    obtain ⟨e,le,pe⟩ := groupAxes S w
    refine ⟨0, Finsupp.single e r, ?_, by simp, ?_, ?_⟩
    · simp [Finsupp.linearCombination_single,smul_eq_mul,pe,mul_comm]
    · intro m hm
      by_cases h : e=m
      · subst m
        omega
      simp [Finsupp.mem_support_iff,h] at hm
    intro m i
    by_cases h : e=m
    · subst m
      rw [Finsupp.single_eq_same,degreeOf_eq_sup,Finset.sup_lt_iff (hs i)]
      intro a ha
      exact lt_of_not_ge fun hi => d a ha i ((axisDeg S i).symm ▸ Finsupp.single_le_iff.mpr hi)
    simp [h,hs]


-- Substitution of one coordinate does not increase any individual degree.
noncomputable def atCoord (i : Fin n) (s : K) : Poly n K →ₐ[K] Poly n K :=
  bind₁ (fun j => if j=i then C s else X j)

theorem degreeAtCoord (i j : Fin n) (s : K) (P : Poly n K) :
    (atCoord i s P).degreeOf j ≤ P.degreeOf j := by
  have hd (k : Fin n) : (atCoord i s (X k)).degreeOf j ≤ if j=k then 1 else 0 := by
    simp only [atCoord,bind₁_X_right]
    split
    · simp
    by_cases h : j=k
    · simp [h]
    simp [h,degreeOf_X_of_ne h]
  conv_lhs => rw [P.as_sum, map_sum]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le ?_)
  intro e he
  rw [monomial_eq,Finsupp.prod_pow,map_mul,map_prod]
  apply (degreeOf_mul_le ..).trans
  rw [show atCoord i s (C (P.coeff e)) = C (P.coeff e) from bind₁_C_right ..,
    degreeOf_C,zero_add]
  apply (degreeOf_prod_le ..).trans
  calc
    _ ≤ ∑ k, e k * (if j=k then 1 else 0) := by
      refine sum_le_sum fun k _ => ?_
      rw [map_pow]
      exact (degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (hd k))
    _ = e j := by simp [mul_ite]
    _ ≤ P.degreeOf j := degreeOf_le_iff.mp le_rfl e he

theorem evalAtCoord (i : Fin n) (s : K) (x : Fin n → K) (P : Poly n K) :
    eval x (atCoord i s P) = eval (Function.update x i s) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [atCoord]
  | add P Q hp hq => simp [hp,hq]
  | mul_X P j hp =>
    rw [map_mul,map_mul,hp,map_mul]
    by_cases h : j=i <;> simp [atCoord,h]

theorem atCoordSub (i : Fin n) (s : K) (P : Poly n K) :
    X i-C s ∣ P-atCoord i s P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [atCoord]
  | add P Q hp hq =>
    rw [map_add,show P+Q-(atCoord i s P+atCoord i s Q)=
      (P-atCoord i s P)+(Q-atCoord i s Q) by ring]
    exact dvd_add hp hq
  | mul_X P j hp =>
    have d : X i-C s ∣ X j - atCoord i s (X j) := by
      by_cases h : j=i <;> simp [atCoord,h]
    rw [map_mul,show P*X j-atCoord i s P*atCoord i s (X j)=
      (P-atCoord i s P)*X j+atCoord i s P*(X j-atCoord i s (X j)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right d _)

theorem dvdCoord (i : Fin n) (s : K) (P : Poly n K) :
    X i-C s ∣ P ↔ atCoord i s P = 0 := by
  constructor
  · rintro ⟨Q,rfl⟩
    simp [atCoord]
  intro h
  simpa [h] using atCoordSub i s P

theorem sliceDvd (i : Fin n) (s : K) (hs : s ∈ S i)
    (hd : ∀ j, P.degreeOf j < (S j).card)
    (hv : ∀ x : Fin n → K, (∀ j, x j ∈ S j) → x i=s → eval x P=0) :
    X i-C s ∣ P := by
  rw [dvdCoord]
  apply eq_zero_of_eval_zero_at_prod_finset _ S (fun j => (degreeAtCoord ..).trans_lt (hd j))
  intro x hx
  rw [evalAtCoord]
  refine hv _ ?_ (by simp)
  intro j
  by_cases h : j=i <;> simp [h, hs, hx]

-- Distinct linear factors stay nonzero on each other's slices.
theorem factorsDvd (U : Fin n → Finset K) (P : Poly n K)
    (hd : ∀ i, ∀ s ∈ U i, X i-C s ∣ P) : (∏ i, axis U i) ∣ P := by
  have join (i : Fin n) (T : Finset K) (Q : Poly n K)
      (h : ∀ s ∈ T, X i-C s ∣ Q) : (∏ s ∈ T, (X i-C s)) ∣ Q := by
    induction T using Finset.induction_on generalizing Q with
    | empty => simp
    | @insert a T m ih =>
      obtain ⟨R,rfl⟩ := h a (mem_insert_self ..)
      rw [prod_insert m]
      apply mul_dvd_mul_left
      apply ih
      intro s hs
      have u := (dvdCoord i s _).mp (h s (mem_insert_of_mem hs))
      rw [map_mul] at u
      have v : atCoord i s (X i-C a) ≠ 0 := by
        have ne : s ≠ a := by rintro rfl; exact m hs
        simp [atCoord,sub_eq_zero,ne]
      exact (dvdCoord ..).mpr ((mul_eq_zero.mp u).resolve_left v)
  suffices ∀ T : Finset (Fin n), ∀ Q : Poly n K,
      (∀ i ∈ T, ∀ s ∈ U i, X i-C s ∣ Q) → (∏ i ∈ T, axis U i) ∣ Q from
    this _ _ (fun i _ => hd i)
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T m ih =>
    intro Q h
    obtain ⟨R,rfl⟩ := join i (U i) Q (h i (mem_insert_self ..))
    rw [prod_insert m]
    apply mul_dvd_mul_left
    apply ih
    intro j hj s hs
    have u := (dvdCoord j s _).mp (h j (mem_insert_of_mem hj) s hs)
    rw [map_mul] at u
    have v : atCoord j s (axis U i) ≠ 0 := by
      have ne : i ≠ j := by rintro rfl; exact m hj
      simpa [atCoord,axis,ne] using (axisMonic U i).ne_zero
    exact (dvdCoord ..).mpr ((mul_eq_zero.mp u).resolve_left v)


noncomputable def shiftGrid (x : Fin n → K) : Poly n K →ₐ[K] Poly n K :=
  bind₁ (fun i => X i + C (x i))

theorem shiftConstant (x : Fin n → K) (P : Poly n K) :
    constantCoeff (shiftGrid x P) = eval x P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [shiftGrid]
  | add P Q hp hq => simp [hp,hq]
  | mul_X P i hp =>
    rw [map_mul,map_mul,hp,map_mul]
    simp [shiftGrid]

-- At a grid point each univariate factor has a simple zero.
theorem shiftAxis {x : Fin n → K} (hx : ∀ i, x i ∈ S i) (i : Fin n) :
    ∃ Q : Poly n K, shiftGrid x (axis S i) = X i * Q ∧ constantCoeff Q ≠ 0 := by
  let Q : Poly n K := ∏ s ∈ (S i).erase (x i), (X i+C (x i)-C s)
  refine ⟨Q,?_,?_⟩
  · unfold axis
    rw [← mul_prod_erase _ _ (hx i)]
    simp [shiftGrid,Q]
  unfold Q
  rw [map_prod]
  refine prod_ne_zero_iff.mpr fun s hs => ?_
  simp [sub_eq_zero, (mem_erase.mp hs).1.symm]

theorem shiftPart {x : Fin n → K} (hx : ∀ i, x i ∈ S i) (e : Expn n) :
    ∃ Q : Poly n K, shiftGrid x (part S e) = monomial e 1 * Q ∧ constantCoeff Q ≠ 0 := by
  choose a ha hn using shiftAxis hx
  refine ⟨∏ i, a i ^ e i, ?_, ?_⟩
  · simp only [part,map_prod,map_pow,ha,mul_pow,prod_mul_distrib]
    rw [monomial_eq, Finsupp.prod_pow,map_one,one_mul]
  simp only [map_prod,map_pow]
  exact prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hn i)

theorem shiftAbsent {x : Fin n → K} (hx : ∀ i, x i ∈ S i) (P : Poly n K)
    {d e : Expn n} (hne : ¬d ≤ e) :
    (shiftGrid x (P * part S d)).coeff e = 0 := by
  obtain ⟨Q,hQ,_⟩ := shiftPart hx d
  rw [mul_comm,map_mul,hQ,mul_assoc,coeff_monomial_mul',ite_eq_right hne]

theorem shiftDiagonal {x : Fin n → K} (hx : ∀ i, x i ∈ S i) (P : Poly n K) (e : Expn n)
    (h : (shiftGrid x (P * part S e)).coeff e = 0) : eval x P = 0 := by
  obtain ⟨Q,hQ,hn⟩ := shiftPart hx e
  rw [mul_comm,map_mul,hQ,mul_assoc,coeff_monomial_mul',ite_eq_left (le_refl e),
    one_mul,tsub_self,←constantCoeff_eq,map_mul,shiftConstant] at h
  exact (mul_eq_zero.mp h).resolve_left hn

theorem shiftSlice {x : Fin n → K} {i : Fin n} {e : Expn n} (he : e i=0)
    (h : X i-C (x i) ∣ P) : (shiftGrid x P).coeff e=0 := by
  obtain ⟨Q,rfl⟩ := h
  rw [map_mul,show shiftGrid x (X i-C (x i))=X i by simp [shiftGrid],coeff_X_mul']
  simp [Finsupp.mem_support_iff,he]

theorem highZero {x : Fin n → K} (hx : ∀ i, x i ∈ S i)
    (h : Indices n t → Poly n K) (e : Expn n) (he : e.degree < t) :
    (shiftGrid x (∑ q, gen S q * h q)).coeff e=0 := by
  rw [map_sum,coeff_sum]
  apply sum_eq_zero
  intro q _
  obtain ⟨d,dt,hd⟩ := groupAxes S q.val
  rw [gen,←hd,mul_comm]
  exact shiftAbsent hx _ fun l => he.not_ge (dt ▸ Finsupp.degree_mono l)


-- On a fixed slice xᵢ=s outside D, proceed by degree of the index.
-- Smaller indices already give multiples of Xᵢ-s. Incomparable or
-- larger indices cannot contribute to the chosen translated coefficient.
theorem lowTermDvd (r : Expn n →₀ Poly n K) (h : Indices n t → Poly n K)
    (decomp : P = (∑ q, gen S q * h q) + Finsupp.linearCombination _ (part S) r)
    (small : ∀ e ∈ r.support, e.degree < t)
    (reduced : ∀ e i, (r e).degreeOf i < (S i).card)
    (van : ∀ x, (∀ i, x i ∈ S i) → (∃ i, x i ∉ D i) → multAtLeast P x t)
    (i : Fin n) (s : K) (hs : s ∈ S i \ D i) (e : Expn n) (he : e ∈ r.support) :
    X i-C s ∣ r e * part S e := by
  induction hk : e.degree using Nat.strong_induction_on generalizing e with
  | ind k ih =>
    obtain ⟨sm,sd⟩ := mem_sdiff.mp hs
    by_cases hi : e i=0
    swap
    · apply dvd_mul_of_dvd_right
      apply dvd_trans _ (dvd_prod_of_mem (fun j => axis S j ^ e j) (mem_univ i))
      exact dvd_pow (dvd_prod_of_mem (fun a => X i-C a) sm) hi
    apply dvd_mul_of_dvd_left
    apply sliceDvd i s sm (reduced e)
    intro x hx xi
    have zero : (shiftGrid x P).coeff e = 0 := by
      by_contra hne
      have mt := van x hx ⟨i,by rwa [xi]⟩
      exact (small e he).not_ge (mt e (mem_support_iff.mpr hne))
    apply shiftDiagonal hx _ e
    rw [decomp,map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,highZero hx h e (small e he),zero_add,
      Finsupp.linearCombination_apply,Finsupp.sum,map_sum,coeff_sum] at zero
    rw [sum_eq_single_of_mem e he] at zero
    · exact zero
    intro d hd ne
    rw [smul_eq_mul]
    by_cases dle : d ≤ e
    · have lt : d.degree < k := by
        have := Finsupp.degree_strictMono (lt_of_le_of_ne dle ne)
        omega
      apply shiftSlice hi
      rw [xi]
      exact ih d.degree lt d hd rfl
    exact shiftAbsent hx _ dle

-- [REPAIR] IMPLICIT_GUARD: The frozen claim uses positive dimension and finite sets for the polynomial products. Multiplicity below t forces t > 0 by nonnegativity.
-- [REPAIR] SAFE_GENERALIZATION: The subset signs allow equality in the formal statement. This covers strict inclusion as well.
theorem prove_claim_4 : Audit.A8447.claim_4 := by
  intro n t _ _ K _ P D S _ sub van witness
  obtain ⟨x,xd,exception⟩ := witness
  have xs : ∀ i, x i ∈ S i := fun i => sub i (xd i)
  have hs : ∀ i, 0 < (S i).card := fun i => card_pos.mpr ⟨x i,xs i⟩
  have ex : Expansion S t P.totalDegree P := by
    simpa using expandWord (B:=P.totalDegree) hs t (Fin.elim0 : Fin 0 → Fin n)
      (Nat.zero_add t) P (by simp)
  obtain ⟨h,r,decomp,bound,small,reduced⟩ := ex
  let U := fun j => S j \ D j
  let R := Finsupp.linearCombination (Poly n K) (part S) r
  have d : (∏ i, axis U i) ∣ R := by
    apply factorsDvd
    intro i s hs'
    unfold R
    rw [Finsupp.linearCombination_apply,Finsupp.sum]
    apply Finset.dvd_sum
    intro e he
    exact lowTermDvd r h decomp small reduced van i s hs' e he
  obtain ⟨u,du⟩ := d
  rw [mul_comm] at du
  change P = (∑ q, gen S q * h q) + R at decomp
  rw [du] at decomp
  have un : u ≠ 0 := by
    intro uz
    rw [uz,zero_mul,add_zero] at decomp
    apply exception
    intro e he
    by_contra! lt
    apply mem_support_iff.mp he
    rw [decomp]
    exact highZero xs h e lt
  refine ⟨h,u,?_,un,?_,decomp⟩
  · intro q
    by_cases hq : h q = 0
    · exact Or.inl hq
    right
    have g := bound q
    rw [gen,mul_comm,totalDegree_mul_of_isDomain hq (axesNonzero _ _ S),axesTotal] at g
    exact g
  have b : (u * ∏ i, axis U i).totalDegree ≤ P.totalDegree := by
    rw [←sub_eq_iff_eq_add' |>.mpr decomp]
    exact (totalDegree_sub ..).trans (max_le le_rfl (totalDegree_finsetSum_le fun q _ => bound q))
  have a := axesTotal univ (fun i => i) U
  rw [totalDegree_mul_of_isDomain un (axesNonzero univ (fun i => i) U),a] at b
  simpa only [U,card_sdiff_of_subset (sub _)] using b

end Sub.S10348
