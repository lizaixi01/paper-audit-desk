import Mathlib
import Audit.A7259

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8035

open Audit.A7259

open Finset

variable {n s l : ℕ} [NeZero n]

theorem finOne (hn : 3 ≤ n) : (1:Fin n).val = 1 := by
  change (Fin.ofNat n 1).val = 1
  rw [Fin.val_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem finNext (hn : 3 ≤ n) (i : Fin n) (hi : i.val+1 < n) :
    (i+1).val = i.val+1 := by rw [Fin.val_add,finOne hn,Nat.mod_eq_of_lt hi]

def topIndex (n : ℕ) [NeZero n] : Fin n := ⟨n-1,by have := NeZero.ne n; omega⟩

theorem wrapNext (hn : 3 ≤ n) : topIndex n + 1 = 0 := by
  apply Fin.ext
  rw [Fin.val_add,finOne hn,Fin.val_zero]
  change (n-1+1) % n = 0
  rw [Nat.sub_add_cancel (by omega),Nat.mod_self]

-- Edge i joins the previous cyclic vertex to i, including edge zero.
noncomputable def cycEdge (i : Fin n) := vertex (i-1) + vertex i
noncomputable def cycMon (c : Fin n → ℕ) := ∑ i, c i • cycEdge i

theorem edgePairMem {d : ℕ} {G : SimpleGraph (Fin d)} {p : Fin d × Fin d} :
    p ∈ edgePairs G ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 := by
  classical
  simp [edgePairs]

theorem edgeIndex (hn : 3 ≤ n) (p : ↥(edgePairs (SimpleGraph.cycleGraph n))) :
    ∃ i : Fin n, cycEdge i = vertex p.val.1 + vertex p.val.2 := by
  have ha := (edgePairMem.mp p.property).2
  rcases SimpleGraph.cycleGraph_adj'.mp ha with ha|ha
  · have he : p.val.1-p.val.2 = 1 := Fin.ext (ha.trans (finOne hn).symm)
    have h' : p.val.1-1 = p.val.2 := by rw [← he,sub_sub_cancel]
    exact ⟨p.val.1,by rw [cycEdge,h',add_comm]⟩
  · have he : p.val.2-p.val.1 = 1 := Fin.ext (ha.trans (finOne hn).symm)
    have h' : p.val.2-1 = p.val.1 := by rw [← he,sub_sub_cancel]
    exact ⟨p.val.2,by rw [cycEdge,h']⟩

theorem indexEdge (hn : 3 ≤ n) (i : Fin n) :
    ∃ p : ↥(edgePairs (SimpleGraph.cycleGraph n)), vertex p.val.1 + vertex p.val.2 = cycEdge i := by
  have ha : (SimpleGraph.cycleGraph n).Adj (i-1) i :=
    SimpleGraph.cycleGraph_adj'.mpr (.inr (by rw [sub_sub_cancel,finOne hn]))
  rcases lt_or_gt_of_ne ha.ne with h|h
  · exact ⟨⟨(i-1,i),edgePairMem.mpr ⟨h,ha⟩⟩,rfl⟩
  · exact ⟨⟨(i,i-1),edgePairMem.mpr ⟨h,ha.symm⟩⟩,add_comm _ _⟩

theorem cycValue (c : Fin n → ℕ) (j : Fin n) : cycMon c j = c j + c (j+1) := by
  simp only [cycMon,Finsupp.finsetSum_apply,Finsupp.smul_apply,cycEdge,Finsupp.add_apply,
    vertex,Finsupp.single_apply,nsmul_eq_mul,Nat.cast_id,mul_add,mul_ite,mul_one,mul_zero,
    sub_eq_iff_eq_add,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,add_comm (c (j+1))]

theorem countsExist (hn : 3 ≤ n) {M : Fin n →₀ ℕ}
    (h : inPow (SimpleGraph.cycleGraph n) s M) :
    ∃ c : Fin n → ℕ, (∑ j, c j) = s ∧ cycMon c = M := by
  obtain ⟨f,rfl⟩ := h
  choose a ha using fun j => edgeIndex hn (f j)
  let c (i : Fin n) := (univ.filter (fun j => a j = i)).card
  refine ⟨c,?_,?_⟩
  · simpa [c] using sum_card_fiberwise_eq_card_filter univ univ a
  · have he : (∑ j, cycEdge (a j)) =
        ∑ j, (vertex (f j).val.1 + vertex (f j).val.2) :=
      sum_congr rfl (fun j _ => ha j)
    refine Eq.trans ?_ he
    rw [← sum_fiberwise univ a (fun j => cycEdge (a j))]
    refine sum_congr rfl ?_
    intro i _
    dsimp only [c]
    rw [← sum_const]
    exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

theorem realizeCounts (hn : 3 ≤ n) (c : Fin n → ℕ) (hs : (∑ i, c i) = s) :
    inPow (SimpleGraph.cycleGraph n) s (cycMon c) := by
  classical
  choose e he using indexEdge hn
  have hc : Fintype.card (Σ i, Fin (c i)) = s := by
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin] using hs
  let E := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun j => e (E j).1,?_⟩
  apply Eq.trans (b:=∑ j : Fin s, cycEdge (E j).1)
  · exact sum_congr rfl (fun j _ => he _)
  · rw [E.sum_comp (fun x => cycEdge x.1),Fintype.sum_sigma]
    simp [cycMon]

def altEdges (i : Fin n) : ℕ := if i.val%2 = 1 then 1 else 0

omit [NeZero n] in
theorem oddTerms {U : Type} [AddCommMonoid U] (hn : n = 2*l+1) (f : Fin n → U) :
    (∑ i : Fin n, altEdges i • f i) =
      ∑ k : Fin l, f ⟨2*k.val+1,by omega⟩ := by
  simp only [altEdges,ite_smul,one_smul,zero_smul,← sum_filter]
  symm
  apply sum_bij (fun k _ => (⟨2*k.val+1,by omega⟩ : Fin n))
  · intro k _
    exact mem_filter.mpr ⟨mem_univ _,by dsimp; omega⟩
  · intro k _ m _ he
    apply Fin.ext
    have h := congrArg Fin.val he
    dsimp only at h
    omega
  · intro j hj
    have h := (mem_filter.mp hj).2
    exact ⟨⟨j.val/2,by omega⟩,mem_univ _,Fin.ext (by dsimp; omega)⟩
  · intro _ _; rfl

omit [NeZero n] in
theorem oddCard (hn : n = 2*l+1) : (∑ i : Fin n, altEdges i) = l := by
  simpa using oddTerms hn (fun _ => (1:ℕ))

theorem oddMon (hn : n = 2*l+1) : cycMon (n:=n) altEdges = prefixSum n l hn := by
  rw [cycMon,oddTerms hn,prefixSum]
  apply sum_congr rfl
  intro i _
  let j : Fin n := ⟨2*i.val+1,by omega⟩
  have hj : j ≠ 0 := by
    intro he
    have h := congrArg Fin.val he
    rw [Fin.val_zero] at h
    dsimp only [j] at h
    omega
  have eq : j - 1 = (⟨2*i.val,by omega⟩ : Fin n) := by
    apply Fin.ext
    rw [Fin.val_sub_one_of_ne_zero hj]
    exact Nat.add_sub_cancel _ _
  rw [cycEdge,eq]

theorem oddPlusLast (h : 3 ≤ n) (hn : n = 2*l+1) (j : Fin n) :
    prefixSum n l hn j + vertex (topIndex n) j = 1 := by
  rw [← oddMon hn,cycValue,vertex,Finsupp.single_apply]
  by_cases hj : topIndex n = j
  · subst j
    rw [wrapNext h,ite_eq_left rfl]
    simp [altEdges,topIndex,show (n-1)%2 ≠ 1 by omega]
  have lt : j.val+1 < n := by
    by_contra! hh
    exact hj (Fin.ext (by dsimp [topIndex]; omega))
  rw [ite_eq_right hj,altEdges,altEdges,finNext h j lt]
  split_ifs <;> omega

theorem cycSplit (c a b : Fin n → ℕ) (h : ∀ i, c i = a i + b i) :
    cycMon c = cycMon a + cycMon b := by
  apply Finsupp.ext
  intro i
  rw [Finsupp.add_apply,cycValue,cycValue,cycValue,h,h]
  omega

-- Comparing two edge multiplicity vectors forces the differences to
-- alternate up to the last vertex. The last equation then forces an odd
-- cycle and requires one copy of each alternating edge in the old product.
theorem forcedPattern (hn : 3 ≤ n) (c d : Fin n → ℕ)
    (he : cycMon d = vertex (topIndex n) + vertex (topIndex n) + cycMon c) :
    n = 2*(n/2)+1 ∧ ∀ i, altEdges i ≤ c i := by
  have col (j : Fin n) : d j + d (j+1) =
      (if topIndex n = j then 1 else 0) + (if topIndex n = j then 1 else 0) +
      (c j + c (j+1)) := by
    have hv := congrArg (fun m : Fin n →₀ ℕ => m j) he
    simpa only [Finsupp.add_apply,cycValue,vertex,Finsupp.single_apply] using hv
  have recEq (k : ℕ) (hk : k < n) :
      (k%2=0 → d ⟨k,hk⟩ + c 0 = c ⟨k,hk⟩ + d 0) ∧
      (k%2=1 → d ⟨k,hk⟩ + d 0 = c ⟨k,hk⟩ + c 0) := by
    induction k with
    | zero =>
      rw [show (⟨0,hk⟩:Fin n) = 0 by rfl]
      omega
    | succ k ih =>
      have hk' : k < n := by omega
      have hn' : topIndex n ≠ (⟨k,hk'⟩:Fin n) := by
        intro h
        have ht := congrArg Fin.val h
        dsimp only [topIndex] at ht
        omega
      have ht := col ⟨k,hk'⟩
      have hs : (⟨k,hk'⟩:Fin n)+1 = ⟨k+1,hk⟩ := Fin.ext (finNext hn _ hk)
      rw [ite_eq_right hn',hs] at ht
      specialize ih hk'
      omega
  have ht := col (topIndex n)
  rw [ite_eq_left rfl,wrapNext hn] at ht
  have hs := recEq (n-1) (by omega)
  unfold topIndex at ht
  have h0 : d 0 = c 0 + 1 ∧ n = 2*(n/2)+1 := by omega
  refine ⟨h0.2,?_⟩
  intro i
  unfold altEdges
  split
  next h =>
    have hi : d i + d 0 = c i + c 0 := (recEq i.val i.isLt).2 h
    omega
  next => exact Nat.zero_le _

theorem necessaryColon (hn : 3 ≤ n) {M : Fin n →₀ ℕ}
    (hm : inPow (SimpleGraph.cycleGraph n) s M)
    (h : inPow (SimpleGraph.cycleGraph n) (s+1)
      (vertex (topIndex n) + vertex (topIndex n) + M)) : colonConclusion n s M := by
  obtain ⟨c,hc,rfl⟩ := countsExist hn hm
  obtain ⟨d,_,hd⟩ := countsExist hn h
  obtain ⟨he,hp⟩ := forcedPattern hn c d hd
  have hl : n/2 ≤ s := by
    rw [← hc,← oddCard he]
    exact Finset.sum_le_sum fun i _ => hp i
  let b (i : Fin n) := c i - altEdges i
  refine ⟨n/2,by omega,hl,he,cycMon b,realizeCounts hn b ?_,?_⟩
  · unfold b
    rw [sum_tsub_distrib _ (fun i _ => hp i),hc,oddCard he]
  · rw [← oddMon he]
    exact cycSplit c altEdges b fun i => (Nat.add_sub_of_le (hp i)).symm

-- Complement the alternating edge set to obtain a cover with the last
-- vertex doubled, then rotate the cover to double any desired vertex.
theorem sufficientColon (hn : 3 ≤ n) {M : Fin n →₀ ℕ} (h : colonConclusion n s M)
    (j : Fin n) : inPow (SimpleGraph.cycleGraph n) (s+1)
      (vertex (topIndex n) + vertex j + M) := by
  obtain ⟨l,_,hl,he,N,hN,rfl⟩ := h
  obtain ⟨c,hc,rfl⟩ := countsExist hn hN
  let b (i : Fin n) := 1 - altEdges i
  have h₀ (i : Fin n) : altEdges i ≤ 1 := by unfold altEdges; split <;> omega
  have h₁ (i : Fin n) : b i + altEdges i = 1 := Nat.sub_add_cancel (h₀ i)
  have hb (i : Fin n) : cycMon b i = 1 + vertex (topIndex n) i := by
    have htot := oddPlusLast hn he i
    rw [← oddMon he,cycValue] at htot
    rw [cycValue]
    have := h₁ i
    have := h₁ (i+1)
    omega
  have hsum : (∑ i, b i) = l+1 := by
    unfold b
    rw [sum_tsub_distrib _ (fun i _ => h₀ i),oddCard he,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul,mul_one]
    omega
  let a := topIndex n - j
  have hja : j + a = topIndex n := add_sub_cancel _ _
  let r (i : Fin n) := b (i+a)
  have hr (i : Fin n) : cycMon r i = 1 + vertex j i := by
    have hx : topIndex n = i+a ↔ j=i := by rw [← hja,add_left_inj]
    have ht := hb (i+a)
    simp only [cycValue,vertex,Finsupp.single_apply,hx] at ht
    rw [cycValue,vertex,Finsupp.single_apply]
    unfold r
    rwa [add_right_comm i 1 a]
  have hs : (∑ i, r i) = l+1 := (Equiv.sum_comp (Equiv.addRight a) b).trans hsum
  have hs' : (∑ i, (r i + c i)) = s+1 := by rw [sum_add_distrib,hs,hc]; omega
  have hx := realizeCounts hn _ hs'
  rw [cycSplit _ r c (fun _ => rfl)] at hx
  have ht : cycMon r + cycMon c =
      vertex (topIndex n) + vertex j + (prefixSum n l he + cycMon c) := by
    apply Finsupp.ext
    intro i
    simp only [Finsupp.add_apply,hr]
    have := oddPlusLast hn he i
    omega
  rwa [ht] at hx

theorem prove_claim_13 : Audit.A7259.claim_13 := by
  intro k t hk M hm
  let _ : NeZero k := ⟨by omega⟩
  exact ⟨⟨necessaryColon hk hm.1,fun h => sufficientColon hk h (topIndex k)⟩,
    sufficientColon hk⟩

end Sub.S8035
