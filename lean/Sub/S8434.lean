import Mathlib
import Audit.A1640

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8434

open Audit.A1640 Finset
open scoped Classical

-- Uniform matroid intervals, arXiv 2503.19621v3, Section 4.
open Polynomial
abbrev Poly16 := Polynomial ℚ

variable {N k n m d i j : ℕ}
lemma extendPart (M : FinMatroid N) {I : Finset (Fin N)} (ind : M.indep I) :
    ∃ B ∈ basesFinset M, I ⊆ B := by
  let F := univ.filter (fun B => M.indep B ∧ I ⊆ B)
  have mem : I ∈ F := mem_filter.mpr ⟨mem_univ _,ind,Subset.rfl⟩
  obtain ⟨B,m,largest⟩ := exists_max_image F card ⟨I,mem⟩
  obtain ⟨_,ok,sub⟩ := mem_filter.mp m
  refine ⟨B,mem_filter.mpr ⟨mem_univ _,ok,?_⟩,sub⟩
  intro J good sup
  exact (eq_of_subset_of_card_le sup (largest J
    (mem_filter.mpr ⟨mem_univ _,good,sub.trans sup⟩))).symm

lemma rankLower (M : FinMatroid N) {I T : Finset (Fin N)} (sub : I ⊆ T) (ind : M.indep I) :
    I.card ≤ matroidRankFun M T := by
  obtain ⟨B,mem,incl⟩ := extendPart M ind
  exact (card_le_card (subset_inter sub incl)).trans
    (Finset.le_sup (f := fun B => (T ∩ B).card) mem)

lemma realizeRank (M : FinMatroid N) (T : Finset (Fin N)) :
    ∃ I ⊆ T, M.indep I ∧ I.card = matroidRankFun M T := by
  obtain ⟨B,hB,_⟩ := extendPart M M.empty_indep
  obtain ⟨C,hC,maxC⟩ := exists_max_image (basesFinset M) (fun B => (T ∩ B).card) ⟨B,hB⟩
  have good : M.indep (T ∩ C) := M.subset_indep inter_subset_right (mem_filter.mp hC).2.1
  exact ⟨T ∩ C,inter_subset_left,good,le_antisymm (rankLower M inter_subset_left good)
    (Finset.sup_le maxC)⟩

lemma rankBound (M : FinMatroid N) (T : Finset (Fin N)) :
    matroidRankFun M T ≤ T.card := by
  obtain ⟨I,hI,_,e⟩ := realizeRank M T
  exact e ▸ card_le_card hI

lemma uniformRank (k N : ℕ) (T : Finset (Fin N)) :
    matroidRankFun (uniformMatroid k N) T = min T.card k := by
  apply le_antisymm
  · obtain ⟨I,hI,h,e⟩ := realizeRank (uniformMatroid k N) T
    rw [← e]
    exact le_min (card_le_card hI) h
  · obtain ⟨I,hI,e⟩ := Finset.exists_subset_card_eq (min_le_left T.card k)
    rw [← e]
    exact rankLower _ hI (show I.card ≤ k from e.le.trans (min_le_right _ _))

variable {F G : Finset (Fin N)}

def segment16 (F G : Finset (Fin N)) : Finset (Finset (Fin N)) :=
  univ.filter fun H => F ⊆ H ∧ H ⊆ G

def small16 (k : ℕ) (F : Finset (Fin N)) :=
  univ.filter fun H : Finset (Fin N) => F ⊆ H ∧ H.card < k

lemma rankSmall (h : F.card ≤ k) : matroidRankFun (uniformMatroid k N) F = F.card := by
  rw [uniformRank,min_eq_left h]

lemma rankAll16 (h : k ≤ N) : matroidRankFun (uniformMatroid k N) univ = k := by
  rw [uniformRank,card_univ,Fintype.card_fin,min_eq_right h]

lemma flatSmall (h : F.card < k) : isFlat (uniformMatroid k N) F := by
  intro i hi
  rw [uniformRank,uniformRank,card_insert_of_notMem hi]
  omega

lemma allFlats (_hk : k ≤ N) (F : Finset (Fin N)) :
    isFlat (uniformMatroid k N) F ↔ F.card < k ∨ F = univ := by
  constructor
  · intro h
    by_cases e : F = univ
    · exact Or.inr e
    obtain ⟨i,_,hi⟩ := exists_of_ssubset (ssubset_univ_iff.mpr e)
    have hlt := h i hi
    rw [uniformRank,uniformRank] at hlt
    exact Or.inl (by omega)
  · rintro (lt|rfl)
    · exact flatSmall lt
    · intro i hi; exact (hi (mem_univ _)).elim

noncomputable def closed16 (M : FinMatroid N) (F G : Finset (Fin N)) :=
  (flatsFinset M).filter fun H => F ⊆ H ∧ H ⊆ G

noncomputable def above16 (M : FinMatroid N) (F G : Finset (Fin N)) :=
  (flatsFinset M).filter fun H => F ⊂ H ∧ H ⊆ G

lemma closedSmall (hg : G.card < k) :
    closed16 (uniformMatroid k N) F G = segment16 F G := by
  ext H
  simp only [closed16,segment16,flatsFinset,mem_filter,mem_univ,true_and]
  exact and_iff_right_of_imp fun h => flatSmall ((card_le_card h.2).trans_lt hg)

lemma closedTop (hk : k ≤ N) (F : Finset (Fin N)) :
    closed16 (uniformMatroid k N) F univ = insert univ (small16 k F) := by
  ext H
  simp only [closed16,small16,flatsFinset,mem_filter,mem_insert,mem_univ,
    allFlats hk,true_and,subset_univ,and_true]
  by_cases h : H = univ
  · simp [h]
  · simp [h,and_comm]

lemma withoutTop (hk : k ≤ N) (F : Finset (Fin N)) :
    (flatsFinset (uniformMatroid k N)).filter (fun H => F ⊆ H ∧ H ⊂ univ) =
      small16 k F := by
  ext H
  simp only [flatsFinset,small16,mem_filter,mem_univ,true_and,allFlats hk,ssubset_univ_iff]
  by_cases h : H = univ
  · simp [h,Fintype.card_fin,hk.not_gt]
  · simp [h,and_comm]

lemma omitFull (hk : k ≤ N) (F : Finset (Fin N)) :
    (univ : Finset (Fin N)) ∉ small16 k F := by
  simp [small16,Fintype.card_fin,hk.not_gt]

lemma closedInsert {M : FinMatroid N} (hf : isFlat M F) (fg : F ⊆ G) :
    closed16 M F G = insert F (above16 M F G) := by
  ext H
  simp only [closed16,above16,flatsFinset,mem_filter,mem_univ,true_and,mem_insert,
    ssubset_iff_subset_ne]
  by_cases e : H = F
  · simp [e,hf,fg]
  · simp [e,Ne.symm e]

lemma omitFirst (M : FinMatroid N) (F G : Finset (Fin N)) : F ∉ above16 M F G := by
  simp [above16]

lemma aggregate16 {R : Type} [Ring R] (fg : F ⊆ G)
    (A : Finset (Finset (Fin N))) (d : ℕ)
    (hA : ∀ H, H ∈ A ↔ F ⊆ H ∧ H ⊆ G ∧ H.card - F.card < d)
    (f : Finset (Fin N) → R) (g : ℕ → R)
    (val : ∀ H ∈ A, f H = g (H.card-F.card)) :
    ∑ H ∈ A, f H = ∑ j ∈ range d, ((G.card-F.card).choose j:R) * g j := by
  have maps (H) (h : H ∈ A) : H.card-F.card ∈ range d :=
    mem_range.mpr ((hA H).mp h).2.2
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro j hj
  have count : ∑ _ ∈ powersetCard j (G \ F), g j = ((G.card-F.card).choose j:R)*g j := by
    rw [sum_const,card_powersetCard,card_sdiff_of_subset fg,nsmul_eq_mul]
  rw [← count]
  apply sum_bij (fun H _ => H \ F)
  · intro H h
    obtain ⟨h,e⟩ := mem_filter.mp h
    obtain ⟨h₁,h₂,_⟩ := (hA H).mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff h₂ Subset.rfl,
      (card_sdiff_of_subset h₁).trans e⟩
  · intro I hI J hJ e
    have fI := ((hA I).mp (mem_filter.mp hI).1).1
    have fJ := ((hA J).mp (mem_filter.mp hJ).1).1
    ext x
    have := Finset.ext_iff.mp e x
    simp only [mem_sdiff] at this
    by_cases h : x ∈ F
    · exact iff_of_true (fI h) (fJ h)
    · tauto
  · intro I hI
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hI
    have e : (F ∪ I) \ F = I := by
      ext x
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,(mem_sdiff.mp (sub h)).2⟩⟩
    have eq : (F ∪ I).card - F.card = j := by
      rw [← card_sdiff_of_subset subset_union_left,e,card]
    exact ⟨F ∪ I,mem_filter.mpr ⟨(hA _).mpr ⟨subset_union_left,
      union_subset fg (sub.trans sdiff_subset),eq ▸ mem_range.mp hj⟩,eq⟩,e⟩
  · intro H h
    exact (val H (mem_filter.mp h).1).trans (congrArg g (mem_filter.mp h).2)

lemma sumSegment {R : Type} [Ring R] (fg : F ⊆ G) (f : Finset (Fin N) → R) (g : ℕ → R)
    (val : ∀ H, F ⊆ H → H ⊆ G → f H = g (H.card-F.card)) :
    ∑ H ∈ segment16 F G, f H =
      ∑ j ∈ range (G.card-F.card+1), ((G.card-F.card).choose j:R) * g j := by
  apply aggregate16 fg _ _ _ _ _ (fun H h => val H (mem_filter.mp h).2.1 (mem_filter.mp h).2.2)
  intro H
  simp only [segment16,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨a,b⟩ => ⟨a,b,by have := card_le_card b;omega⟩,fun h => ⟨h.1,h.2.1⟩⟩

lemma sumSmall {R : Type} [Ring R] (hf : F.card < k)
    (f : Finset (Fin N) → R) (g : ℕ → R)
    (val : ∀ H, F ⊆ H → H.card < k → f H = g (H.card-F.card)) :
    ∑ H ∈ small16 k F, f H =
      ∑ j ∈ range (k-F.card), ((N-F.card).choose j:R) * g j := by
  have e := aggregate16 (subset_univ F) (small16 k F) (k-F.card) (by
    intro H
    simp only [small16,mem_filter,mem_univ,true_and,subset_univ]
    refine and_congr_right fun sub => ?_
    have h := card_le_card sub
    omega) f g (fun H h => val H (mem_filter.mp h).2.1 (mem_filter.mp h).2.2)
  simpa only [card_univ,Fintype.card_fin] using e

lemma alternatingFull (R : Type) [CommRing R] (d : ℕ) :
    (∑ j ∈ range (d+1), (d.choose j:R)*(-1)^j) = if d = 0 then 1 else 0 := by
  have z : (0:R)^d = if d = 0 then 1 else 0 := by cases d <;> simp
  rw [← z]
  have e := add_pow (-1:R) 1 d
  rw [neg_add_cancel] at e
  rw [e]
  exact sum_congr rfl fun j _ => by ring

lemma alternatingCut (n d : ℕ) :
    -(∑ j ∈ range (d+1), ((n+1).choose j:ℤ)*(-1)^j) =
      (-1:ℤ)^(d+1)*n.choose d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,neg_add,ih,Nat.choose_succ_succ,pow_succ (-1:ℤ) (d+1)]
    push_cast
    ring

lemma mobSmall (hg : G.card < k) (fg : F ⊆ G) (fuel : ℕ)
    (enough : G.card-F.card ≤ fuel) :
    mobiusAux (uniformMatroid k N) F G fuel = (-1:ℤ)^(G.card-F.card) := by
  induction fuel generalizing G with
  | zero =>
    have e := eq_of_subset_of_card_le fg (by omega)
    simp [mobiusAux,e]
  | succ fuel ih =>
    by_cases eq : F = G
    · simp [mobiusAux,eq]
    have lt := card_lt_card (show F ⊂ G from Finset.ssubset_iff_subset_ne.mpr ⟨fg,eq⟩)
    let d := G.card-F.card
    have pos : 0 < d := Nat.sub_pos_of_lt lt
    rw [mobiusAux,ite_eq_right eq,ite_eq_left fg]
    have part (H : Finset (Fin N)) :
        H ∈ (flatsFinset (uniformMatroid k N)).filter (fun H => F ⊆ H ∧ H ⊂ G) ↔
        F ⊆ H ∧ H ⊆ G ∧ H.card-F.card < d := by
      simp only [flatsFinset,mem_filter,mem_univ,true_and]
      unfold d
      constructor
      · rintro ⟨_,f,h⟩
        exact ⟨f,h.subset,by have := card_lt_card h;omega⟩
      · rintro ⟨f,h,u⟩
        exact ⟨flatSmall ((card_le_card h).trans_lt hg),f,
          Finset.ssubset_iff_subset_ne.mpr ⟨h, fun e => by subst H;omega⟩⟩
    rw [aggregate16 fg _ d part _ (fun j => (-1:ℤ)^j) (by
      intro H h
      obtain ⟨f,h,u⟩ := (part H).mp h
      exact ih ((card_le_card h).trans_lt hg) f (by unfold d at u;omega))]
    have h := alternatingFull ℤ d
    rw [sum_range_succ,ite_eq_right pos.ne',Nat.choose_self,Nat.cast_one,one_mul] at h
    change -(∑ j ∈ range d, (d.choose j:ℤ) * (-1)^j) = (-1:ℤ)^d
    exact neg_eq_of_add_eq_zero_right h

lemma mobTop (hk : k < N) (hf : F.card < k) :
    mobiusAux (uniformMatroid k N) F univ N =
      (-1:ℤ)^(k-F.card)*((N-F.card-1).choose (k-F.card-1)) := by
  cases N with
  | zero => omega
  | succ n =>
    have ne : F ≠ univ := by
      intro e
      rw [e,card_univ,Fintype.card_fin] at hf
      omega
    rw [mobiusAux,ite_eq_right ne,ite_eq_left (subset_univ _),withoutTop hk.le]
    rw [sumSmall hf _ (fun j => (-1:ℤ)^j) (by
      intro H h g
      exact mobSmall g h n (by omega))]
    have e := alternatingCut (n+1-F.card-1) (k-F.card-1)
    rw [show n+1-F.card-1+1 = n+1-F.card by omega,
        show k-F.card-1+1 = k-F.card by omega] at e
    exact e

lemma charSmall (hg : G.card < k) (fg : F ⊆ G) :
    charPolyInterval (uniformMatroid k N) F G = (X-1)^(G.card-F.card) := by
  unfold charPolyInterval
  rw [show (flatsFinset (uniformMatroid k N)).filter _ = segment16 F G from closedSmall hg]
  rw [sumSegment fg _ (fun j => (-1:Poly16)^j * X^(G.card-F.card-j)) (by
    intro H f g
    have hG := card_le_card g
    have hF := card_le_card f
    have hN : G.card ≤ N := by simpa only [card_univ,Fintype.card_fin] using card_le_univ G
    rw [mobSmall (hG.trans_lt hg) f N (by omega),rankSmall hg.le,
        rankSmall (hG.trans hg.le),show G.card-F.card-(H.card-F.card) = G.card-H.card by omega]
    push_cast
    rw [map_pow,map_neg,map_one])]
  rw [sub_eq_neg_add,add_pow]
  exact sum_congr rfl fun _ _ => by ring

noncomputable def topChar (m d : ℕ) : Poly16 :=
  C ((-1:ℚ)^d * (m+d-1).choose (d-1)) +
    ∑ j ∈ range d, ((m+d).choose j:Poly16)*((-1:Poly16)^j * X^(d-j))

lemma charTop (hk : k < N) (hf : F.card < k) :
    charPolyInterval (uniformMatroid k N) F univ = topChar (N-k) (k-F.card) := by
  unfold charPolyInterval
  rw [show (flatsFinset (uniformMatroid k N)).filter _ = insert univ (small16 k F) from
    closedTop hk.le F,sum_insert (omitFull hk.le F),mobTop hk hf,Nat.sub_self,pow_zero,mul_one]
  unfold topChar
  rw [show N-k+(k-F.card) = N-F.card by omega]
  congr 1
  · push_cast
    rfl
  · apply sumSmall hf
    intro H f h
    have e := card_le_card f
    rw [mobSmall h f N (by omega),rankAll16 hk.le,rankSmall h.le,
      show k-F.card-(H.card-F.card) = k-H.card by omega]
    push_cast
    rw [map_pow,map_neg,map_one]

lemma klSelf (M : FinMatroid N) (F : Finset (Fin N)) (fuel : ℕ) :
    klPolyAux M F F fuel = 1 := by
  cases fuel <;> simp [klPolyAux]

lemma klRecover (hf : F.card < k) (fg : F ⊆ G) (ne : F ≠ G)
    (d fuel : ℕ) (rank : matroidRankFun (uniformMatroid k N) G - F.card = d)
    (P : Finset (Fin N) → Poly16)
    (ph : ∀ H ∈ above16 (uniformMatroid k N) F G,
      klPolyAux (uniformMatroid k N) H G fuel = P H)
    (lo : ∀ i, i < (d+1)/2 →
      (∑ H ∈ closed16 (uniformMatroid k N) F G,
        charPolyInterval (uniformMatroid k N) F H * P H).coeff i = 0)
    (hi : ∀ i, (d+1)/2 ≤ i → (P F).coeff i = 0) :
    klPolyAux (uniformMatroid k N) F G (fuel+1) = P F := by
  let M := uniformMatroid k N
  let A := above16 M F G
  let S := ∑ H ∈ A, charPolyInterval M F H * klPolyAux M H G fuel
  have e : (∑ H ∈ closed16 M F G, charPolyInterval M F H * P H) = P F + S := by
    rw [closedInsert (flatSmall hf) fg,sum_insert (omitFirst _ _ _)]
    have one : charPolyInterval M F F = 1 := by
      rw [charSmall hf Subset.rfl,Nat.sub_self,pow_zero]
    rw [one,one_mul]
    congr 1
    exact sum_congr rfl fun H h => by rw [ph H h]
  rw [klPolyAux,ite_eq_right ne,ite_eq_left fg]
  dsimp only
  rw [rankSmall hf.le,rank]
  change ∑ i ∈ range ((d+1)/2), C (-(S.coeff i)) * X^i = P F
  ext i
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,sum_ite_eq,mem_range]
  split
  · rename_i h
    have l := lo i h
    rw [e,coeff_add] at l
    exact (eq_neg_of_add_eq_zero_left l).symm
  · rename_i h
    exact (hi i (le_of_not_gt h)).symm

lemma klBoolean (hg : G.card < k) (fg : F ⊆ G) (fuel : ℕ)
    (enough : G.card-F.card ≤ fuel) :
    klPolyAux (uniformMatroid k N) F G fuel = 1 := by
  induction fuel generalizing F with
  | zero =>
    have e := eq_of_subset_of_card_le fg (by omega)
    rw [e,klSelf]
  | succ fuel ih =>
    by_cases e : F = G
    · rw [e,klSelf]
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fg,e⟩)
    have hf := lt.trans hg
    let d := G.card-F.card
    apply klRecover hf fg e d fuel (by rw [rankSmall hg.le]) (fun _ => 1)
    · intro H hH
      obtain ⟨_,sub,h⟩ := mem_filter.mp hH
      exact ih h (by have := card_lt_card sub;omega)
    · intro i hi
      have hsum : (∑ H ∈ closed16 (uniformMatroid k N) F G,
          charPolyInterval (uniformMatroid k N) F H * 1) = X^d := by
        rw [closedSmall hg,sumSegment fg _ (fun j => (X-1:Poly16)^j)
          (by intro H f h; rw [mul_one,charSmall ((card_le_card h).trans_lt hg) f])]
        calc
          _ = ((X-1:Poly16)+1)^d := by
            rw [add_pow]
            exact sum_congr rfl fun j _ => by rw [one_pow,mul_one,mul_comm]
          _ = _ := by rw [sub_add_cancel]
      rw [hsum,coeff_X_pow,ite_eq_right (show i ≠ d by unfold d at *;omega)]
    · intro i hi
      rw [coeff_one,ite_eq_right (show i ≠ 0 by unfold d at *;omega)]

lemma triangle16 {R : Type} [AddCommMonoid R] (d : ℕ) (f : ℕ → ℕ → R) :
    (∑ i ∈ range d, ∑ j ∈ range (d-i), f i j) =
      ∑ h ∈ range d, ∑ i ∈ range (h+1), f i (h-i) := by
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1+p.2,p.1⟩) (fun p _ => ⟨p.2,p.1-p.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp; simp only [mem_sigma,mem_range] at hp ⊢;omega
  · intro p hp; simp only [mem_sigma,mem_range] at hp ⊢;omega
  · rintro ⟨i,j⟩ h; simp
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma,mem_range] at h
    simp only [Nat.add_sub_of_le (show j ≤ i by omega)]
  · rintro ⟨i,j⟩ _; simp

noncomputable def trans16 (m : ℕ) (x : Poly16) (P : ℕ → Poly16) (d : ℕ) :=
  ∑ j ∈ range d, ((m+d).choose j:Poly16) * (x^j * P (d-j))

lemma transComp (m : ℕ) (x y : Poly16) (P : ℕ → Poly16) (d : ℕ) :
    trans16 m x (trans16 m y P) d = trans16 m (x+y) P d := by
  unfold trans16
  simp only [Finset.mul_sum]
  rw [triangle16]
  apply sum_congr rfl
  intro h hh
  rw [add_pow,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i hi
  have he := Nat.choose_mul (n := m+d) (k := h) (s := i) (by rw [mem_range] at hi;omega)
  have hu : ((m+d).choose i:Poly16) * ((m+(d-i)).choose (h-i):Poly16) =
      ((m+d).choose h:Poly16) * (h.choose i:Poly16) := by
    have := mem_range.mp hh
    have := mem_range.mp hi
    rw [show m+(d-i)=m+d-i by omega]
    exact_mod_cast he.symm
  have := mem_range.mp hh
  have := mem_range.mp hi
  rw [show d-i-(h-i) = d-h by omega]
  linear_combination x^i*y^(h-i)*P (d-h)*hu

-- Partial fractions simplify the candidate inverse polynomial and
-- make the required alternating binomial sums first differences.
def frac16 (m i : ℕ) := (m:ℚ)/(m+i)
def core16 (m d i : ℕ) :=
  ((m+d).choose d:ℚ) * (d.choose i:ℚ) * (frac16 m i - frac16 m (d-i))

noncomputable def inverse16 (m d : ℕ) : Poly16 :=
  ∑ i ∈ range ((d+1)/2), C (core16 m d i) * X^i

noncomputable def signed16 (m d : ℕ) : Poly16 := -((-1:Poly16)^d * inverse16 m d)
noncomputable def result16 (m : ℕ) := trans16 m 1 (signed16 m)

lemma invCoeff (m d i : ℕ) :
    (inverse16 m d).coeff i = if i < (d+1)/2 then core16 m d i else 0 := by
  rw [inverse16,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,sum_ite_eq,mem_range]

lemma signedCoeff (m d i : ℕ) :
    (signed16 m d).coeff i =
      -((-1:ℚ)^d * (if i < (d+1)/2 then core16 m d i else 0)) := by
  rw [signed16,coeff_neg,show (-1:Poly16)^d = C ((-1:ℚ)^d) by rw [map_pow,map_neg,map_one],
    coeff_C_mul,invCoeff]

lemma highZero {i d : ℕ} (m : ℕ) (hi : (d+1)/2 ≤ i) :
    (result16 m d).coeff i = 0 := by
  rw [result16,trans16,finsetSum_coeff]
  apply sum_eq_zero
  intro j hj
  have e : ((m+d).choose j : Poly16) = C ((m+d).choose j:ℚ) := (map_natCast _ _).symm
  rw [e,one_pow,one_mul,coeff_C_mul,signedCoeff,ite_eq_right (by omega)]
  ring

def alt16 (d : ℕ) (f : ℕ → ℚ) :=
  ∑ j ∈ range (d+1), (d.choose j:ℚ)*(-1)^j*f j

lemma altStep (d : ℕ) (f : ℕ → ℚ) :
    alt16 (d+1) f = alt16 d f - alt16 d (fun j => f (j+1)) := by
  have e : (∑ j ∈ range (d+1), (d.choose (j+1):ℚ)*(-1)^(j+1)*f (j+1)) + f 0 =
      alt16 d f := by
    let g (j : ℕ) := (d.choose j:ℚ)*(-1)^j*f j
    have h : (∑ j ∈ range (d+1+1), g j) = alt16 d f := by
      rw [sum_range_succ]
      have z : g (d+1) = 0 := by simp [g]
      rw [z,add_zero];rfl
    rw [sum_range_succ'] at h
    have z : g 0 = f 0 := by simp [g]
    rw [z] at h
    exact h
  rw [← e,alt16,sum_range_succ',alt16]
  simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul]
  rw [add_sub_right_comm,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [Nat.choose_succ_succ,Nat.cast_add,pow_succ]
  ring

lemma reciprocal {m : ℕ} (hm : 0 < m) (i : ℕ) :
    alt16 i (fun j => 1 / ((m:ℚ)+j)) =
      1/((m:ℚ)*(m+i).choose i) := by
  induction i generalizing m with
  | zero => simp [alt16]
  | succ i ih =>
    have step : (fun j : ℕ => 1/((m:ℚ)+↑(j+1))) = (fun j : ℕ => 1/((↑(m+1):ℚ)+j)) := by
      funext j; push_cast; ring
    rw [altStep,step,ih hm,ih (Nat.succ_pos m)]
    rw [show m+1+i = m+i+1 by omega,show m+(i+1)=m+i+1 by omega]
    have ca : (0:ℚ) < (m+i).choose i := by exact_mod_cast Nat.choose_pos (by omega)
    have cb : (0:ℚ) < (m+i+1).choose (i+1) := by exact_mod_cast Nat.choose_pos (by omega)
    have e : ((m+1:ℕ):ℚ)*(m+i+1).choose i = ((m+i+1:ℕ):ℚ)*(m+i).choose i := by
      have h := Nat.choose_mul_succ_eq (m+i) i
      rw [show m+i+1-i=m+1 by omega,mul_comm,mul_comm _ (m+1)] at h
      exact_mod_cast h.symm
    have b : ((m+i+1:ℕ):ℚ)*(m+i).choose i =
        ((m+i+1).choose (i+1):ℚ)*((i+1:ℕ):ℚ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (m+i) i
    rw [e]
    push_cast at b ⊢
    field_simp
    linarith

lemma weightedAlt {m : ℕ} (hm : 0 < m) (i : ℕ) :
    alt16 i (frac16 m) = 1/((m+i).choose i:ℚ) := by
  have h : alt16 i (frac16 m) = m*alt16 i (fun j => 1/((m:ℚ)+j)) := by
    unfold alt16 frac16
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [h,reciprocal hm]
  have hp : (0:ℚ) < (m+i).choose i := by exact_mod_cast Nat.choose_pos (by omega)
  field_simp

lemma scaleChoose (hi : i ≤ d) (hj : j ≤ i) (m : ℕ) :
    ((m+d).choose j:ℚ) * (m+(d-j)).choose (d-j) * (d-j).choose (i-j) =
      ((m+d).choose d:ℚ) * d.choose i * i.choose j := by
  rw [show m+(d-j)=m+d-j by omega]
  have h := Nat.choose_mul (n := m+d) (hj.trans hi)
  have e := Nat.choose_mul (n := d) hj
  have : (m+d).choose j * (m+d-j).choose (d-j) * (d-j).choose (i-j) =
      (m+d).choose d * d.choose i * i.choose j := by
    rw [← h,mul_assoc,mul_assoc _ (d.choose i),← e]
  exact_mod_cast this

lemma xCoeff {m d i : ℕ} (hi : i < (d+1)/2) :
    (trans16 m X (signed16 m) d).coeff i =
    ∑ j ∈ range (i+1), ((m+d).choose j:ℚ) *
      (-((-1:ℚ)^(d-j) * core16 m (d-j) (i-j))) := by
  rw [trans16,finsetSum_coeff]
  let f (j : ℕ) := (((m+d).choose j:Poly16) * (X^j*signed16 m (d-j))).coeff i
  have h (j : ℕ) : f j = ((m+d).choose j:ℚ) *
      (if j ≤ i then (signed16 m (d-j)).coeff (i-j) else 0) := by
    unfold f
    rw [show ((m+d).choose j:Poly16) = C ((m+d).choose j:ℚ) from (map_natCast _ _).symm,
      coeff_C_mul,coeff_X_pow_mul']
  change ∑ j ∈ range d, f j = _
  rw [← Finset.sum_subset (s₁ := range (i+1)) (s₂ := range d)
    (range_mono (show i+1 ≤ d by omega)) (f := f) (by
      intro j _ hj
      rw [mem_range] at hj
      rw [h,ite_eq_right (by omega),mul_zero])]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [h,ite_eq_left (by omega),signedCoeff,ite_eq_left (by omega)]

lemma altSub (f : ℕ → ℚ) (i : ℕ) (c : ℚ) :
    (∑ j ∈ range (i+1), (i.choose j:ℚ)*(-1)^j*(f j-c)) =
    alt16 i f - (if i = 0 then (1:ℚ) else 0)*c := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib,← sum_mul,alternatingFull ℚ i]
  rfl

lemma xFormula {m d i : ℕ} (hm : 0 < m) (hi : i < (d+1)/2) :
    (trans16 m X (signed16 m) d).coeff i =
      -((-1:ℚ)^(d-i)*((m+d).choose d:ℚ)*d.choose i) *
        (1/((m+i).choose i:ℚ) - (if i = 0 then (1:ℚ) else 0)*frac16 m (d-i)) := by
  rw [xCoeff hi,← weightedAlt hm i,← altSub,Finset.mul_sum,← Finset.sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [Nat.add_sub_cancel]
  unfold core16
  rw [show d-(i-j)-(i-(i-j)) = d-i by omega,
    show i-(i-j) = j by omega,show (-1:ℚ)^(d-(i-j)) = (-1)^(d-i)*(-1)^j by
      rw [← pow_add,show d-(i-j) = d-i+j by omega]]
  have h := scaleChoose (d := d) (i := i) (j := i-j) (by omega) (by omega) m
  rw [show i-(i-j) = j by omega,Nat.choose_symm (show j ≤ i by omega)] at h
  linear_combination -((-1:ℚ)^(d-i)*(-1)^j*(frac16 m j-frac16 m (d-i)))*h

lemma topCharCoeff (m : ℕ) (hi : i < (d+1)/2) :
    (topChar m d).coeff i =
    if i = 0 then (-1:ℚ)^d * (m+d-1).choose (d-1)
    else ((m+d).choose (d-i):ℚ)*(-1)^(d-i) := by
  rw [topChar,coeff_add,coeff_C,finsetSum_coeff]
  have eq (j : ℕ) :
      (((m+d).choose j:Poly16) * ((-1:Poly16)^j * X^(d-j))).coeff i =
        ((m+d).choose j:ℚ) * (if i = d-j then (-1:ℚ)^j else 0) := by
    rw [show ((m+d).choose j:Poly16) = C ((m+d).choose j:ℚ) from (map_natCast _ _).symm,
        show (-1:Poly16)^j = C ((-1:ℚ)^j) by rw [map_pow,map_neg,map_one],
        coeff_C_mul,coeff_C_mul_X_pow]
  simp_rw [eq]
  by_cases h : i = 0
  · rw [ite_eq_left h,ite_eq_left h]
    have hz : (∑ j ∈ range d, ((m+d).choose j:ℚ) *
        (if i = d-j then (-1:ℚ)^j else 0)) = 0 := by
      apply sum_eq_zero
      intro j hj
      rw [mem_range] at hj
      rw [ite_eq_right (by omega),mul_zero]
    rw [hz,add_zero]
  · rw [ite_eq_right h,ite_eq_right h,zero_add,sum_eq_single_of_mem (d-i)
      (mem_range.mpr (by omega))]
    · rw [ite_eq_left (by omega)]
    · intro j hj hj'
      rw [mem_range] at hj
      rw [ite_eq_right (by omega),mul_zero]

lemma constantBin {m d : ℕ} (hd : 0 < d) :
    ((m+d).choose d:ℚ)*(1-frac16 m d) = ((m+d-1).choose (d-1):ℚ) := by
  have e := Nat.add_one_mul_choose_eq (m+d-1) (d-1)
  rw [Nat.sub_add_cancel (show 1 ≤ m+d by omega),Nat.sub_add_cancel hd] at e
  have eq : ((m:ℚ)+d)*(↑((m+d-1).choose (d-1))) = ((m+d).choose d:ℚ)*d := by
    exact_mod_cast e
  unfold frac16
  field_simp
  linarith

lemma highBin {m d i : ℕ} (hi : i ≤ d) :
    ((m+d).choose d:ℚ) * d.choose i / ((m+i).choose i:ℚ) = (m+d).choose (d-i) := by
  have pos : (0:ℚ) < (m+i).choose i := by exact_mod_cast Nat.choose_pos (by omega)
  have e := Nat.choose_mul (n := m+d) (k := d) (s := d-i) (by omega)
  rw [Nat.choose_symm hi, show m+d-(d-i) = m+i by omega,
    show d-(d-i) = i by omega] at e
  rw [div_eq_iff pos.ne']
  exact_mod_cast e

lemma lowVanish {m d : ℕ} (hm : 0 < m) (hi : i < (d+1)/2) :
    (topChar m d + trans16 m (X-1) (result16 m) d).coeff i = 0 := by
  rw [result16,transComp,sub_add_cancel,coeff_add,topCharCoeff _ hi,xFormula hm hi]
  by_cases it : i = 0
  · subst i
    simp only [ite_true,Nat.add_zero,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,
      one_mul,mul_one,div_one]
    linear_combination -((-1:ℚ)^d)*constantBin (m := m) (d := d) (by omega)
  · rw [ite_eq_right it,ite_eq_right it,zero_mul,sub_zero]
    have e := highBin (m := m) (d := d) (i := i) (by omega)
    linear_combination -((-1:ℚ)^(d-i))*e

lemma notTop16 (hk : k ≤ N) (hf : F.card < k) : F ≠ univ := by
  intro e
  rw [e,card_univ,Fintype.card_fin] at hf
  omega

lemma klTop (hk : k < N) (hf : F.card < k) (fuel : ℕ) (enough : k-F.card ≤ fuel) :
    klPolyAux (uniformMatroid k N) F univ fuel = result16 (N-k) (k-F.card) := by
  induction fuel generalizing F with
  | zero => omega
  | succ fuel ih =>
    let Q (H : Finset (Fin N)) := if H = univ then (1:Poly16)
      else result16 (N-k) (k-H.card)
    have e (H : Finset (Fin N)) (hh : H.card < k) :
        Q H = result16 (N-k) (k-H.card) := ite_eq_right (notTop16 hk.le hh)
    rw [← e F hf]
    apply klRecover hf (subset_univ _) (notTop16 hk.le hf) (k-F.card) fuel
      (by rw [rankAll16 hk.le]) Q
    · intro H hH
      obtain ⟨h,lt,_⟩ := mem_filter.mp hH
      rcases (allFlats hk.le H).mp (mem_filter.mp h).2 with hh | rfl
      · rw [e H hh]
        exact ih hh (by have := card_lt_card lt;omega)
      · simp [Q,klSelf]
    · intro i hi
      rw [closedTop hk.le,sum_insert (omitFull hk.le F),charTop hk hf,
        show Q univ = 1 by simp [Q],mul_one]
      rw [sumSmall hf _ (fun j => (X-1)^j * result16 (N-k) (k-F.card-j)) (by
        intro H f h
        rw [charSmall h f,e H h,show k-F.card-(H.card-F.card) = k-H.card by
          have := card_le_card f;omega])]
      have vanish := lowVanish (m := N-k) (by omega) hi
      rw [trans16,show N-k+(k-F.card) = N-F.card by omega] at vanish
      exact vanish
    · intro i hi
      rw [e F hf]
      exact highZero _ hi

lemma signProd {R : Type} [CommRing R] (hj : j ≤ d) :
    (-1:R)^d * (-1)^(d-j) = (-1)^j := by
  have e : (-1:R)^d = (-1)^j * (-1)^(d-j) := by
    rw [← pow_add,Nat.add_sub_of_le hj]
  rw [e,mul_assoc,← mul_pow]
  simp

lemma inverseSum (m d : ℕ) : (-1:Poly16)^d * result16 m d +
    (∑ j ∈ range d, ((m+d).choose j:Poly16) * ((-1)^j * inverse16 m (d-j))) = 0 := by
  rw [result16,trans16,mul_sum,← sum_add_distrib]
  apply sum_eq_zero
  intro j hj
  have e := signProd (R := Poly16) (mem_range.mp hj).le
  rw [one_pow,one_mul,signed16]
  linear_combination -((m+d).choose j:Poly16) * inverse16 m (d-j) * e

lemma invSelf (M : FinMatroid N) (F : Finset (Fin N)) (fuel : ℕ) :
    invKlPolyAux M F F fuel = 1 := by cases fuel <;> simp [invKlPolyAux]

lemma invTop (hk : k < N) (hf : F.card < k) (fuel : ℕ) (enough : k-F.card ≤ fuel) :
    invKlPolyAux (uniformMatroid k N) F univ fuel = inverse16 (N-k) (k-F.card) := by
  induction fuel generalizing F with
  | zero => omega
  | succ fuel ih =>
    let M := uniformMatroid k N
    let Q (H : Finset (Fin N)) := if H = univ then (1:Poly16)
      else inverse16 (N-k) (k-H.card)
    have e (H : Finset (Fin N)) (hh : H.card < k) :
        Q H = inverse16 (N-k) (k-H.card) := ite_eq_right (notTop16 hk.le hh)
    let T (H : Finset (Fin N)) := (-1:Poly16)^(matroidRankFun M H - matroidRankFun M F) *
      klPolyAux M F H N
    have total : (∑ H ∈ closed16 M F univ, T H*Q H) = 0 := by
      unfold M
      rw [closedTop hk.le,sum_insert (omitFull hk.le F)]
      have top : T univ * Q univ = (-1:Poly16)^(k-F.card) * result16 (N-k) (k-F.card) := by
        unfold T M
        rw [rankAll16 hk.le,rankSmall hf.le,klTop hk hf N (by omega),
          show Q univ = 1 by simp [Q],mul_one]
      rw [top,sumSmall hf _ (fun j => (-1:Poly16)^j * inverse16 (N-k) (k-F.card-j)) (by
        intro H f h
        have := card_le_card f
        unfold T M
        rw [rankSmall h.le,rankSmall hf.le,klBoolean h f N (by omega),mul_one,e H h,
          show k-F.card-(H.card-F.card) = k-H.card by omega])]
      have z := inverseSum (N-k) (k-F.card)
      rw [show N-k+(k-F.card) = N-F.card by omega] at z
      exact z
    rw [closedInsert (flatSmall hf) (subset_univ _),sum_insert (omitFirst _ _ _),
      show T F = 1 by simp [T,klSelf],one_mul,e F hf] at total
    rw [invKlPolyAux,ite_eq_right (notTop16 hk.le hf),ite_eq_left (subset_univ _),
      eq_neg_of_add_eq_zero_left total]
    congr 1
    apply sum_congr rfl
    intro H hH
    obtain ⟨h,lt,_⟩ := mem_filter.mp hH
    change T H * invKlPolyAux M H univ fuel = T H * Q H
    congr 1
    rcases (allFlats hk.le H).mp (mem_filter.mp h).2 with hh | rfl
    · rw [e H hh]
      exact ih hh (by have := card_lt_card lt;omega)
    · simp [Q,invSelf]

theorem prove_claim_16 : Audit.A1640.claim_16 := by
  intro k n hk hkn
  rw [invKlPoly,invTop hkn (by simp;omega) n (by omega),card_empty,Nat.sub_zero,inverse16,
    Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have hki : i ≤ k := by omega
  rw [← mul_assoc,← map_mul]
  congr 2
  unfold core16 frac16
  rw [Nat.sub_add_cancel hkn.le, Nat.cast_sub hkn.le, Nat.cast_sub hki]
  have hm : (i:ℚ) ≤ k := by exact_mod_cast hki
  have hh : (k:ℚ) < n := by exact_mod_cast hkn
  have h₀ : 0 < (n:ℚ)-k+i := by linarith
  have h₁ : 0 < (n:ℚ)-i := by linarith
  rw [show (n:ℚ)-k+(k-i) = n-i by ring]
  field_simp
  ring

def weight14 (r i j : ℕ) : ℚ := (-1:ℚ)^(i+j+1) * (r.choose j:ℚ)
def tail14 (m r i : ℕ) : ℚ :=
  ∑ j ∈ Ioc i r, weight14 r i j * (frac16 m i - frac16 m j)

lemma triple14 (m : ℕ) (hi : i ≤ k-j) (hj : j ≤ k) :
    ((m+k).choose j:ℚ) * (m+(k-j)).choose (k-j) * (k-j).choose i =
      ((m+k).choose i:ℚ) * (m+(k-i)).choose (k-i) * (k-i).choose (k-j-i) := by
  have eq : (m+k).choose j * (m+(k-j)).choose (k-j) * (k-j).choose i =
      (m+k).choose i * (m+(k-i)).choose (k-i) * (k-i).choose (k-j-i) := by
    rw [show m+(k-j) = m+k-j by omega,show m+(k-i) = m+k-i by omega,
      ← Nat.choose_mul (n := m+k) hj,← Nat.choose_mul (n := m+k) (k := k) (s := i) (by omega),
      Nat.choose_symm_of_eq_add (n := k-j) (a := i) (b := k-j-i) (by omega),
      Nat.choose_symm_of_eq_add (n := k-i) (a := k-j-i) (b := j) (by omega)]
    rw [mul_assoc,mul_assoc]
    have a := Nat.choose_mul (n := k) (k := k-j) (s := i) hi
    rw [Nat.choose_symm hj,show k-j-i = k-i-j by omega,
      Nat.choose_symm (n := k-i) (k := j) (by omega)] at a
    rw [Nat.choose_symm (n := k-j) (k := i) hi,a]
  exact_mod_cast eq

lemma expand14 (m k i : ℕ) (hi : i ≤ k) :
    (result16 m k).coeff i =
      ((m+k).choose i:ℚ) * (m+(k-i)).choose (k-i) * tail14 m (k-i) i := by
  rw [result16,trans16,finsetSum_coeff]
  let f (j : ℕ) := (((m+k).choose j:Poly16) * (1^j * signed16 m (k-j))).coeff i
  have step (j : ℕ) : f j =
      ((m+k).choose j:ℚ) * (-((-1:ℚ)^(k-j) *
        (if i < (k-j+1)/2 then core16 m (k-j) i else 0))) := by
    unfold f
    rw [one_pow,one_mul,show ((m+k).choose j:Poly16) = C ((m+k).choose j:ℚ)
      from (map_natCast _ _).symm,coeff_C_mul,signedCoeff]
  change ∑ j ∈ range k, f j = _
  have eq : ∑ j ∈ range k, f j = ∑ j ∈ range (k-i-i), f j := by
    symm
    apply sum_subset (range_mono (by omega))
    intro j hj h
    rw [mem_range] at hj h
    rw [step,ite_eq_right (by omega)]
    ring
  rw [eq,tail14,mul_sum]
  apply sum_bij (fun j _ => k-j-i)
  · intro j hj
    rw [mem_range] at hj
    rw [mem_Ioc]
    omega
  · intro j hj l hl e
    rw [mem_range] at hj hl
    omega
  · intro h hh
    rw [mem_Ioc] at hh
    exact ⟨k-i-h,mem_range.mpr (by omega),by omega⟩
  · intro j hj
    rw [mem_range] at hj
    rw [step,ite_eq_left (by omega),core16,weight14,
      show i+(k-j-i)+1 = k-j+1 by omega,pow_succ]
    linear_combination -((-1:ℚ)^(k-j)*(frac16 m i-frac16 m (k-j-i))) *
      triple14 (k := k) (j := j) (i := i) m (by omega) (by omega)

lemma weightTail {r : ℕ} (hi : i < r) :
    ∑ j ∈ Ioc i r, weight14 r i j = ((r-1).choose i:ℚ) := by
  have pos : 0 < r := by omega
  have all := alternatingFull ℚ r
  have e : range (r+1) = range (i+1) ∪ Ioc i r := by
    ext x; simp only [mem_union,mem_range,mem_Ioc];omega
  have dis : Disjoint (range (i+1)) (Ioc i r) := by
    rw [Finset.disjoint_left]
    intro j hj hk
    rw [mem_range] at hj
    rw [mem_Ioc] at hk
    omega
  rw [e,sum_union dis,ite_eq_right pos.ne'] at all
  have l : -(∑ j ∈ range (i+1), (r.choose j:ℚ)*(-1)^j) =
      (-1:ℚ)^(i+1)*(r-1).choose i := by
    have h := alternatingCut (r-1) i
    rw [Nat.sub_add_cancel pos] at h
    exact_mod_cast h
  calc
    _ = (-1:ℚ)^(i+1) * ∑ j ∈ Ioc i r, (r.choose j:ℚ)*(-1)^j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [weight14,show i+j+1 = i+1+j by omega,pow_add]
      ring
    _ = _ := by
      rw [eq_neg_of_add_eq_zero_right all,l,← mul_assoc,← mul_pow]
      simp

def gap14 (m i : ℕ) : ℚ := (i:ℚ)/((m+i)*((m:ℚ)+i+1))
def flow14 (m i j : ℕ) : ℚ := j*((j:ℚ)-i-1)/(((m:ℚ)+i+1)*((m:ℚ)+j))

lemma increment14 (m r : ℕ) (hi : 0 < i) (hj : i < j) :
    (((m:ℚ)+r+1)/(m+1)) * (frac16 (m+1) i - frac16 (m+1) j) -
      (frac16 m i - frac16 m j) =
    gap14 m i + flow14 m i j +
      ((r:ℚ)-j)*((j:ℚ)-i) / (((m:ℚ)+i+1)*((m:ℚ)+j+1)) := by
  have jp : 0 < j := by omega
  unfold frac16 gap14 flow14
  push_cast
  field_simp
  ring

lemma weightNext {r : ℕ} (hj : j ≤ r) (i : ℕ) :
    weight14 r i (j+1)*((j:ℚ)+1) = -weight14 r i j*((r:ℚ)-j) := by
  have e : (r.choose (j+1):ℚ)*((j:ℚ)+1) = (r.choose j:ℚ)*((r:ℚ)-j) := by
    rw [← Nat.cast_sub hj]
    exact_mod_cast Nat.choose_succ_right_eq r j
  unfold weight14
  rw [show i+(j+1)+1 = i+j+1+1 by omega,pow_succ (-1:ℚ) (i+j+1)]
  linear_combination -((-1:ℚ)^(i+j+1))*e

lemma weightedGap (m r : ℕ) (hi : 0 < i) (hj : j ∈ Ioc i r) :
    weight14 r i j * ((((m:ℚ)+r+1)/(m+1)) * (frac16 (m+1) i - frac16 (m+1) j) -
      (frac16 m i - frac16 m j)) =
    weight14 r i j * gap14 m i +
      (weight14 r i j * flow14 m i j - weight14 r i (j+1) * flow14 m i (j+1)) := by
  obtain ⟨ij,jr⟩ := mem_Ioc.mp hj
  rw [increment14 _ _ hi ij]
  unfold flow14
  push_cast
  linear_combination ((j:ℚ)-i)/(((m:ℚ)+i+1)*((m:ℚ)+j+1)) * weightNext jr i

lemma tailGap (m r : ℕ) (hi : 0 < i) (hir : i < r) :
    (((m:ℚ)+r+1)/(m+1))*tail14 (m+1) r i - tail14 m r i =
    ((r-1).choose i:ℚ)*gap14 m i := by
  let D (j : ℕ) := weight14 r i j * flow14 m i j
  have zero : ∑ j ∈ Ioc i r, (D j - D (j+1)) = 0 := by
    have e : Ioc i r = Ico (i+1) (r+1) := by
      ext j; simp only [mem_Ioc,mem_Ico];omega
    rw [e]
    have h := Finset.sum_Ico_sub D (show i+1 ≤ r+1 by omega)
    rw [sum_sub_distrib] at h ⊢
    have h0 : D (i+1) = 0 := by simp [D,flow14]
    have h1 : D (r+1) = 0 := by simp [D,weight14]
    rw [h0,h1] at h
    linarith
  calc
    _ = ∑ j ∈ Ioc i r, (weight14 r i j*gap14 m i + (D j-D (j+1))) := by
      rw [tail14,tail14,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro j hj
      exact (show _ = weight14 r i j * ((((m:ℚ)+r+1)/(m+1)) *
        (frac16 (m+1) i - frac16 (m+1) j) - (frac16 m i - frac16 m j)) by ring).trans
        (weightedGap m r hi hj)
    _ = _ := by rw [sum_add_distrib,zero,add_zero,← sum_mul,weightTail hir]

lemma ratBinomial (n j : ℕ) : ratChoose (n:ℚ) j = n.choose j := by
  unfold ratChoose
  by_cases h : j ≤ n
  · have e : (∏ i ∈ range j, ((n:ℚ)-i)) = (n.descFactorial j:ℚ) := by
      rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
      apply prod_congr rfl
      intro i hi
      rw [Nat.cast_sub ((mem_range.mp hi).le.trans h)]
    rw [e,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
      mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.factorial_ne_zero j))]
  · rw [prod_eq_zero (mem_range.mpr (lt_of_not_ge h)) (sub_self _),
      zero_div,Nat.choose_eq_zero_of_lt (lt_of_not_ge h),Nat.cast_zero]

lemma chooseShift14 {r : ℕ} (hr : 0 < r) (h : i ≤ r) :
    ((r-1).choose i:ℚ)*r = (r.choose i:ℚ)*((r:ℚ)-i) := by
  have e := Nat.choose_mul_succ_eq (r-1) i
  rw [Nat.sub_add_cancel hr] at e
  rw [← Nat.cast_sub h]
  exact_mod_cast e

lemma positiveStep (m r : ℕ) (hi : 0 < i) (hir : i < r) :
    (r:ℚ)*((m+r).choose r:ℚ) * ((r-1).choose i:ℚ)*gap14 m i =
      ((r+m).choose (m+i+1):ℚ) * ratChoose ((i:ℚ)-1+m) m := by
  have rp : 0 < r := by omega
  have eq : ((m+r).choose r:ℚ) * ((r-1).choose i:ℚ) * r =
      ((m+r).choose (m+i+1):ℚ)*((m:ℚ)+i+1)*(m+i).choose m := by
    have e : ((m+r).choose r:ℚ) * r.choose i =
        ((m+r).choose (m+i):ℚ) * (m+i).choose m := by
      have h := Nat.choose_mul (n := m+r) (k := m+i) (s := m) (by omega)
      rw [show m+r-m = r by omega, show m+i-m=i by omega,
        Nat.choose_symm_add (a := m) (b := r)] at h
      exact_mod_cast h.symm
    have b : ((m+r).choose (m+i):ℚ)*((r:ℚ)-i) =
        ((m+r).choose (m+i+1):ℚ)*((m:ℚ)+i+1) := by
      have h := Nat.choose_succ_right_eq (m+r) (m+i)
      rw [show m+r-(m+i) = r-i by omega] at h
      rw [← Nat.cast_sub hir.le]
      exact_mod_cast h.symm
    rw [mul_assoc,chooseShift14 rp hir.le,← mul_assoc,e,mul_right_comm,b]
  have c : ((i-1+m).choose m:ℚ)*((m:ℚ)+i) = ((m+i).choose m:ℚ)*i := by
    have e := chooseShift14 (r := m+i) (i := m) (by omega) (by omega)
    rw [show m+i-1 = i-1+m by omega] at e
    push_cast at e
    convert e using 1
    ring
  have he : (i:ℚ)-1+m = (↑(i-1+m):ℚ) := by
    rw [Nat.cast_add,Nat.cast_sub hi,Nat.cast_one]
  rw [he,ratBinomial,add_comm r m]
  have el : (r:ℚ)*((m+r).choose r:ℚ)*((r-1).choose i:ℚ) =
      ((m+r).choose (m+i+1):ℚ)*((m:ℚ)+i+1)*(m+i).choose m := by
    rw [← eq];ring
  rw [el,gap14]
  field_simp
  linear_combination -((m+r).choose (m+i+1):ℚ)*c

lemma chooseGrowth (m r : ℕ) :
    ((m+1+r).choose r:ℚ) = ((m+r).choose r:ℚ)*(((m:ℚ)+r+1)/(m+1)) := by
  have h := Nat.choose_mul_succ_eq (m+r) r
  rw [show m+r+1-r = m+1 by omega, show m+r+1 = m+1+r by omega] at h
  rw [← mul_div_assoc,eq_div_iff (by positivity)]
  rw [show (m:ℚ)+r+1 = m+1+r by ring]
  exact_mod_cast h.symm

lemma tailPositive (r : ℕ) (hi : 0 < i) (hir : i < r) (m : ℕ) :
    (r:ℚ)*((m+r).choose r:ℚ)*tail14 m r i =
      ∑ h ∈ range m, ((r+h).choose (h+i+1):ℚ) * ratChoose ((i:ℚ)-1+h) h := by
  induction m with
  | zero => simp [tail14,frac16]
  | succ m ih =>
    rw [sum_range_succ, ← ih,← positiveStep m r hi hir,chooseGrowth]
    linear_combination (r:ℚ)*((m+r).choose r:ℚ)*tailGap m r hi hir

lemma tailConstant {r m : ℕ} (hr : 0 < r) (hm : 0 < m) :
    tail14 m r 0 = 1/((m+r).choose r:ℚ) := by
  have one : frac16 m 0 = 1 := by simp [frac16,hm.ne']
  let f (j : ℕ) := (r.choose j:ℚ)*(-1)^j*(frac16 m j-1)
  have e : (∑ j ∈ range (r+1), f j) = 1/((m+r).choose r:ℚ) := by
    unfold f
    rw [altSub,weightedAlt hm,ite_eq_right hr.ne',zero_mul,sub_zero]
  rw [← e,tail14]
  have sub : Ioc 0 r ⊆ range (r+1) := fun j hj => mem_range.mpr
    (Nat.lt_succ_of_le (mem_Ioc.mp hj).2)
  rw [← Finset.sum_subset sub (f := f) (by
    intro j hj h
    rw [mem_Ioc] at h
    rw [mem_range] at hj
    simp [show j = 0 by omega,f,one])]
  apply sum_congr rfl
  intro j _
  rw [weight14,zero_add,pow_succ,one]
  unfold f
  ring

lemma ratZero {h : ℕ} (hh : h ≠ 0) : ratChoose ((0:ℚ)-1+h) h = 0 := by
  have e : (0:ℚ)-1+h = (↑(h-1):ℚ) := by
    rw [Nat.cast_sub (show 1 ≤ h by omega),Nat.cast_one];ring
  rw [e,ratBinomial,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]

lemma tailSum14 (r : ℕ) (hir : i < r) (hm : 0 < m) :
    (r:ℚ)*((m+r).choose r:ℚ)*tail14 m r i =
      ∑ h ∈ range m, ((r+h).choose (h+i+1):ℚ) * ratChoose ((i:ℚ)-1+h) h := by
  by_cases hi : i = 0
  · subst i
    rw [tailConstant hir hm,sum_eq_single_of_mem 0 (mem_range.mpr hm)]
    · have p : (0:ℚ) < (m+r).choose r := by exact_mod_cast Nat.choose_pos (by omega)
      simp [ratChoose,p.ne']
    · intro j _ je
      rw [Nat.cast_zero,ratZero je,mul_zero]
  exact tailPositive r (Nat.pos_of_ne_zero hi) hir m

theorem prove_claim_14 : Audit.A1640.claim_14 := by
  intro k n i hk hkn hi
  have hki : i < k-i := by omega
  have hl : (i:ℚ) < k := by exact_mod_cast (show i<k by omega)
  rw [klPoly,klTop hkn (by simp;omega) n (by omega),card_empty,Nat.sub_zero,
    expand14 _ _ _ (by omega), Nat.sub_add_cancel hkn.le,
    ← tailSum14 _ hki (show 0 < n-k by omega)]
  have pos : (k:ℚ)-i ≠ 0 := (sub_pos.mpr hl).ne'
  rw [Nat.cast_sub (show i ≤ k by omega)]
  field_simp

-- Theorem 4.12. For r = k - i, take a second binomial transform.
def B18 (m r i : ℕ) := ∑ u ∈ range (i+1), (i.choose u:ℚ)*tail14 m r u

lemma zCoeff (hk : 0 < k) (h : k < n) (i : ℕ) :
    (zPoly (uniformMatroid k n)).coeff i =
      (if i = k then 1 else 0) +
      ∑ j ∈ range k, (n.choose j:ℚ) *
        (if j ≤ i then (result16 (n-k) (k-j)).coeff (i-j) else 0) := by
  let M := uniformMatroid k n
  have e : flatsFinset M = insert univ (small16 k (∅ : Finset (Fin n))) := by
    rw [← closedTop h.le]
    simp [closed16,M]
  rw [zPoly,e,sum_insert (omitFull h.le _),rankAll16 h.le,klSelf,mul_one,coeff_add,
    coeff_X_pow,finsetSum_coeff]
  congr 1
  have hf : (∅ : Finset (Fin n)).card < k := hk
  have b := sumSmall hf (fun H => (X ^ matroidRankFun M H * klPolyAux M H univ n).coeff i)
    (fun j => if j ≤ i then (result16 (n-k) (k-j)).coeff (i-j) else 0) (by
      intro H _ hh
      unfold M
      rw [rankSmall hh.le,klTop h hh n (by omega),coeff_X_pow_mul',card_empty,Nat.sub_zero])
  simpa only [card_empty,Nat.sub_zero] using b

lemma zInside (h : k < n) (hi : i < k) :
    (zPoly (uniformMatroid k n)).coeff i =
      (n.choose i:ℚ)*((n-k+(k-i)).choose (k-i):ℚ)*B18 (n-k) (k-i) i := by
  rw [zCoeff (by omega) h,ite_eq_right hi.ne,zero_add]
  rw [← sum_subset (range_mono (show i+1 ≤ k from hi)) (by
    intro j _ hj
    rw [mem_range] at hj
    rw [ite_eq_right (by omega),mul_zero])]
  rw [B18,mul_sum,← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [Nat.add_sub_cancel,ite_eq_left (by omega), expand14 _ _ _ (by omega),
    show i-(i-j)=j by omega, show k-(i-j)-j=k-i by omega,
    show n-k+(k-(i-j))=n-(i-j) by omega]
  have b := Nat.choose_mul (n := n) (k := i) (s := i-j) (by omega)
  rw [Nat.choose_symm (by omega : j ≤ i),show i-(i-j)=j by omega] at b
  have e : (n.choose (i-j):ℚ)*(n-(i-j)).choose j =
      (n.choose i:ℚ)*i.choose j := by exact_mod_cast b.symm
  linear_combination ((n-k+(k-i)).choose (k-i):ℚ)*tail14 (n-k) (k-i) j * e

lemma zLast (hk : 0 < k) (h : k < n) :
    (zPoly (uniformMatroid k n)).coeff k = 1 := by
  rw [zCoeff hk h,ite_eq_left rfl]
  suffices (∑ j ∈ range k, (n.choose j:ℚ) *
      (if j ≤ k then (result16 (n-k) (k-j)).coeff (k-j) else 0)) = 0 by rw [this,add_zero]
  apply sum_eq_zero
  intro j hj
  rw [mem_range] at hj
  rw [ite_eq_left hj.le,highZero (n-k) (by omega),mul_zero]

def H18 (i r j : ℕ) : ℚ := ((i-1).choose j:ℚ)*(r-1).choose j
def D18 (i r m : ℕ) : ℚ := ∑ j ∈ range i, H18 i r j / ((m:ℚ)+j)
def E18 (i r j : ℕ) : ℚ := ((i-1+j).choose j:ℚ)*(r-1+j).choose j

lemma stepTail18 {r : ℕ} (hr : 0 < r) (m j : ℕ) :
    tail14 m r j + tail14 m r (j+1) =
      ((r-1).choose j:ℚ)*(frac16 m j-frac16 m (j+1)) := by
  by_cases l : j < r
  · have e : Ioc j r = insert (j+1) (Ioc (j+1) r) := by
      ext u; simp only [mem_Ioc,mem_insert];omega
    rw [← weightTail l,Finset.sum_mul,tail14,tail14,e,sum_insert (by simp),
      sum_insert (by simp),add_assoc,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro h _
    unfold weight14
    rw [show j+1+h+1 = j+h+1+1 by omega,pow_succ (-1:ℚ) (j+h+1)]
    ring
  · simp [tail14,Ioc_eq_empty_of_le (show r ≤ j by omega),
      Ioc_eq_empty_of_le (show r ≤ j+1 by omega),Nat.choose_eq_zero_of_lt (show r-1 < j by omega)]

lemma doubleTransform {r : ℕ} (hi : 0 < i) (hr : 0 < r) (m : ℕ) :
    B18 m r i = m * (D18 i r m - D18 i r (m+1)) := by
  let f := tail14 m r
  have e : B18 m r i = ∑ j ∈ range i, ((i-1).choose j:ℚ)*(f j+f (j+1)) := by
    have d : ∑ j ∈ range i, ((i-1).choose j:ℚ)*f j =
        (∑ j ∈ range i, ((i-1).choose (j+1):ℚ)*f (j+1)) + f 0 := by
      have z := sum_range_succ' (fun j => ((i-1).choose j:ℚ)*f j) i
      rw [sum_range_succ,Nat.choose_eq_zero_of_lt (show i-1 < i by omega)] at z
      simpa using z
    rw [B18,sum_range_succ']
    simp_rw [mul_add]
    rw [sum_add_distrib,d,add_right_comm,← sum_add_distrib]
    simp only [Nat.choose_zero_right,Nat.cast_one,one_mul]
    congr 1
    apply sum_congr rfl
    intro j _
    have b := Nat.choose_succ_succ (i-1) j
    rw [Nat.succ_eq_add_one,Nat.sub_add_cancel hi] at b
    rw [b,Nat.cast_add]
    unfold f
    ring
  rw [e,D18,D18,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold f
  rw [stepTail18 hr]
  unfold H18 frac16
  push_cast
  rw [show (m:ℚ)+1+j = m+(j+1) by ring]
  ring

lemma size18 {r : ℕ} (hi : 0 < i) (hr : 0 < r) :
    ((i:ℚ)+r)*((i:ℚ)+r-1)*(∑ j ∈ range i, H18 i r j) =
      (i:ℚ)*r*((i+r).choose i:ℚ) := by
  have raw : (∑ j ∈ range i, H18 i r j) = ((i+r-2).choose (i-1):ℚ) := by
    rw [show i+r-2 = (r-1)+(i-1) by omega,Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.succ_eq_add_one,Nat.sub_add_cancel hi,
      Nat.cast_sum]
    apply sum_congr rfl
    intro j hj
    simp only [Nat.cast_mul,H18]
    rw [Nat.choose_symm (show j ≤ i-1 by rw [mem_range] at hj;omega),mul_comm]
  rw [raw]
  have a := Nat.add_one_mul_choose_eq (i+r-1) (i-1)
  have b := Nat.choose_mul_succ_eq (i+r-2) (i-1)
  rw [show i+r-1+1=i+r by omega,Nat.sub_add_cancel hi] at a
  rw [show i+r-2+1=i+r-1 by omega,show i+r-1-(i-1)=r by omega] at b
  rw [← Nat.cast_add, ← Nat.cast_one (R := ℚ),
      ← Nat.cast_sub (show 1 ≤ i+r by omega)]
  exact_mod_cast (show (i+r)*(i+r-1)*(i+r-2).choose (i-1) = i*r*(i+r).choose i by
    calc
      _ = (i+r)*((i+r-2).choose (i-1)*(i+r-1)) := by ring
      _ = ((i+r)*(i+r-1).choose (i-1))*r := by rw [b];ring
      _ = _ := by rw [a];ring)

lemma hStep18 {r : ℕ} (hi : 0 < i) (hr : 0 < r) (j : ℕ) :
    ((j:ℚ)+1)^2 * H18 i r (j+1) = ((i:ℚ)-1-j)*((r:ℚ)-1-j)*H18 i r j := by
  have e (z : ℕ) (hz : 0 < z) :
      ((j:ℚ)+1)*((z-1).choose (j+1):ℚ) = ((z:ℚ)-1-j)*((z-1).choose j:ℚ) := by
    by_cases h : j ≤ z-1
    · have eq : (z:ℚ)-1-j = (↑(z-1-j):ℚ) := by
        rw [Nat.cast_sub h,Nat.cast_sub hz,Nat.cast_one]
      rw [eq,mul_comm,mul_comm _ (↑((z-1).choose j):ℚ)]
      exact_mod_cast Nat.choose_succ_right_eq (z-1) j
    · rw [Nat.choose_eq_zero_of_lt (show z-1 < j+1 by omega),
        Nat.choose_eq_zero_of_lt (show z-1 < j by omega)]
      simp
  unfold H18
  rw [sq,mul_mul_mul_comm,e _ hi,e _ hr]
  ring

lemma eStep18 {r : ℕ} (hi : 0 < i) (hr : 0 < r) (j : ℕ) :
    ((j:ℚ)+1)^2 * E18 i r (j+1) = ((i:ℚ)+j)*((r:ℚ)+j)*E18 i r j := by
  have e (z : ℕ) (hz : 0 < z) :
      ((j:ℚ)+1)*((z-1+(j+1)).choose (j+1):ℚ) = ((z:ℚ)+j)*((z-1+j).choose j:ℚ) := by
    have h := Nat.add_one_mul_choose_eq (z-1+j) j
    have l : z-1+j+1 = z+j := by omega
    rw [l] at h
    rw [show z-1+(j+1)=z+j by omega,mul_comm]
    exact_mod_cast h.symm
  unfold E18
  rw [sq,mul_mul_mul_comm,e _ hi,e _ hr]
  ring

lemma dStep18 {r : ℕ} (hi : 0 < i) (hr : 0 < r) (m : ℕ) :
    ((i:ℚ)+m)*((r:ℚ)+m)*D18 i r (m+1) - (m:ℚ)^2*D18 i r m =
      ((i:ℚ)+r-1)*(∑ j ∈ range i, H18 i r j) := by
  let f (j : ℕ) := (j:ℚ)^2 * H18 i r j / ((m:ℚ)+j)
  have z : f i = 0 := by simp [f,H18,Nat.choose_eq_zero_of_lt (show i-1 < i by omega)]
  have tot := Finset.sum_range_sub f i
  rw [z,show f 0 = 0 by simp [f],sub_zero] at tot
  rw [← sub_eq_zero,← tot]
  unfold D18
  rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold f
  push_cast
  rw [hStep18 hi hr]
  by_cases pos : m+j = 0
  · have mz : m = 0 := by omega
    have jz : j = 0 := by omega
    rw [mz,jz]
    norm_num
    ring
  have mp : 0 < (m:ℚ)+j := by exact_mod_cast Nat.pos_of_ne_zero pos
  field_simp
  ring

lemma dSum18 {r : ℕ} (hi : 0 < i) (hr : 0 < r) (m : ℕ) :
    (m:ℚ)^2*E18 i r m*D18 i r m =
    ((i:ℚ)+r-1)*(∑ j ∈ range i, H18 i r j)*(∑ h ∈ range m, E18 i r h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,Nat.cast_add,Nat.cast_one,eStep18 hi hr]
    linear_combination E18 i r m * dStep18 hi hr m + ih

def zTerm18 (m i r j : ℕ) : ℚ :=
  (((i:ℚ)*((j:ℚ)-m+1)+m)/(((j:ℚ)+1)*m)) *
    ratChoose ((i:ℚ)-1+j) j * ((r+j).choose j:ℚ)

lemma eScale18 (z j : ℕ) (hz : 0 < z) :
    (z:ℚ)*((z+j).choose j:ℚ) = ((z:ℚ)+j)*((z-1+j).choose j:ℚ) := by
  have e := chooseShift14 (r := z+j) (i := j) (by omega) (by omega)
  rw [show z+j-1=z-1+j by omega] at e
  push_cast at e
  linear_combination -e

lemma telescope18 {r : ℕ} (hi : 0 < i) (hr : 0 < r) (hm : 0 < m) :
    (m:ℚ)*(i+r:ℚ)*(∑ h ∈ range m, zTerm18 m i r h) =
    (m*(i+r:ℚ)+(i:ℚ)*r)*(∑ h ∈ range m, E18 i r h) - (m:ℚ)^2*E18 i r m := by
  let f (j : ℕ) := ((i:ℚ)*j^2 - m*(i+r:ℚ)*j)*E18 i r j
  have loc (j : ℕ) : (r:ℚ)*m*(i+r:ℚ)*zTerm18 m i r j -
      r*(m*(i+r:ℚ)+(i:ℚ)*r)*E18 i r j = f (j+1)-f j := by
    have he : E18 i r (j+1) = ((i:ℚ)+j)*((r:ℚ)+j)*E18 i r j/((j:ℚ)+1)^2 :=
      (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans (eStep18 hi hr j))
    have h : ((r+j).choose j:ℚ) = ((r:ℚ)+j)*((r-1+j).choose j:ℚ)/r :=
      (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans (eScale18 r j hr))
    have e : (i:ℚ)-1+j = (↑(i-1+j):ℚ) := by
      rw [Nat.cast_add,Nat.cast_sub hi,Nat.cast_one]
    unfold f zTerm18
    rw [he,e,h,ratBinomial]
    unfold E18
    push_cast
    field_simp
    ring
  have s := Finset.sum_congr (s₁ := range m) rfl (fun j _ => loc j)
  rw [sum_range_sub,sum_sub_distrib,← mul_sum,← mul_sum,show f 0 = 0 by simp [f],sub_zero] at s
  apply mul_left_cancel₀ (show (r:ℚ) ≠ 0 by positivity)
  unfold f at s
  linear_combination s

lemma transformed18 {r : ℕ} (hi : 0 < i) (hr : 0 < r) (hm : 0 < m) :
    ((m+i).choose i:ℚ) * ((m+r).choose r:ℚ) * B18 m r i =
      ((i+r).choose i:ℚ) * ∑ h ∈ range m, zTerm18 m i r h := by
  have c (z : ℕ) (hz : 0 < z) :
      (z:ℚ)*((m+z).choose z:ℚ) = ((z:ℚ)+m)*((z-1+m).choose m:ℚ) := by
    rw [Nat.choose_symm_of_eq_add (n := m+z) (a := z) (b := m) (by omega), add_comm m z]
    exact eScale18 _ _ hz
  have bound : (i:ℚ)*r*((m+i).choose i:ℚ)*((m+r).choose r:ℚ) =
      ((i:ℚ)+m)*((r:ℚ)+m)*E18 i r m := by
    unfold E18
    linear_combination (r:ℚ)*((m+r).choose r:ℚ)*c i hi +
      ((i:ℚ)+m)*((i-1+m).choose m:ℚ)*c r hr
  rw [doubleTransform hi hr]
  apply mul_left_cancel₀ (show (i:ℚ)*r*(i+r:ℚ)*m ≠ 0 by positivity)
  have H := size18 hi hr
  have D := dSum18 hi hr m
  have T := dStep18 hi hr m
  have S := telescope18 hi hr hm
  linear_combination
    ((i:ℚ)+r)*(m:ℚ)^2*(D18 i r m-D18 i r (m+1))*bound +
    ((i:ℚ)+r)*(m*(i+r:ℚ)+(i:ℚ)*r)*D -
    ((i:ℚ)+r)*(m:ℚ)^2*E18 i r m*T +
    (m*(i+r:ℚ)+(i:ℚ)*r)*(∑ h ∈ range m, E18 i r h)*H -
    (m:ℚ)^2*E18 i r m*H -
    (i:ℚ)*r*((i+r).choose i:ℚ)*S

lemma zAllLast (hi : 0 < i) (hm : 0 < m) :
    (∑ j ∈ range m, zTerm18 m i 0 j) = 1 := by
  let f (j : ℕ) := ((j:ℚ)-m)*((i-1+j).choose j:ℚ)
  have term (j : ℕ) : (m:ℚ)*zTerm18 m i 0 j = f (j+1)-f j := by
    have e : (i:ℚ)-1+j = (↑(i-1+j):ℚ) := by
      rw [Nat.cast_add,Nat.cast_sub hi,Nat.cast_one]
    have h := Nat.add_one_mul_choose_eq (i-1+j) j
    rw [show i-1+j+1 = i+j by omega] at h
    have step : ((i+j).choose (j+1):ℚ) = ((i:ℚ)+j)*((i-1+j).choose j:ℚ)/(j+1) := by
      rw [eq_div_iff (by positivity)]
      exact_mod_cast h.symm
    unfold f zTerm18
    rw [e,ratBinomial,zero_add,Nat.choose_self,show i-1+(j+1)=i+j by omega,step]
    push_cast
    field_simp
    ring
  apply mul_left_cancel₀ (show (m:ℚ) ≠ 0 by positivity)
  rw [Finset.mul_sum,Finset.sum_congr rfl (fun j _ => term j),Finset.sum_range_sub]
  simp [f]

lemma zAllFirst (k : ℕ) (hm : 0 < m) :
    (∑ j ∈ range m, zTerm18 m 0 k j) = 1 := by
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hm)]
  · simp [zTerm18,ratChoose,hm.ne']
  · intro j _ ne
    rw [zTerm18,Nat.cast_zero,ratZero ne,mul_zero,zero_mul]

lemma zRatio18 (h : k < n) (hi : i ≤ k) :
    (n.choose (i+(n-k)):ℚ) / (n.choose (n-k):ℚ) =
      (k.choose i:ℚ)/((n-k+i).choose i:ℚ) := by
  have p : (0:ℚ) < n.choose (n-k) := by exact_mod_cast Nat.choose_pos (by omega)
  have q : (0:ℚ) < (n-k+i).choose i := by exact_mod_cast Nat.choose_pos (by omega)
  have e := Nat.choose_mul (n := n) (k := i+(n-k)) (s := n-k) (by omega)
  rw [Nat.choose_symm_of_eq_add (n := i+(n-k)) (a := n-k) (b := i) (by omega),
      show n-(n-k)=k by omega,show i+(n-k)-(n-k)=i by omega,mul_comm (n.choose (n-k))] at e
  rw [div_eq_div_iff p.ne' q.ne',add_comm (n-k) i]
  exact_mod_cast e

lemma zAnswer (hk : 0 < k) (h : k < n) (hi : i ≤ k) :
    (zPoly (uniformMatroid k n)).coeff i =
    ((n.choose (i+(n-k)):ℚ)*n.choose i/n.choose (n-k)) *
      ∑ j ∈ range (n-k), zTerm18 (n-k) i (k-i) j := by
  have hm : 0 < n-k := by omega
  have p : (0:ℚ) < n.choose (n-k) := by exact_mod_cast Nat.choose_pos (by omega)
  rcases eq_or_lt_of_le hi with e | hr
  · subst i
    rw [zLast hk h,Nat.sub_self,zAllLast hk hm,
      show k+(n-k)=n by omega,Nat.choose_self,Nat.cast_one,one_mul,mul_one,
      ← Nat.choose_symm h.le,div_self p.ne']
  rw [zInside h hr]
  by_cases e : i = 0
  · subst i
    rw [Nat.sub_zero,zAllFirst _ hm,B18]
    have q : (0:ℚ) < (n-k+k).choose k := by exact_mod_cast Nat.choose_pos (by omega)
    simp [tailConstant hk hm,p.ne',q.ne']
  have eq := transformed18 (Nat.pos_of_ne_zero e) (Nat.sub_pos_of_lt hr) hm
  rw [show i+(k-i) = k by omega] at eq
  have q : (0:ℚ) < (n-k+i).choose i := by exact_mod_cast Nat.choose_pos (by omega)
  rw [mul_div_right_comm,zRatio18 h hi]
  apply mul_left_cancel₀ q.ne'
  field_simp
  linear_combination (n.choose i:ℚ)*eq

theorem prove_claim_18 : Audit.A1640.claim_18 := by
  intro k n i hk h hi
  rw [zAnswer hk h hi]
  congr 1
  apply sum_congr rfl
  intro j _
  unfold zTerm18
  rw [Nat.cast_sub h.le]
  ring

end Sub.S8434
