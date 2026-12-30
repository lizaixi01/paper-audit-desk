import Mathlib
import Audit.A2694

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11115

open Audit.A2694 Finset
open scoped Classical
variable {s : ℕ}

-- Keep the sign at every position and retain the residues only on S.
def retainK (z : Fin s) (f : KWord 7 → KNode 7 s) (S : Finset (Fin 7))
    (a : KWord 7) (i : Fin 7) : Digit s :=
  ((f a i).1, if i ∈ S then (f a i).2 else z)

theorem needResidue (z : Fin s) (f : KWord 7 → KNode 7 s) (hf : transversalK f) :
    ¬transversalK (retainK z f ∅) := by
  intro h
  let a : KWord 7 := fun _ => 0
  let b : KWord 7 := fun i => if i=0 then 1 else 0
  have hab : a ≠ b := by
    intro e
    have eq := congrFun e 0
    simp [a,b] at eq
  have same (j : Fin 7) (hj : j ≠ 0) : retainK z f ∅ a j = retainK z f ∅ b j := by
    have ha : (f a j).1 = a j := congrFun (hf.1 a) j
    have hb : (f b j).1 = b j := congrFun (hf.1 b) j
    simp only [retainK,notMem_empty,ite_false,ha,hb]
    simp [a,b,hj]
  obtain ⟨_,i,j,hij,hi,hj⟩ := h.2 a b hab
  by_cases e : i = 0
  · exact hj (same j (e ▸ hij.symm))
  exact hi (same i e)

-- A smallest set of retained coordinates has a critical residue position.
-- Deleting it keeps every complementary pair but must eliminate the second
-- difference for at least one pair of vertices.
theorem sparsePair (z : Fin s) (f : KWord 7 → KNode 7 s) (hf : transversalK f) :
    ∃ (K : Finset (KNode 7 s)), isK K ∧ K.card=128 ∧
      ∃ x ∈ K, ∃ y ∈ K, ∃ i j : Fin 7, i ≠ j ∧
        (x i).1 ≠ (y i).1 ∧ (x i).2 = (y i).2 ∧
        (x j).1 = (y j).1 ∧ (x j).2 ≠ (y j).2 ∧
        ∀ t, t ≠ i → t ≠ j → x t = y t := by
  let ok := univ.filter fun S : Finset (Fin 7) => transversalK (retainK z f S)
  have full : univ ∈ ok := by
    have e : retainK z f univ = f := by
      funext a i
      simp [retainK]
    exact mem_filter.mpr ⟨mem_univ _, e.symm ▸ hf⟩
  obtain ⟨S,hs,hmin⟩ := exists_min_image ok Finset.card ⟨univ,full⟩
  let g := retainK z f S
  have hg : transversalK g := (mem_filter.mp hs).2
  have sn : S.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro e
    exact needResidue z f hf (e ▸ (mem_filter.mp hs).2)
  obtain ⟨j,mj⟩ := sn
  let h := retainK z f (S.erase j)
  have bad : ¬∀ a b, a ≠ b → kEdge (h a) (h b) := by
    intro hb
    have t : transversalK h := ⟨hf.1,hb⟩
    exact (card_erase_lt_of_mem mj).not_ge
      (hmin _ (mem_filter.mpr ⟨mem_univ _,t⟩))
  push Not at bad
  obtain ⟨a,b,ne,fail⟩ := bad
  obtain ⟨⟨i,hi,ri⟩,u,v,uv,hu,hv⟩ := hg.2 a b ne
  have comp : (h a i).1 ≠ (h b i).1 ∧ (h a i).2 = (h b i).2 := by
    refine ⟨hi,?_⟩
    by_cases e : i = j
    · simp [h,retainK,e]
    simpa [h,g,retainK,e] using ri
  have only (t) (ti : t ≠ i) : h a t = h b t := by
    by_contra hn
    exact fail ⟨⟨i,comp⟩,i,t,ti.symm,fun e => comp.1 (congrArg Prod.fst e),hn⟩
  have outside (t) (ti : t ≠ i) (tj : t ≠ j) : g a t = g b t := by
    simpa [g,h,retainK,tj] using only t ti
  have other : ∃ t, t ≠ i ∧ g a t ≠ g b t := by
    by_cases e : u=i
    · exact ⟨v,e ▸ uv.symm,hv⟩
    exact ⟨u,e,hu⟩
  obtain ⟨t,ti,ht⟩ := other
  have tj : t = j := by by_contra e; exact ht (outside t ti e)
  subst t
  have eqj : (g a j).1 = (g b j).1 := by
    have h₁ := congrArg Prod.fst (only j ti)
    exact h₁
  have inj : Function.Injective g := Function.LeftInverse.injective (g:=bitsOf) hg.1
  refine ⟨univ.image g,?_,?_,g a,mem_image_of_mem _ (mem_univ _),
    g b,mem_image_of_mem _ (mem_univ _),i,j,ti.symm,hi,ri,eqj,
    fun e => ht (Prod.ext eqj e),outside⟩
  · intro x hx y hy hne
    obtain ⟨r,_,rfl⟩ := mem_image.mp hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hy
    exact hg.2 _ _ (fun e => hne (congrArg g e))
  rw [card_image_of_injective _ inj,card_univ]
  simp [KWord]

theorem arrangeK (i j : Fin 7) (hne : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 7), σ 0=i ∧ σ 1=j := by
  let e := Equiv.swap (0 : Fin 7) i
  have nz : 0 ≠ e j := by
    intro h
    apply hne
    calc
      i = e 0 := (Equiv.swap_apply_left _ _).symm
      _ = e (e j) := congrArg e h
      _ = j := Equiv.swap_apply_self _ _ _
  refine ⟨(Equiv.swap 1 (e j)).trans e,?_,?_⟩
  · simp only [Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 7) ≠ 1) nz]
    exact Equiv.swap_apply_left _ _
  rw [Equiv.trans_apply,Equiv.swap_apply_left]
  exact Equiv.swap_apply_self _ _ _

theorem normalizeK {K : Finset (KNode 7 s)} (hs : 2 ≤ s) (hk : isK K)
    (hc : K.card=128) (x y : KNode 7 s) (hx : x ∈ K) (hy : y ∈ K)
    (i j : Fin 7) (ij : i ≠ j) (hi : (x i).1 ≠ (y i).1) (ri : (x i).2 = (y i).2)
    (hj : (x j).1 = (y j).1) (rj : (x j).2 ≠ (y j).2)
    (other : ∀ t, t ≠ i → t ≠ j → x t = y t) :
    ∃ L : Finset (KNode 7 s), isK L ∧ L.card=128 ∧ firstTwo L := by
  obtain ⟨σ,h0,h1⟩ := arrangeK i j ij
  let z : Fin s := ⟨0,by omega⟩
  let o : Fin s := ⟨1,by omega⟩
  let t := fun k => Equiv.swap (x (σ k)).1 0
  let r := fun k => Equiv.swap (x (σ k)).2 z
  let u := r 1 (y j).2
  have uz : u ≠ z := by
    have e : r 1 (x j).2 = z := by simp [r,h1]
    exact fun h => rj ((r 1).injective (e.trans h.symm))
  let q := fun k : Fin 7 =>
    (r k).trans (if k=1 then Equiv.swap u o else Equiv.refl _)
  let τ := fun k => Equiv.prodCongr (t k) (q k)
  let F := fun (w : KNode 7 s) k => τ k (w (σ k))
  have hτ : ∀ k, matched (τ k) := fun k => ⟨q k,fun _ => rfl⟩
  have autom := prove_claim_29 7 s (by decide) (by omega) σ τ hτ
  obtain ⟨hl,he⟩ := autom.2.2 K hk
  have atX (k : Fin 7) : F x k = (0,z) := by
    refine Prod.ext ?_ ?_
    · exact Equiv.swap_apply_left _ _
    change q k (x (σ k)).2 = z
    simp only [q,r,Equiv.trans_apply,Equiv.swap_apply_left]
    split
    · exact Equiv.swap_apply_of_ne_of_ne uz.symm (show z ≠ o by simp [z,o])
    rfl
  have fx (k : Fin 7) : decode (F x k) = 0 := by rw [atX]; simp [decode,z]
  have fy0 : decode (F y 0) = s := by
    have e : t 0 (y i).1 ≠ 0 := by
      have a : t 0 (x i).1 = 0 := by simp [t,h0]
      exact fun b => hi ((t 0).injective (a.trans b.symm))
    have ev : (t 0 (y i).1).val=1 := by omega
    have w : q 0 (y i).2 = z := by simp [q,r,h0,← ri]
    change s*(t 0 (y (σ 0)).1).val + (q 0 (y (σ 0)).2).val = s
    simp [h0,ev,w,z]
  have fy1 : decode (F y 1) = 1 := by
    have e : t 1 (y j).1 = 0 := by simp [t,h1,← hj]
    have w : q 1 (y j).2 = o := by
      simp only [q,Equiv.trans_apply,ite_true]
      exact Equiv.swap_apply_left u o
    change s*(t 1 (y (σ 1)).1).val + (q 1 (y (σ 1)).2).val = 1
    simp [h1,e,w,o]
  have rest (k : Fin 7) (u₀ : k ≠ 0) (u₁ : k ≠ 1) : decode (F y k) = 0 := by
    have neq0 : σ k ≠ i := by rw [← h0]; exact σ.injective.ne u₀
    have neq1 : σ k ≠ j := by rw [← h1]; exact σ.injective.ne u₁
    have h : F x k = F y k := congrArg (τ k) (other _ neq0 neq1)
    exact (congrArg decode h).symm.trans (fx k)
  refine ⟨K.image F,hl,he.trans hc,⟨F x,mem_image_of_mem _ hx,?_⟩,F y,
    mem_image_of_mem _ hy,?_⟩
  · funext k
    fin_cases k <;> exact fx _
  funext k
  fin_cases k
  · exact fy0
  · exact fy1
  all_goals exact rest _ (by decide) (by decide)

theorem prove_claim_9 : Audit.A2694.claim_9 := by
  intro s sc h
  have hs : 2 ≤ s := by unfold inScope at sc; omega
  obtain ⟨f,hf⟩ := (prove_claim_27 7 s (by decide) (by omega)).mp h
  obtain ⟨K,hk,hc,x,hx,y,hy,i,j,ij,hi,ri,hj,rj,other⟩ :=
    sparsePair ⟨0,by omega⟩ f hf
  exact normalizeK hs hk hc x y hx hy i j ij hi ri hj rj other

-- The third vertex may use either sign at a nonzero tail residue:
-- a separate swap for that residue will put it in the lower half.
def initialK (z o : Fin s) (K : Finset (KNode 7 s)) : Prop :=
    (fun _ => ((0 : Fin 2),z)) ∈ K ∧
    (fun i => if i=0 then ((1 : Fin 2),z) else
        if i=1 then ((0 : Fin 2),o) else ((0 : Fin 2),z)) ∈ K

theorem decodeInj (s : ℕ) : Function.Injective (@decode s) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  have ha : a.val=0 ∨ a.val=1 := by omega
  have hc : c.val=0 ∨ c.val=1 := by omega
  rcases ha with h|h <;> rcases hc with g|g <;>
    simp only [decode,h,g,mul_zero,mul_one] at e <;>
    apply Prod.ext <;> dsimp <;> omega

theorem initialOfFirst (z o : Fin s) (hz : z.val=0) (ho : o.val=1)
    {K : Finset (KNode 7 s)} (h : firstTwo K) : initialK z o K := by
  obtain ⟨⟨x,hx,ex⟩,y,hy,ey⟩ := h
  constructor
  · convert hx using 1
    funext i
    apply decodeInj
    change _ = (decode ∘ x) i
    rw [ex]
    fin_cases i <;> simp [decode,hz]
  convert hy using 1
  funext i
  apply decodeInj
  change _ = (decode ∘ y) i
  rw [ey]
  fin_cases i <;> simp [decode,hz,ho]

theorem firstOfInitial (z o : Fin s) (hz : z.val=0) (ho : o.val=1)
    {K : Finset (KNode 7 s)} (h : initialK z o K) : firstTwo K := by
  refine ⟨⟨_,h.1,?_⟩,_,h.2,?_⟩ <;> funext i <;> fin_cases i <;>
    simp [decode,hz,ho]

variable {K : Finset (KNode 7 s)} {z o : Fin s} {w : KNode 7 s}
theorem wordInK (hk : isK K) (hc : K.card=128) (a : KWord 7) :
    ∃ x ∈ K, ∀ i, (x i).1 = a i := by
  have h : K.image bitsOf = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_iff.mpr (injBits K hk),card_univ,hc]
    simp [KWord]
  obtain ⟨x,hx,e⟩ := mem_image.mp (show a ∈ K.image bitsOf by rw [h]; simp)
  exact ⟨x,hx,fun i => congrFun e i⟩

def liveK (z : Fin s) (w : KNode 7 s) (i : Fin 7) :=
  i ≠ 0 ∧ i ≠ 1 ∧ (w i).2 ≠ z
def thirdK (z o : Fin s) (w : KNode 7 s) :=
  w 0=(1,z) ∧ w 1=(1,o) ∧
  ∀ i, i ≠ 0 → i ≠ 1 → (w i).2=z → (w i).1=0

theorem forceK (hk : isK K) (init : initialK z o K) (zo : z ≠ o)
    (hw : w ∈ K) (p : (w 0).1=1) (q : (w 1).1=1)
    (tailok : ∀ i, i ≠ 0 → i ≠ 1 → (w i).2=z → (w i).1=0) :
    thirdK z o w := by
  have e := hk w hw _ init.2 (by
    intro e
    rw [e] at q
    simp at q)
  have h₁ : w 1=(1,o) := by
    obtain ⟨i,b,r⟩ := e.1
    by_cases t : i=0
    · simp [t,p] at b
    by_cases l : i=1
    · simp [l] at r
      exact Prod.ext q r
    simp [t,l] at b r
    exact (b (tailok _ t l r)).elim
  have h₀ : w 0=(1,z) := by
    obtain ⟨i,b,r⟩ := (hk w hw _ init.1 (by intro e; rw [e] at p; simp at p)).1
    by_cases t : i=0
    · subst i
      exact Prod.ext p r
    by_cases l : i=1
    · simp [l,h₁] at r
      exact (zo r.symm).elim
    exact (b (tailok _ t l r)).elim
  exact ⟨h₀,h₁,tailok⟩

theorem anotherK {x y : KNode 7 s} (e : kEdge x y) (i : Fin 7) :
    ∃ j, j ≠ i ∧ x j ≠ y j := by
  obtain ⟨u,v,h,hu,hv⟩ := e.2
  by_cases eq : u=i
  · exact ⟨v,eq ▸ h.symm,hv⟩
  exact ⟨u,eq,hu⟩

theorem beginThirdK (hk : isK K) (hc : K.card=128)
    (init : initialK z o K) (zo : z ≠ o) :
    ∃ w ∈ K, thirdK z o w ∧ ∃ i, liveK z w i := by
  obtain ⟨w,hw,t⟩ := wordInK hk hc (fun i => if i=0 ∨ i=1 then 1 else 0)
  have h : thirdK z o w := forceK hk init zo hw (by simp [t]) (by simp [t])
    (by intro i u v _; simp [t,u,v])
  obtain ⟨i,n,d⟩ := anotherK (hk w hw _ init.2 (by
    intro e
    have e₁ := h.2.1
    rw [e] at e₁
    simp at e₁)) 1
  have k : i ≠ 0 := by intro e; simp [e,h.1] at d
  refine ⟨w,hw,h,i,k,n,?_⟩
  intro r
  apply d
  simp [k,n]
  exact Prod.ext (by simp [t,k,n]) r

def flipK (w u : KNode 7 s) (i : Fin 7) :=
  (u i).1 ≠ (w i).1 ∧ (u i).2 = (w i).2 ∧
  ∀ j, j ≠ i → (u j).1 = (w j).1

theorem hasFlipK (hk : isK K) (hc : K.card=128) (hw : w ∈ K) (i : Fin 7) :
    ∃ u ∈ K, flipK w u i := by
  obtain ⟨u,hu,t⟩ := wordInK hk hc
    (fun j => if j=i then (if (w i).1=0 then 1 else 0) else (w j).1)
  have hi : (u i).1 ≠ (w i).1 := by rw [t,ite_eq_left rfl]; split <;> omega
  have same (j) (ji : j ≠ i) : (u j).1=(w j).1 := by rw [t,ite_eq_right ji]
  obtain ⟨j,n,r⟩ := (hk u hu w hw (by intro e; rw [e] at hi; exact hi rfl)).1
  have e : j=i := by by_contra h; exact n (same j h)
  subst j
  exact ⟨u,hu,hi,r,same⟩

theorem extendThirdK (hk : isK K) (init : initialK z o K) (zo : z ≠ o)
    (hw : w ∈ K) (tw : thirdK z o w) {u : KNode 7 s} (hu : u ∈ K)
    {i : Fin 7} (hi : liveK z w i) (fu : flipK w u i)
    (keep : ∀ k, liveK z w k → (u k).2 = (w k).2) :
    thirdK z o u ∧ (∀ k, liveK z w k → liveK z u k) ∧
      ∃ k, liveK z u k ∧ ¬liveK z w k := by
  have tu : thirdK z o u := by
    apply forceK hk init zo hu
    · rw [fu.2.2 _ hi.1.symm,tw.1]
    · rw [fu.2.2 _ hi.2.1.symm,tw.2.1]
    intro k a b e
    have r : (w k).2=z := by
      by_contra ne
      exact ne ((keep k ⟨a,b,ne⟩).symm.trans e)
    have ki : k ≠ i := by intro eq; subst k; exact hi.2.2 r
    rw [fu.2.2 _ ki]
    exact tw.2.2 k a b r
  refine ⟨tu,fun k h => ⟨h.1,h.2.1,by rw [keep k h]; exact h.2.2⟩,?_⟩
  obtain ⟨k,ki,ne⟩ := anotherK (hk u hu w hw (by
    intro e
    have t := fu.1
    rw [e] at t
    exact t rfl)) i
  have r : (u k).2 ≠ (w k).2 := fun e => ne (Prod.ext (fu.2.2 k ki) e)
  have a : k ≠ 0 := by intro e; simp [e,tu.1,tw.1] at ne
  have b : k ≠ 1 := by intro e; simp [e,tu.2.1,tw.2.1] at ne
  have notlive : ¬liveK z w k := fun h => r (keep _ h)
  have e : (w k).2=z := by by_contra h; exact notlive ⟨a,b,h⟩
  exact ⟨k,⟨a,b,fun h => r (h.trans e.symm)⟩,notlive⟩

-- Flip one occupied tail position. With two such positions the two
-- neighbors are adjacent, so one also preserves the other's residue.
theorem twoThirdK (hk : isK K) (hc : K.card=128) (init : initialK z o K) (zo : z ≠ o) :
    ∃ w ∈ K, thirdK z o w ∧ ∃ i j, liveK z w i ∧ liveK z w j ∧ i ≠ j := by
  obtain ⟨w,hw,tw,i,hi⟩ := beginThirdK hk hc init zo
  by_cases h : ∃ j, liveK z w j ∧ i ≠ j
  · obtain ⟨j,hj,e⟩ := h
    exact ⟨w,hw,tw,i,j,hi,hj,e⟩
  obtain ⟨u,hu,fu⟩ := hasFlipK hk hc hw i
  have keep (k) (b : liveK z w k) : (u k).2=(w k).2 := by
    have e : i=k := by by_contra n; exact h ⟨k,b,n⟩
    subst k
    exact fu.2.1
  obtain ⟨tu,pr,j,hj,e⟩ := extendThirdK hk init zo hw tw hu hi fu keep
  exact ⟨u,hu,tu,i,j,pr i hi,hj,fun eq => e (eq ▸ hi)⟩

theorem threeThirdK (hk : isK K) (hc : K.card=128) (init : initialK z o K) (zo : z ≠ o) :
    ∃ w ∈ K, thirdK z o w ∧ ∃ i j k, liveK z w i ∧ liveK z w j ∧ liveK z w k ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨w,hw,tw,i,j,hi,hj,ij⟩ := twoThirdK hk hc init zo
  by_cases h : ∃ k, liveK z w k ∧ i ≠ k ∧ j ≠ k
  · obtain ⟨k,hk',ik,jk⟩ := h
    exact ⟨w,hw,tw,i,j,k,hi,hj,hk',ij,ik,jk⟩
  obtain ⟨u,hu,fu⟩ := hasFlipK hk hc hw i
  obtain ⟨v,hv,fv⟩ := hasFlipK hk hc hw j
  have uv : u ≠ v := by
    intro e
    have t := fu.1
    rw [e] at t
    exact t (fv.2.2 i ij)
  obtain ⟨l,nl,rl⟩ := (hk u hu v hv uv).1
  have choice : ∃ a ∈ K, (∃ t, liveK z w t ∧ flipK w a t) ∧
      (a i).2=(w i).2 ∧ (a j).2=(w j).2 := by
    by_cases e : l=i
    · subst l
      exact ⟨v,hv,⟨j,hj,fv⟩,rl.symm.trans fu.2.1,fv.2.1⟩
    have eq : l=j := by
      by_contra d
      exact nl ((fu.2.2 l e).trans (fv.2.2 l d).symm)
    subst l
    exact ⟨u,hu,⟨i,hi,fu⟩,fu.2.1,rl.trans fv.2.1⟩
  obtain ⟨a,ha,⟨t,ht,ft⟩,ai,aj⟩ := choice
  have keep (k) (b : liveK z w k) : (a k).2=(w k).2 := by
    by_cases e : i=k
    · subst k; exact ai
    by_cases d : j=k
    · subst k; exact aj
    exact (h ⟨k,b,e,d⟩).elim
  obtain ⟨ta,pr,k,hk',e⟩ := extendThirdK hk init zo hw tw ha ht ft keep
  exact ⟨a,ha,ta,i,j,k,pr _ hi,pr _ hj,hk',ij,
    fun eq => e (eq ▸ hi),fun eq => e (eq ▸ hj)⟩

def sendK (σ : Equiv.Perm (Fin 7)) (a b : Fin 7) : Equiv.Perm (Fin 7) :=
  (Equiv.swap a (σ.symm b)).trans σ

theorem sendKHere (σ : Equiv.Perm (Fin 7)) (a b : Fin 7) :
    sendK σ a b a = b := by simp [sendK]

theorem sendKAway {σ : Equiv.Perm (Fin 7)} {a b k : Fin 7}
    (ka : k ≠ a) (e : σ k ≠ b) : sendK σ a b k = σ k := by
  have n : k ≠ σ.symm b := by
    intro eq
    apply e
    rw [eq,Equiv.apply_symm_apply]
  exact congrArg σ (Equiv.swap_apply_of_ne_of_ne ka n)

theorem toLastK {i j k : Fin 7} (hi : liveK z w i) (hj : liveK z w j)
    (hk : liveK z w k) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ σ : Equiv.Perm (Fin 7), σ 0=0 ∧ σ 1=1 ∧
      σ 4=i ∧ σ 5=j ∧ σ 6=k := by
  let a := sendK (Equiv.refl _) 4 i
  have a₀ : a 0 = 0 := sendKAway (σ:=Equiv.refl _) (by decide : (0:Fin 7) ≠ 4) hi.1.symm
  have a₁ : a 1 = 1 := sendKAway (σ:=Equiv.refl _) (by decide : (1:Fin 7) ≠ 4) hi.2.1.symm
  have a₄ : a 4 = i := sendKHere _ _ _
  let b := sendK a 5 j
  have b₀ : b 0 = 0 := (sendKAway (σ:=a) (by decide : (0:Fin 7) ≠ 5)
    (by rw [a₀]; exact hj.1.symm : a 0 ≠ j)).trans a₀
  have b₁ : b 1 = 1 := (sendKAway (σ:=a) (by decide : (1:Fin 7) ≠ 5)
    (by rw [a₁]; exact hj.2.1.symm : a 1 ≠ j)).trans a₁
  have b₄ : b 4 = i := (sendKAway (σ:=a) (by decide : (4:Fin 7) ≠ 5)
    (by rw [a₄]; exact ij : a 4 ≠ j)).trans a₄
  have b₅ : b 5 = j := sendKHere _ _ _
  refine ⟨sendK b 6 k,?_,?_,?_,?_,sendKHere _ _ _⟩
  · exact (sendKAway (by decide) (by rw [b₀]; exact hk.1.symm)).trans b₀
  · exact (sendKAway (by decide) (by rw [b₁]; exact hk.2.1.symm)).trans b₁
  · exact (sendKAway (by decide) (by rw [b₄]; exact ik)).trans b₄
  · exact (sendKAway (by decide) (by rw [b₅]; exact jk)).trans b₅

-- Flip signs only on nonzero residues. This fixes the zero digit and
-- still sends each complementary pair to a complementary pair.
def swapBitK (z : Fin s) (b : Fin 2) (x : Digit s) : Digit s :=
  (if x.2=z then x.1 else Equiv.swap b 0 x.1,x.2)

theorem swapBitInvK (z : Fin s) (b : Fin 2) :
    Function.Involutive (swapBitK z b) := by
  rintro ⟨a,c⟩
  by_cases e : c=z <;> simp [swapBitK,e]

def lowerK (z o : Fin s) (x : Digit s) : Equiv.Perm (Digit s) :=
  if x.2=z then Equiv.refl _ else
    ((swapBitInvK z x.1).toPerm).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.swap x.2 o))

theorem lowerMatchedK (z o : Fin s) (x : Digit s) : matched (lowerK z o x) := by
  unfold lowerK
  split
  · exact ⟨Equiv.refl _,fun _ => rfl⟩
  exact ⟨Equiv.swap x.2 o,fun _ => rfl⟩

theorem lowerZeroK (zo : z ≠ o) (x : Digit s) : lowerK z o x (0,z) = (0,z) := by
  unfold lowerK
  split
  · rfl
  next h =>
    change ((swapBitK z x.1 (0,z)).1,Equiv.swap x.2 o z) = _
    simp [swapBitK,Equiv.swap_apply_of_ne_of_ne (Ne.symm h) zo]

theorem lowerOneK (x : Digit s) (n : x.2 ≠ z) : lowerK z o x x = (0,o) := by
  rw [lowerK,ite_eq_right n]
  change ((swapBitK z x.1 x).1,Equiv.swap x.2 o x.2) = _
  simp [swapBitK,n]

theorem prove_claim_11 : Audit.A2694.claim_11 := by
  intro s sc full
  have hs : 2 ≤ s := by unfold inScope at sc; omega
  let z : Fin s := ⟨0,by omega⟩
  let o : Fin s := ⟨1,by omega⟩
  have zo : z ≠ o := by simp [z,o]
  obtain ⟨K,hk,hc,first⟩ := prove_claim_9 s sc full
  have init := initialOfFirst z o rfl rfl first
  obtain ⟨w,hw,tw,i,j,k,hi,hj,hk',ij,ik,jk⟩ := threeThirdK hk hc init zo
  obtain ⟨σ,h0,h1,h4,h5,h6⟩ := toLastK hi hj hk' ij ik jk
  let τ := fun t : Fin 7 =>
    if t=0 ∨ t=1 then Equiv.refl _ else lowerK z o (w (σ t))
  let F := fun (a : KNode 7 s) t => τ t (a (σ t))
  have hτ : ∀ t, matched (τ t) := by
    intro t
    unfold τ
    split
    · exact ⟨Equiv.refl _,fun _ => rfl⟩
    exact lowerMatchedK _ _ _
  obtain ⟨hl,he⟩ := (prove_claim_29 7 s (by decide) (by omega) σ τ hτ).2.2 K hk
  have nz (t : Fin 7) (ht : t ≠ 0) : σ t ≠ 0 := by rw [← h0]; exact σ.injective.ne ht
  have no (t : Fin 7) (ht : t ≠ 1) : σ t ≠ 1 := by rw [← h1]; exact σ.injective.ne ht
  have init' : initialK z o (K.image F) := by
    constructor
    · refine mem_image.mpr ⟨_,init.1,?_⟩
      funext t
      simp only [F,τ]
      split
      · rfl
      exact lowerZeroK zo _
    refine mem_image.mpr ⟨_,init.2,?_⟩
    funext t
    by_cases n : t=0
    · simp [F,τ,n,h0]
    by_cases m : t=1
    · simp [F,τ,m,h1]
    simp [F,τ,n,m,nz t n,no t m,lowerZeroK zo]
  have bit (t : Fin 7) (n : t ≠ 0) (m : t ≠ 1) :
      ∃ b : Fin 2, decode (F w t) = b.val := by
    have e : F w t = lowerK z o (w (σ t)) (w (σ t)) := by simp [F,τ,n,m]
    rw [e]
    by_cases u : (w (σ t)).2=z
    · refine ⟨0,?_⟩
      have q := tw.2.2 _ (nz t n) (no t m) u
      rw [lowerK,ite_eq_left u,Equiv.refl_apply,decode,q,u]
      simp [z]
    refine ⟨1,?_⟩
    rw [lowerOneK _ u]
    simp [decode,o]
  have one (t : Fin 7) (h : liveK z w (σ t)) : decode (F w t) = 1 := by
    have n : t ≠ 0 := by intro e; exact h.1 ((congrArg σ e).trans h0)
    have m : t ≠ 1 := by intro e; exact h.2.1 ((congrArg σ e).trans h1)
    have e : F w t = lowerK z o (w (σ t)) (w (σ t)) := by simp [F,τ,n,m]
    rw [e,lowerOneK _ h.2.2]
    simp [decode,o]
  obtain ⟨a,ha⟩ := bit 2 (by decide) (by decide)
  obtain ⟨b,hb⟩ := bit 3 (by decide) (by decide)
  refine ⟨K.image F,hl,he.trans hc,firstOfInitial _ _ rfl rfl init',F w,
    mem_image_of_mem _ hw,a,b,?_⟩
  funext t
  fin_cases t
  · change decode (F w 0) = s
    simp [F,τ,h0,tw.1,decode,z]
  · change decode (F w 1) = s+1
    simp [F,τ,h1,tw.2.1,decode,o]
  · exact ha
  · exact hb
  · exact one 4 (by rw [h4]; exact hi)
  · exact one 5 (by rw [h5]; exact hj)
  · exact one 6 (by rw [h6]; exact hk')

end Sub.S11115
