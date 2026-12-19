import Mathlib
import Audit.A7118

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8403

open Audit.A7118

open SimpleGraph Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V}

private lemma no_triangle (h : G.CliqueFree 3) {u x y : V}
    (hx : G.Adj u x) (hy : G.Adj u y) : ¬G.Adj x y :=
  fun hxy => h _ (is3Clique_iff.mpr ⟨u,x,y,hx,hy,hxy,rfl⟩)

private lemma leftover (h : ¬G.IsBipartite) (S : Finset V)
    (hs : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) :
    ∃ x ∉ S, ∃ y ∉ S, G.Adj x y := by
  by_contra! h0
  apply h
  apply IsBipartiteWith.isBipartite (s := S) (t := (S : Set V)ᶜ)
  refine ⟨disjoint_compl_right,?_⟩
  intro x y hxy
  by_cases hx : x ∈ S
  · exact .inl ⟨hx,fun hy => hs _ hx _ hy hxy⟩
  exact .inr ⟨hx,by by_contra hy; exact h0 x hx y hy hxy⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private def residual (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  (Sᶜ ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2

private lemma pair_in {S : Finset V} {x y : V} :
    (x,y) ∈ residual G S ↔ x ∉ S ∧ y ∉ S ∧ G.Adj x y := by
  simp [residual,and_assoc]

private lemma sum_swap (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ x ∈ S, G.degree x = ∑ y, (G.neighborFinset y ∩ S).card := by
  simp only [← G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter,filter_inter,
    univ_inter,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : G.Adj i j
  · simp [h,h.symm]
  simp [h,mt Adj.symm h]

private lemma residual_count (S : Finset V) (hs : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) :
    2*(∑ x ∈ S, G.degree x) + (residual G S).card = 2*G.edgeFinset.card := by
  have h0 (x : V) (hx : x ∈ S) : (G.neighborFinset x ∩ S).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hy,hys⟩ := mem_inter.mp hy
    exact hs x hx y hys ((G.mem_neighborFinset _ _).mp hy)
  have h1 : ∑ x ∈ S, G.degree x = ∑ y ∈ Sᶜ, (G.neighborFinset y ∩ S).card := by
    have h := S.sum_add_sum_compl (fun x => (G.neighborFinset x ∩ S).card)
    rw [sum_eq_zero h0,zero_add] at h
    exact (sum_swap G S).trans h.symm
  have h2 : (residual G S).card = ∑ x ∈ Sᶜ, (G.neighborFinset x ∩ Sᶜ).card := by
    unfold residual
    rw [card_filter,sum_product]
    apply sum_congr rfl
    intro x _
    simp only [G.neighborFinset_eq_filter,filter_inter,univ_inter,card_filter]
  have h3 : ∑ x ∈ Sᶜ, G.degree x = (∑ y ∈ Sᶜ, (G.neighborFinset y ∩ S).card) +
      ∑ y ∈ Sᶜ, (G.neighborFinset y ∩ Sᶜ).card := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [← sdiff_eq_inter_compl,card_inter_add_card_sdiff,G.card_neighborFinset_eq_degree]
  have h4 := S.sum_add_sum_compl (fun x => G.degree x)
  rw [G.sum_degrees_eq_twice_card_edges,h3,← h1,← h2] at h4
  omega

private lemma missed_pair (h : ¬G.IsBipartite) (S : Finset V)
    (hs : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) :
    2 ≤ (residual G S).card := by
  obtain ⟨p,hp,q,hq,hpq⟩ := leftover h S hs
  have hsub : ({(p,q),(q,p)} : Finset (V × V)) ⊆ residual G S :=
    insert_subset (pair_in.mpr ⟨hp,hq,hpq⟩) (singleton_subset_iff.mpr (pair_in.mpr ⟨hq,hp,hpq.symm⟩))
  have := card_le_card hsub
  simpa [hpq.ne] using this

omit [DecidableEq V] in
private lemma neighbors_free (h : G.CliqueFree 3) (u : V) :
    ∀ x ∈ G.neighborFinset u, ∀ y ∈ G.neighborFinset u, ¬G.Adj x y :=
  fun _ hx _ hy => no_triangle h ((G.mem_neighborFinset _ _).mp hx)
    ((G.mem_neighborFinset _ _).mp hy)

private lemma first_value {k : ℕ} (f : Fin k → ℝ) (h : 0 < k) :
    (List.ofFn f).headI = f ⟨0,h⟩ := by
  cases k with
  | zero => omega
  | succ k => rw [List.ofFn_succ]; rfl

-- Rescale by an entry of largest absolute value. This avoids any
-- irreducibility assumption and works in the presence of isolated points.
private lemma peak_vector (H : SimpleGraph V) (hne : Nonempty V) :
    ∃ (u : V) (f : V → ℝ), 0 < f u ∧ (∀ v, f v ≤ f u) ∧
      (∀ v, ∑ w ∈ H.neighborFinset v, f w = lam1 H * f v) := by
  let i : Fin (Fintype.card V) := ⟨0,Fintype.card_pos_iff.mpr hne⟩
  let h := H.isHermitian_adjMatrix (R := ℝ)
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let j := e i
  let w : V → ℝ := (h.eigenvectorBasis j).ofLp
  have hv : h.eigenvalues j = lam1 H := by
    rw [lam1,eigList,first_value _ i.isLt]
    change h.eigenvalues₀ (e.symm (e i)) = h.eigenvalues₀ i
    rw [Equiv.symm_apply_apply]
  have hw (v : V) : ∑ z ∈ H.neighborFinset v, w z = lam1 H * w v := by
    have he := congrFun (h.mulVec_eigenvectorBasis j) v
    rwa [H.adjMatrix_mulVec_apply,hv,Pi.smul_apply,smul_eq_mul] at he
  have h0 : ∃ v, w v ≠ 0 := by
    by_contra! hall
    apply h.eigenvectorBasis.orthonormal.ne_zero j
    ext x
    exact hall x
  obtain ⟨v,hv⟩ := h0
  obtain ⟨u,_,hu⟩ := univ.exists_max_image (fun z => |w z|) ⟨v,mem_univ _⟩
  have hp := (abs_pos.mpr hv).trans_le (hu v (mem_univ _))
  refine ⟨u,fun z => w u * w z,mul_self_pos.mpr (abs_pos.mp hp),?_,?_⟩
  · intro z
    change w u * w z ≤ w u*w u
    apply le_trans (le_abs_self _)
    rw [abs_mul,← sq,← sq_abs,sq]
    exact mul_le_mul_of_nonneg_left (hu z (mem_univ _)) hp.le
  intro z
  rw [← mul_sum,hw]
  ring

private lemma walk_peak {f : V → ℝ} {M a : ℝ} (hnb : ¬ G.IsBipartite)
    (hf : G.CliqueFree 3) (hp : 0 < M) (hu : ∀ z, f z ≤ M)
    (he : ∀ z, ∑ w ∈ G.neighborFinset z, f w = a * f z)
    (hb : (G.edgeFinset.card:ℝ)-1 ≤ a^2) (x : V) (hx : f x = M) :
    (residual G (G.neighborFinset x)).card = 2 ∧
    ∀ y, G.Adj x y → ∀ z, G.Adj y z → f z = M := by
  let S := G.neighborFinset x
  let D := ∑ y ∈ S, G.degree y
  have hS : ∀ y ∈ S, ∀ z ∈ S, ¬G.Adj y z := neighbors_free hf x
  have hcount : 2*D+(residual G S).card = 2*G.edgeFinset.card := residual_count S hS
  have hmin := missed_pair hnb S hS
  have hmax : D+1 ≤ G.edgeFinset.card := by omega
  have walk : (∑ y ∈ S, ∑ z ∈ G.neighborFinset y, f z) = a^2*M := by
    simp only [he,← mul_sum]
    unfold S
    rw [he,hx]
    ring
  have H (y : V) (_ : y ∈ S) : (∑ z ∈ G.neighborFinset y, f z) ≤ ∑ _z ∈ G.neighborFinset y, M :=
    sum_le_sum fun z _ => hu z
  have upper : (∑ y ∈ S, ∑ _z ∈ G.neighborFinset y, M) = D*M := by
    simp only [sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree,← sum_mul]
    unfold D
    rw [Nat.cast_sum]
  have hdm : a^2*M ≤ D*M := by rw [← walk,← upper]; exact sum_le_sum H
  have hd := le_of_mul_le_mul_right hdm hp
  have h1 : (D:ℝ)+1 ≤ G.edgeFinset.card := by exact_mod_cast hmax
  have h2 : G.edgeFinset.card ≤ D+1 := by
    exact_mod_cast (by linarith : (G.edgeFinset.card:ℝ) ≤ (D:ℝ)+1)
  have htotal : (∑ y ∈ S, ∑ z ∈ G.neighborFinset y, f z) =
      ∑ y ∈ S, ∑ _z ∈ G.neighborFinset y, M := by
    rw [walk,upper,show a^2 = D by linarith]
  refine ⟨by change (residual G S).card = 2; omega,?_⟩
  intro y hy z hz
  have hy' := (sum_eq_sum_iff_of_le H).mp htotal y ((G.mem_neighborFinset _ _).mpr hy)
  exact (sum_eq_sum_iff_of_le (fun v _ => hu v)).mp hy' z ((G.mem_neighborFinset _ _).mpr hz)

private def onlyOutside (G : SimpleGraph V) (S : Finset V) (p q : V) : Prop :=
  ∀ x ∉ S, ∀ y ∉ S, G.Adj x y → (x = p ∧ y = q) ∨ (x = q ∧ y = p)

private lemma single_edge (hnb : ¬ G.IsBipartite) (S : Finset V)
    (hs : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) (hc : (residual G S).card = 2) :
    ∃ p ∉ S, ∃ q ∉ S, G.Adj p q ∧ onlyOutside G S p q := by
  obtain ⟨p,hp,q,hq,hpq⟩ := leftover hnb S hs
  have hsub : ({(p,q),(q,p)} : Finset (V × V)) ⊆ residual G S :=
    insert_subset (pair_in.mpr ⟨hp,hq,hpq⟩) (singleton_subset_iff.mpr (pair_in.mpr ⟨hq,hp,hpq.symm⟩))
  have he := eq_of_subset_of_card_le hsub (by simp [hc,hpq.ne])
  refine ⟨p,hp,q,hq,hpq,?_⟩
  intro x hx y hy hxy
  have h : (x,y) ∈ residual G S := pair_in.mpr ⟨hx,hy,hxy⟩
  rw [← he] at h
  simpa only [mem_insert,mem_singleton,Prod.mk.injEq] using h

omit [Fintype V] in
private lemma touches (hnb : ¬G.IsBipartite) {S : Finset V}
    (hs : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) {p q : V} (ho : onlyOutside G S p q) :
    ∃ x ∈ S, G.Adj p x := by
  by_contra! h
  have h' : ∀ x ∈ insert p S, ∀ y ∈ insert p S, ¬G.Adj x y := by
    intro x hx y hy
    rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
    · exact fun he => he.ne rfl
    · exact h y hy'
    · exact fun he => h x hx' he.symm
    · exact hs _ hx' _ hy'
  obtain ⟨x,hx,y,hy,hxy⟩ := leftover hnb _ h'
  rcases ho x (fun h => hx (mem_insert_of_mem h)) y (fun h => hy (mem_insert_of_mem h)) hxy with he|he
  · exact hx (mem_insert.mpr (.inl he.1))
  · exact hy (mem_insert.mpr (.inl he.2))

private lemma pair_degree {S : Finset V} {p q : V} (hp : p ∉ S) (hq : q ∉ S)
    (hpq : G.Adj p q) (ho : onlyOutside G S p q) (hf : G.CliqueFree 3) :
    G.degree p + G.degree q ≤ S.card + 2 := by
  have sub (p q : V) (hp : p ∉ S) (h : onlyOutside G S p q) :
      (G.neighborFinset p).erase q ⊆ S := by
    intro v hv
    obtain ⟨hn,hv⟩ := mem_erase.mp hv
    have h' := (G.mem_neighborFinset _ _).mp hv
    by_contra hvs
    rcases h _ hp _ hvs h' with a|a
    · exact hn a.2
    · exact h'.ne a.2.symm
  have rev : onlyOutside G S q p := fun x hx y hy h => (ho x hx y hy h).symm
  have hd : Disjoint ((G.neighborFinset p).erase q) ((G.neighborFinset q).erase p) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hp' := (G.mem_neighborFinset _ _).mp (mem_erase.mp hx).2
    have hq' := (G.mem_neighborFinset _ _).mp (mem_erase.mp hy).2
    exact no_triangle hf hpq hp' hq'
  have h1 := card_le_card (union_subset (sub p q hp ho) (sub q p hq rev))
  rw [card_union_of_disjoint hd] at h1
  have h2 := card_erase_add_one ((G.mem_neighborFinset _ _).mpr hpq)
  have h3 := card_erase_add_one ((G.mem_neighborFinset _ _).mpr hpq.symm)
  rw [G.card_neighborFinset_eq_degree] at h2 h3
  omega

-- Equality in the two-step walk estimate propagates to every vertex
-- two steps from a maximum. Both ends of the missed edge meet the
-- neighbourhood of u, so all its entries also attain that maximum.
omit [DecidableEq V] in
private lemma max_degree {f : V → ℝ} {M a : ℝ} (hp : 0 < M)
    (he : ∀ z, ∑ w ∈ G.neighborFinset z, f w = a * f z)
    {x : V} (hx : f x = M) (hh : ∀ y, G.Adj x y → f y = M) :
    (G.degree x:ℝ) = a := by
  have h : (∑ y ∈ G.neighborFinset x, f y) = ∑ _y ∈ G.neighborFinset x, M :=
    sum_congr rfl (fun y hy => hh y ((G.mem_neighborFinset _ _).mp hy))
  rw [he,hx,sum_const,nsmul_eq_mul,G.card_neighborFinset_eq_degree] at h
  exact mul_right_cancel₀ hp.ne' h.symm

private lemma degrees_two {f : V → ℝ} {M L : ℝ} (hf : G.CliqueFree 3)
    (hm : 0 < M) (he : ∀ z, ∑ w ∈ G.neighborFinset z, f w = L * f z)
    (ht : ∀ x, f x = M → ∀ y, G.Adj x y → ∀ z, G.Adj y z → f z = M)
    {u p q a b : V} (hu : f u = M) (hpq : G.Adj p q)
    (ha : a ∈ G.neighborFinset u) (hpa : G.Adj p a)
    (hb : b ∈ G.neighborFinset u) (hqb : G.Adj q b)
    (hp : p ∉ G.neighborFinset u) (hq : q ∉ G.neighborFinset u)
    (ho : onlyOutside G (G.neighborFinset u) p q) :
    G.degree u = 2 ∧ G.degree p = 2 ∧ G.degree q = 2 ∧ G.degree a = 2 ∧ G.degree b = 2 := by
  let S := G.neighborFinset u
  have hua := (G.mem_neighborFinset _ _).mp ha
  have hub := (G.mem_neighborFinset _ _).mp hb
  have h1 := ht u hu a hua p hpa.symm
  have h2 := ht u hu b hub q hqb.symm
  have h3 := ht q h2 p hpq.symm a hpa
  have h4 (x : V) (hx : x ∈ S) := ht a h3 u hua.symm x ((G.mem_neighborFinset _ _).mp hx)
  have hd : (G.degree u:ℝ) = L :=
    max_degree hm he hu (fun v h => h4 v ((G.mem_neighborFinset _ _).mpr h))
  have d1 : (G.degree p:ℝ) = L := by
    apply max_degree hm he h1
    intro y hy
    by_cases h : y ∈ S
    · exact h4 _ h
    rcases ho _ hp _ h hy with h|h
    · rwa [h.2]
    · exact (hpq.ne h.1).elim
  have d2 : (G.degree q:ℝ) = L := by
    apply max_degree hm he h2
    intro y hy
    by_cases h : y ∈ S
    · exact h4 _ h
    rcases ho _ hq _ h hy with h|h
    · exact (hpq.ne h.1.symm).elim
    · rwa [h.2]
  have d3 := max_degree hm he h3 (ht u hu a hua)
  have d4 := max_degree hm he (h4 b hb) (ht u hu b hub)
  have hab : a ≠ b := fun h => no_triangle hf hpq hpa (h.symm ▸ hqb)
  have hmin : 2 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    have h := card_le_card (insert_subset ha (singleton_subset_iff.mpr hb))
    simpa [hab] using h
  have hmax := pair_degree hp hq hpq ho hf
  rw [G.card_neighborFinset_eq_degree] at hmax
  have deq {x : V} (h : (G.degree x:ℝ) = L) : G.degree x = G.degree u := by
    exact_mod_cast h.trans hd.symm
  rw [deq d1,deq d2] at hmax
  rw [deq d1,deq d2,deq d3,deq d4]
  omega

private lemma neighbor_pair {x y z : V} (hd : G.degree x = 2) (hy : G.Adj x y)
    (hz : G.Adj x z) (hne : y ≠ z) : G.neighborFinset x = {y,z} := by
  symm
  apply eq_of_subset_of_card_le (insert_subset ((G.mem_neighborFinset _ _).mpr hy)
    (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr hz)))
  simp [hd,hne]

private lemma five_shape (hf : G.CliqueFree 3)
    {u p q a b : V} (hpq : G.Adj p q)
    (ha : a ∈ G.neighborFinset u) (hpa : G.Adj p a)
    (hb : b ∈ G.neighborFinset u) (hqb : G.Adj q b)
    (hp : p ∉ G.neighborFinset u) (hq : q ∉ G.neighborFinset u)
    (ho : onlyOutside G (G.neighborFinset u) p q)
    (hd : G.degree u = 2 ∧ G.degree p = 2 ∧ G.degree q = 2 ∧
      G.degree a = 2 ∧ G.degree b = 2) : IsC5WithIsolates G := by
  obtain ⟨du,dp,dq,da,db⟩ := hd
  have hua := (G.mem_neighborFinset _ _).mp ha
  have hub := (G.mem_neighborFinset _ _).mp hb
  have hup : u ≠ p := fun h => hq ((G.mem_neighborFinset _ _).mpr (h.symm ▸ hpq))
  have huq : u ≠ q := fun h => hp ((G.mem_neighborFinset _ _).mpr (h.symm ▸ hpq.symm))
  have haq : a ≠ q := fun h => hq (h ▸ ha)
  have hbp : b ≠ p := fun h => hp (h ▸ hb)
  have hab : a ≠ b := fun h => no_triangle hf hpq hpa (h.symm ▸ hqb)
  have Nu := neighbor_pair du hua hub hab
  have Na := neighbor_pair da hua.symm hpa.symm hup
  have Np := neighbor_pair dp hpa hpq haq
  have Nq := neighbor_pair dq hpq.symm hqb hbp.symm
  have Nb := neighbor_pair db hub.symm hqb.symm huq
  let r : Fin 5 → V := ![u,a,p,q,b]
  have hu1 := hua.ne
  have hu2 := hub.ne
  have hp1 := hpa.ne
  have hq2 := hqb.ne
  have hp2 := hpq.ne
  have hinj : Function.Injective r := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [r,hu1,hu2,hup,huq,haq,hbp,hab,hp1,hq2,hp2,
        hu1.symm,hu2.symm,hup.symm,huq.symm,haq.symm,hbp.symm,hab.symm,hp1.symm,hq2.symm,hp2.symm]
  let S := univ.image r
  have hc : S.card = 5 := by rw [show S = _ from rfl,card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
  let f : Fin 5 → S := fun i => ⟨r i,mem_image_of_mem r (mem_univ _)⟩
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ he => hinj (congrArg Subtype.val he),by simp [hc]⟩
  let T : Fin 5 → Fin 5 × Fin 5 := ![(1,4),(0,2),(1,3),(2,4),(0,3)]
  have ht : ∀ i j : Fin 5, (cycleGraph 5).Adj i j ↔ j = (T i).1 ∨ j = (T i).2 := by
    unfold T
    decide
  have row (i : Fin 5) : G.neighborFinset (r i) = {r (T i).1,r (T i).2} := by
    fin_cases i
    · exact Nu
    · exact Na
    · exact Np
    · exact Nq
    · exact Nb
  have hm (i j : Fin 5) : G.Adj (r i) (r j) ↔ (cycleGraph 5).Adj i j := by
    rw [← G.mem_neighborFinset,row,mem_insert,mem_singleton,hinj.eq_iff,hinj.eq_iff,ht]
  have he : cycleGraph 5 ≃g G.induce (S : Set V) := {
    toEquiv := Equiv.ofBijective f hbij
    map_rel_iff' := fun {i j} => hm i j
  }
  refine ⟨S,hc,?_,⟨he.symm⟩⟩
  intro x hx y hxy
  have hn (i : Fin 5) : x ≠ r i := fun h => hx (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)
  have hxu : x ∉ G.neighborFinset u := by
    rw [Nu,mem_insert,mem_singleton]
    exact not_or.mpr ⟨hn 1,hn 4⟩
  have hyu : y ∈ G.neighborFinset u := by
    by_contra h
    exact (ho x hxu y h hxy).elim (fun hp => hn 2 hp.1) (fun hq => hn 3 hq.1)
  have hyx := (G.mem_neighborFinset _ _).mpr hxy.symm
  rw [Nu,mem_insert,mem_singleton] at hyu
  rcases hyu with rfl|rfl
  · rw [Na,mem_insert,mem_singleton] at hyx
    exact hyx.elim (hn 0) (hn 2)
  rw [Nb,mem_insert,mem_singleton] at hyx
  exact hyx.elim (hn 0) (hn 3)

theorem prove_claim_2 : Audit.A7118.claim_2 := by
  intro V _ G hnb hl
  by_cases h : HasTriangle G
  · exact .inl h
  have hf : G.CliqueFree 3 := not_not.mp h
  obtain ⟨v,_,_⟩ := leftover hnb ∅ (by simp)
  obtain ⟨u,f,hp,hmax,he⟩ := peak_vector G ⟨v⟩
  have hb : (G.edgeFinset.card:ℝ)-1 ≤ lam1 G ^ 2 := by
    have hle := pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2
    change (edgeCount G:ℝ)-1 ≤ _
    by_cases hpos : 0 ≤ (edgeCount G:ℝ)-1
    · rwa [Real.sq_sqrt hpos] at hle
    exact (le_of_not_ge hpos).trans (sq_nonneg _)
  have hw (x : V) (hx : f x = f u) := walk_peak hnb hf hp hmax he hb x hx
  let S := G.neighborFinset u
  have hs := neighbors_free hf u
  obtain ⟨p,hp',q,hq,hpq,ho⟩ := single_edge hnb S hs (hw u rfl).1
  obtain ⟨a,ha,hpa⟩ := touches hnb hs ho
  have hrev : onlyOutside G S q p := fun x hx y hy hxy => (ho x hx y hy hxy).symm
  obtain ⟨b,hb',hqb⟩ := touches hnb hs hrev
  have hd := degrees_two hf hp he (fun x hx => (hw x hx).2) rfl hpq ha hpa hb' hqb hp' hq ho
  exact .inr (five_shape hf hpq ha hpa hb' hqb hp' hq ho hd)

end Sub.S8403
