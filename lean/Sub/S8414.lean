import Mathlib
import Audit.A7118

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8414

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

variable [Fintype V]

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
private noncomputable def row (G : SimpleGraph V) (x : V → ℝ) (i : V) :=
  ∑ j, if G.Adj i j then x j else 0

private noncomputable def energy (G : SimpleGraph V) (x : V → ℝ) := ∑ i, x i * row G x i

private lemma row_eq (G : SimpleGraph V) (x : V → ℝ) :
    (G.adjMatrix ℝ).mulVec x = row G x := by
  ext i
  rw [G.adjMatrix_mulVec_apply,G.neighborFinset_eq_filter,row,sum_filter]

private lemma energy_eq (G : SimpleGraph V) (x : V → ℝ) :
    energy G x = x ⬝ᵥ (G.adjMatrix ℝ).mulVec x := by rw [row_eq]; rfl

private lemma top_psd (G : SimpleGraph V) {L : ℝ} (hL : lam1 G ≤ L) :
    (L • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).PosSemidef := by
  let h := G.isHermitian_adjMatrix (R := ℝ)
  let U := h.eigenvectorUnitary
  have hd (v : V) : h.eigenvalues v ≤ L := by
    have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    apply le_trans _ hL
    rw [lam1,eigList,first_value _ hn]
    exact h.eigenvalues₀_antitone (show (⟨0,hn⟩ : Fin (Fintype.card V)) ≤ _ from Nat.zero_le _)
  have hb : (Matrix.diagonal (fun v => L - h.eigenvalues v)).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => sub_nonneg.mpr (hd i))
  have hq := hb.mul_mul_conjTranspose_same (U : Matrix V V ℝ)
  have hdiag : Matrix.diagonal (fun _ : V => L) = L • (1 : Matrix V V ℝ) := by
    ext i j
    simp [Matrix.diagonal_apply,Matrix.one_apply]
  have hspec : (U : Matrix V V ℝ) * Matrix.diagonal h.eigenvalues * star (U : Matrix V V ℝ) =
      G.adjMatrix ℝ := by
    have hh := h.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply,U] using hh.symm
  have heq : Matrix.diagonal (fun v => L-h.eigenvalues v) =
      Matrix.diagonal (fun _ : V => L) - Matrix.diagonal h.eigenvalues :=
    (Matrix.diagonal_sub _ _).symm
  rw [heq,hdiag,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,← Matrix.star_eq_conjTranspose,hspec,
    ← Unitary.coe_star,Unitary.coe_mul_star_self] at hq
  exact hq

private lemma rayleigh (G : SimpleGraph V) (x : V → ℝ) :
    energy G x ≤ lam1 G * (x ⬝ᵥ x) ∧
    (lam1 G * (x ⬝ᵥ x) ≤ energy G x → ∀ i, row G x i = lam1 G * x i) := by
  have h := top_psd G le_rfl
  have h1 := h.dotProduct_mulVec_nonneg x
  have h2 := h.dotProduct_mulVec_zero_iff (x := x)
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,← energy_eq,sub_nonneg,sub_eq_zero] at h1 h2
  refine ⟨h1,?_⟩
  intro he i
  rw [← row_eq]
  exact (congrFun (h2.mp (le_antisymm he h1)) i).symm

private def orderBest (G : SimpleGraph V) :=
  ¬ G.IsBipartite ∧ G.CliqueFree 3 ∧
  ∀ H : SimpleGraph V, ¬H.IsBipartite → H.CliqueFree 3 → lam1 H ≤ lam1 G

private lemma positive_candidate (h : ¬ G.IsBipartite) :
    ∃ x : V → ℝ, (∃ i, 0 < x i) ∧ (∀ i, 0 ≤ x i) ∧
      (∀ i, row G x i = lam1 G * x i) := by
  obtain ⟨v,_,_⟩ := leftover h ∅ (by simp)
  obtain ⟨u,w,hp,_,hw⟩ := peak_vector G ⟨v⟩
  let x := fun i => |w i|
  have he : energy G w = lam1 G * (w ⬝ᵥ w) := by
    unfold energy dotProduct
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    have hrow : row G w i = lam1 G*w i := by rw [← row_eq,G.adjMatrix_mulVec_apply,hw]
    rw [hrow]
    ring
  have hnorm : x ⬝ᵥ x = w ⬝ᵥ w := by
    apply sum_congr rfl
    intro i _
    simp [x,← sq]
  refine ⟨x,⟨u,abs_pos.mpr hp.ne'⟩,fun i => abs_nonneg _,(rayleigh G x).2 ?_⟩
  rw [hnorm,← he]
  unfold energy
  apply sum_le_sum
  intro i _
  unfold row
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  split
  · simpa [x,abs_mul] using le_abs_self (w i*w j)
  simp

private lemma trial_eq (h : orderBest G) {x : V → ℝ}
    (he : ∀ i, row G x i = lam1 G * x i)
    (H : SimpleGraph V) (hn : ¬H.IsBipartite) (hf : H.CliqueFree 3)
    (ht : energy G x ≤ energy H x) :
    ∀ i, row H x i = lam1 G*x i := by
  have hL := h.2.2 H hn hf
  have hps := top_psd H hL
  have h0 := hps.dotProduct_mulVec_nonneg x
  have h1 := hps.dotProduct_mulVec_zero_iff (x := x)
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,← energy_eq,sub_nonneg,sub_eq_zero] at h0 h1
  have heq : energy G x = lam1 G * (x ⬝ᵥ x) := by
    unfold energy dotProduct
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [he]; ring
  rw [heq] at ht
  intro i
  rw [← row_eq]
  exact (congrFun (h1.mp (le_antisymm ht h0)) i).symm

private def rewire (G : SimpleGraph V) (u : V) (R : V → Prop) : SimpleGraph V where
  Adj i j := i ≠ j ∧ ((i = u ∧ R j) ∨ (j = u ∧ R i) ∨ (i ≠ u ∧ j ≠ u ∧ G.Adj i j))
  symm := by
    constructor
    rintro i j ⟨hn,h|h|h⟩
    · exact ⟨hn.symm,.inr (.inl h)⟩
    · exact ⟨hn.symm,.inl h⟩
    · exact ⟨hn.symm,.inr (.inr ⟨h.2.1,h.1,h.2.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype V] in
private lemma at_center {u : V} {R : V → Prop} (hr : ¬ R u) (v : V) :
    (rewire G u R).Adj u v ↔ R v := by
  by_cases h : v = u
  · simp [h,hr]
  simp [rewire,h,Ne.symm h]

omit [Fintype V] in
private lemma off_center {u i j : V} {R : V → Prop} (hi : i ≠ u) (hj : j ≠ u) :
    (rewire G u R).Adj i j ↔ G.Adj i j := by
  exact ⟨fun h => ((h.2.resolve_left (fun a => hi a.1)).resolve_left
    (fun a => hj a.1)).2.2,fun h => ⟨h.ne,.inr (.inr ⟨hi,hj,h⟩)⟩⟩

omit [Fintype V] in
private lemma rewire_free {u : V} {R : V → Prop} (hf : G.CliqueFree 3) (hr : ¬R u)
    (hind : ∀ x y, R x → R y → ¬G.Adj x y) : (rewire G u R).CliqueFree 3 := by
  let H := rewire G u R
  have hi (x y : V) (hx : H.Adj u x) (hy : H.Adj u y) (h : H.Adj x y) : False :=
    hind x y ((at_center hr x).mp hx) ((at_center hr y).mp hy)
      ((off_center hx.ne.symm hy.ne.symm).mp h)
  intro S hS
  obtain ⟨a,b,c,hab,hac,hbc,_⟩ := is3Clique_iff.mp hS
  by_cases ha : a = u
  · subst a; exact hi b c hab hac hbc
  by_cases hb : b = u
  · subst b; exact hi a c hab.symm hbc hac
  by_cases hc : c = u
  · subst c; exact hi a b hac.symm hbc.symm hab
  exact no_triangle hf ((off_center ha hb).mp hab) ((off_center ha hc).mp hac)
    ((off_center hb hc).mp hbc)

private lemma altered_row {u i : V} {R : V → Prop} (hi : i ≠ u) (x : V → ℝ) :
    row (rewire G u R) x i - row G x i =
    (if (rewire G u R).Adj u i then x u else 0) - (if G.Adj u i then x u else 0) := by
  unfold row
  rw [← sum_sub_distrib,sum_eq_single_of_mem u (mem_univ _)]
  · simp only [show (rewire G u R).Adj i u ↔ (rewire G u R).Adj u i from adj_comm _ _ _,
      show G.Adj i u ↔ G.Adj u i from adj_comm _ _ _]
  intro j _ hj
  simp only [off_center hi hj,sub_self]

private lemma rewire_gain (G : SimpleGraph V) (x : V → ℝ) (u : V) (R : V → Prop) :
    energy (rewire G u R) x - energy G x =
      2*x u*(row (rewire G u R) x u-row G x u) := by
  let H := rewire G u R
  let d := fun i => (if H.Adj u i then x i else 0) - (if G.Adj u i then x i else 0)
  let r := row H x u-row G x u
  have hs : ∑ i, d i = r := by unfold d r row; rw [sum_sub_distrib]
  have h (i : V) : x i * row H x i - x i * row G x i =
      x u*d i + if i = u then x u*r else 0 := by
    rw [← mul_sub]
    by_cases hi : i = u
    · subst i
      simp [d,r]
    rw [ite_eq_right hi]
    have hrow : row H x i - row G x i =
        (if H.Adj u i then x u else 0) - (if G.Adj u i then x u else 0) := altered_row hi x
    rw [hrow]
    unfold d
    split_ifs <;> ring
  change energy H x-energy G x = 2*x u*r
  unfold energy
  rw [← sum_sub_distrib]
  simp only [h,sum_add_distrib,← mul_sum,hs,sum_ite_eq',mem_univ,ite_true]
  ring

private lemma add_if_possible (hg : orderBest G) {x : V → ℝ} (hp : ∀ i, 0 ≤ x i)
    (he : ∀ i, row G x i = lam1 G*x i) {a b : V}
    (ha : 0 < x a) (hne : a ≠ b) (hab : ¬G.Adj a b) :
    ∃ w, G.Adj a w ∧ G.Adj b w := by
  by_contra h
  let R := fun v => v = a ∨ G.Adj b v
  let H := rewire G b R
  have hr : ¬ R b := by simp [R,hne.symm]
  have hs : ∀ v w, R v → R w → ¬G.Adj v w := by
    rintro v w (rfl|hv) (rfl|hw) hvw
    · exact hvw.ne rfl
    · exact h ⟨_,hvw,hw⟩
    · exact h ⟨_,hvw.symm,hv⟩
    · exact no_triangle hg.2.1 hv hw hvw
  have hnb : ¬H.IsBipartite := by
    intro hc
    apply hg.1
    obtain ⟨c⟩ := hc
    refine ⟨Coloring.mk c ?_⟩
    intro i j hij
    apply c.valid
    by_cases hi : i = b
    · subst i
      exact (at_center hr _).mpr (.inr hij)
    by_cases hj : j = b
    · subst j
      exact ((at_center (G := G) hr _).mpr (Or.inr hij.symm)).symm
    exact (off_center hi hj).mpr hij
  have hrow : row H x b - row G x b = x a := by
    unfold row
    rw [← sum_sub_distrib,sum_eq_single_of_mem a (mem_univ _)]
    · have hba : H.Adj b a := (at_center hr _).mpr (Or.inl rfl)
      simp [hba,mt Adj.symm hab]
    intro j _ hj
    have hij : H.Adj b j ↔ G.Adj b j := by rw [at_center hr j]; simp [R,hj]
    simp only [hij,sub_self]
  have hq : energy G x ≤ energy H x := by
    apply sub_nonneg.mp
    rw [rewire_gain,hrow]
    exact mul_nonneg (mul_nonneg (by norm_num) (hp b)) ha.le
  have heq := trial_eq hg he H hnb (rewire_free hg.2.1 hr hs) hq b
  linarith [he b]

private lemma propagate {x : V → ℝ} (hp : ∀ i, 0 ≤ x i)
    (he : ∀ i, row G x i = lam1 G*x i) {a b : V}
    (ha : 0 < x a) (hab : G.Adj a b) : 0 < x b := by
  have h1 : x a ≤ row G x b := by
    unfold row
    apply le_trans _ (single_le_sum (a := a) _ (mem_univ a))
    · simp [hab.symm]
    intro i _
    split <;> simp [hp]
  rw [he] at h1
  exact lt_of_le_of_ne (hp b) (fun h => by rw [← h,mul_zero] at h1; linarith)

private def diameterTwo (G : SimpleGraph V) : Prop :=
  ∀ a b, a ≠ b → ¬G.Adj a b → ∃ w, G.Adj a w ∧ G.Adj b w

private lemma saturated (hg : orderBest G) :
    diameterTwo G ∧ ∃ x : V → ℝ, (∀ v, 0 < x v) ∧ (∀ v, row G x v = lam1 G*x v) := by
  obtain ⟨x,⟨a,ha⟩,hp,he⟩ := positive_candidate hg.1
  have hpos (v : V) : 0 < x v := by
    by_cases hv : a = v
    · exact hv ▸ ha
    by_cases h : G.Adj a v
    · exact propagate hp he ha h
    obtain ⟨w,h1,h2⟩ := add_if_possible hg hp he ha hv h
    exact propagate hp he (propagate hp he ha h1) h2.symm
  exact ⟨fun _ _ h => add_if_possible hg hp he (hpos _) h,x,hpos,he⟩

private abbrev Pentagon := cycleGraph 5

private def core5 (G : SimpleGraph V) (c : Fin 5 → V) :=
  ∀ i j, G.Adj (c i) (c j) ↔ Pentagon.Adj i j

private lemma common_five : ∀ i j, ¬Pentagon.Adj i j ↔
    ∃ k, Pentagon.Adj i k ∧ Pentagon.Adj j k := by decide

omit [Fintype V] in
private lemma preserve_odd {c : Fin 5 → V}
    (h : ∀ i j, Pentagon.Adj i j → G.Adj (c i) (c j)) : ¬G.IsBipartite := by
  rintro ⟨a⟩
  have h0 : ∀ f : Fin 5 → Fin 2, ¬ (f 0 ≠ f 1 ∧ f 1 ≠ f 2 ∧ f 2 ≠ f 3 ∧
      f 3 ≠ f 4 ∧ f 4 ≠ f 0) := by
    intro f
    have hh : ∀ a b c d e : Fin 2, ¬ (a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ e ∧ e ≠ a) := by decide
    exact hh _ _ _ _ _
  exact h0 (a ∘ c) ⟨a.valid (h 0 1 (by decide)),a.valid (h 1 2 (by decide)),
    a.valid (h 2 3 (by decide)),a.valid (h 3 4 (by decide)),a.valid (h 4 0 (by decide))⟩

omit [Fintype V] in
private lemma around_five (hf : G.CliqueFree 3) {u a p q b : V} (h1 : G.Adj u a)
    (h2 : G.Adj a p) (h3 : G.Adj p q) (h4 : G.Adj q b) (h5 : G.Adj b u) :
    core5 G ![u,a,p,q,b] := by
  let c : Fin 5 → V := ![u,a,p,q,b]
  have adj (i j : Fin 5) (h : Pentagon.Adj i j) : G.Adj (c i) (c j) := by
    fin_cases i <;> fin_cases j <;> first
      | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
      | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm | exact h5.symm
      | exact (show ¬_ from by decide) h |>.elim
  intro i j
  refine ⟨?_,adj i j⟩
  intro h
  by_contra hn
  obtain ⟨k,hi,hj⟩ := (common_five i j).mp hn
  exact no_triangle hf (adj i k hi).symm (adj j k hj).symm h

private lemma five_core (hg : orderBest G) : ∃ c, core5 G c := by
  obtain ⟨v,_,_⟩ := leftover hg.1 ∅ (by simp)
  let S := G.neighborFinset v
  have hs : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j :=
    fun _ hi _ hj => no_triangle hg.2.1 ((G.mem_neighborFinset _ _).mp hi)
      ((G.mem_neighborFinset _ _).mp hj)
  obtain ⟨p,hp,q,hq,hpq⟩ := leftover hg.1 S hs
  have hp' : ¬G.Adj v p := fun h => hp ((G.mem_neighborFinset _ _).mpr h)
  have hq' : ¬G.Adj v q := fun h => hq ((G.mem_neighborFinset _ _).mpr h)
  have h1 : v ≠ p := fun h => hq' (h.symm ▸ hpq)
  have h2 : v ≠ q := fun h => hp' (h.symm ▸ hpq.symm)
  obtain ⟨a,ha,hpa⟩ := (saturated hg).1 _ _ h1 hp'
  obtain ⟨b,hb,hqb⟩ := (saturated hg).1 _ _ h2 hq'
  exact ⟨_,around_five hg.2.1 ha hpa.symm hpq hqb hb.symm⟩

omit [Fintype V] in
private lemma core_inj {c : Fin 5 → V} (hc : core5 G c) : Function.Injective c := by
  have h : ∀ i j, (∀ k, Pentagon.Adj i k ↔ Pentagon.Adj j k) → i = j := by decide
  intro i j he
  exact h i j fun k => by rw [← hc,← hc,he]

private lemma large_rad (hg : orderBest G) {c : Fin 5 → V} (hc : core5 G c) :
    1 < lam1 G := by
  obtain ⟨_,f,hp,he⟩ := saturated hg
  have hrow (i : V) : (∑ j ∈ G.neighborFinset i, f j) = lam1 G * f i := by
    rw [← G.adjMatrix_mulVec_apply,row_eq,he]
  have h1 : G.Adj (c 0) (c 1) := (hc _ _).mpr (by decide)
  have h2 : G.Adj (c 0) (c 4) := (hc _ _).mpr (by decide)
  have h3 := core_inj hc |>.ne (show (1:Fin 5) ≠ 4 by decide)
  have hs : ({c 1,c 4} : Finset V) ⊆ G.neighborFinset (c 0) :=
    insert_subset ((G.mem_neighborFinset _ _).mpr h1)
      (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr h2))
  have h4 := sum_le_sum_of_subset_of_nonneg hs (f := f) (fun j _ _ => (hp j).le)
  rw [hrow,sum_pair h3] at h4
  have h5 := single_le_sum (f := f) (fun i _ => (hp i).le) ((G.mem_neighborFinset _ _).mpr h1.symm)
  rw [hrow] at h5
  by_contra! h
  linarith [mul_le_mul_of_nonneg_right h (hp (c 0)).le,
    mul_le_mul_of_nonneg_right h (hp (c 1)).le,hp (c 4)]

-- Replace one outside vertex by a copy of another non-neighbour.
-- Equality of the Rayleigh quotients forces every affected row to keep
-- the same weighted sum. Positivity then forces the neighbourhoods to agree.
private lemma clone_best (hg : orderBest G) {c : Fin 5 → V} (hc : core5 G c)
    (f : V → ℝ) (hp : ∀ v, 0 < f v) (he : ∀ v, row G f v = lam1 G*f v)
    {a b : V} (ha : a ∉ Set.range c) (hab : ¬G.Adj a b)
    (hle : row G f a ≤ row G f b) :
    ∀ z, G.Adj a z ↔ G.Adj b z := by
  let R := G.Adj b
  let H := rewire G a R
  have hr : ¬ R a := mt Adj.symm hab
  have hnb : ¬ H.IsBipartite := by
    apply preserve_odd (c := c)
    intro i j h
    have hne (k) : c k ≠ a := fun h => ha ⟨k,h⟩
    exact (off_center (hne i) (hne j)).mpr ((hc i j).mpr h)
  have hf : H.CliqueFree 3 := rewire_free hg.2.1 hr (fun _ _ => no_triangle hg.2.1)
  have hrow : row H f a = row G f b := by
    unfold row
    apply sum_congr rfl
    intro z _
    have h : H.Adj a z ↔ G.Adj b z := at_center hr z
    simp only [h]
  have hgain : energy G f ≤ energy H f := by
    apply sub_nonneg.mp
    rw [rewire_gain,hrow]
    exact mul_nonneg (by have := hp a; positivity) (sub_nonneg.mpr hle)
  have heq := trial_eq hg he H hnb hf hgain
  intro z
  by_cases hn : z = a
  · subst z
    exact iff_of_false (G.loopless.irrefl _) hr
  have h := altered_row (G := G) (R := R) hn f
  have h' : H.Adj a z ↔ G.Adj b z := at_center hr z
  change row H f z - row G f z = (if H.Adj a z then f a else 0) -
    (if G.Adj a z then f a else 0) at h
  simp only [heq,he,h',sub_self] at h
  by_cases h1 : G.Adj a z <;> by_cases h2 : G.Adj b z <;>
    simp [h1,h2,(hp a).ne',(hp a).ne] at h ⊢

private lemma outside_twins (hg : orderBest G) {c : Fin 5 → V} (hc : core5 G c)
    {a b : V} (ha : a ∉ Set.range c) (hb : b ∉ Set.range c) (hab : ¬G.Adj a b) :
    ∀ z, G.Adj a z ↔ G.Adj b z := by
  obtain ⟨_,f,hp,he⟩ := saturated hg
  rcases le_total (row G f a) (row G f b) with h|h
  · exact clone_best hg hc f hp he ha hab h
  exact fun z => (clone_best hg hc f hp he hb (mt Adj.symm hab) h z).symm

private def neighbour5 (i : Fin 5) : Finset (Fin 5) :=
  univ.filter fun j => Pentagon.Adj i j

private lemma profile_five : ∀ P Q : Finset (Fin 5),
    (∀ i ∈ P, ∀ j ∈ P, ¬Pentagon.Adj i j) →
    (∀ i ∈ Q, ∀ j ∈ Q, ¬Pentagon.Adj i j) →
    (∀ i, i ∈ P ∨ (∃ j ∈ P, Pentagon.Adj i j) ∨ i ∈ Q) →
    ∃ z, P = neighbour5 z := by
  decide +kernel

private lemma edge_five : ∀ D : Finset (Fin 5),
    (∀ i ∈ D, ∀ j ∈ D, i ≠ j → Pentagon.Adj i j) →
    ∃ r : Fin 5, ∀ z ∈ D, z = r+1 ∨ z = r+2 := by
  decide +kernel

private noncomputable def profileOn (G : SimpleGraph V) (c : Fin 5 → V) (v : V) :=
  univ.filter fun j => G.Adj v (c j)

omit [Fintype V] in
private lemma profile_member (G : SimpleGraph V) (c : Fin 5 → V) (v : V) (i : Fin 5) :
    i ∈ profileOn G c v ↔ G.Adj v (c i) := by simp [profileOn]

private lemma has_profile (hg : orderBest G) {c : Fin 5 → V} (hc : core5 G c) (v : V) :
    ∃ i, ∀ j, G.Adj v (c j) ↔ Pentagon.Adj i j := by
  by_cases hv : v ∈ Set.range c
  · obtain ⟨i,rfl⟩ := hv
    exact ⟨i,hc i⟩
  have ind (u : V) : ∀ i ∈ profileOn G c u, ∀ j ∈ profileOn G c u, ¬Pentagon.Adj i j := by
    intro i hi j hj h
    exact no_triangle hg.2.1 ((profile_member _ _ _ _).mp hi)
      ((profile_member _ _ _ _).mp hj) ((hc i j).mpr h)
  have pick : ∃ w, ∀ z, z ∉ Set.range c → G.Adj v z →
      ∀ i, G.Adj z (c i) → i ∈ profileOn G c w := by
    by_cases h : ∃ w ∉ Set.range c, G.Adj v w
    · obtain ⟨w,hw,hw'⟩ := h
      refine ⟨w,?_⟩
      intro z hz hz' i hi
      exact (profile_member _ _ _ _).mpr
        ((outside_twins hg hc hz hw (no_triangle hg.2.1 hz' hw') _).mp hi)
    exact ⟨v,fun z hz hz' => (h ⟨z,hz,hz'⟩).elim⟩
  obtain ⟨w,hw⟩ := pick
  have cover (i : Fin 5) :
      i ∈ profileOn G c v ∨ (∃ j ∈ profileOn G c v, Pentagon.Adj i j) ∨ i ∈ profileOn G c w := by
    by_cases h : G.Adj v (c i)
    · exact .inl ((profile_member _ _ _ _).mpr h)
    obtain ⟨z,hz,hz'⟩ := (saturated hg).1 v (c i) (fun he => hv ⟨i,he.symm⟩) h
    by_cases hzc : z ∈ Set.range c
    · obtain ⟨j,rfl⟩ := hzc
      exact .inr (.inl ⟨j,(profile_member _ _ _ _).mpr hz,(hc _ _).mp hz'⟩)
    exact .inr (.inr (hw z hzc hz i hz'.symm))
  obtain ⟨i,hi⟩ := profile_five _ _ (ind v) (ind w) cover
  exact ⟨i,fun j => by rw [← profile_member G c v j,hi]; simp [neighbour5]⟩

private def model5 (G : SimpleGraph V) (p : V → Fin 5) :=
  ∀ u v, G.Adj u v ↔ Pentagon.Adj (p u) (p v)

private def stock (p : V → Fin 5) (i : Fin 5) := (univ.filter fun v => p v = i).card

private def shape (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∃ p, model5 G p ∧ stock p = ![1,a,b,1,1]

private lemma best_shape (hg : orderBest G) :
    ∃ a b, 0 < a ∧ 0 < b ∧ shape G a b := by
  obtain ⟨c,hc⟩ := five_core hg
  choose p hp using has_profile hg hc
  have hsep : ∀ i j, (∀ k, Pentagon.Adj i k ↔ Pentagon.Adj j k) → i = j := by decide
  have hpc (i) : p (c i) = i :=
    hsep _ _ fun j => (hp (c i) j).symm.trans (hc i j)
  have hmodel : model5 G p := by
    intro x y
    constructor
    · intro h
      by_contra hn
      obtain ⟨i,h1,h2⟩ := (common_five _ _).mp hn
      exact no_triangle hg.2.1 ((hp x i).mpr h1).symm ((hp y i).mpr h2).symm h
    intro h
    by_cases hy : y ∈ Set.range c
    · obtain ⟨i,rfl⟩ := hy
      rw [hpc] at h
      exact (hp _ _).mpr h
    by_cases hx : x ∈ Set.range c
    · obtain ⟨i,rfl⟩ := hx
      rw [hpc] at h
      exact ((hp _ _).mpr h.symm).symm
    by_contra hn
    have hxy := outside_twins hg hc hx hy hn
    exact h.ne (hsep _ _ fun j => (hp x j).symm.trans ((hxy _).trans (hp y j)))
  let D := univ.filter fun i => ∃ v ∉ Set.range c, p v = i
  have hcl : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Pentagon.Adj i j := by
    intro i hi j hj hn
    obtain ⟨v,hv,rfl⟩ := (mem_filter.mp hi).2
    obtain ⟨w,hw,rfl⟩ := (mem_filter.mp hj).2
    by_contra ha
    have hxy := outside_twins hg hc hv hw (mt (hmodel _ _).mp ha)
    exact hn (hsep _ _ fun j => (hp v j).symm.trans ((hxy _).trans (hp w j)))
  obtain ⟨r,hr⟩ := edge_five D hcl
  let q := fun x => p x-r
  have hq (i : Fin 5) : q (c (i+r)) = i := by simp [q,hpc]
  have hsingle (i : Fin 5) (h1 : i ≠ 1) (h2 : i ≠ 2) : stock q i = 1 := by
    apply card_eq_one.mpr
    refine ⟨c (i+r),?_⟩
    ext x
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨_,hx⟩
      have hpx : p x = i+r := sub_eq_iff_eq_add.mp hx
      by_cases hin : x ∈ Set.range c
      · obtain ⟨j,rfl⟩ := hin
        rw [hpc] at hpx
        rw [hpx]
      rcases hr (p x) (mem_filter.mpr ⟨mem_univ _,x,hin,rfl⟩) with h|h
      · exact (h1 (add_right_cancel (hpx.symm.trans (h.trans (add_comm _ _))))).elim
      exact (h2 (add_right_cancel (hpx.symm.trans (h.trans (add_comm _ _))))).elim
    rintro rfl
    exact ⟨mem_univ _,hq i⟩
  have hpos (i) : 0 < stock q i :=
    card_pos.mpr ⟨c (i+r),mem_filter.mpr ⟨mem_univ _,hq i⟩⟩
  refine ⟨stock q 1,stock q 2,hpos _,hpos _,q,?_,?_⟩
  · have hr' : ∀ a b r : Fin 5, Pentagon.Adj a b ↔ Pentagon.Adj (a-r) (b-r) := by decide
    exact fun x y => (hmodel x y).trans (hr' _ _ r)
  ext i
  fin_cases i
  · exact hsingle 0 (by decide) (by decide)
  · rfl
  · rfl
  · exact hsingle 3 (by decide) (by decide)
  · exact hsingle 4 (by decide) (by decide)

private lemma reflect_shape {a b : ℕ} (h : shape G a b) : shape G b a := by
  obtain ⟨p,hp,he⟩ := h
  let q := fun v => 3-p v
  have hadj : ∀ i j : Fin 5, Pentagon.Adj i j ↔ Pentagon.Adj (3-i) (3-j) := by decide
  refine ⟨q,fun x y => (hp x y).trans (hadj _ _),?_⟩
  have hh (i : Fin 5) : stock q i = stock p (3-i) := by
    have hu : ∀ j i : Fin 5, 3-j = i ↔ j = 3-i := by decide
    unfold stock
    simp only [q,hu]
  ext i
  rw [hh,he]
  fin_cases i <;> rfl

private lemma size_shape {a b : ℕ} (h : shape G a b) :
    Fintype.card V = a+b+3 := by
  obtain ⟨p,_,hp⟩ := h
  have ht : ∑ i, stock p i = Fintype.card V := by
    simpa [stock] using sum_fiberwise univ p (fun _ => (1:ℕ))
  rw [← ht,hp]
  simp [Fin.sum_univ_succ]
  omega

private lemma model_iso {W : Type} [Fintype W] {H : SimpleGraph W}
    {a b : ℕ} (h : shape G a b) (h' : shape H a b) : Nonempty (G ≃g H) := by
  obtain ⟨p,hp,h1⟩ := h
  obtain ⟨q,hq,h2⟩ := h'
  have he (i : Fin 5) : Fintype.card {x // p x = i} = Fintype.card {y // q y = i} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact congrFun (h1.trans h2.symm) i
  let u (i : Fin 5) := Fintype.equivOfCardEq (he i)
  let e := ((Equiv.sigmaFiberEquiv p).symm.trans
    (Equiv.sigmaCongrRight u)).trans (Equiv.sigmaFiberEquiv q)
  have hv (x : V) : q (e x) = p x := (u (p x) ⟨x,rfl⟩).property
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro x y
  rw [hq,hp,hv,hv]

private def subdivLabel {a b : ℕ} : Option (Fin (a+1) ⊕ Fin (b+1)) → Fin 5
  | none => 4
  | some (.inl i) => if i.val = 0 then 3 else 1
  | some (.inr j) => if j.val = 0 then 0 else 2

private lemma subdiv_shape (a b : ℕ) : shape (subdivGraph (a+1) (b+1)) a b := by
  let p := subdivLabel (a := a) (b := b)
  refine ⟨p,?_,?_⟩
  · have hc : ∀ i j : Fin 5, Pentagon.Adj i j ↔ i-j=1 ∨ j-i=1 := by decide
    rintro (_|i|j) (_|k|l) <;>
      simp [subdivGraph,SimpleGraph.fromRel,subdivRel,p,subdivLabel] <;>
      split_ifs <;> simp_all <;> decide
  have h (i : Fin 5) : stock p i = ∑ x, if p x = i then (1:ℕ) else 0 := by
    rw [sum_boole]
    rfl
  ext i
  rw [h,Fintype.sum_option,Fintype.sum_sum_type]
  simp only [Fin.sum_univ_succ]
  fin_cases i <;> simp [p,subdivLabel]

open Matrix

private noncomputable def lift5 (p : V → Fin 5) : Matrix V (Fin 5) ℝ :=
  Matrix.of fun v i => if p v = i then 1 else 0

private noncomputable def ring5 := Pentagon.adjMatrix ℝ

private noncomputable def sizes5 (a b : ℕ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal (fun i => ((![1,a,b,1,1] i : ℕ):ℝ))

omit [Fintype V] in
private lemma lift_adjacency {p : V → Fin 5} (h : model5 G p) :
    G.adjMatrix ℝ = lift5 p * ring5 * (lift5 p)ᵀ := by
  ext x y
  have row (j) : (lift5 p * ring5) x j = ring5 (p x) j := by
    simp [Matrix.mul_apply,lift5,ite_mul]
  rw [Matrix.mul_apply]
  simp only [row]
  simp only [Matrix.transpose_apply,lift5,Matrix.of_apply,mul_ite,mul_one,mul_zero,
    sum_ite_eq,mem_univ,ite_true]
  simp only [ring5,SimpleGraph.adjMatrix_apply,h x y]

private lemma lift_gram {p : V → Fin 5} {a b : ℕ} (h : stock p = ![1,a,b,1,1]) :
    (lift5 p)ᵀ * lift5 p = sizes5 a b := by
  ext i j
  rw [Matrix.mul_apply,sizes5,diagonal_apply]
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl,← h]
    unfold stock
    rw [← sum_boole]
    apply sum_congr rfl
    intro v _
    by_cases hv : p v = i <;> simp [lift5,hv]
  rw [ite_eq_right he]
  apply sum_eq_zero
  intro v _
  simp only [lift5,Matrix.transpose_apply,Matrix.of_apply]
  split_ifs <;> simp_all

private noncomputable def quotient5 (L : ℝ) (a b : ℕ) :=
  L • (1 : Matrix (Fin 5) (Fin 5) ℝ) - sizes5 a b * ring5

private lemma pruned_action {p : V → Fin 5} {a b : ℕ} (h : model5 G p)
    (hp : stock p = ![1,a,b,1,1]) (L : ℝ) :
    (lift5 p)ᵀ * (L • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) =
      quotient5 L a b * (lift5 p)ᵀ := by
  rw [lift_adjacency h,quotient5,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,lift_gram hp]

private lemma quotient_nonneg {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : shape G a b)
    {L : ℝ} (hl : lam1 G ≤ L) : 0 ≤ (quotient5 L a b).det := by
  obtain ⟨p,hp,hs⟩ := h
  have h0 := ((top_psd G hl).conjTranspose_mul_mul_same (lift5 p)).det_nonneg
  rw [conjTranspose_eq_transpose_of_trivial,pruned_action hp hs,Matrix.mul_assoc,lift_gram hs,
    Matrix.det_mul] at h0
  have he : (sizes5 a b).det = (a:ℝ)*b := by
    rw [sizes5,det_diagonal]
    simp [Fin.prod_univ_succ]
  rw [he] at h0
  exact nonneg_of_mul_nonneg_left h0 (by positivity : 0 < (a:ℝ)*b)

private lemma quotient_zero {a b : ℕ} (h : shape G a b) (hL : 1 < lam1 G)
    (x : V → ℝ) (he : ∀ i, row G x i = lam1 G*x i) (hx : ∃ v, 0 < x v) :
    (quotient5 (lam1 G) a b).det = 0 := by
  obtain ⟨p,hp,hs⟩ := h
  have heq : (G.adjMatrix ℝ) *ᵥ x = lam1 G • x := by
    rw [row_eq]
    exact funext he
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨(lift5 p)ᵀ *ᵥ x,?_,?_⟩
  · intro hz
    rw [lift_adjacency hp,← mulVec_mulVec,hz,mulVec_zero] at heq
    obtain ⟨v,hv⟩ := hx
    have hv' : (0:ℝ) = lam1 G*x v := congrFun heq v
    exact (mul_pos (by linarith : 0 < lam1 G) hv).ne hv'
  rw [mulVec_mulVec,← pruned_action hp hs,← mulVec_mulVec,sub_mulVec,smul_mulVec,one_mulVec,
    heq,sub_self,mulVec_zero]

private noncomputable def quotientTable (L a b : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![L, -1, 0, 0, -1;
    -a, L, -a, 0, 0;
    0, -b, L, -b, 0;
    0, 0, -1, L, -1;
    -1, 0, 0, -1, L]

private lemma expand_quotient (L : ℝ) (a b : ℕ) :
    quotient5 L a b = quotientTable L a b := by
  let T : Matrix (Fin 5) (Fin 5) ℕ :=
    !![0,1,0,0,1;1,0,1,0,0;0,1,0,1,0;0,0,1,0,1;1,0,0,1,0]
  have h : ∀ i j, Pentagon.Adj i j ↔ T i j = 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [T] <;> decide
  have hh : ∀ i j, T i j = 0 ∨ T i j = 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [T]
  have he (i j) : ring5 i j = (T i j:ℝ) := by
    rw [ring5,SimpleGraph.adjMatrix_apply]
    rcases hh i j with ht|ht <;> simp [h,ht]
  ext i j
  rw [quotient5,Matrix.sub_apply,sizes5,diagonal_mul,he,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num [quotientTable,T]

private noncomputable def value5 (L a b : ℝ) :=
  L^5 - (a*b+a+b+2)*L^3 + (3*a*b+a+b)*L - 2*a*b

private lemma det_table (L a b : ℝ) : (quotientTable L a b).det = value5 L a b := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Matrix.det_succ_row_zero (n := 3),Matrix.det_fin_three,
    Matrix.submatrix_apply,Fin.sum_univ_zero]
  norm_num [quotientTable,Fin.succAbove,value5]
  ring

private lemma det_quotient (L : ℝ) (a b : ℕ) :
    (quotient5 L a b).det = value5 L a b := by rw [expand_quotient,det_table]

private lemma quintic_strict {a b s t L : ℝ} (hL : 1 < L)
    (he : a+b = s+t) (ha : a < s) (hs : s ≤ t) :
    value5 L s t < value5 L a b := by
  have hd : 0 < (s-a)*(t-a)*(L-1)^2*(L+2) := by
    have h1 := sub_pos.mpr ha
    have h2 := sub_pos.mpr (ha.trans_le hs)
    have h3 := sub_pos.mpr hL
    positivity
  have hq : value5 L a b - value5 L s t = (s-a)*(t-a)*(L-1)^2*(L+2) := by
    rw [show b = s+t-a by linarith]
    unfold value5
    ring
  linarith

private lemma balanced_shape (hg : orderBest G)
    (ht : lam1 (subdivGraph ((Fintype.card V-1)/2) (Fintype.card V/2)) ≤ lam1 G) :
    Nonempty (G ≃g subdivGraph ((Fintype.card V-1)/2) (Fintype.card V/2)) := by
  obtain ⟨c,hc⟩ := five_core hg
  have hL := large_rad hg hc
  obtain ⟨f,hf,hx⟩ := (saturated hg).2
  have horder : ∃ a b, 0 < a ∧ a ≤ b ∧ shape G a b := by
    obtain ⟨a,b,ha,hb,h⟩ := best_shape hg
    rcases le_total a b with hle|hle
    · exact ⟨a,b,ha,hle,h⟩
    exact ⟨b,a,hb,hle,reflect_shape h⟩
  obtain ⟨a,b,ha,hab,h⟩ := horder
  have hn := size_shape h
  let s := (Fintype.card V-1)/2-1
  let t := Fintype.card V/2-1
  have hs : 0 < s := by unfold s; omega
  have hst : s ≤ t := by unfold s t; omega
  have hb : shape (subdivGraph ((Fintype.card V-1)/2) (Fintype.card V/2)) s t := by
    rw [show (Fintype.card V-1)/2 = s+1 by unfold s; omega,
      show Fintype.card V/2 = t+1 by unfold t; omega]
    exact subdiv_shape s t
  have hpos := quotient_nonneg hs (hs.trans_le hst) hb ht
  have hzero := quotient_zero h hL f hx ⟨c 0,hf _⟩
  rw [det_quotient] at hpos hzero
  have hsum : a+b = s+t := by unfold s t; omega
  have he : a = s := by
    by_contra hne
    have hlt : a < s := by unfold s t at *; omega
    have hstrict := quintic_strict (a := a) (b := b) (s := s) (t := t)
      hL (by exact_mod_cast hsum) (by exact_mod_cast hlt) (by exact_mod_cast hst)
    linarith
  have he' : b = t := by omega
  rw [he,he'] at h
  exact model_iso h hb

private lemma iso_upper {W : Type} [Fintype W] {H : SimpleGraph W}
    (hg : orderBest G) (e : G ≃g H) : lam1 G ≤ lam1 H := by
  obtain ⟨f,hp,he⟩ := (saturated hg).2
  let g := fun w => f (e.symm w)
  have hrow (w : W) : row H g w = lam1 G*g w := by
    rw [← he (e.symm w)]
    unfold row
    rw [← Equiv.sum_comp e.toEquiv]
    apply sum_congr rfl
    intro i _
    have ht : H.Adj w (e i) ↔ G.Adj (e.symm w) i := by
      simpa using (e.map_rel_iff' (a := e.symm w) (b := i))
    simp [g,ht]
  obtain ⟨c,_⟩ := five_core hg
  have hn : 0 < g ⬝ᵥ g := by
    unfold dotProduct
    exact sum_pos' (fun i _ => mul_self_nonneg _) ⟨e (c 0),mem_univ _,mul_pos (hp _) (hp _)⟩
  have hform : energy H g = lam1 G*(g ⬝ᵥ g) := by
    unfold energy dotProduct
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [hrow]; ring
  apply le_of_mul_le_mul_right _ hn
  rw [← hform]
  exact (rayleigh H g).1

theorem prove_claim_3 : Audit.A7118.claim_3 := by
  intro V _ G hnb ht
  by_cases h : HasTriangle G
  · exact .inl h
  have hf : G.CliqueFree 3 := not_not.mp h
  let S := univ.filter fun K : SimpleGraph V => ¬K.IsBipartite ∧ K.CliqueFree 3
  have hg : G ∈ S := mem_filter.mpr ⟨mem_univ _,hnb,hf⟩
  obtain ⟨K,hK,hmax⟩ := S.exists_max_image lam1 ⟨G,hg⟩
  have best : orderBest K := ⟨(mem_filter.mp hK).2.1,(mem_filter.mp hK).2.2,
    fun H hn hf => hmax H (mem_filter.mpr ⟨mem_univ _,hn,hf⟩)⟩
  obtain ⟨e⟩ := balanced_shape best (ht.trans (hmax G hg))
  have hKG : lam1 K ≤ lam1 G := (iso_upper best e).trans ht
  exact .inr (balanced_shape ⟨hnb,hf,fun H hn hf => (best.2.2 H hn hf).trans hKG⟩ ht)

end Sub.S8414
