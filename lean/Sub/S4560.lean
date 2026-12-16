import Audit.A4292
import Audit.A4292s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4560

open Audit.A4292.Friedman0405020TangleReadback Audit.A4292.Friedman0405020LateReadback
open Audit.A4292s1 Finset
open scoped Classical

variable {V E : Type}

theorem two_darts (G : PairedGraph V E) (h : ∀ a, G.opposite a ≠ a) :
    Nat.card E = Nat.card (Quotient G.edgePairSetoid) * 2 := by
  let Q := Quotient G.edgePairSetoid
  let f : Q × Bool → E := fun x => if x.2 then G.opposite x.1.out else x.1.out
  have back (x : Q × Bool) : Quotient.mk G.edgePairSetoid (f x) = x.1 := by
    suffices Quotient.mk G.edgePairSetoid (f x) = Quotient.mk G.edgePairSetoid x.1.out from
      this.trans (Quotient.out_eq x.1)
    apply Quotient.sound
    change x.1.out = f x ∨ x.1.out = G.opposite (f x)
    unfold f
    split
    · exact .inr (G.opposite_involutive _).symm
    · exact .inl rfl
  have b : Function.Bijective f := by
    constructor
    · rintro ⟨x,i⟩ ⟨y,j⟩ e
      obtain rfl : x = y := (back (x,i)).symm.trans ((congrArg (Quotient.mk G.edgePairSetoid) e).trans (back (y,j)))
      cases i <;> cases j
      · rfl
      · exact (h _ e.symm).elim
      · exact (h _ e).elim
      · rfl
    · intro x
      let a := Quotient.mk G.edgePairSetoid x
      have e : x = a.out ∨ x = G.opposite a.out := Quotient.exact (Quotient.out_eq a)
      rcases e with e|e
      · exact ⟨(a,false),e.symm⟩
      · exact ⟨(a,true),e.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f b),Nat.card_prod]
  simp [Q]

theorem free_of_draw {d : ℕ} (G : PairedGraph V E) (h : realizable .permutations d G) :
    ∀ a, G.opposite a ≠ a := by
  obtain ⟨n,p,_,_,f,_,e⟩ := h
  intro a he
  have z := e a
  rw [he] at z
  have u : (f a).2 = !(f a).2 := congrArg Prod.snd z
  cases ha : (f a).2 <;> simp [ha] at u

theorem crossing (G : PairedGraph V E) (hc : G.connected) (S : Finset V)
    (hx : S.Nonempty) (hy : ∃ v, v ∉ S) : ∃ a, G.source a ∈ S ∧ G.target a ∉ S := by
  by_contra hn
  have stable (x y : V) (t : G.adjacent x y) : x ∈ S ↔ y ∈ S := by
    obtain ⟨a,rfl,rfl⟩ := t
    constructor
    · exact fun ha => by_contra fun u => hn ⟨a,ha,u⟩
    · intro h
      by_contra u
      exact hn ⟨G.opposite a,h,by rwa [PairedGraph.target,G.opposite_involutive]⟩
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  obtain ⟨r,hr⟩ := hc
  have same (v : V) : r ∈ S ↔ v ∈ S := by
    have path := hr v
    induction path with
    | refl => rfl
    | tail _ e ih => exact ih.trans (stable _ _ e)
  exact hy ((same y).mp ((same x).mpr hx))

variable [Fintype E]

noncomputable def inner (G : PairedGraph V E) (S : Finset V) :=
  univ.filter (fun a => G.source a ∈ S ∧ G.target a ∈ S)

theorem internal_iff (G : PairedGraph V E) (S : Finset V) (a : E) :
    a ∈ inner G S ↔ G.source a ∈ S ∧ G.target a ∈ S := by simp [inner]

theorem extension [Fintype V] (G : PairedGraph V E) (hc : G.connected) (S : Finset V)
    (hx : S.Nonempty) :
    (inner G S).card + 2 * Fintype.card V ≤ Fintype.card E + 2 * S.card := by
  by_cases hy : ∃ v, v ∉ S
  · obtain ⟨a,h₁,h₂⟩ := crossing G hc S hx hy
    let T := insert (G.target a) S
    have cd : T.card = S.card + 1 := card_insert_of_notMem h₂
    have ih := extension G hc T ⟨_,mem_insert_self _ _⟩
    have out : a ∉ inner G S := fun h => h₂ ((internal_iff G S a).mp h).2
    have ne : G.opposite a ≠ a := fun e => h₂ (by rw [PairedGraph.target,e];exact h₁)
    have other : G.opposite a ∉ insert a (inner G S) := by
      rw [mem_insert]
      exact fun h => h.elim ne (fun h => h₂ ((internal_iff _ _ _).mp h).1)
    have sub : insert (G.opposite a) (insert a (inner G S)) ⊆ inner G T := by
      intro b hb
      rw [internal_iff]
      simp only [mem_insert,internal_iff] at hb
      rcases hb with rfl|rfl|h
      · exact ⟨mem_insert_self _ _,by rw [PairedGraph.target,G.opposite_involutive];exact mem_insert_of_mem h₁⟩
      · exact ⟨mem_insert_of_mem h₁,mem_insert_self _ _⟩
      · exact ⟨mem_insert_of_mem h.1,mem_insert_of_mem h.2⟩
    have c := card_le_card sub
    rw [card_insert_of_notMem other,card_insert_of_notMem out] at c
    omega
  · push Not at hy
    have eq : S = univ := eq_univ_of_forall hy
    rw [eq,card_univ]
    exact Nat.add_le_add_right (card_le_univ _) _
termination_by Fintype.card V - S.card
decreasing_by
  change Fintype.card V - T.card < _
  have := card_le_univ T
  omega

noncomputable def around (G : PairedGraph V E) (S : Finset V) (x : V) :=
  (inner G S).filter (fun a => G.source a = x)

theorem around_iff (G : PairedGraph V E) (S : Finset V) (x : V) (a : E) :
    a ∈ around G S x ↔ G.source a ∈ S ∧ G.target a ∈ S ∧ G.source a = x := by
  simp [around,internal_iff,and_assoc]

theorem degree_bound [Fintype V] (G : PairedGraph V E) (hc : G.connected)
    (S : Finset V) (hS : ∀ v ∈ S, 2 ≤ (around G S v).card) (x : V) (hx : x ∈ S) :
    (around G S x).card + 2 * Fintype.card V ≤ Fintype.card E + 2 := by
  have ms : Set.MapsTo G.source (↑(inner G S)) (↑S) :=
    fun a h => ((internal_iff _ _ a).mp h).1
  have eq : (inner G S).card = ∑ y ∈ S, (around G S y).card :=
    card_eq_sum_card_fiberwise ms
  have e := extension G hc S ⟨x,hx⟩
  have low : ∑ _ ∈ S.erase x, (2:ℕ) ≤ ∑ y ∈ S.erase x, (around G S y).card :=
    sum_le_sum (fun v hv => hS v (mem_of_mem_erase hv))
  rw [eq,← add_sum_erase _ _ hx] at e
  rw [sum_const,smul_eq_mul,card_erase_of_mem hx] at low
  omega

def compatible (G : PairedGraph V E) (f : E → ℂ) (a b : E) :=
  nonbacktrackingStep G a b ∧ f b ≠ 0

def live (G : PairedGraph V E) (f : E → ℂ) (R : Finset E) :=
  R.Nonempty ∧ (∀ a ∈ R, f a ≠ 0) ∧ ∀ a ∈ R, ∀ b, compatible G f a b → b ∈ R

theorem core_set (G : PairedGraph V E) (f : E → ℂ) (hf : f ≠ 0)
    (nxt : ∀ a, f a ≠ 0 → ∃ b, compatible G f a b) :
    ∃ R : Finset E, live G f R ∧ ∀ b ∈ R, ∃ a ∈ R, compatible G f a b := by
  let L := (univ : Finset (Finset E)).filter (live G f)
  have hL : L.Nonempty := by
    obtain ⟨a,ha⟩ := Function.ne_iff.mp hf
    refine ⟨univ.filter (fun a => f a ≠ 0),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact ⟨⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩,fun _ hb => (mem_filter.mp hb).2,
      fun _ _ b e => mem_filter.mpr ⟨mem_univ _,e.2⟩⟩
  obtain ⟨R,hR,le⟩ := L.exists_min_image card hL
  have h := (mem_filter.mp hR).2
  let S := R.filter (fun b => ∃ a ∈ R, compatible G f a b)
  have sub : S ⊆ R := filter_subset _ _
  have hS : S ∈ L := by
    refine mem_filter.mpr ⟨mem_univ _,?_,fun a ha => h.2.1 a (sub ha),?_⟩
    · obtain ⟨a,ha⟩ := h.1
      obtain ⟨b,hb⟩ := nxt a (h.2.1 a ha)
      exact ⟨b,mem_filter.mpr ⟨h.2.2 a ha b hb,a,ha,hb⟩⟩
    · exact fun a ha b hb => mem_filter.mpr ⟨h.2.2 a (sub ha) b hb,a,sub ha,hb⟩
  have eq : S = R := eq_of_subset_of_card_le sub (le S hS)
  exact ⟨R,h,fun b hb => (mem_filter.mp (show b ∈ S from eq.symm ▸ hb)).2⟩

theorem eigenrow (G : PairedGraph V E) (f : E → ℂ) (z : ℂ)
    (h : G.nonbacktracking.mulVec f = z • f) (a : E) :
    z * f a = ∑ b ∈ univ.filter (compatible G f a), f b := by
  have he := congrFun h a
  change (z • f) a = _
  rw [← he,Matrix.mulVec,dotProduct,sum_filter]
  apply sum_congr rfl
  intro b _
  simp only [PairedGraph.nonbacktracking,compatible,nonbacktrackingStep]
  split_ifs <;> simp only [zero_mul,one_mul] <;> grind

theorem radius_bound [Fintype V] (G : PairedGraph V E) (hc : G.connected)
    (free : ∀ a, G.opposite a ≠ a) : G.irredRadius ≤ max 0 (2*(G.order:ℝ)+1) := by
  apply csSup_le
  · exact ⟨0,Set.mem_insert _ _⟩
  intro r hr
  rcases Set.mem_insert_iff.mp hr with rfl|⟨z,f,nz,h,rfl⟩
  · exact le_max_left _ _
  by_cases hz : z = 0
  · simpa only [hz,norm_zero] using (le_max_left (0:ℝ) (2*(G.order:ℝ)+1))
  have nxt (a : E) (ha : f a ≠ 0) : ∃ b, compatible G f a b := by
    by_contra hn
    have empty : univ.filter (compatible G f a) = ∅ :=
      eq_empty_of_forall_notMem (fun b hb => hn ⟨b,(mem_filter.mp hb).2⟩)
    have e := eigenrow G f z h a
    rw [empty,sum_empty] at e
    exact mul_ne_zero hz ha e
  obtain ⟨R,hR,back⟩ := core_set G f nz nxt
  let S := R.image G.source
  have ends (a : E) (ha : a ∈ R) : G.source a ∈ S ∧ G.target a ∈ S := by
    obtain ⟨b,e⟩ := nxt _ (hR.2.1 a ha)
    exact ⟨mem_image_of_mem _ ha,mem_image.mpr ⟨b,hR.2.2 a ha b e,e.1.1.symm⟩⟩
  have large (v : V) (hv : v ∈ S) : 2 ≤ (around G S v).card := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨b,hb,e⟩ := back a ha
    have ar : a ∈ around G S (G.source a) :=
      (around_iff _ _ _ _).mpr ⟨(ends _ ha).1,(ends _ ha).2,rfl⟩
    have br : G.opposite b ∈ around G S (G.source a) :=
      (around_iff _ _ _ _).mpr ⟨(ends _ hb).2,by
        rw [PairedGraph.target,G.opposite_involutive]
        exact (ends _ hb).1,e.1.1⟩
    exact one_lt_card.mpr ⟨_,br,_,ar,e.1.2⟩
  obtain ⟨a,ha,big⟩ := R.exists_max_image (fun b => ‖f b‖) hR.1
  let T := univ.filter (compatible G f a)
  have le : ‖z‖ ≤ T.card := by
    have pos := norm_pos_iff.mpr (hR.2.1 a ha)
    apply le_of_mul_le_mul_right _ pos
    rw [← norm_mul,eigenrow G f z h]
    refine le_trans (norm_sum_le _ _) ?_
    convert sum_le_sum (s:=T) (f:=fun b => ‖f b‖) (g:=fun _ => ‖f a‖)
      (fun b hb => big b (hR.2.2 a ha b (mem_filter.mp hb).2)) using 1
    simp
  have miss : G.opposite a ∉ T := fun hb => (mem_filter.mp hb).2.1.2 rfl
  have sub : insert (G.opposite a) T ⊆ around G S (G.target a) := by
    intro b hb
    rw [around_iff]
    rcases mem_insert.mp hb with rfl|e
    · exact ⟨(ends _ ha).2,by rw [PairedGraph.target,G.opposite_involutive];exact (ends _ ha).1,rfl⟩
    · have c := (mem_filter.mp e).2
      have y := ends b (hR.2.2 a ha b c)
      exact ⟨y.1,y.2,c.1.1.symm⟩
  have card := card_le_card sub
  rw [card_insert_of_notMem miss] at card
  have deg := degree_bound G hc S large _ (ends a ha).2
  have h2 := two_darts G free
  rw [Nat.card_eq_fintype_card (α:=E)] at h2
  have e : (T.card : ℤ) ≤ 2*G.order+1 := by
    rw [PairedGraph.order,Nat.card_eq_fintype_card (α:=V)]
    omega
  exact le_max_of_le_right (le.trans (by exact_mod_cast e))

noncomputable def tags (m : ℕ) : Fin (m*2) ≃ Fin m × Bool :=
  (Fintype.equivFinOfCardEq (α:=Fin m × Bool) (by simp)).symm

noncomputable def rose (m : ℕ) : PairedGraph (Fin 1) (Fin (m*2)) where
  source _ := 0
  opposite x := (tags m).symm ((tags m x).1,!(tags m x).2)
  opposite_involutive := by intro i; simp

theorem rose_connected (m : ℕ) : (rose m).connected :=
  ⟨0,fun x => by rw [Subsingleton.elim x 0]⟩

theorem rose_embeds {m s : ℕ} (h : m ≤ s) (p : Fin s → Equiv.Perm (Fin 1)) :
    (rose m).includes (permutationGraph p) := by
  let f : Fin (m*2) → (Fin s × Fin 1) × Bool :=
    fun x => ((Fin.castLE h (tags m x).1,0),(tags m x).2)
  have hi : Function.Injective f := by
    intro x y e
    apply (tags m).injective
    apply Prod.ext
    · exact Fin.ext (congrArg (fun r => r.1.1.val) e)
    · exact congrArg (fun r : (Fin s × Fin 1) × Bool => r.2) e
  refine ⟨Function.Embedding.refl _,⟨f,hi⟩,fun _ => Subsingleton.elim _ _,?_⟩
  intro i
  simp [f,rose,permutationGraph]

theorem rose_order (m : ℕ) : (rose m).order = (m:ℤ)-1 := by
  have fr : ∀ a, (rose m).opposite a ≠ a := by
    apply free_of_draw (d:=2*m)
    exact ⟨1,fun _ => 1,Nat.one_pos,rose_embeds (by omega) _⟩
  have n := two_darts _ fr
  rw [Nat.card_fin] at n
  rw [PairedGraph.order,Nat.card_fin]
  omega

theorem rose_radius (m : ℕ) (hm : 0 < m) :
    (rose m).irredRadius = 2*(m:ℝ)-1 := by
  have hi : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h : NeZero (m*2) := ⟨by omega⟩
  refine PairedGraph.irredRadius_of_positive_vector _ _ (by linarith) (fun _ => 1)
    (fun _ => zero_lt_one) ?_
  intro i
  unfold PairedGraph.rowWeighted
  trans ∑ j ∈ (univ : Finset (Fin (m*2))).erase ((rose m).opposite i), (1:ℝ)
  · rw [← filter_ne',sum_filter]
    apply sum_congr rfl
    intro j _
    simp only [Subsingleton.elim ((rose m).target i) ((rose m).source j),true_and]
    split_ifs <;> grind
  · rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_sub (by omega)]
    push_cast
    ring

theorem exponent_range (d : ℕ) (hd : 0 < d) (he : Even d) :
    1 ≤ permutationExponent d ∧ permutationExponent d ≤ ((d/2:ℕ):ℝ) := by
  obtain ⟨k,hk⟩ := he
  have ev : d = (d/2)*2 := by omega
  have h2 : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have e : (d:ℝ) = ((d/2:ℕ):ℝ)*2 := by exact_mod_cast ev
  unfold permutationExponent
  have ub : Real.sqrt ((d:ℝ)-1) ≤ d-1 :=
    (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
  have lb : 1 ≤ Real.sqrt ((d:ℝ)-1) := Real.le_sqrt_of_sq_le (by linarith)
  constructor <;> linarith

theorem least_order (d : ℕ) (hd : 0 < d) (he : Even d) :
    IsLeast (supercriticalOrders .permutations d) (⌈permutationExponent d⌉-1) := by
  obtain ⟨hlo,hhi⟩ := exponent_range d hd he
  have p := Int.natCast_ceil_eq_ceil (by linarith : 0 ≤ permutationExponent d)
  let m := ⌈permutationExponent d⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by linarith)
  have hs : m ≤ d/2 := Nat.ceil_le.mpr hhi
  constructor
  · refine ⟨1,m*2,rose m,rose_connected m,⟨1,fun _ => 1,by decide,rose_embeds hs _⟩,?_,?_⟩
    · rw [PairedGraph.supercritical,rose_radius _ hm]
      have b : permutationExponent d ≤ (m:ℝ) := Nat.le_ceil _
      unfold permutationExponent at b
      linarith
    · rw [rose_order,p]
  · rintro r ⟨v,e,G,hc,hR,hS,rfl⟩
    have h := hS.trans (radius_bound G hc (free_of_draw G hR))
    have u : 0 < Real.sqrt ((d:ℝ)-1) := by unfold permutationExponent at hlo;linarith
    have upper := (le_max_iff.mp h).resolve_left (not_le.mpr u)
    rw [sub_le_iff_le_add,Int.ceil_le,Int.cast_add,Int.cast_one]
    unfold permutationExponent
    linarith

theorem adjacency_count (G : PairedGraph V E) (v w : V) :
    adjacency G v w = ∑ a, if G.source a = v ∧ G.target a = w then (1:ℝ) else 0 := by
  unfold adjacency outgoing
  rw [filter_filter,sum_boole]

theorem mat_eq {n d : ℕ} (p : Draw n d) :
    adjacency (permutationGraph p) = mat (d:=d) p := by
  ext v w
  have one (u z : Fin n) : occurrence (d:=d) p u z =
      ∑ j, ∑ x, if x = u ∧ p j x = z then (1:ℝ) else 0 := by
    unfold occurrence
    refine sum_congr rfl (fun j _ => ?_)
    rw [sum_eq_single u]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  rw [adjacency_count,mat,Matrix.of_apply,one,one,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,PairedGraph.target,permutationGraph]
  rw [Fintype.sum_prod_type]
  simp only [sum_add_distrib]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro x _
  simp [and_comm]

theorem spectrum_eq {n d : ℕ} (p : Draw n d) :
    sortedSpectrum (permutationGraph p) = eig (d:=d) p := by
  have generic (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian)
      (h : A = B) : hA.eigenvalues₀ = hB.eigenvalues₀ := by subst A;rfl
  exact funext fun i => congrFun (generic _ _ (adjacencyHermitian _) (symmetricDraw p) (mat_eq p))
    (Fin.cast (Fintype.card_fin n).symm i)

def upperEvent {n d : ℕ} (ε : ℝ) (p : Draw n d) : Prop :=
  ∀ i : Fin n, 0 < i.val → |eig (d:=d) p i| ≤ rootEdge d + ε

def lowerEvent {n d : ℕ} (hn : 2 ≤ n) (p : Draw n d) : Prop :=
  rootEdge d < eig (d:=d) p ⟨1,hn⟩

theorem draw_mass (d n : ℕ) (P : SpectralEvent) :
    modelEvent .permutations d n P =
      proportion (d:=d) univ (fun p => P.admits n (eig (d:=d) p)) := by
  unfold modelEvent permutationEvent uniformOf proportion
  simp only [Bool.false_eq_true,false_implies,filter_true]
  simp only [spectrum_eq (d:=d)]

variable {n d : ℕ}

theorem eigenpair (p : Draw n d) (i : Fin n) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ (mat p).mulVec v = eig p i • v := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let j := e (Fin.cast (Fintype.card_fin n).symm i)
  let A := symmetricDraw p
  have val : A.eigenvalues j = eig p i := by
    change A.eigenvalues₀ (e.symm (e _)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  refine ⟨(A.eigenvectorBasis j).ofLp,?_,?_⟩
  · intro h
    have z : A.eigenvectorBasis j = 0 := by
      ext i
      exact congrFun h i
    exact A.eigenvectorBasis.orthonormal.ne_zero j z
  · rw [← val]
    exact A.mulVec_eigenvectorBasis j

theorem action (p : Draw n d) (v : Fin n → ℝ) (i : Fin n) :
    (mat p).mulVec v i = ∑ j, (v (p j i) + v ((p j).symm i)) := by
  simp only [Matrix.mulVec,dotProduct,mat,Matrix.of_apply,occurrence,add_mul,
    sum_mul,sum_add_distrib]
  congr 1
  · rw [sum_comm]
    simp
  · rw [sum_comm]
    simp [← Equiv.eq_symm_apply]

theorem cap_eigen (p : Draw n d) (i : Fin n) : eig p i ≤ 2*((d/2:ℕ):ℝ) := by
  obtain ⟨v,hv,e⟩ := eigenpair p i
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hv
  obtain ⟨x,_,hbig⟩ := univ.exists_max_image (fun x => |v x|) ⟨k,mem_univ _⟩
  have b (j : Fin n) : |v j| ≤ |v x| := hbig _ (mem_univ _)
  have pos := (abs_pos.mpr (show v k ≠ 0 from hk)).trans_le (b k)
  apply le_of_mul_le_mul_right _ pos
  have he : (∑ j, (v (p j x) + v ((p j).symm x))) = eig p i * v x :=
    (action p v x).symm.trans (congrFun e x)
  calc
    _ ≤ |eig p i| * |v x| := mul_le_mul_of_nonneg_right (le_abs_self _) pos.le
    _ = |∑ j, (v (p j x) + v ((p j).symm x))| := by rw [he,abs_mul]
    _ ≤ ∑ _ : Fin (d/2), (|v x| + |v x|) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
        (abs_add_le _ _).trans (add_le_add (b _) (b _)))
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring

theorem attains (n d : ℕ) (i : Fin n) :
    eig (d:=d) (fun _ => 1) i = 2*((d/2:ℕ):ℝ) := by
  let p : Draw n d := fun _ => 1
  obtain ⟨v,hv,e⟩ := eigenpair p i
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hv
  apply mul_right_cancel₀ (show v k ≠ 0 from hk)
  change eig p i * v k = _
  have a : eig p i * v k = (mat p).mulVec v k := (congrFun e k).symm
  rw [a,action]
  simp [p,show (Equiv.symm (1 : Equiv.Perm (Fin n))) = 1 from rfl]
  ring

noncomputable def success (d : ℕ) (ε : ℝ) (m : ℕ) : ℝ :=
  proportion (d:=d) (n:=m+2) univ (upperEvent ε)

noncomputable def high (d m : ℕ) : ℝ :=
  proportion (d:=d) (n:=m+2) univ (lowerEvent (by omega))

theorem high_iff (d m : ℕ) : 0 < high d m ↔ rootEdge d < 2*((d/2:ℕ):ℝ) := by
  have div : 0 < ((univ : Finset (Draw (m+2) d)).card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨fun _ => 1,mem_univ _⟩
  rw [high,proportion,lt_div_iff₀ div,zero_mul,Nat.cast_pos,card_pos]
  constructor
  · rintro ⟨p,hp⟩
    exact lt_of_lt_of_le (mem_filter.mp hp).2 (cap_eigen p _)
  · intro hp
    refine ⟨fun _ => 1,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [lowerEvent,attains]
    exact hp

def every (d : ℕ) (ε : ℝ) (t s : ℕ) : Prop :=
  ∃ c c' : ℝ, 0 < c' ∧ ∀ m : ℕ,
    1 - c/(m+2:ℝ)^t ≤ success d ε m ∧ c'/(m+2:ℝ)^s ≤ high d m

def eventual (d : ℕ) (ε : ℝ) (t s : ℕ) : Prop :=
  ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∃ N : ℕ, ∀ m : ℕ, N ≤ m+2 →
    1 - c/(m+2:ℝ)^t ≤ success d ε m ∧ c'/(m+2:ℝ)^s ≤ high d m

theorem uniformize (d : ℕ) (ε : ℝ) (t s : ℕ) : eventual d ε t s ↔ every d ε t s := by
  constructor
  · rintro ⟨c,b,hc,hb,N,h⟩
    have pos : 0 < high d N := lt_of_lt_of_le (by positivity) (h N (by omega)).2
    have pos' (m : ℕ) : 0 < high d m := (high_iff d m).mpr ((high_iff d N).mp pos)
    let weight (m : ℕ) := high d m * (m+2:ℝ)^s
    obtain ⟨k,_,hk⟩ := (range (N+1)).exists_min_image weight ⟨0,by simp⟩
    have hk0 : 0 < weight k := mul_pos (pos' k) (by positivity)
    let C := max c ((N+2:ℝ)^t)
    refine ⟨C,min b (weight k),lt_min hb hk0,?_⟩
    intro m
    by_cases cut : N ≤ m+2
    · obtain ⟨h1,h2⟩ := h m cut
      exact ⟨le_trans (sub_le_sub_left
        (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)) _) h1,
        le_trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)) h2⟩
    · have hmn : (m:ℝ) ≤ N := by exact_mod_cast (show m ≤ N by omega)
      have h0 : 0 ≤ success d ε m := by unfold success proportion; positivity
      have hC : (m+2:ℝ)^t ≤ C :=
        le_max_of_le_right (pow_le_pow_left₀ (by positivity) (by linarith) t)
      have big := (one_le_div (by positivity : (0:ℝ) < (m+2:ℝ)^t)).mpr hC
      refine ⟨le_trans (sub_nonpos.mpr big) h0,(div_le_iff₀ (by positivity)).mpr ?_⟩
      exact le_trans (min_le_right _ _) (hk m (mem_range.mpr (by omega)))
  · rintro ⟨c,b,hb,h⟩
    refine ⟨max c 1,b,lt_max_of_lt_right zero_lt_one,hb,0,fun m _ => ?_⟩
    exact ⟨le_trans (sub_le_sub_left
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)) _) (h m).1,(h m).2⟩

theorem transport (d : ℕ) (ε : ℝ) (hd : 0 < d) (he : Even d) :
    mainBounds .permutations d ε (⌈permutationExponent d⌉ - 1) ⌊permutationExponent d⌋ ↔
    every d ε (⌈permutationExponent d⌉₊ - 1) ⌊permutationExponent d⌋₊ := by
  have h1 := (exponent_range d hd he).1
  have h0 : 0 ≤ permutationExponent d := zero_le_one.trans h1
  have h2 : 1 ≤ ⌈permutationExponent d⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have ce : ⌈permutationExponent d⌉ - 1 = ((⌈permutationExponent d⌉₊ - 1:ℕ):ℤ) := by
    rw [Int.natCast_sub h2,Int.natCast_ceil_eq_ceil h0,Int.natCast_one]
  rw [mainBounds,and_iff_right (least_order d hd he),ce,← Int.natCast_floor_eq_floor h0,← uniformize]
  simp only [draw_mass,modelDomain,true_implies,zpow_natCast]
  rfl

theorem solution : Audit.A4292.claim_1 ↔ Audit.A4292s1.claim_1 := by
  constructor
  · intro h ε hε d hd he
    obtain ⟨c,b,hb,g⟩ := (transport d ε hd he).mp (h d ε hd he hε)
    refine ⟨c,b,hb,?_⟩
    intro n hn
    obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+2 := ⟨n-2,by omega⟩
    rw [show ((m+2:ℕ):ℝ) = m+2 by norm_num]
    exact g m
  · intro h d ε hd he hε
    apply (transport d ε hd he).mpr
    obtain ⟨c,b,hb,g⟩ := h ε hε d hd he
    refine ⟨c,b,hb,fun m => ?_⟩
    have hm := g (m+2) (by omega)
    rw [show ((m+2:ℕ):ℝ) = m+2 by norm_num] at hm
    exact hm

end Sub.S4560
