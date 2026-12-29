import Mathlib
import Audit.A3636
import Audit.A3636s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s4

open Audit.A3636 Audit.A3636s4 Finset Matrix
variable {V : Type}
private theorem reach46 (A : Matrix V V ℝ) (G : SimpleGraph V)
    (ad : ∀ i j, G.Adj i j ↔ A i j ≠ 0) (x y : V) :
    y ∈ rdComp A x ↔ G.connectedComponentMk y = G.connectedComponentMk x := by
  constructor
  · rintro ⟨n,k,t,w⟩
    symm
    apply SimpleGraph.ConnectedComponent.sound
    induction w with
    | stop => exact ⟨.nil⟩
    | step u _ ih =>
      obtain ⟨r⟩ := ih
      exact ⟨.cons ((ad _ _).mpr u) r⟩
  · intro eq
    obtain ⟨r⟩ := SimpleGraph.ConnectedComponent.exact eq.symm
    clear eq
    induction r with
    | nil => exact ⟨_,_,_,rdWalk.stop _⟩
    | cons e _ ih =>
      obtain ⟨_,_,_,w⟩ := ih
      exact ⟨_,_,_,rdWalk.step ((ad _ _).mp e) w⟩


private theorem concat14 {A : Matrix V V ℝ} {x y z : V} {n k m l : ℕ} {s t : ℝ}
    (w : rdWalk A x y n k s) (r : rdWalk A y z m l t) :
    ∃ a b, rdWalk A x z a b (s*t) := by
  induction w with
  | stop => rw [one_mul];exact ⟨_,_,r⟩
  | step e _ ih =>
    obtain ⟨_,_,v⟩ := ih r
    rw [mul_assoc]
    exact ⟨_,_,rdWalk.step e v⟩

private theorem reverse14 {A : Matrix V V ℝ} (g : rdGraph A) {x y : V} {n k : ℕ} {s : ℝ}
    (w : rdWalk A x y n k s) : ∃ a b, rdWalk A y x a b s := by
  induction w with
  | stop x => exact ⟨_,_,rdWalk.stop x⟩
  | @step x y z m k t e r ih =>
    obtain ⟨_,_,v⟩ := ih
    have he : A y x ≠ 0 := by rwa [g.sym]
    have q := concat14 v (rdWalk.step he (rdWalk.stop x))
    rwa [mul_one,g.sym y x,mul_comm] at q


private theorem pm4 {A : Matrix V V ℝ} (g : rdGraph A) {x y : V} {n k : ℕ} {t : ℝ}
    (w : rdWalk A x y n k t) : rdPM t := by
  induction w with
  | stop => exact Or.inl rfl
  | @step x y z m b v e _ ih =>
    rcases g.sign _ _ e with h|h <;> rcases ih with u|u <;> simp [rdPM,h,u]

private theorem count4 (A : Matrix V V ℝ) (g : rdGraph A) (G : SimpleGraph V)
    (s : V → V → ℝ) (ad : ∀ i j, G.Adj i j ↔ A i j ≠ 0)
    (he : ∀ i j, G.Adj i j → A i j = s i j) :
    rdB A = balancedComponents G s := by
  classical
  have comp (x : V) : Component G x = rdComp A x := by
    ext y
    change Relation.ReflTransGen G.Adj x y ↔ _
    rw [← SimpleGraph.reachable_iff_reflTransGen,reach46 A G ad]
    exact ⟨fun r => (SimpleGraph.ConnectedComponent.sound r).symm,
      fun h => SimpleGraph.ConnectedComponent.exact h.symm⟩
  have eq : rdSets A (rdLocal A) =
      {S | (∃ x, S = Component G x) ∧ IsBalancedOn G s S} := by
    ext S
    constructor
    · rintro ⟨x,h,rfl⟩
      refine ⟨⟨x,(comp x).symm⟩,?_⟩
      have paths : ∀ i : V, ∃ t, i ∈ rdComp A x → ∃ n k, rdWalk A x i n k t := by
        intro i
        by_cases hi : i ∈ rdComp A x
        · obtain ⟨_,_,_,w⟩ := hi
          exact ⟨_,fun _ => ⟨_,_,w⟩⟩
        · exact ⟨1,fun q => (hi q).elim⟩
      choose τ hτ using paths
      refine ⟨τ,?_,?_⟩
      · intro i hi
        obtain ⟨_,_,w⟩ := hτ i hi
        exact pm4 g w
      · intro i j hi hj e
        obtain ⟨_,_,wi⟩ := hτ i hi
        obtain ⟨_,_,wj⟩ := hτ j hj
        obtain ⟨_,_,r⟩ := reverse14 g wj
        obtain ⟨_,_,p⟩ := concat14 wi (rdWalk.step ((ad i j).mp e) r)
        have v := h _ _ _ p
        rw [← he _ _ e]
        rcases pm4 g wi with u|u <;> rcases pm4 g wj with z|z <;>
          rw [u,z] at v ⊢ <;> linarith
    · rintro ⟨⟨x,rfl⟩,τ,ht,h⟩
      rw [comp] at ht h ⊢
      have path {i j : V} {m k : ℕ} {t : ℝ} (r : rdWalk A i j m k t)
          (hi : i ∈ rdComp A x) : t = τ i * τ j := by
        induction r with
        | stop a => rcases ht a hi with u|u <;> simp [u]
        | @step a b d m k t e _ ih =>
          have hb : b ∈ rdComp A x := by
            obtain ⟨_,_,_,w⟩ := hi
            obtain ⟨_,_,p⟩ := concat14 w (rdWalk.step e (rdWalk.stop b))
            exact ⟨_,_,_,p⟩
          have u := (ad _ _).mpr e
          rw [ih hb,he _ _ u,h _ _ hi hb u]
          rcases ht _ hb with l|l <;> rw [l] <;> ring
      have hx : x ∈ rdComp A x := ⟨_,_,_,rdWalk.stop _⟩
      refine ⟨x,?_,rfl⟩
      intro n k t w
      rw [path w hx]
      rcases ht _ hx with u|u <;> simp [u]
  rw [rdB,eq]
  rfl

variable [Fintype V] [DecidableEq V]


private theorem char_iff (A B : Matrix V V ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    rdSimilar A B ↔ A.charpoly = B.charpoly := by
  constructor
  · rintro ⟨U,W,_,h,rfl⟩
    rw [charpoly_mul_comm _ W,← Matrix.mul_assoc,h,Matrix.one_mul]
  · intro h
    have he := (hA.eigenvalues_eq_eigenvalues_iff hB).mpr h
    let U : Matrix V V ℝ := hA.eigenvectorUnitary
    let W : Matrix V V ℝ := hB.eigenvectorUnitary
    have u₁ : star U * U = 1 := hA.eigenvectorUnitary.property.1
    have u₂ : U * star U = 1 := hA.eigenvectorUnitary.property.2
    have w₁ : star W * W = 1 := hB.eigenvectorUnitary.property.1
    have w₂ : W * star W = 1 := hB.eigenvectorUnitary.property.2
    let D := diagonal ((RCLike.ofReal ∘ hA.eigenvalues) : V → ℝ)
    have e₁ : A = U * D * star U := hA.spectral_theorem
    have e₂ : B = W * D * star W := by
      unfold D
      rw [he]
      exact hB.spectral_theorem
    refine ⟨W * star U,U * star W,?_,?_,?_⟩
    · rw [← Matrix.mul_assoc,Matrix.mul_assoc W,u₁,Matrix.mul_one,w₂]
    · rw [← Matrix.mul_assoc,Matrix.mul_assoc U,w₁,Matrix.mul_one,u₂]
    · calc
        _ = W * (star U * U) * D * (star U * U) * star W := by rw [e₁];simp only [Matrix.mul_assoc]
        _ = B := by rw [u₁,Matrix.mul_one,Matrix.mul_one,e₂]



private theorem graph4 (A : Matrix V V ℝ) (g : rdGraph A) (G : SimpleGraph V)
    [DecidableRel G.Adj] (ad : ∀ i j, G.Adj i j ↔ A i j ≠ 0) (i : V) :
    rdDeg A i = (vertexDegree G i : ℝ) := by
  have val (j : V) : |A i j| = if G.Adj i j then (1 : ℝ) else 0 := by
    split
    · next e => rcases g.sign i j ((ad i j).mp e) with h|h <;> simp [h]
    · next e => simp [not_not.mp (mt (ad i j).mpr e)]
  simp [rdDeg,val,← Finset.sum_filter,vertexDegree]

private theorem bound4 (A : Matrix V V ℝ) (d : ℕ) (reg : rdRegular A d) :
    rdB A ≤ Fintype.card V ∧ (d = 0 → rdB A = Fintype.card V) := by
  classical
  let S := {i : V // rdLocal A i}
  let F : S → ↥(rdSets A (rdLocal A)) := fun i => ⟨rdComp A i, i, i.property, rfl⟩
  have sur : Function.Surjective F := by
    rintro ⟨s,x,h,rfl⟩
    exact ⟨⟨x,h⟩,rfl⟩
  have b : rdB A ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_le_card_of_surjective F sur).trans
      (Nat.card_le_card_of_injective (fun i : S => (i : V)) Subtype.val_injective)
  refine ⟨b,?_⟩
  rintro rfl
  have zero : ∀ i j, A i j = 0 := by
    intro i j
    have rr := reg i
    unfold rdDeg at rr
    rw [Nat.cast_zero] at rr
    exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => abs_nonneg (A i a))).mp rr _ (mem_univ j))
  have key {x y : V} {n k : ℕ} {t : ℝ} (r : rdWalk A x y n k t) : x = y ∧ t = 1 := by
    cases r with
    | stop => exact ⟨rfl,rfl⟩
    | step e => exact (e (zero _ _)).elim
  let T : V → ↥(rdSets A (rdLocal A)) := fun x =>
    ⟨rdComp A x,x,(fun _ _ _ w => (key w).2),rfl⟩
  apply le_antisymm b
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_le_card_of_injective T
  intro i j he
  have hh : rdComp A i = rdComp A j := congrArg Subtype.val he
  have hj : j ∈ rdComp A i := by rw [hh];exact ⟨_,_,_,rdWalk.stop _⟩
  obtain ⟨_,_,_,r⟩ := hj
  exact (key r).1

private theorem lapHerm17 (P : Matrix V V ℝ) (g : rdGraph P) : (rdL P).IsHermitian := by
  rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [transpose_apply,rdL,Matrix.sub_apply,rdD,diagonal_apply,g.sym j i]
  by_cases e : i = j
  · simp [e]
  · simp [e,Ne.symm e]


private theorem spec4 (M : Matrix V V ℝ) (hm : M.IsHermitian) (f : V → ℝ) :
    rdSpec M f ↔ M.charpoly.roots = univ.val.map f := by
  have hd : (diagonal f).IsHermitian := isHermitian_diagonal_iff.mpr fun _ => by rfl
  have hr : (diagonal f).charpoly.roots = univ.val.map f := by
    rw [charpoly_diagonal,Polynomial.roots_prod]
    · simp
    · simp [prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]
  rw [rdSpec,char_iff M _ hm hd,← hr]
  refine ⟨fun he => by rw [he],fun he => ?_⟩
  exact (hm.splits_charpoly.eq_prod_roots_of_monic M.charpoly_monic).trans
    (by rw [he,← hd.splits_charpoly.eq_prod_roots_of_monic (diagonal f).charpoly_monic])

private theorem reindex4 (e : Fin (Fintype.card V) ≃ V) (f : V → ℝ) :
    univ.val.map (f ∘ e) = univ.val.map f := by
  apply Multiset.map_eq_map_of_bij_of_nodup _ _ univ.nodup univ.nodup (fun a _ => e a)
  · exact fun _ _ => mem_univ _
  · exact fun _ _ _ _ h => e.injective h
  · intro b _
    exact ⟨_,mem_univ (e.symm b),e.apply_symm_apply _⟩
  · exact fun _ _ => rfl

private theorem cnt4 (e : Fin (Fintype.card V) ≃ V) (f : V → ℝ) (x : ℝ) :
    rdCount f x = rdCount (f ∘ e) x := by
  classical
  have eq := congrArg (Multiset.count x) (reindex4 e f)
  rw [Multiset.count_map,Multiset.count_map] at eq
  unfold rdCount
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype,Fintype.card_subtype]
  simpa only [Finset.card,Finset.filter_val,@eq_comm ℝ x] using eq.symm

private theorem ends4 {n : ℕ} (f : Fin n → ℝ) (d a b : ℕ) (mono : Monotone f)
    (ha : a ≤ n ∧ (d = 0 → a = n)) (hb : b ≤ n ∧ (d = 0 → b = n)) :
    (rdCount f (-d) = a ∧ rdCount f d = b ∧
      ∀ i, f i ≠ -d → f i ≠ d → -(d:ℝ) < f i ∧ f i < d) ↔
    ((∀ i : Fin n, i.val < a → f i = -(d : ℝ)) ∧
      (∀ i : Fin n, a ≤ i.val → i.val < n - b → -(d : ℝ) < f i ∧ f i < d) ∧
      ∀ i : Fin n, n - b ≤ i.val → f i = d) := by
  classical
  let L (i : Fin n) := f i = -(d : ℝ)
  let R (i : Fin n) := f i = (d : ℝ)
  have l : rdCount f (-(d:ℝ)) = #(univ.filter L) := by
    rw [rdCount,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have r : rdCount f d + #(univ.filter (fun i => ¬R i)) = n := by
    rw [rdCount,Nat.card_eq_fintype_card,Fintype.card_subtype]
    simpa only [card_univ,Fintype.card_fin] using (card_filter_add_card_filter_not (s := univ) R)
  constructor
  · rintro ⟨u,v,t⟩
    have bd (i : Fin n) : -(d:ℝ) ≤ f i ∧ f i ≤ d := by
      by_cases h : L i
      · unfold L at h;constructor <;> linarith [Nat.cast_nonneg (α := ℝ) d]
      by_cases k : R i
      · unfold R at k;constructor <;> linarith [Nat.cast_nonneg (α := ℝ) d]
      exact ⟨(t i h k).1.le,(t i h k).2.le⟩
    have lp (i : Fin n) : i.val < a ↔ L i := by
      rw [← u,l]
      apply Fin.lt_card_filter_univ_iff_apply_of_imp
      intro x y he hx
      exact le_antisymm (le_trans (mono he) (le_of_eq hx)) (bd _).1
    have rp (i : Fin n) : i.val < n - b ↔ ¬ R i := by
      have eq : n - b = #(univ.filter (fun i => ¬ R i)) := by omega
      rw [eq]
      apply Fin.lt_card_filter_univ_iff_apply_of_imp
      intro x y he hx hy
      exact hx (le_antisymm (bd _).2 ((ge_of_eq hy).trans (mono he)))
    exact ⟨fun i => (lp i).mp,fun i li ri => t i (mt (lp i).mpr (not_lt.mpr li)) ((rp i).mp ri),
      fun i ri => not_not.mp (mt (rp i).mpr (not_lt.mpr ri))⟩
  · rintro ⟨u,v,t⟩
    have lp (i : Fin n) : L i ↔ i.val < a := by
      refine ⟨fun hi => ?_,u i⟩
      by_cases z : d = 0
      · rw [ha.2 z];exact i.isLt
      have pos : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero z
      by_contra! low
      unfold L at hi
      by_cases upper : i.val < n - b
      · exact (v i low upper).1.ne hi.symm
      · linarith [t i (le_of_not_gt upper)]
    have rp (i : Fin n) : ¬R i ↔ i.val < n - b := by
      refine ⟨fun hi => lt_of_not_ge (fun h => hi (t i h)),fun hi he => ?_⟩
      by_cases z : d = 0
      · rw [hb.2 z] at hi;omega
      have pos : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero z
      unfold R at he
      by_cases lower : i.val < a
      · linarith [u i lower]
      · exact (v i (le_of_not_gt lower) hi).2.ne he
    refine ⟨?_,?_,?_⟩
    · rw [l,Finset.filter_congr (fun i _ => lp i),Fin.card_filter_val_lt,min_eq_right ha.1]
    · rw [Finset.filter_congr (fun i _ => rp i),Fin.card_filter_val_lt,
        min_eq_right (Nat.sub_le n b)] at r
      omega
    · intro i h k
      exact v i (le_of_not_gt (mt (lp i).mpr h)) ((rp i).mp k)

private def p4 (A : Matrix V V ℝ) (d : ℕ) (f : V → ℝ) : Prop :=
  let l := fun i => (d : ℝ) - f i
  rdCount f (-d) = rdB (-A) ∧ rdCount f d = rdB A ∧
  (∀ i, f i ≠ -d → f i ≠ d → -(d:ℝ) < f i ∧ f i < d) ∧
  rdSpec (rdL A) l ∧ rdCount l (2*d) = rdB (-A) ∧ rdCount l 0 = rdB A ∧
  (∀ i, f i ≠ -d → f i ≠ d → 0 < l i ∧ l i < 2*d) ∧
  rdNorm (rdCentered A l) = rdNorm f

private def s4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V → V → ℝ) (d : ℕ) (lam : Fin (Fintype.card V) → ℝ) : Prop :=
  let a := balancedComponents G (negSign s)
  let b := balancedComponents G s
  (∀ i : Fin (Fintype.card V), i.val < a → lam i = -(d : ℝ)) ∧
  (∀ i : Fin (Fintype.card V), a ≤ i.val → i.val < Fintype.card V - b → -(d : ℝ) < lam i ∧ lam i < d) ∧
  (∀ i : Fin (Fintype.card V), Fintype.card V - b ≤ i.val → lam i = d) ∧
  IsEigenListing (laplacianMatrix G s) (fun i => (d : ℝ) - lam i) ∧
  (∀ i : Fin (Fintype.card V), i.val < a → (d : ℝ) - lam i = 2 * d) ∧
  (∀ i : Fin (Fintype.card V), a ≤ i.val → i.val < Fintype.card V - b → 0 < (d : ℝ) - lam i ∧ (d : ℝ) - lam i < 2 * d) ∧
  (∀ i : Fin (Fintype.card V), Fintype.card V - b ≤ i.val → (d : ℝ) - lam i = 0) ∧
  laplacianEnergy G s = adjacencyEnergy G s

private theorem gg4 (A : Matrix V V ℝ) (g : rdGraph A) : A.IsHermitian := by
  rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  exact g.sym j i

private theorem bridge4 (A : Matrix V V ℝ) (g : rdGraph A) (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : V → V → ℝ) (d : ℕ) (e : Fin (Fintype.card V) ≃ V) (f : V → ℝ)
    (ad : ∀ i j, G.Adj i j ↔ A i j ≠ 0) (hs : ∀ i j, G.Adj i j → A i j = s i j)
    (reg : rdRegular A d) (hf : rdSpec A f) (mono : Monotone (f ∘ e)) :
    p4 A d f ↔ s4 G s d (f ∘ e) := by
  classical
  let l := fun i => (d : ℝ) - f i
  have eq : adjacencyMatrix G s = A := by
    ext i j
    by_cases h : G.Adj i j
    · simp [adjacencyMatrix,h,hs i j h]
    · simp [adjacencyMatrix,h,not_not.mp (mt (ad i j).mpr h)]
  have dl : laplacianMatrix G s = rdL A := by
    rw [laplacianMatrix,rdL,rdD,eq,show rdDeg A = fun i => (vertexDegree G i : ℝ) from
      funext (graph4 A g G ad)]
  have avg : averageDegree G = rdAvg A := by
    simp only [averageDegree,rdAvg,graph4 A g G ad]
  have neg : rdGraph (-A) := by
    constructor
    · simp [g.diag]
    · intro i j
      simp [g.sym i j]
    · intro i j h
      have t : A i j ≠ 0 := by simpa using h
      rcases g.sign _ _ t with u|u <;> simp [rdPM,u]
  have nr : rdRegular (-A) d := by
    intro i
    simpa [rdDeg] using reg i
  have negc : rdB (-A) = balancedComponents G (negSign s) := by
    apply count4 _ neg
    · intro i j
      simp [ad]
    · intro i j h
      simp [negSign,hs i j h]
  have posc := count4 A g G s ad hs
  have steps := ends4 (f ∘ e) d _ _ mono (bound4 (-A) d nr) (bound4 A d reg)
  rw [← cnt4 e f,← cnt4 e f] at steps
  have listing : rdSpec (rdL A) l ↔
      IsEigenListing (laplacianMatrix G s) (fun i => (d : ℝ) - (f ∘ e) i) := by
    rw [spec4 _ (lapHerm17 _ g),IsEigenListing,dl,← reindex4 e l]
    exact eq_comm
  have energy (hh : rdSpec (rdL A) l) : rdNorm (rdCentered A l) = rdNorm f ↔
      laplacianEnergy G s = adjacencyEnergy G s := by
    rw [laplacianEnergy,adjacencyEnergy,eq,dl,avg,
      (spec4 _ (gg4 A g) _).mp hf,(spec4 _ (lapHerm17 A g) _).mp hh,
      Multiset.map_map,Multiset.map_map,rdNorm,rdNorm,
      Finset.sum_eq_multiset_sum,Finset.sum_eq_multiset_sum]
    rfl
  unfold s4
  dsimp only
  rw [← negc,← posc]
  constructor
  · rintro ⟨ha,hb,hi,hl,_,_,_,he⟩
    obtain ⟨t,u,v⟩ := steps.mp ⟨ha,hb,fun i => hi (e i)⟩
    refine ⟨t,u,v,listing.mp hl,?_,?_,?_,(energy hl).mp he⟩
    · intro i h
      rw [t i h];ring
    · intro i h k
      obtain ⟨z,w⟩ := u i h k
      constructor <;> linarith
    · intro i h
      rw [v i h,sub_self]
  · rintro ⟨ha,hb,hc,hl,_,_,_,he⟩
    obtain ⟨a,b,inter⟩ := steps.mpr ⟨ha,hb,hc⟩
    have h (i : V) : f i ≠ -d → f i ≠ d → -(d:ℝ) < f i ∧ f i < d := by
      obtain ⟨j,rfl⟩ := e.surjective i
      exact inter j
    have lap := listing.mpr hl
    refine ⟨a,b,h,lap,?_,?_,?_,(energy lap).mpr he⟩
    · rw [← a,rdCount,rdCount]
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun i => by
        change (d:ℝ) - f i = 2 * d ↔ f i = -d
        constructor <;> intro heq <;> linarith))
    · rw [← b,rdCount,rdCount]
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun i => sub_eq_zero.trans eq_comm))
    · intro i h₁ h₂
      obtain ⟨z,w⟩ := h i h₁ h₂
      constructor <;> linarith

private theorem all4 (H : Audit.A3636.claim_4) (A : Matrix V V ℝ) (d : ℕ) (f : V → ℝ)
    (g : rdGraph A) (r : rdRegular A d) (h : rdSpec A f) : p4 A d f := by
  cases isEmpty_or_nonempty V with
  | inr _ => exact H V A d f g r h
  | inl e =>
    have z (B : Matrix V V ℝ) : rdB B = 0 := by
      have he : rdSets B (rdLocal B) = ∅ := by ext; simp [rdSets]
      simp [rdB,he]
    have sp (l : V → ℝ) : rdSpec (rdL A) l :=
      ⟨1,1,Matrix.one_mul _,Matrix.one_mul _,by ext i;exact isEmptyElim i⟩
    simp [p4,sp,z,rdCount,rdNorm]

theorem solution : Audit.A3636.claim_4 ↔ Audit.A3636s4.claim_1 := by
  classical
  constructor
  · intro H V _ _ G _ s d hs reg lam q
    let A := adjacencyMatrix G s
    have he (i j : V) (a : G.Adj i j) : A i j = s i j := if_pos a
    have ad (i j : V) : G.Adj i j ↔ A i j ≠ 0 := by
      by_cases a : G.Adj i j
      · rcases hs.2 i j a with b|b <;> simp [a,he i j a,b]
      · simp [A,adjacencyMatrix,a]
    have g : rdGraph A := by
      constructor
      · intro i
        simp [A,adjacencyMatrix]
      · intro i j
        by_cases a : G.Adj i j
        · rw [he _ _ a,he _ _ a.symm,hs.1 _ _ a]
        · have b : ¬ G.Adj j i := fun t => a t.symm
          simp [A,adjacencyMatrix,a,b]
      · intro i j h
        have u := (ad i j).mpr h
        rw [he _ _ u]
        exact hs.2 _ _ u
    let e := (Fintype.equivFin V).symm
    let f := lam ∘ e.symm
    have eq : f ∘ e = lam := by ext i;simp [f]
    have hg : rdRegular A d := by intro i; rw [graph4 A g G ad,reg]
    have hf : rdSpec A f := by
      rw [spec4 A (gg4 A g),← reindex4 e f,eq]
      exact q.2.symm
    change s4 G s d lam
    rw [← eq]
    exact (bridge4 A g G s d e f ad he hg hf (by rw [eq];exact q.1)).mp
      (all4 H A d f g hg hf)
  · intro H V _ _ _ A d f g reg hf
    let G : SimpleGraph V := ⟨fun i j => A i j ≠ 0,⟨fun i j t => by rwa [g.sym j i]⟩,
      ⟨fun i t => t (g.diag i)⟩⟩
    let s := fun i j => A i j
    have ad (i j : V) : G.Adj i j ↔ A i j ≠ 0 := Iff.rfl
    have hs : IsSigning G s := ⟨fun i j _ => g.sym _ _,fun i j h => g.sign i j h⟩
    have dg (i : V) : vertexDegree G i = d := by
      have ht := reg i
      rw [graph4 A g G ad] at ht
      exact_mod_cast ht
    let b := (Fintype.equivFin V).symm
    let e := (Tuple.sort (f ∘ b)).trans b
    have hm : Monotone (f ∘ e) := Tuple.monotone_sort (f ∘ b)
    apply (bridge4 A g G s d e f ad (fun _ _ _ => rfl) reg hf hm).mpr
    apply H V G s d hs dg
    refine ⟨hm,?_⟩
    have eq : adjacencyMatrix G s = A := by
      ext i j
      by_cases h : A i j = 0 <;> simp [adjacencyMatrix,ad,s,h]
    rw [IsEigenListing,eq,reindex4]
    exact ((spec4 A (gg4 _ g) f).mp hf).symm

end Sub.S3636s4
