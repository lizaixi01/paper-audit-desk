import Mathlib
import Audit.A3636
import Audit.A3636s46

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s46

open Audit.A3636 Audit.A3636s46 Finset Matrix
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

private theorem append46 {A : Matrix V V ℝ} {x y z : V} {n k m l : ℕ} {s t : ℝ}
    (w : rdWalk A x y n k s) (r : rdWalk A y z m l t) :
    ∃ a b, rdWalk A x z (n+m) a b := by
  induction w with
  | stop => rw [zero_add];exact ⟨_,_,r⟩
  | step e _ ih =>
    obtain ⟨_,_,v⟩ := ih r
    rw [Nat.succ_add]
    exact ⟨_,_,rdWalk.step e v⟩

private theorem reverse46 {A : Matrix V V ℝ} (g : rdGraph A) {x y : V} {n k : ℕ} {s : ℝ}
    (w : rdWalk A x y n k s) : ∃ a b, rdWalk A y x n a b := by
  induction w with
  | stop x => exact ⟨_,_,rdWalk.stop x⟩
  | @step x y z m k t e r ih =>
    obtain ⟨_,_,v⟩ := ih
    have he : A y x ≠ 0 := by rwa [g.sym]
    exact append46 v (rdWalk.step he (rdWalk.stop x))

private theorem bip46 (A : Matrix V V ℝ) (g : rdGraph A) (G : SimpleGraph V)
    (ad : ∀ i j, G.Adj i j ↔ A i j ≠ 0) (x : V) :
    rdBiLocal A x ↔ componentBipartite G (G.connectedComponentMk x) := by
  classical
  let C := G.connectedComponentMk
  have same {i j : V} (e : A i j ≠ 0) : C j = C i :=
    (reach46 A G ad i j).mp ⟨_,_,_,rdWalk.step e (rdWalk.stop _)⟩
  constructor
  · intro h
    let c (i : V) := decide (∃ n k t, rdWalk A x i n k t ∧ Even n)
    have parity {i : V} {m k : ℕ} {t : ℝ} (r : rdWalk A x i m k t) : c i ↔ Even m := by
      simp only [c,decide_eq_true_eq]
      constructor
      · rintro ⟨n,l,s,w,ev⟩
        obtain ⟨_,_,u⟩ := reverse46 g w
        obtain ⟨_,_,v⟩ := append46 r u
        have he := h _ _ _ v
        rw [Nat.even_iff] at he ev ⊢
        omega
      · exact fun he => ⟨_,_,_,r,he⟩
    refine ⟨c,?_⟩
    intro i j hi _ e hc
    obtain ⟨n,k,t,w⟩ := (reach46 A G ad x i).mpr hi
    obtain ⟨_,_,r⟩ := append46 w (rdWalk.step ((ad i j).mp e) (rdWalk.stop j))
    have con := parity w
    rw [hc,parity r,Nat.even_iff,Nat.even_iff] at con
    omega
  · rintro ⟨c,h⟩
    have path {i j : V} {m k : ℕ} {t : ℝ} (r : rdWalk A i j m k t) :
        C i = C x → (c i = c j ↔ Even m) := by
      induction r with
      | stop => simp
      | @step a b d m k t e _ ih =>
        intro ha
        have hb := (same e).trans ha
        have hd := h a b ha hb ((ad a b).mpr e)
        have sw : c a = c d ↔ c b ≠ c d := by
          revert hd
          generalize c a = p, c b = q, c d = u
          cases p <;> cases q <;> cases u <;> decide
        rw [sw,ne_eq,ih hb,Nat.even_iff,Nat.even_iff]
        omega
    exact fun _ _ _ w => (path w rfl).mp rfl

private theorem counts46 (A : Matrix V V ℝ) (g : rdGraph A) (G : SimpleGraph V)
    (ad : ∀ i j, G.Adj i j ↔ A i j ≠ 0) :
    rdC A = componentCount G ∧ rdCB A = bipartiteComponentCount G := by
  let F (C : G.ConnectedComponent) := {i | G.connectedComponentMk i = C}
  have sur : Function.Surjective G.connectedComponentMk :=
    fun C => SimpleGraph.ConnectedComponent.ind (β := fun c => ∃ x, G.connectedComponentMk x = c)
      (fun i => ⟨i,rfl⟩) C
  have inj : Function.Injective F := by
    intro C D he
    obtain ⟨x,rfl⟩ := sur C
    exact show x ∈ F D by rw [← he];exact rfl
  have rel (x : V) : F (G.connectedComponentMk x) = rdComp A x :=
    Set.ext fun i => (reach46 A G ad x i).symm
  have key (p : G.ConnectedComponent → Prop) (q : V → Prop)
      (hh : ∀ i, q i ↔ p (G.connectedComponentMk i)) :
      Nat.card (rdSets A q) = Nat.card {C // p C} := by
    let K : Set G.ConnectedComponent := {C | p C}
    have im : F '' K = rdSets A q := by
      ext D
      constructor
      · rintro ⟨C,h,rfl⟩
        obtain ⟨i,rfl⟩ := sur C
        exact ⟨i,(hh i).mpr h,(rel i).symm⟩
      · rintro ⟨i,h,rfl⟩
        exact ⟨_,(hh i).mp h,rel i⟩
    exact (Nat.card_congr ((Equiv.Set.image F K inj).trans (Equiv.Set.congr im))).symm
  constructor
  · exact (key (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)).trans
      (Nat.card_congr (Equiv.Set.univ G.ConnectedComponent))
  · exact key _ _ (bip46 A g G ad)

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


private theorem graph46 (A : Matrix V V ℝ) (g : rdGraph A) (G : SimpleGraph V)
    [DecidableRel G.Adj] (ad : ∀ i j, G.Adj i j ↔ A i j ≠ 0) (d : ℕ) :
    rdAbs A = adjacencyMatrix G ∧ (rdRegular A d ↔ regularOfDegree G d) := by
  have val (i j : V) : |A i j| = if G.Adj i j then (1 : ℝ) else 0 := by
    split
    · next e => rcases g.sign i j ((ad i j).mp e) with h|h <;> simp [h]
    · next e => simp [not_not.mp (mt (ad i j).mpr e)]
  refine ⟨by ext i j;exact val i j,?_⟩
  have hm (i : V) : rdDeg A i = ((univ.filter (fun j => G.Adj i j)).card : ℝ) := by
    simp [rdDeg,val,← Finset.sum_filter]
  simp [rdRegular,regularOfDegree,hm]

private theorem roots46 (M : Matrix V V ℝ) (hm : M.IsHermitian) (f : V → ℝ)
    (hf : rdSpec M f) : M.charpoly.roots = univ.val.map f := by
  have hd : (diagonal f).IsHermitian := isHermitian_diagonal_iff.mpr fun _ => by rfl
  rw [(char_iff M _ hm hd).mp hf,charpoly_diagonal,Polynomial.roots_prod]
  · simp
  · simp [prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]

private theorem count46 (f : V → ℝ) (x : ℝ) :
    rootCount x (univ.val.map f) = rdCount f x := by
  classical
  unfold rootCount rdCount
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Multiset.count_map]
  simp [Finset.card,Finset.filter_val,eq_comm]

private theorem herm46 (A : Matrix V V ℝ) (g : rdGraph A) : (rdAbs A).IsHermitian := by
  rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  exact congrArg abs (g.sym j i)

private theorem extend46 (H : Audit.A3636.claim_46)
    (A : Matrix V V ℝ) (g : rdGraph A) (d : ℕ) (f : V → ℝ) (h : rdRegular A d)
    (hs : rdSpec (rdAbs A) f) :
    rdCount f (-d) = rdCB A ∧ rdCount f d = rdC A ∧
    ∀ i, f i ≠ -d → f i ≠ d → -(d:ℝ) < f i ∧ f i < d := by
  cases isEmpty_or_nonempty V with
  | inl e =>
    have z (p : V → Prop) : rdSets A p = ∅ := by
      ext w
      simp [rdSets]
    simp [rdCount,rdCB,rdC,rdCC,z]
  | inr e => exact H V A d f g h hs

theorem solution : Audit.A3636.claim_46 ↔ Audit.A3636s46.claim_1 := by
  classical
  constructor
  · intro H V _ _ G _ d hd
    let A := adjacencyMatrix G
    have ad (i j : V) : G.Adj i j ↔ A i j ≠ 0 := by
      by_cases e : G.Adj i j <;> simp [A,adjacencyMatrix,e]
    have g : rdGraph A := by
      constructor
      · intro i
        simp [A,adjacencyMatrix]
      · intro i j
        by_cases e : G.Adj i j
        · simp [A,adjacencyMatrix,e,e.symm]
        · have n : ¬G.Adj j i := fun u => e u.symm
          simp [A,adjacencyMatrix,e,n]
      · intro i j h
        exact Or.inl (if_pos ((ad i j).mpr h))
    obtain ⟨ha,hr⟩ := graph46 A g G ad d
    obtain ⟨hc,hb⟩ := counts46 A g G ad
    let T := herm46 A g
    let f := T.eigenvalues
    have hdiag : (diagonal f).IsHermitian := isHermitian_diagonal_iff.mpr fun _ => by rfl
    have hs : rdSpec (rdAbs A) f := by
      apply (char_iff _ _ T hdiag).mpr
      rw [charpoly_diagonal,T.charpoly_eq]
      simp [f,RCLike.ofReal_real_eq_id]
    obtain ⟨hn,hp,hi⟩ := extend46 H A g d f (hr.mpr hd) hs
    have ht : adjacencySpectrum G = univ.val.map f := by
      unfold adjacencySpectrum
      rw [← ha]
      exact roots46 _ T f hs
    rw [ht,count46,count46,hn,hp,hb,hc]
    refine ⟨?_,rfl,rfl,?_⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
      by_cases l : f i = - (d : ℝ)
      · rw [l]; constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) d)]
      by_cases r : f i = d
      · rw [r]; constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) d)]
      exact ⟨(hi i l r).1.le,(hi i l r).2.le⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
      exact hi i
  · intro H V _ _ _ A d f g h hs
    let G : SimpleGraph V := ⟨fun i j => A i j ≠ 0,⟨fun i j t => by rwa [g.sym j i]⟩,
      ⟨fun i t => t (g.diag i)⟩⟩
    obtain ⟨ha,hr⟩ := graph46 A g G (fun i j => Iff.rfl) d
    obtain ⟨hc,hb⟩ := counts46 A g G (fun i j => Iff.rfl)
    have p := H V G d (hr.mp h)
    have ht : adjacencySpectrum G = univ.val.map f := by
      unfold adjacencySpectrum
      rw [← ha]
      exact roots46 _ (herm46 A g) f hs
    rw [ht,count46,count46,← hb,← hc] at p
    exact ⟨p.2.1,p.2.2.1,fun i => p.2.2.2 _ (Multiset.mem_map.mpr ⟨i,mem_univ i,rfl⟩)⟩

end Sub.S3636s46
