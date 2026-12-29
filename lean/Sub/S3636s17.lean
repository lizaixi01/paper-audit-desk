import Mathlib
import Audit.A3636
import Audit.A3636s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s17

open Audit.A3636 Audit.A3636s17 Finset Matrix
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

private theorem match17 (f : W → ℂ) (g : V → ℂ)
    (h : Multiset.map f univ.val = Multiset.map g univ.val) :
    ∃ e : W ≃ V, ∀ i, g (e i) = f i := by
  classical
  have card : ∀ c, Fintype.card {x // f x = c} = Fintype.card {x // g x = c} := by
    intro c
    have t := congrArg (Multiset.count c) h
    rw [Multiset.count_map,Multiset.count_map] at t
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simp only [Finset.card,Finset.filter_val]
    simpa only [@eq_comm ℂ c] using t
  let e := fun c => Fintype.equivOfCardEq (card c)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

private theorem get17 (l : List ℂ) (i : ℕ) (hi : i < l.length) :
    sgListGetD l i 0 = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [sgListGetD,List.getElem_cons_succ]
      exact ih i (by simpa using hi)

private theorem list17 (l : List ℂ) (n : ℕ) (h : l.length = n) :
    Multiset.map (fun i : Fin n => sgListGetD l i.val 0) univ.val = (l : Multiset ℂ) := by
  subst n
  rw [Fin.univ_val_map]
  congr 1
  have eq : (fun i : Fin l.length => sgListGetD l i.val 0) = l.get := by
    funext i
    exact get17 _ i.val i.isLt
  rw [eq,List.ofFn_get]

private theorem eigen17 (M : Matrix W W ℂ) (f : V → ℝ) (e : W ≃ V)
    (h : M.charpoly = ∏ i, (Polynomial.X - Polynomial.C (f i : ℂ))) :
    ∃ E : Fin (Fintype.card W) ≃ V, ∀ j, (f (E j) : ℂ) = sgEigAt M j := by
  have r : M.charpoly.roots = Multiset.map (fun i => (f i : ℂ)) univ.val := by
    rw [h,Polynomial.roots_prod]
    · simp
    · simp [prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]
  have len : (sgEigList M).length = Fintype.card W := by
    simp [sgEigList,r,Fintype.card_congr e]
  apply match17 (sgEigAt M) (fun i => (f i : ℂ))
  unfold sgEigAt
  rw [list17 _ _ len]
  simpa [sgEigList] using r

private theorem graph17 (P : Matrix V V ℝ) (A : W → W → ℤ) (e : W ≃ V)
    (h : ∀ i j, P (e i) (e j) = (A i j : ℝ)) : rdGraph P ↔ sgIsAdj A := by
  constructor
  · intro g
    refine ⟨fun i j => ?_,fun i => ?_,fun i j => ?_⟩
    · have he := g.sym (e i) (e j)
      rw [h,h] at he
      exact_mod_cast he
    · have he := g.diag (e i)
      rw [h] at he
      exact_mod_cast he
    · by_cases he : A i j = 0
      · exact Or.inl he
      · have hn : P (e i) (e j) ≠ 0 := by simpa [h] using he
        have ht := g.sign _ _ hn
        rw [rdPM,h] at ht
        right
        exact_mod_cast ht
  · rintro ⟨sy,di,sg⟩
    constructor
    · intro x
      obtain ⟨i,rfl⟩ := e.surjective x
      rw [h,di,Int.cast_zero]
    · intro x y
      obtain ⟨i,rfl⟩ := e.surjective x
      obtain ⟨j,rfl⟩ := e.surjective y
      rw [h,h,sy]
    · intro x y ht
      obtain ⟨i,rfl⟩ := e.surjective x
      obtain ⟨j,rfl⟩ := e.surjective y
      rw [h] at ht ⊢
      rcases sg i j with hz|hp|hn
      · exact (ht (by simp [hz])).elim
      · exact Or.inl (by simp [hp])
      · exact Or.inr (by simp [hn])

private theorem avg17 (A : W → W → ℤ) (a : sgIsAdj A) :
    2 * sgEdgeCount A = ∑ i, sgDegree A i := by
  classical
  let G : SimpleGraph W := ⟨fun x y => A x y ≠ 0,⟨fun x y h => by rwa [a.1 y x]⟩,
    ⟨fun x h => h (a.2.1 x)⟩⟩
  have hd : ∀ x, sgDegree A x = G.degree x := by
    intro x
    rw [← G.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter]
    unfold sgDegree
    change _ = #(univ.filter (fun y => A x y ≠ 0))
    rw [← Nat.cast_id (#_),← Finset.sum_boole]
    apply sum_congr rfl
    intro y _
    by_cases h : A x y = 0 <;> simp [h]
  unfold sgEdgeCount
  simp_rw [hd]
  rw [G.sum_degrees_eq_twice_card_edges]
  omega

private theorem degree17 (P : Matrix V V ℝ) (A : W → W → ℤ) (e : W ≃ V)
    (h : ∀ i j, P (e i) (e j) = (A i j : ℝ)) (a : sgIsAdj A) :
    (∀ i, rdDeg P (e i) = sgDegree A i) ∧ rdAvg P = sgAverageDegree A ∧
    sgLapMatrixC A = (Matrix.reindex e.symm e.symm (rdL P)).map (Complex.ofRealHom : ℝ →+* ℂ) := by
  have hd : ∀ i, rdDeg P (e i) = sgDegree A i := by
    intro i
    unfold rdDeg sgDegree
    rw [← e.sum_comp,Nat.cast_sum]
    apply sum_congr rfl
    intro j _
    rcases a.2.2 i j with hv|hv|hv <;> simp [h,hv]
  refine ⟨hd,?_,?_⟩
  · unfold rdAvg sgAverageDegree
    rw [← Fintype.card_congr e,← e.sum_comp]
    simp only [hd,← Nat.cast_sum,← avg17 A a,Nat.cast_mul,Nat.cast_ofNat]
  · ext i j
    simp only [sgLapMatrixC,sgLapMatrix,Matrix.map_apply,reindex_apply,submatrix_apply,
      Equiv.symm_symm,rdL,Matrix.sub_apply,rdD,diagonal_apply,hd,Equiv.apply_eq_iff_eq,h]
    by_cases he : i = j <;> simp [he]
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


private theorem lapHerm17 (P : Matrix V V ℝ) (g : rdGraph P) : (rdL P).IsHermitian := by
  rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [transpose_apply,rdL,Matrix.sub_apply,rdD,diagonal_apply,g.sym j i]
  by_cases e : i = j
  · simp [e]
  · simp [e,Ne.symm e]

private theorem exists17 (P : Matrix V V ℝ) (g : rdGraph P) : ∃ f, rdSpec (rdL P) f := by
  let a := lapHerm17 P g
  have hd : (diagonal a.eigenvalues).IsHermitian := isHermitian_diagonal_iff.mpr fun _ => by rfl
  refine ⟨a.eigenvalues,(char_iff _ _ a hd).mpr ?_⟩
  rw [charpoly_diagonal,a.charpoly_eq]
  simp [RCLike.ofReal_real_eq_id]

private theorem lap17 (P : Matrix V V ℝ) (A : W → W → ℤ) (e : W ≃ V)
    (h : ∀ i j, P (e i) (e j) = (A i j : ℝ)) (g : rdGraph P) (f : V → ℝ) (hf : rdSpec (rdL P) f) :
    sgAverageDegree A = rdAvg P ∧ sgLaplacianEnergy A = rdNorm (rdCentered P f) ∧
      ∃ E : Fin (Fintype.card W) ≃ V, ∀ j, (f (E j) : ℂ) = sgLapEigAt A j := by
  have ht := degree17 P A e h ((graph17 P A e h).mp g)
  have hd : (diagonal f).IsHermitian := isHermitian_diagonal_iff.mpr fun _ => by rfl
  have hp := (char_iff _ _ (lapHerm17 P g) hd).mp hf
  have hc : (sgLapMatrixC A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (f i : ℂ)) := by
    rw [ht.2.2,charpoly_map,charpoly_reindex,hp,charpoly_diagonal,Polynomial.map_prod]
    simp
  obtain ⟨E,he⟩ := eigen17 _ f e hc
  have hg : ∀ j, (f (E j) : ℂ) = sgLapEigAt A j := he
  refine ⟨ht.2.1.symm,?_,E,hg⟩
  unfold sgLaplacianEnergy rdNorm rdCentered
  rw [← E.sum_comp]
  apply sum_congr rfl
  intro i _
  rw [← hg,ht.2.1,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]


variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

private theorem mag52 (P : ∀ i, Matrix (X i) (X i) ℝ) (g : ∀ i, rdGraph (P i))
    (B : Finset (I → Bool)) (u v : ∀ i, X i) (h : rdNE P B u v ≠ 0) :
    |rdNE P B u v| = 1 := by
  rw [rdNE,Matrix.of_apply] at h ⊢
  split
  next hb =>
    rw [if_pos hb,prod_ne_zero_iff] at h
    rw [abs_prod]
    apply prod_eq_one
    intro i hi
    have hh := h i hi
    split
    next e =>
      rw [if_pos e] at hh
      rcases (g i).sign _ _ hh with he|he <;> simp [he]
    next => exact abs_one
  next hb => simp [hb] at h

private theorem expansion11 (P : ∀ i, Matrix (X i) (X i) ℝ) (G : ∀ i, rdGraph (P i))
    (B : Finset (I → Bool)) : rdNE P B = ∑ b ∈ B, rdTM P b := by
  ext u v
  have hz : ∀ b : I → Bool, b ≠ rdDiff u v → rdTM P b u v = 0 := by
    intro b hb
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
    unfold rdTM rdTensor
    rw [Matrix.of_apply]
    apply Finset.prod_eq_zero (mem_univ i)
    by_cases e : u i = v i
    · have h : b i = true := by simpa [rdDiff,e] using hi
      simp [h,e,(G i).diag]
    · have h : b i = false := by simpa [rdDiff,e] using hi
      simp [h,Matrix.one_apply,e]
  rw [rdNE,Matrix.of_apply,Matrix.sum_apply]
  by_cases h : rdDiff u v ∈ B
  · rw [if_pos h,Finset.sum_eq_single_of_mem _ h (fun b _ => hz b)]
    unfold rdTM rdTensor
    rw [Matrix.of_apply]
    apply prod_congr rfl
    intro i _
    by_cases e : u i = v i <;> simp [rdDiff,e,Matrix.one_apply]
  · rw [if_neg h]
    exact (sum_eq_zero fun b hb => hz b (fun e => h (e ▸ hb))).symm

private theorem cart11 (P : ∀ i, Matrix (X i) (X i) ℝ) (G : ∀ i, rdGraph (P i)) :
    rdNE P (rdCart I) = ∑ i, rdTM P (rdUnit i) := by
  rw [expansion11 P G,rdCart,Finset.sum_image]
  intro i _ j _ h
  simpa [rdUnit] using (congrFun h i).symm

private theorem sym11 (P : ∀ i, Matrix (X i) (X i) ℝ) (G : ∀ i, rdGraph (P i))
    (B : Finset (I → Bool)) (u v : ∀ i, X i) : rdNE P B u v = rdNE P B v u := by
  rw [expansion11 P G,Matrix.sum_apply,Matrix.sum_apply]
  apply sum_congr rfl
  intro b _
  unfold rdTM rdTensor
  rw [Matrix.of_apply,Matrix.of_apply]
  apply prod_congr rfl
  intro i _
  by_cases h : b i = true
  · simpa only [if_pos h] using (G i).sym (u i) (v i)
  · simp only [if_neg h,Matrix.one_apply]
    exact if_congr eq_comm rfl rfl

private theorem cartG17 (P : ∀ i, Matrix (X i) (X i) ℝ) (g : ∀ i, rdGraph (P i)) :
    rdGraph (rdNE P (rdCart I)) := by
  refine ⟨?_,sym11 P g _,fun x y h => ?_⟩
  · intro x
    have h : rdDiff x x ∉ rdCart I := by
      intro hi
      obtain ⟨i,_,he⟩ := mem_image.mp hi
      have e := congrFun he i
      simp [rdDiff,rdUnit] at e
    rw [rdNE,Matrix.of_apply,if_neg h]
  · have t := mag52 P g _ _ _ h
    rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at t
    exact t
private theorem tm10 {W : Type} [DecidableEq W] (M : Matrix W W ℝ)
    (b : Bool) (x y : W) :
    (if b then M else 1) x y = if b then M x y else (if x = y then 1 else 0) := by
  cases b <;> simp [Matrix.one_apply]


variable {d : ℕ} {Y : Fin d → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]

private theorem cart17 (P : ∀ i, Matrix (X i) (X i) ℝ) (g : ∀ i, rdGraph (P i))
    (A : ∀ j, Y j → Y j → ℤ) (e : Fin d ≃ I) (l : ∀ j, Y j ≃ X (e j))
    (h : ∀ j u v, P (e j) (l j u) (l j v) = (A j u v : ℝ)) (x y : ∀ j, Y j) :
    rdNE P (rdCart I) (Equiv.piCongr e l x) (Equiv.piCongr e l y) = (sgCartAdj A x y : ℝ) := by
  rw [cart11 P g,Matrix.sum_apply,← e.sum_comp,sgCartAdj,Int.cast_sum]
  apply sum_congr rfl
  intro i _
  unfold rdTM rdTensor
  rw [Matrix.of_apply,← e.prod_comp]
  have t : ∀ j, (if rdUnit (e i) (e j) then P (e j) else 1)
      (Equiv.piCongr e l x (e j)) (Equiv.piCongr e l y (e j)) =
        if j = i then (A j (x j) (y j) : ℝ) else if x j = y j then 1 else 0 := by
    intro j
    rw [tm10,Equiv.piCongr_apply_apply,Equiv.piCongr_apply_apply,h]
    simp only [rdUnit,decide_eq_true_eq,Equiv.apply_eq_iff_eq]
  by_cases he : ∀ j, j ≠ i → x j = y j
  · rw [if_pos he,prod_eq_single_of_mem i (mem_univ i)]
    · exact (t i).trans (if_pos rfl)
    · intro j _ hn
      exact (t j).trans (by simp [hn,he j hn])
  · rw [if_neg he,Int.cast_zero]
    obtain ⟨j,hj⟩ := not_forall.mp he
    have hn : j ≠ i := by_contra fun he => hj fun h => (he h).elim
    have hne : x j ≠ y j := fun t => hj (fun _ => t)
    exact prod_eq_zero (mem_univ j) ((t j).trans (by simp [hn,hne]))

private theorem spectrum17 (P : ∀ i, Matrix (X i) (X i) ℝ) (g : ∀ i, rdGraph (P i))
    (A : ∀ j, Y j → Y j → ℤ) (e : Fin d ≃ I) (l : ∀ j, Y j ≃ X (e j))
    (h : ∀ j u v, P (e j) (l j u) (l j v) = (A j u v : ℝ))
    (f : ∀ i, X i → ℝ) (hf : ∀ i, rdSpec (rdL (P i)) (f i))
    (m : ℝ) :
    (∑ x : ∀ i, X i, |(∑ i, f i (x i)) - m|) =
    ∑ j : ∀ k, Fin (Fintype.card (Y k)), ‖(∑ k, sgLapEigAt (A k) (j k)) - (m : ℂ)‖ := by
  have he := fun j => (lap17 _ _ (l j) (h j) (g _) _ (hf _)).2.2
  choose p hp using he
  rw [← (Equiv.piCongr e p).sum_comp]
  apply sum_congr rfl
  intro j _
  have t : ((∑ i, f i (Equiv.piCongr e p j i) : ℝ) : ℂ) = ∑ k, sgLapEigAt (A k) (j k) := by
    rw [← e.sum_comp,Complex.ofReal_sum]
    apply sum_congr rfl
    intro k _
    rw [Equiv.piCongr_apply_apply,hp]
  rw [← t,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

private theorem active17 (P : ∀ i, Matrix (X i) (X i) ℝ) (A : ∀ j, Y j → Y j → ℤ)
    (e : Fin d ≃ I) (l : ∀ j, Y j ≃ X (e j))
    (h : ∀ j u v, P (e j) (l j u) (l j v) = (A j u v : ℝ)) :
    (Fintype.card I ≠ 1 ∧ ∃ i k, i ≠ k ∧ rdActive (P i) ∧ rdActive (P k)) ↔
    (d ≠ 1 ∧ ∃ i k, i ≠ k ∧ sgHasEdge (A i) ∧ sgHasEdge (A k)) := by
  have t : ∀ j, rdActive (P (e j)) ↔ sgHasEdge (A j) := by
    intro j
    constructor
    · rintro ⟨x,y,hn⟩
      obtain ⟨x,rfl⟩ := (l j).surjective x
      obtain ⟨y,rfl⟩ := (l j).surjective y
      exact ⟨x,y,by simpa [h] using hn⟩
    · rintro ⟨x,y,hn⟩
      exact ⟨l j x,l j y,by simpa [h] using hn⟩
  rw [← Fintype.card_congr e,Fintype.card_fin]
  apply and_congr_right'
  constructor
  · rintro ⟨i,j,hij,hi,hj⟩
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    exact ⟨i,j,fun he => hij (congrArg e he),(t i).mp hi,(t j).mp hj⟩
  · rintro ⟨i,j,hij,hi,hj⟩
    exact ⟨e i,e j,fun he => hij (e.injective he),(t i).mpr hi,(t j).mpr hj⟩

private theorem bridge17 (P : ∀ i, Matrix (X i) (X i) ℝ) (g : ∀ i, rdGraph (P i))
    (A : ∀ j, Y j → Y j → ℤ) (e : Fin d ≃ I) (l : ∀ j, Y j ≃ X (e j))
    (h : ∀ j u v, P (e j) (l j u) (l j v) = (A j u v : ℝ))
    (f : ∀ i, X i → ℝ) (hf : ∀ i, rdSpec (rdL (P i)) (f i)) :
    let M := rdNE P (rdCart I)
    let w := fun x : ∀ i, X i => ∑ i, f i (x i)
    let N := sgCartAdj A
    let L := (1 / (Fintype.card (∀ j, Y j) : ℝ)) * sgLaplacianEnergy N
    let R := ∑ j, (1 / (Fintype.card (Y j) : ℝ)) * sgLaplacianEnergy (A j)
    (rdLEnergy M (∑ x, |w x - rdAvg M|) ∧
      rdMean (rdCentered M w) ≤ (∑ i, rdMean (rdCentered (P i) (f i))) ∧
      (Fintype.card I ≠ 1 → (∃ i k, i ≠ k ∧ rdActive (P i) ∧ rdActive (P k)) →
        rdMean (rdCentered M w) < ∑ i, rdMean (rdCentered (P i) (f i)))) ↔
    ((sgLaplacianEnergy N = ∑ j : ∀ k, Fin (Fintype.card (Y k)),
      ‖(∑ k, sgLapEigAt (A k) (j k)) - (sgAverageDegree N : ℂ)‖) ∧ L ≤ R ∧
      ((d ≠ 1 ∧ ∃ i k, i ≠ k ∧ sgHasEdge (A i) ∧ sgHasEdge (A k)) → L < R)) := by
  intro M w N L R
  let E := Equiv.piCongr e l
  have gm := cartG17 P g
  have ht := cart17 P g A e l h
  obtain ⟨m,sm⟩ := exists17 M gm
  have av : sgAverageDegree N = rdAvg M := (lap17 M N E ht gm m sm).1
  have norm : rdNorm (rdCentered M w) =
      ∑ j : ∀ k, Fin (Fintype.card (Y k)), ‖(∑ k, sgLapEigAt (A k) (j k)) - (sgAverageDegree N : ℂ)‖ := by
    rw [av]
    exact spectrum17 P g A e l h f hf (rdAvg M)
  have energy : rdLEnergy M (∑ x, |w x - rdAvg M|) ↔ sgLaplacianEnergy N = rdNorm (rdCentered M w) := by
    constructor
    · rintro ⟨v,s,hv⟩
      exact (lap17 M N E ht gm v s).2.1.trans hv
    · intro t
      exact ⟨m,sm,(lap17 M N E ht gm m sm).2.1.symm.trans t⟩
  have left : sgLaplacianEnergy N = rdNorm (rdCentered M w) → rdMean (rdCentered M w) = L := by
    intro t
    unfold rdMean L
    rw [t,one_div,← div_eq_inv_mul,Fintype.card_congr E]
  have right : (∑ i, rdMean (rdCentered (P i) (f i))) = R := by
    rw [← e.sum_comp]
    unfold R
    apply sum_congr rfl
    intro j _
    unfold rdMean
    rw [(lap17 _ _ (l j) (h j) (g _) _ (hf _)).2.1,one_div,← div_eq_inv_mul,Fintype.card_congr (l j)]
  rw [energy,← norm,right,← and_imp,active17 P A e l h]
  exact and_congr_right fun t => by rw [left t]

private theorem forward17 (H : Audit.A3636.claim_17) : Audit.A3636s17.claim_1 := by
  intro d hd V _ _ A ha h
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : ∀ i, Nonempty (V i) := fun i => Fintype.card_pos_iff.mp (ha i)
  let P : ∀ i, Matrix (V i) (V i) ℝ := fun i => Matrix.of fun x y => (A i x y : ℝ)
  have g : ∀ i, rdGraph (P i) := fun i =>
    (graph17 _ _ (Equiv.refl _) (fun _ _ => rfl)).mpr (h i)
  choose f hf using fun i => exists17 _ (g i)
  exact (bridge17 P g A (Equiv.refl _) (fun i => Equiv.refl _) (fun _ _ _ => rfl) f hf).mp
    (H (Fin d) V P f g hf)

private theorem back17 (H : Audit.A3636s17.claim_1) : Audit.A3636.claim_17 := by
  intro I _ _ _ X _ _ _ P f g hf
  classical
  let d := Fintype.card I
  let e : Fin d ≃ I := (Fintype.equivFin I).symm
  let V := fun i => X (e i)
  let l : ∀ j, V j ≃ X (e j) := fun j => Equiv.refl _
  let A : ∀ i, V i → V i → ℤ := fun i x y =>
    if P (e i) x y = 0 then 0 else if P (e i) x y = 1 then 1 else -1
  have t : ∀ i x y, P (e i) (l i x) (l i y) = (A i x y : ℝ) := by
    intro i x y
    by_cases h : P (e i) x y = 0
    · simp [l,A,h]
    · rcases (g (e i)).sign _ _ h with hp|hp <;> simp [l,A,hp]
  have a := fun i => (graph17 _ _ (l i) (t i)).mp (g (e i))
  exact (bridge17 P g A e l t f hf).mpr
    (H d Fintype.card_pos V A (fun i => Fintype.card_pos) a)

theorem solution : Audit.A3636.claim_17 ↔ Audit.A3636s17.claim_1 := by
  exact ⟨forward17,back17⟩

end Sub.S3636s17
