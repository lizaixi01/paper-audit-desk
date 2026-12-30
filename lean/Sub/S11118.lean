import Mathlib
import Audit.A7734

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11118

open SimpleGraph Finset Filter Audit.A7734
open scoped Classical

variable {n t h k : ℕ} {G : Gr n} {i j : Fin n}


theorem edge7 (U : G.Subgraph) (e : Complete t ≃g U.coe) (u v : Fin n) :
    U.Adj u v ↔ u ∈ U.verts ∧ v ∈ U.verts ∧ u≠v := by
  refine ⟨fun a => ⟨a.fst_mem,a.symm.fst_mem,a.ne⟩,?_⟩
  rintro ⟨hu,hv,ne⟩
  let x : U.verts := ⟨u,hu⟩
  let y : U.verts := ⟨v,hv⟩
  have hxy : x ≠ y := fun h => ne (congrArg Subtype.val h)
  have h : (Complete t).Adj (e.symm x) (e.symm y) := e.symm.injective.ne hxy
  exact e.symm.map_adj_iff.mp h

theorem verts7 (U : G.Subgraph) (e : Complete t ≃g U.coe) :
    G.IsNClique t U.verts.toFinset := by
  constructor
  · rw [Set.coe_toFinset]
    exact fun u hu v hv ne => U.adj_sub ((edge7 U e u v).mpr ⟨hu,hv,ne⟩)
  rw [Set.toFinset_card,←Fintype.card_congr e.toEquiv,Fintype.card_fin]

theorem copy7 {S : Finset (Fin n)} (cl : G.IsNClique t S) :
    ∃ U : G.Subgraph, Nonempty (Complete t ≃g U.coe) ∧ U.verts.toFinset = S := by
  let e : Fin t ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans cl.2)).symm
  let f : (Complete t).Copy G := {
    toHom := ⟨fun i => (e i).val,fun {i j} ne =>
      cl.1 (e i).property (e j).property (fun h => ne (e.injective (Subtype.ext h)))⟩
    injective' := fun _ _ h => e.injective (Subtype.ext h) }
  refine ⟨f.toSubgraph,⟨f.isoToSubgraph⟩,?_⟩
  ext u
  rw [Set.mem_toFinset,Copy.toSubgraph,Subgraph.map_verts]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (e i).property
  intro hu
  obtain ⟨i,hi⟩ := e.surjective ⟨u,hu⟩
  exact ⟨i,Set.mem_univ _,congrArg Subtype.val hi⟩


theorem inject7 (U V : G.Subgraph) (e : Complete t ≃g U.coe) (g : Complete t ≃g V.coe)
    (eq : U.verts.toFinset = V.verts.toFinset) : U=V := by
  have same := Set.toFinset_inj.mp eq
  apply Subgraph.ext same
  funext u v
  exact propext (by rw [edge7 U e,edge7 V g,same])

theorem countAux7 (G : Gr n) (t : ℕ) (D : Finset G.Subgraph)
    (ok : ∀ U, U ∈ D ↔ Nonempty (Complete t ≃g U.coe)) :
    D.card = (G.cliqueFinset t).card := by
  refine card_bij (fun U _ => U.verts.toFinset) ?_ ?_ ?_
  · intro U h
    obtain ⟨e⟩ := (ok U).mp h
    exact mem_cliqueFinset_iff.mpr (verts7 U e)
  · intro U h V q eq
    obtain ⟨e⟩ := (ok U).mp h
    obtain ⟨g⟩ := (ok V).mp q
    exact inject7 U V e g eq
  intro S h
  obtain ⟨U,e,eq⟩ := copy7 (mem_cliqueFinset_iff.mp h)
  exact ⟨U,(ok U).mpr e,eq⟩

theorem cliqueCount7 (G : Gr n) (t : ℕ) :
    G.copyCount (Complete t) = (G.cliqueFinset t).card := by
  unfold copyCount
  apply countAux7
  intro U
  simp only [mem_filter,mem_univ,true_and]





theorem pairsLower2 (A : Finset (Fin n × Fin n)) (B : Finset (Finset (Fin n)))
    (g : Fin n × Fin n → Finset (Fin n))
    (rep : ∀ U ∈ B, ∃ x y : Fin n, x ≠ y ∧ (x,y) ∈ A ∧ (y,x) ∈ A ∧
      g (x,y) = U ∧ g (y,x) = U) : 2 * B.card ≤ A.card := by
  have h : ∀ U ∈ B, 2 ≤ (A.filter fun e => g e = U).card := by
    intro U w
    obtain ⟨x,y,ne,p,q,e,f⟩ := rep U w
    have sub : {(x,y),(y,x)} ⊆ A.filter (fun e => g e = U) := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_filter.mpr ⟨p,e⟩
      exact mem_filter.mpr ⟨q,f⟩
    have sz : ({(x,y),(y,x)} : Finset (Fin n × Fin n)).card = 2 := by simp [ne]
    exact sz ▸ card_le_card sub
  have a := sum_le_sum h
  rw [sum_card_fiberwise_eq_card_filter,sum_const,smul_eq_mul,mul_comm] at a
  exact a.trans (card_filter_le _ _)

theorem edges2 (G : Gr n) :
    (univ.filter (fun e : Fin n × Fin n => G.Adj e.1 e.2)).card = 2 * G.copyCount (Complete 2) := by
  rw [cliqueCount7]
  let B := G.cliqueFinset 2
  let A := univ.filter (fun e : Fin n × Fin n => G.Adj e.1 e.2)
  let g := fun e : Fin n × Fin n => ({e.1,e.2} : Finset (Fin n))
  apply le_antisymm
  · have all : (A.filter fun e => g e ∈ B) = A := by
      apply filter_true_of_mem
      intro e he
      have z := (mem_filter.mp he).2
      apply mem_cliqueFinset_iff.mpr
      exact ⟨by simp [g,z], by simp [g,z.ne]⟩
    have up (U) (w : U ∈ B) : (A.filter fun e => g e = U).card ≤ 2 := by
      obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (mem_cliqueFinset_iff.mp w).2
      have sz : ({(x,y),(y,x)} : Finset (Fin n × Fin n)).card = 2 := by simp [ne]
      rw [←sz]
      apply card_le_card
      rintro ⟨i,j⟩ m
      obtain ⟨h,e⟩ := mem_filter.mp m
      have neq : i ≠ j := (mem_filter.mp h).2.ne
      have a : i = x ∨ i = y := by
        have u : i ∈ ({x,y} : Finset (Fin n)) := by rw [← e]; simp [g]
        simpa using u
      have b : j = x ∨ j = y := by
        have u : j ∈ ({x,y} : Finset (Fin n)) := by rw [← e]; simp [g]
        simpa using u
      simp
      grind
    have a := sum_le_sum up
    rw [sum_card_fiberwise_eq_card_filter,all,sum_const,smul_eq_mul,mul_comm] at a
    exact a
  apply pairsLower2 A B g
  intro U w
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (mem_cliqueFinset_iff.mp w).2
  have z : G.Adj x y := (mem_cliqueFinset_iff.mp w).1 (by simp) (by simp) ne
  exact ⟨x,y,ne,mem_filter.mpr ⟨mem_univ _,z⟩,mem_filter.mpr ⟨mem_univ _,z.symm⟩,
    rfl,by simp [g,pair_comm]⟩





open SimpleGraph Finset Filter Audit.A7734
open scoped Classical

theorem centers11 {s t n : ℕ} (G : Gr n) (fr : (Bip s t).Free G)
    (A B : Finset (Fin n)) (sz : A.card = s)
    (edges : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y) : B.card < t := by
  by_contra! large
  obtain ⟨C,sub,ct⟩ := exists_subset_card_eq large
  apply fr
  apply completeBipartiteGraph_isContained_iff.mpr
  exact ⟨A,C,by simpa using sz,by simpa using ct,fun x hx y hy ↦ edges x hx y (sub hy)⟩

theorem starOne11 {t n : ℕ} (tp : 0 < t) (G : Gr n) (fr : (Bip 1 t).Free G)
    (v : Fin n) : G.degree v ≤ t-1 := by
  rw [Nat.le_sub_iff_add_le tp,← card_neighborFinset_eq_degree]
  apply centers11 G fr {v} _ (card_singleton _)
  intro x hx y hy
  rw [mem_singleton.mp hx]
  simpa using hy

theorem countStar11 {s t n : ℕ} (G : Gr n) (fr : (Bip s t).Free G) :
    (∑ v, (G.degree v).descFactorial s) ≤ (t-1)*n^s := by
  let C (f : Fin s ↪ Fin n) := univ.filter fun v ↦ ∀ i, G.Adj v (f i)
  have small (f : Fin s ↪ Fin n) : (C f).card ≤ t-1 := by
    have h := centers11 G fr (univ.map f) (C f) (by simp) (by
      intro x hx y hy
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact ((mem_filter.mp hy).2 i).symm)
    omega
  let leaves (v : Fin n) (g : Fin s ↪ G.neighborSet v) : Fin s ↪ Fin n :=
    ⟨fun i ↦ (g i).val,Subtype.val_injective.comp g.injective⟩
  let encode : (Σ v : Fin n, Fin s ↪ G.neighborSet v) →
      (Σ f : Fin s ↪ Fin n, ↥(C f)) :=
    fun ⟨v,g⟩ ↦ ⟨leaves v g,v,mem_filter.mpr ⟨mem_univ _,fun i ↦ (g i).property⟩⟩
  have inj : Function.Injective encode := by
    rintro ⟨v,g⟩ ⟨w,q⟩ eq
    have e : v = w := congrArg (fun z ↦ z.2.val) eq
    subst w
    have d : leaves v g = leaves v q := congrArg Sigma.fst eq
    have same : g = q := by
      apply DFunLike.ext
      intro i
      exact Subtype.ext (DFunLike.congr_fun d i)
    rw [same]
  have count := Fintype.card_le_of_injective encode inj
  rw [Fintype.card_sigma,Fintype.card_sigma] at count
  simp only [Fintype.card_embedding_eq,Fintype.card_fin,card_neighborSet_eq_degree,
    Fintype.card_coe] at count
  refine (count.trans (sum_le_sum fun f _ ↦ small f)).trans ?_
  rw [sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,
    smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n s)

theorem powers11 (s : ℕ) {η : ℝ} (hp : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, (d:ℝ)^s ≤ (1+η)*(d.descFactorial s:ℝ) + C := by
  obtain ⟨N,high⟩ := eventually_atTop.mp ((isEquivalent_descFactorial s).symm.isLittleO.bound hp)
  refine ⟨(N:ℝ)^s,by positivity,?_⟩
  intro d
  by_cases h : N ≤ d
  · have w := high d h
    simp only [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)] at w
    have z := (le_abs_self _).trans w
    linarith [show 0 ≤ (N:ℝ)^s by positivity]
  · apply le_add_of_nonneg_of_le (by positivity)
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) s

theorem star11 {s t : ℕ} (sp : 0 < s) (st : s ≤ t) (eps : ℝ) (ep : 0 < eps) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (G : Gr n), (Bip s t).Free G →
      (∑ v, (G.degree v:ℝ)^s) ≤ ((t:ℝ)-1+eps)*(n:ℝ)^s + C*n := by
  have tp : 0 < (t:ℝ) := by exact_mod_cast sp.trans_le st
  let η := eps/t
  have pos : 0 < η := div_pos ep tp
  obtain ⟨C,cp,lim⟩ := powers11 s pos
  refine ⟨C,cp,?_⟩
  intro n G fr
  have bound : (∑ v, ((G.degree v).descFactorial s:ℝ)) ≤ ((t:ℝ)-1)*(n:ℝ)^s := by
    have b := Nat.cast_le (α:=ℝ) |>.mpr (countStar11 G fr)
    rwa [Nat.cast_sum,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one,Nat.cast_pow] at b
  have coeff : (1+η)*((t:ℝ)-1) ≤ t-1+eps := by
    have e : η*t = eps := div_mul_cancel₀ eps tp.ne'
    linarith
  refine (sum_le_sum (s:=univ) (fun v _ ↦ lim (G.degree v))).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm _ C]
  refine add_le_add_left ?_ _
  refine (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 1+η)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right coeff (by positivity)


open Finset Audit.A7734

theorem means11 {n s : ℕ} (np : 0 < n) (sp : 0 < s) {r A : ℝ}
    (rp : 0 < r) (rs : r ≤ s) (ap : 0 < A) (d : Fin n → ℝ)
    (nn : ∀ i, 0 ≤ d i) (bd : (∑ i, (d i)^s) ≤ A * (n:ℝ)^s) :
    (∑ i, (d i)^r) ≤ A^(r/s) * (n:ℝ)^(1+r-r/s) := by
  have sn : (0:ℝ) < s := by exact_mod_cast sp
  have pn : (0:ℝ) < n := by exact_mod_cast np
  have p : 1 ≤ (s:ℝ)/r := (one_le_div rp).mpr rs
  have dn (i) : 0 ≤ (d i)^r := Real.rpow_nonneg (nn i) _
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := univ) (f := fun i => (d i)^r) p (fun i _ => dn i)
  have dr (i) : ((d i)^r)^((s:ℝ)/r) = (d i)^s := by
    rw [← Real.rpow_mul (nn i),mul_div_cancel₀ _ rp.ne',Real.rpow_natCast]
  simp_rw [dr,card_univ,Fintype.card_fin] at h
  have step : (∑ i, (d i)^r)^((s:ℝ)/r) ≤ A * (n:ℝ)^((s:ℝ)/r-1+s) := by
    apply h.trans
    apply (mul_le_mul_of_nonneg_left bd (by positivity : 0 ≤ (n:ℝ)^((s:ℝ)/r-1))).trans
    rw [Real.rpow_add pn,Real.rpow_natCast]
    exact le_of_eq (by ring)
  have pos : 0 ≤ ∑ i, (d i)^r := sum_nonneg fun i _ => dn i
  have eq : ((s:ℝ)/r-1+s)*(r/s) = 1+r-r/s := by field_simp; ring
  have out := Real.rpow_le_rpow (Real.rpow_nonneg pos _) step (by positivity : 0 ≤ r/s)
  rw [← Real.rpow_mul pos,show (s:ℝ)/r*(r/s) = 1 by field_simp,Real.rpow_one,
    Real.mul_rpow ap.le (by positivity),← Real.rpow_mul pn.le,eq] at out
  exact out

theorem stepEx11 {m s : ℕ} (mp : 2 ≤ m) (ms : m ≤ s) :
    0 < powerK m (s-1) ∧ powerK m (s-1) ≤ s ∧
    1 + powerK m (s-1) - powerK m (s-1)/s = powerK (m+1) s ∧
    lost m (s-1) + powerK m (s-1)/s = lost (m+1) s ∧ 1 < powerK (m+1) s := by
  have p : (2:ℝ) ≤ m := by exact_mod_cast mp
  have q : (m:ℝ) ≤ s := by exact_mod_cast ms
  have sp : (0:ℝ) < s := by linarith
  have sm : (0:ℝ) < (s:ℝ)-1 := by linarith
  have lo : 0 ≤ lost m (s-1) := by unfold lost; positivity
  have hi : lost m (s-1) ≤ (m:ℝ)/2 := by
    rw [lost,Nat.cast_choose_two,Nat.cast_sub (by omega),Nat.cast_one,div_le_iff₀ sm]
    linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ (m:ℝ) by positivity)]
  have hi' : lost (m+1) s ≤ ((m:ℝ)+1)/2 := by
    rw [lost,Nat.cast_choose_two,Nat.cast_add_one,div_le_iff₀ sp]
    linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ (m:ℝ)+1 by positivity)]
  have iden : lost m (s-1) + powerK m (s-1)/s = lost (m+1) s := by
    unfold powerK lost
    rw [Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_sub (by omega),
      Nat.cast_one,Nat.cast_add_one]
    field_simp
    ring
  refine ⟨?_,?_,?_,iden,?_⟩
  · unfold powerK
    linarith
  · unfold powerK
    linarith
  · unfold powerK at *
    rw [Nat.cast_add_one]
    linarith
  · rw [powerK,Nat.cast_add_one]
    linarith



open Filter Audit.A7734

theorem delta11 {m s t : ℕ} (mp : 2 ≤ m) (ms : m ≤ s) (st : s ≤ t)
    {eps : ℝ} (ep : 0 < eps) :
    ∃ δ : ℝ, 0 < δ ∧ (1/(m.factorial:ℝ)+δ) * ((t:ℝ)-1)^lost m (s-1) *
      ((t:ℝ)-1+δ)^(powerK m (s-1)/s) / ((m:ℝ)+1) + δ ≤
      (1/((m+1).factorial:ℝ)+eps) * ((t:ℝ)-1)^lost (m+1) s := by
  have t2 : (2:ℝ) ≤ t := by exact_mod_cast mp.trans (ms.trans st)
  have tp : 0 < (t:ℝ)-1 := by linarith
  obtain ⟨_,_,_,expEq,_⟩ := stepEx11 mp ms
  let F (δ : ℝ) := (1/(m.factorial:ℝ)+δ) * ((t:ℝ)-1)^lost m (s-1) *
    ((t:ℝ)-1+δ)^(powerK m (s-1)/s) / ((m:ℝ)+1) + δ
  have con : ContinuousAt F 0 := by
    unfold F
    fun_prop (disch := first | positivity | left; linarith | linarith)
  have base : F 0 = (1/((m+1).factorial:ℝ)) * ((t:ℝ)-1)^lost (m+1) s := by
    unfold F
    simp only [add_zero]
    rw [mul_assoc,← Real.rpow_add tp,expEq,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have lt : F 0 < (1/((m+1).factorial:ℝ)+eps) * ((t:ℝ)-1)^lost (m+1) s := by
    rw [base]
    exact mul_lt_mul_of_pos_right (lt_add_of_pos_right _ ep) (Real.rpow_pos_of_pos tp _)
  obtain ⟨δ,dp,dl⟩ := (con.tendsto.eventually_lt_const lt).exists_gt
  exact ⟨δ,dp,dl.le⟩

theorem error11 {p δ C : ℝ} (pp : 1 < p) (dp : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C*n ≤ δ*(n:ℝ)^p := by
  have ev : Tendsto (fun n : ℕ => (n:ℝ)^(p-1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr pp)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ev.eventually (eventually_ge_atTop (C/δ)),eventually_ge_atTop 1] with n c pn
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have b : C ≤ (n:ℝ)^(p-1)*δ := (div_le_iff₀ dp).mp c
  have eq : (n:ℝ)^p = (n:ℝ)^(p-1) * n := by
    rw [← Real.rpow_add_one np.ne',sub_add_cancel]
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_right b np.le]





open SimpleGraph Finset Audit.A7734
open scoped Classical

theorem linkFree11 {n d s t : ℕ} (G : Gr n) (fr : (Bip (s+1) t).Free G)
    (v : Fin n) (e : Fin d ↪ Fin n) (near : ∀ i, G.Adj v (e i)) :
    (Bip s t).Free (G.comap e) := by
  intro bad
  obtain ⟨A,B,ca,cb,ab⟩ := completeBipartiteGraph_isContained_iff.mp bad
  have out : v ∉ A.map e := by
    intro hv
    obtain ⟨i,_,eq⟩ := mem_map.mp hv
    exact (near i).ne eq.symm
  apply fr
  apply completeBipartiteGraph_isContained_iff.mpr
  refine ⟨insert v (A.map e),B.map e,?_,by rw [card_map,cb],?_⟩
  · rw [card_insert_of_notMem out,card_map,ca,Fintype.card_fin,Fintype.card_fin]
  intro x hx y hy
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
  rcases mem_insert.mp hx with rfl | h
  · exact near j
  obtain ⟨i,hi,rfl⟩ := mem_map.mp h
  exact ab hi hj

theorem linkClique11 {n d : ℕ} (G : Gr n) (m : ℕ) (v : Fin n)
    (e : Fin d ↪ Fin n) (cover : ∀ x, G.Adj v x → ∃ i, e i = x) :
    ((G.cliqueFinset (m+1)).filter fun K ↦ v ∈ K).card ≤ ((G.comap e).cliqueFinset m).card := by
  let lift := fun A : Finset (Fin d) ↦ insert v (A.map e)
  refine le_trans (card_le_card ?_) (card_image_le (f:=lift))
  intro K hk
  obtain ⟨cl,hv⟩ := mem_filter.mp hk
  have c := mem_cliqueFinset_iff.mp cl
  let A := univ.filter fun i ↦ e i ∈ K.erase v
  have eq : A.map e = K.erase v := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hi).2
    intro hx
    obtain ⟨ne,mem⟩ := mem_erase.mp hx
    obtain ⟨i,rfl⟩ := cover x (c.isClique hv mem ne.symm)
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  refine mem_image.mpr ⟨A,mem_cliqueFinset_iff.mpr ⟨?_,?_⟩,?_⟩
  · intro i hi j hj ne
    exact c.isClique (mem_erase.mp (mem_filter.mp hi).2).2
      (mem_erase.mp (mem_filter.mp hj).2).2 (e.injective.ne ne)
  · rw [← card_map e,eq,card_erase_of_mem hv,c.card_eq,Nat.add_sub_cancel]
  · unfold lift
    rw [eq,insert_erase hv]

theorem sumLinks11 {n : ℕ} (G : Gr n) (m : ℕ) :
    (m+1)*(G.cliqueFinset (m+1)).card =
      ∑ v, ((G.cliqueFinset (m+1)).filter fun K ↦ v ∈ K).card := by
  calc
    _ = ∑ _ ∈ G.cliqueFinset (m+1), (m+1) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ = ∑ K ∈ G.cliqueFinset (m+1), ∑ v, if v ∈ K then 1 else 0 := by
      refine sum_congr rfl ?_
      intro K hk
      rw [← card_eq_sum_ite (subset_univ K), (mem_cliqueFinset_iff.mp hk).card_eq]
    _ = _ := by rw [sum_comm]; simp only [sum_boole,Nat.cast_id]

theorem links11 (counts : ∀ {n : ℕ} (G : Gr n) (m : ℕ),
    G.copyCount (Complete m) = (G.cliqueFinset m).card) {n m s t : ℕ}
    (G : Gr n) (fr : (Bip (s+1) t).Free G) :
    ∃ D : ∀ v, Gr (G.degree v), (∀ v, (Bip s t).Free (D v)) ∧
      (m+1)*G.copyCount (Complete (m+1)) ≤ ∑ v, (D v).copyCount (Complete m) := by
  let bij (v : Fin n) := (Fintype.equivFinOfCardEq (G.card_neighborSet_eq_degree v)).symm
  let e (v : Fin n) : Fin (G.degree v) ↪ Fin n :=
    ⟨fun i ↦ (bij v i).val,Subtype.val_injective.comp (bij v).injective⟩
  refine ⟨fun v ↦ G.comap (e v),fun v ↦ linkFree11 G fr v (e v) (fun i ↦ (bij v i).property),?_⟩
  rw [counts,sumLinks11]
  apply sum_le_sum
  intro v _
  rw [counts]
  apply linkClique11
  intro x hx
  obtain ⟨i,hi⟩ := (bij v).surjective ⟨x,hx⟩
  exact ⟨i,congrArg Subtype.val hi⟩


open SimpleGraph Finset Filter Audit.A7734
open scoped Classical

theorem handshake11E {n : ℕ} (G : Gr n) :
    (∑ v, (G.degree v:ℝ)) = 2*(G.copyCount (Complete 2):ℝ) := by
  have eq (u) : (G.degree u:ℝ) = ∑ v, if G.Adj u v then (1:ℝ) else 0 := by
    rw [sum_boole,←card_neighborFinset_eq_degree,neighborFinset_eq_filter]
  simp_rw [eq]
  rw [←Fintype.sum_prod_type' (f:=fun x y => if G.Adj x y then (1:ℝ) else 0),sum_boole,edges2]
  push_cast
  rfl

theorem moment11 {s t : ℕ} (sp : 2 ≤ s) (st : s ≤ t) (eps : ℝ) (ep : 0 < eps) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Gr n, (Bip s t).Free G →
      (∑ v, (G.degree v:ℝ)^s) ≤ ((t:ℝ)-1+eps)*(n:ℝ)^s := by
  obtain ⟨C,_,bound⟩ := star11 (by omega : 0 < s) st (eps/2) (by positivity)
  obtain ⟨N,lim⟩ := exists_nat_gt (C/(eps/2))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n large n1
  intro G free
  apply (bound n G free).trans
  have c : C ≤ (n:ℝ)*(eps/2) :=
    (div_le_iff₀ (by positivity : 0 < eps/2)).mp (lim.le.trans (by exact_mod_cast large))
  have g : (n:ℝ)^2 ≤ (n:ℝ)^s :=
    pow_le_pow_right₀ (by exact_mod_cast n1) sp
  linarith only [mul_le_mul_of_nonneg_right c (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left g ep.le]


theorem inflate11E {T e p : ℝ} (ht : 1 ≤ T) (ep : 0 < e) (pp : 0 ≤ p) (p1 : p ≤ 1) :
    (T+e)^p ≤ (1+e)*T^p := by
  have one : 1 ≤ 1+e := by linarith
  have tn : 0 ≤ T := by linarith
  have step : T+e ≤ (1+e)*T := by linarith [mul_le_mul_of_nonneg_left ht ep.le]
  have hi := Real.rpow_le_rpow_of_exponent_le one p1
  rw [Real.rpow_one] at hi
  apply (Real.rpow_le_rpow (by positivity) step pp).trans
  rw [Real.mul_rpow (by positivity) tn]
  exact mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg tn _)

theorem base11 {s t : ℕ} (sp : 0 < s) (st : s ≤ t) (eps : ℝ) (ep : 0 < eps) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Gr n, (Bip s t).Free G →
      (G.copyCount (Complete 2):ℝ) ≤
      (1 / ((2:ℕ).factorial : ℝ) + eps) * ((t:ℝ)-1)^lost 2 s * (n:ℝ)^powerK 2 s := by
  have sr : (1:ℝ) ≤ s := by exact_mod_cast sp
  have tr : (s:ℝ) ≤ t := by exact_mod_cast st
  have tn : 0 ≤ (t:ℝ)-1 := by linarith
  have id1 : lost 2 s = 1/(s:ℝ) := by norm_num [lost]
  have id2 : powerK 2 s = 1+1-1/(s:ℝ) := by rw [powerK,id1]; norm_num
  have f : ((2:ℕ).factorial:ℝ) = 2 := by norm_num [Nat.factorial]
  by_cases s1 : s = 1
  · subst s
    filter_upwards with n
    intro G free
    have d (v : Fin n) : (G.degree v:ℝ) ≤ (t:ℝ)-1 := by
      rw [←Nat.cast_one (R:=ℝ),←Nat.cast_sub (by omega : 1 ≤ t)]
      exact_mod_cast starOne11 (by omega) G free v
    have bound := sum_le_sum (s:=univ) fun v _ => d v
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,handshake11E] at bound
    rw [f,id1,id2,Nat.cast_one,div_one,Real.rpow_one,add_sub_cancel_right,Real.rpow_one]
    linarith only [bound,mul_nonneg (mul_nonneg ep.le tn) (Nat.cast_nonneg (α:=ℝ) n)]
  have s2 : 2 ≤ s := by omega
  filter_upwards [moment11 s2 st eps ep,eventually_gt_atTop 0] with n moment np
  intro G free
  have deg := means11 np sp (by norm_num : (0:ℝ) < 1) sr
    (by linarith : 0 < (t:ℝ)-1+eps) (fun v => (G.degree v:ℝ)) (fun _ => by positivity)
    (moment G free)
  simp_rw [Real.rpow_one] at deg
  rw [handshake11E] at deg
  have ht : 1 ≤ (t:ℝ)-1 := by linarith only [tr,show (2:ℝ) ≤ s by exact_mod_cast s2]
  have u := inflate11E ht ep (by positivity : (0:ℝ) ≤ 1/s)
    ((div_le_one (by positivity)).mpr sr)
  rw [f,id1,id2]
  have nn : 0 ≤ ((t:ℝ)-1)^(1/(s:ℝ)) := Real.rpow_nonneg tn _
  have non : 0 ≤ (n:ℝ)^(1+1-1/(s:ℝ)) := by positivity
  linarith only [deg,mul_le_mul_of_nonneg_right u non,mul_nonneg (mul_nonneg ep.le nn) non]



theorem extend11 {m s t : ℕ} {A r : ℝ} (ann : 0 ≤ A)
    (ev : ∀ᶠ d : ℕ in atTop, ∀ G : Gr d, (Bip s t).Free G →
      (G.copyCount (Complete m):ℝ) ≤ A * (d:ℝ)^r) :
    ∃ C : ℝ, ∀ d : ℕ, ∀ G : Gr d, (Bip s t).Free G →
      (G.copyCount (Complete m):ℝ) ≤ A * (d:ℝ)^r + C := by
  obtain ⟨N,ub⟩ := eventually_atTop.1 ev
  refine ⟨(2:ℝ)^N,?_⟩
  intro d G fr
  rcases le_total N d with small|big
  · exact (ub d small G fr).trans (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [cliqueCount7]
  have z := card_le_univ (G.cliqueFinset m)
  rw [Fintype.card_finset,Fintype.card_fin] at z
  exact_mod_cast (z.trans (Nat.pow_le_pow_right (by decide) big))

theorem all11 {m s t : ℕ} (mp : 2 ≤ m) (ms : m-1 ≤ s) (st : s ≤ t)
    (eps : ℝ) (ep : 0 < eps) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Gr n, (Bip s t).Free G →
      (G.copyCount (Complete m):ℝ) ≤
      (1 / (m.factorial : ℝ) + eps) * ((t:ℝ)-1)^lost m s * (n:ℝ)^powerK m s := by
  induction m,mp using Nat.le_induction generalizing s eps with
  | base => exact base11 (by omega) st eps ep
  | succ m mp ih =>
    have ms' : m ≤ s := by omega
    obtain ⟨δ,dp,small⟩ := delta11 mp ms' st ep
    obtain ⟨rp,rs,rw1,_,pp⟩ := stepEx11 mp ms'
    let r := powerK m (s-1)
    let p := powerK (m+1) s
    let A := (1 / (m.factorial:ℝ)+δ) * ((t:ℝ)-1)^lost m (s-1)
    let B := ((t:ℝ)-1+δ)^(r/s)
    have tt : (1:ℝ) < t := by exact_mod_cast (show 1 < t by omega)
    have tp := sub_pos.mpr tt
    have ann : 0 ≤ A := by unfold A; positivity
    obtain ⟨C,ext⟩ := extend11 ann (ih (s:=s-1) (by omega) (by omega) δ dp)
    filter_upwards [moment11 (mp.trans ms') st δ dp,
      error11 (C:=C/((m:ℝ)+1)) pp dp,eventually_gt_atTop 0] with n mom err np
    intro G fr
    have fr' : (Bip (s-1+1) t).Free G := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)]
    obtain ⟨D,avoid,count⟩ := links11 cliqueCount7 (m:=m) G fr'
    have av : (∑ i, (G.degree i:ℝ)^r) ≤ B*(n:ℝ)^p := by
      have d := means11 np (by omega : 0 < s) rp rs
        (by positivity : 0 < (t:ℝ)-1+δ) (fun i => (G.degree i:ℝ))
        (fun _ => Nat.cast_nonneg _) (mom G fr)
      rw [rw1] at d
      exact d
    have u : ((m:ℝ)+1)*(G.copyCount (Complete (m+1)):ℝ) ≤ A*(B*(n:ℝ)^p) + n*C := by
      calc
        _ ≤ ∑ v, ((D v).copyCount (Complete m):ℝ) := by exact_mod_cast count
        _ ≤ ∑ v, (A*(G.degree v:ℝ)^r + C) := sum_le_sum fun v _ => ext _ _ (avoid v)
        _ ≤ _ := by
          rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
          exact add_le_add (mul_le_mul_of_nonneg_left av ann) le_rfl
    have z : 0 < (m:ℝ)+1 := by positivity
    calc
      _ ≤ (A*(B*(n:ℝ)^p) + n*C) / ((m:ℝ)+1) := (le_div_iff₀' z).mpr u
      _ = A*B/((m:ℝ)+1)*(n:ℝ)^p + C/((m:ℝ)+1)*n := by ring
      _ ≤ (A*B/((m:ℝ)+1)+δ)*(n:ℝ)^p := by rw [add_mul]; exact add_le_add le_rfl err
      _ ≤ _ := mul_le_mul_of_nonneg_right small (by positivity)

theorem raise11 {m n : ℕ} (T : Gr m) (s t : ℕ) (sp : 0 < s) (tp : 0 < t)
    (C : ℝ) (bound : ∀ G : Gr n, (Bip s t).Free G → (G.copyCount T : ℝ) ≤ C) :
    extremal T (Bip s t) n ≤ C := by
  let S := {w : ℕ | ∃ G : Gr n, (Bip s t).Free G ∧ G.copyCount T = w}
  have no : (Bip s t).Free (⊥ : Gr n) := by
    rintro ⟨f⟩
    have z : (Bip s t).Adj (.inl ⟨0,sp⟩) (.inr ⟨0,tp⟩) := by simp [Bip]
    exact f.toHom.map_adj z
  have ne : S.Nonempty := ⟨_,⊥,no,rfl⟩
  have nn : 0 ≤ C := (Nat.cast_nonneg _).trans (bound _ no)
  have top : sSup S ≤ ⌊C⌋₊ := by
    apply csSup_le ne
    rintro w ⟨G,hG,rfl⟩
    exact Nat.le_floor (bound _ hG)
  exact (Nat.cast_le.mpr top).trans (Nat.floor_le nn)

-- [REPAIR] PROOF_COMPLETION L717-767: use falling factorials to count stars, split off bounded degrees to control the moment, and keep a uniform additive constant in each neighbourhood bound before summing. For s=1 use the exact maximum degree, including t=1.
theorem lrMainBound : Audit.A7734.claim_11 := by
  intro m s t mp ms st eps ep
  filter_upwards [all11 mp ms st eps ep] with n ub
  exact raise11 _ _ _ (by omega) (by omega) _ ub

theorem padIsolated6 {n : ℕ} {B : Type} {H : SimpleGraph B} {X : Type} {K : SimpleGraph X}
    (a : ∀ i, ∃ j, H.Adj i j) (no : H.Free K) (e : X ↪ Fin n) : H.Free (K.map e) := by
  rintro ⟨f⟩
  have lift (i) : ∃ z, e z = f i := by
    obtain ⟨j,b⟩ := a i
    obtain ⟨x,y,_,u,_⟩ := (map_adj e K _ _).mp (f.toHom.map_adj b)
    exact ⟨x,u⟩
  choose g ge using lift
  have gi : Function.Injective g := by
    intro x y eq
    exact f.injective ((ge x).symm.trans ((congrArg e eq).trans (ge y)))
  refine no ⟨⟨⟨g,?_⟩,gi⟩⟩
  intro i j b
  obtain ⟨x,y,z,u,v⟩ := (map_adj e K _ _).mp (f.toHom.map_adj b)
  rw [← e.injective (u.trans (ge i).symm),← e.injective (v.trans (ge j).symm)]
  exact z


-- [REPAIR] Proof completion for Theorem 4.6. Use an affine coset graph and
-- count triangles on three distinct cosets directly. Proportional
-- representatives need not define independent equations in the paper.
-- Pass to all large n via primes in progressions and isolated vertices.
open Audit.A7734 SimpleGraph Finset Filter
open scoped Classical

theorem lrUnit {C : Type} [CommGroup C] (a : C) : a*1=a := mul_one a
theorem lrComm {C : Type} [CommGroup C] (a b : C) : a*b=b*a := mul_comm a b
theorem lrLeft {C : Type} [CommGroup C] {a b c : C} (e : a*b=a*c) : b=c := mul_left_cancel e
theorem lrRight {C : Type} [CommGroup C] {a b c : C} (e : b*a=c*a) : b=c := mul_right_cancel e

variable {L : Type} [Field L]

-- Vertices carry a field coordinate and a coset. Edges prescribe the
-- multiplicative coset of the sum of the two field coordinates.
abbrev LrVert (H : Subgroup Lˣ) := L × (Lˣ ⧸ H)

def lrGraph (H : Subgroup Lˣ) : SimpleGraph (LrVert H) :=
  fromRel fun x y =>
    ∃ u : Lˣ, (u : L) = x.1 + y.1 ∧ QuotientGroup.mk' H u = x.2 * y.2

variable {H : Subgroup Lˣ}

theorem lrEdge {x y : LrVert H} (h : (lrGraph H).Adj x y) :
    ∃ u : Lˣ, (u : L) = x.1 + y.1 ∧ QuotientGroup.mk' H u = x.2 * y.2 := by
  rcases ((fromRel_adj ..).mp h).2 with e | ⟨u,e,f⟩
  · exact e
  exact ⟨u,e.trans (add_comm _ _),f.trans (lrComm y.2 x.2)⟩

-- For fixed distinct vertices a common neighbor is uniquely encoded
-- by the ratio of the two nonzero edge sums.
theorem lrRatio {x y : LrVert H} (ne : x ≠ y)
    {z w : LrVert H} {a b c d : Lˣ}
    (ha : (a:L) = x.1 + z.1) (pa : QuotientGroup.mk' H a = x.2 * z.2)
    (hb : (b:L) = y.1 + z.1) (pb : QuotientGroup.mk' H b = y.2 * z.2)
    (hc : (c:L) = x.1 + w.1) (pc : QuotientGroup.mk' H c = x.2 * w.2)
    (hd : (d:L) = y.1 + w.1) (e : a/b = c/d) : z = w := by
  have xy : x.1 ≠ y.1 := by
    intro f
    have ab : a = b := Units.ext (by rw [ha,hb,f])
    apply ne
    apply Prod.ext f
    apply lrRight (a := z.2)
    rw [← pa,← pb,ab]
  have cross := congrArg (fun u : Lˣ => (u:L)) (div_eq_div_iff_mul_eq_mul.mp e)
  simp only [Units.val_mul,ha,hb,hc,hd] at cross
  have first : z.1 = w.1 := by
    have diff : (x.1 - y.1) * (z.1 - w.1) = 0 := by linear_combination -cross
    exact sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_left (sub_ne_zero.mpr xy))
  have ac : a = c := Units.ext (by rw [ha,hc,first])
  apply Prod.ext first
  exact lrLeft (by rw [← pa,← pc,ac] : x.2*z.2 = x.2*w.2)

theorem lrFree [Finite L] {k : ℕ} (cardH : Nat.card H = k) : (Bip 2 (k+1)).Free (lrGraph H) := by
  rintro ⟨f⟩
  let x := f (Sum.inl 0)
  let y := f (Sum.inl 1)
  let z := fun i : Fin (k+1) => f (Sum.inr i)
  have ne : x ≠ y := f.injective.ne (by simp)
  have left (i : Fin (k+1)) : (lrGraph H).Adj x (z i) := f.toHom.map_adj (by simp [Bip])
  have right (i : Fin (k+1)) : (lrGraph H).Adj y (z i) := f.toHom.map_adj (by simp [Bip])
  choose a ha pa using fun i => lrEdge (left i)
  choose b hb pb using fun i => lrEdge (right i)
  let u := fun i => a i / b i
  have cos (i) : QuotientGroup.mk' H (u i) = x.2 / y.2 := by
    unfold u
    rw [map_div,pa,pb,mul_div_mul_right_eq_div]
  let t : Fin (k+1) → H := fun i => ⟨(u 0)⁻¹ * u i, QuotientGroup.eq.mp ((cos 0).trans (cos i).symm)⟩
  have inj : Function.Injective t := by
    intro i j hij
    have eq : u i = u j := mul_left_cancel (congrArg Subtype.val hij : (u 0)⁻¹*u i = (u 0)⁻¹*u j)
    exact Sum.inr.inj (f.injective (lrRatio ne (ha i) (pa i) (hb i) (pb i) (ha j) (pa j) (hb j) eq))
  have s := Nat.card_le_card_of_injective t inj
  rw [Nat.card_fin,cardH] at s
  omega


-- Choose a representative in each product coset and vary its multiplier.
noncomputable def lrRep (A : Lˣ ⧸ H) : Lˣ :=
  (QuotientGroup.mk_surjective (s := H) A).choose

noncomputable def lrLift (A : Lˣ ⧸ H) (h : H) : Lˣ := lrRep A * h.val

theorem lrClass (A : Lˣ ⧸ H) (h : H) : QuotientGroup.mk' H (lrLift A h) = A := by
  have e : QuotientGroup.mk' H (lrRep A) = A :=
    (QuotientGroup.mk_surjective (s := H) A).choose_spec
  have f : QuotientGroup.mk' H h.val = 1 := (QuotientGroup.eq_one_iff _).mpr h.property
  rw [lrLift,map_mul,e,f,lrUnit A]

theorem lrLiftInj (A : Lˣ ⧸ H) {h g : H} (e : (lrLift A h : L) = lrLift A g) : h = g :=
  Subtype.ext (mul_left_cancel (Units.ext e : lrRep A * h.val = lrRep A * g.val))

abbrev LrCode (H : Subgroup Lˣ) :=
  (Fin 3 ↪ (Lˣ ⧸ H)) × (Fin 3 → H)

-- The edge sum opposite each vertex.
noncomputable def lrSum (c : LrCode H) (i : Fin 3) : Lˣ :=
  lrLift (c.1 (i+1) * c.1 (i+2)) (c.2 i)

noncomputable def lrMid (c : LrCode H) : L :=
  ((lrSum c 0:L) + lrSum c 1 + lrSum c 2) / 2

noncomputable def lrPoints (c : LrCode H) (i : Fin 3) : LrVert H :=
  (lrMid c - lrSum c i, c.1 i)

theorem lrPointsInj (c : LrCode H) : Function.Injective (lrPoints c) :=
  fun _ _ h => c.1.injective (congrArg Prod.snd h)

theorem lrSums (h₂ : (2:L) ≠ 0) (c : LrCode H) (i : Fin 3) :
    (lrSum c i : L) = (lrPoints c (i+1)).1 + (lrPoints c (i+2)).1 := by
  change _ = (lrMid c - lrSum c (i+1)) + (lrMid c - lrSum c (i+2))
  unfold lrMid
  fin_cases i <;> norm_num <;> field_simp <;> ring

theorem lrAdj (h₂ : (2:L) ≠ 0) (c : LrCode H) (i : Fin 3) :
    (lrGraph H).Adj (lrPoints c (i+1)) (lrPoints c (i+2)) := by
  apply (fromRel_adj ..).mpr
  exact ⟨(lrPointsInj c).ne (by fin_cases i <;> decide),
    Or.inl ⟨lrSum c i,lrSums h₂ c i,lrClass _ _⟩⟩

noncomputable def lrCopy (h₂ : (2:L) ≠ 0) (c : LrCode H) : (Complete 3).Copy (lrGraph H) :=
  ⟨⟨lrPoints c,by
      intro i j e
      change i ≠ j at e
      have a := lrAdj h₂ c 0
      have b := lrAdj h₂ c 1
      have d := lrAdj h₂ c 2
      fin_cases i <;> fin_cases j <;> first
        | exact a
        | exact b
        | exact d
        | exact a.symm
        | exact b.symm
        | exact d.symm
        | exact False.elim (e rfl)⟩,lrPointsInj c⟩

theorem lrEncode (h₂ : (2:L) ≠ 0) : Function.Injective (lrCopy (H := H) h₂) := by
  intro c d e
  have eq (i) : lrPoints c i = lrPoints d i := congrArg (fun f : (Complete 3).Copy (lrGraph H) => f i) e
  have first : c.1 = d.1 := by
    ext i
    exact congrArg Prod.snd (eq i)
  apply Prod.ext first
  funext i
  have h : (lrSum c i:L) = lrSum d i := by rw [lrSums h₂,lrSums h₂,eq,eq]
  unfold lrSum at h
  rw [first] at h
  exact lrLiftInj _ h


theorem lrLabels {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (T : SimpleGraph W) :
    G.labelledCopyCount T = Nat.card (T.Copy G) := by
  unfold labelledCopyCount
  exact Nat.card_eq_fintype_card.symm

theorem lrEmbedding (D : Type) [Finite D] :
    Nat.card (Fin 3 ↪ D) = (Nat.card D).descFactorial 3 := by
  let _ := Fintype.ofFinite D
  rw [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin,Nat.card_eq_fintype_card]

theorem lrArithmetic (d k : ℕ) :
    (d*k - 2*k)^3 ≤ d.descFactorial 3 * k^3 := by
  rw [← Nat.sub_mul,mul_pow]
  apply Nat.mul_le_mul_right
  rw [Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_zero]
  rw [mul_one,pow_succ,pow_two,mul_assoc]
  exact Nat.mul_le_mul le_rfl (Nat.mul_le_mul (by omega) (by omega))

theorem lrCopyFinite {V W : Type} [Finite V] [Finite W] (G : SimpleGraph V) (T : SimpleGraph W) :
    Finite (T.Copy G) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  infer_instance

theorem lrBound [Finite L] (h₂ : (2:L) ≠ 0) (H : Subgroup Lˣ) :
    (Nat.card Lˣ - 2*Nat.card H)^3 ≤ Nat.card ((Complete 3).Copy (lrGraph H)) := by
  let _ := lrCopyFinite (lrGraph H) (Complete 3)
  apply le_trans _ (Nat.card_le_card_of_injective _ (lrEncode (H := H) h₂))
  unfold LrCode
  rw [Nat.card_prod,lrEmbedding,Nat.card_fun,Nat.card_fin,H.card_eq_card_quotient_mul_card_subgroup]
  exact lrArithmetic _ _

theorem lrCardV (H : Subgroup Lˣ) :
    Nat.card (LrVert H) * Nat.card H = Nat.card L * Nat.card Lˣ := by
  unfold LrVert
  rw [Nat.card_prod,mul_assoc,← H.card_eq_card_quotient_mul_card_subgroup]

theorem lrConstruct {q k : ℕ} [Fact (Nat.Prime q)] (hq : 5 ≤ q) (_hk : 1 ≤ k)
    (div : k ∣ q-1) : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    Fintype.card V * k = q*(q-1) ∧ (Bip 2 (k+1)).Free G ∧
    (q-1-2*k)^3 ≤ G.labelledCopyCount (Complete 3) := by
  have size : Nat.card (ZMod q)ˣ = q-1 := by
    rw [Nat.card_units,Nat.card_eq_fintype_card,ZMod.card]
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
  rw [size] at hg
  let H := Subgroup.zpowers (g ^ (orderOf g / k))
  have cardH : Nat.card H = k := by
    change Nat.card (Subgroup.zpowers (g ^ (orderOf g / k))) = k
    rw [Nat.card_zpowers]
    apply orderOf_pow_orderOf_div
    · omega
    · rw [hg]; exact div
  have h₂ : (2:ZMod q) ≠ 0 := by
    intro e
    have dv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using e)
    have t := Nat.le_of_dvd (by decide : 0 < 2) dv
    omega
  refine ⟨LrVert H,inferInstance,lrGraph H,?_,lrFree cardH,?_⟩
  · rw [← Nat.card_eq_fintype_card,← cardH,lrCardV,size,Nat.card_eq_fintype_card,ZMod.card]
  rw [lrLabels,← cardH,← size]
  exact lrBound h₂ H

open Filter Finset SimpleGraph
open scoped Classical Topology

-- Compare the weighted prime sums at the two endpoints after dividing
-- both by the same parameter x. The strict inequality forces a new term.
theorem lrPrimeWindow (k : ℕ) (hk : 1 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, ∃ q : ℕ, Nat.Prime q ∧ k ∣ q-1 ∧ a*x < q ∧ (q : ℝ) ≤ b*x := by
  let : NeZero k := ⟨by omega⟩
  let S := fun y : ℝ => {p ∈ Ioc 0 ⌊y⌋₊ | Nat.Prime p ∧ p ≡ 1 [MOD k]}
  let W := fun y : ℝ => ∑ p ∈ S y, Real.log p
  have lim : Tendsto (fun y : ℝ => W y / y) atTop (𝓝 (k.totient : ℝ)⁻¹) :=
    Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (Nat.coprime_one_left k)
  have scaled (c : ℝ) (hc : 0 < c) :
      Tendsto (fun x => W (c*x) / x) atTop (𝓝 ((k.totient : ℝ)⁻¹ * c)) := by
    refine ((lim.comp (tendsto_id.const_mul_atTop hc)).mul_const c).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    change W (c*x) / (c*x) * c = W (c*x) / x
    field_simp
  have tp : 0 < (k.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hk)
  have hb := ha.trans hab
  filter_upwards [(scaled a ha).eventually_lt (scaled b hb)
    (mul_lt_mul_of_pos_left hab (inv_pos.mpr tp)), eventually_gt_atTop (0:ℝ)] with x lt hx
  by_contra! bad
  have eq : S (a*x) = S (b*x) := by
    ext q
    simp only [S, mem_filter, mem_Ioc, Nat.le_floor_iff (mul_pos ha hx).le,
      Nat.le_floor_iff (mul_pos hb hx).le]
    constructor
    · rintro ⟨⟨h₀,h₁⟩,h⟩
      exact ⟨⟨h₀,h₁.trans (mul_le_mul_of_nonneg_right hab.le hx.le)⟩,h⟩
    rintro ⟨⟨h₀,h₁⟩,pr,cong⟩
    have dv := (Nat.modEq_iff_dvd' (show 1 ≤ q by omega)).mp cong.symm
    exact ⟨⟨h₀,le_of_not_gt fun h => (bad q pr dv h).not_ge h₁⟩,pr,cong⟩
  unfold W at lt
  rw [eq] at lt
  exact lt_irrefl _ lt

theorem lrRootCube (z : ℕ) : (z:ℝ)^(3/2:ℝ) = (Real.sqrt z)^3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

-- The lower endpoint a is close enough to sqrt k to meet the requested
-- error. An intermediate endpoint c absorbs the constant loss of 1 + 2k.
theorem lrAsymp (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ q : ℕ, Nat.Prime q ∧ 5 ≤ q ∧ k ∣ q-1 ∧ q*(q-1) ≤ n*k ∧
      ((1/6:ℝ) * (k:ℝ)^(3/2:ℝ) - ε) * (n:ℝ)^(3/2:ℝ) ≤ (((q-1-2*k : ℕ):ℝ)^3)/6 := by
  let b := Real.sqrt k
  have hb : 0 < b := Real.sqrt_pos_of_pos (by exact_mod_cast hk)
  have cont : Tendsto (fun z : ℝ => z^3/6) (𝓝[<] b) (𝓝 (b^3/6)) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    exact (show Continuous (fun z : ℝ => z^3/6) by fun_prop).tendsto b
  obtain ⟨a,ha,h1,h2⟩ := ((cont.eventually_const_lt (sub_lt_self _ he)).and
    (((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Iio b))).eventually_const_lt hb).and
      (eventually_mem_nhdsWithin (a := b) (s := Set.Iio b)))).exists
  change a < b at h2
  change 0 < a at h1
  obtain ⟨c,hac,hcb⟩ := exists_between h2
  have root : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [root.eventually (lrPrimeWindow k hk (h1.trans hac) hcb),
    (root.const_mul_atTop (sub_pos.mpr hac)).eventually_ge_atTop (5 + 2*(k : ℝ))]
    with n ⟨q,qpr,dv,lo,hi⟩ gap
  have ap : 0 ≤ a * Real.sqrt n := mul_nonneg h1.le (Real.sqrt_nonneg _)
  have qbig : (5:ℝ) + 2*k ≤ q := by linarith
  have qnat : 5 + 2*k ≤ q := by exact_mod_cast qbig
  refine ⟨q,qpr,by omega,dv,?_,?_⟩
  · have hu := pow_le_pow_left₀ (Nat.cast_nonneg q) hi 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt (Nat.cast_nonneg n)] at hu
    have le : q^2 ≤ k*n := by exact_mod_cast hu
    rw [mul_comm n k]
    exact le_trans (by rw [sq]; exact Nat.mul_le_mul_left q (Nat.sub_le _ _)) le
  have lhs : a * Real.sqrt n ≤ ((q-1-2*k : ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 2*k ≤ q-1), Nat.cast_sub (by omega : 1 ≤ q)]
    push_cast
    linarith
  rw [lrRootCube k, lrRootCube n]
  calc
    _ = (b^3/6 - ε) * (Real.sqrt n)^3 := by unfold b; ring
    _ ≤ (a^3/6) * (Real.sqrt n)^3 := mul_le_mul_of_nonneg_right ha.le (by positivity)
    _ = (a * Real.sqrt n)^3 / 6 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ ap lhs 3) (by norm_num)



theorem lrLab {A B : Type} [Fintype A] [Fintype B]
    (T : SimpleGraph A) (G : SimpleGraph B) : G.labelledCopyCount T = Nat.card (T.Copy G) := by
  unfold labelledCopyCount
  exact Nat.card_eq_fintype_card.symm

-- Each image of a labelled triangle admits at most the six vertex permutations.
theorem lrUnlabel {V : Type} [Fintype V] (G : SimpleGraph V) (T : SimpleGraph (Fin 3)) :
    G.labelledCopyCount T ≤ 6 * G.copyCount T := by
  rw [lrLab,copyCount_eq_card_image_copyToSubgraph,Nat.card_eq_fintype_card,← card_univ]
  apply card_le_mul_card_image
  intro U hu
  obtain ⟨f,_,rfl⟩ := mem_image.mp hu
  let S := univ.filter (fun g : T.Copy G => g.toSubgraph = f.toSubgraph)
  have pre (g : ↥S) (i) : ∃ j, f j = g.val i := by
    have eq : Set.range (fun k => g.val k) = Set.range (fun k => f k) := by
      simpa [Copy.toSubgraph,Subgraph.map_verts] using
        congrArg Subgraph.verts (mem_filter.mp g.property).2
    show g.val i ∈ Set.range (fun k => f k)
    rw [← eq]
    exact Set.mem_range_self _
  choose a ha using pre
  have inj (g) : Function.Injective (a g) := by
    intro i j e
    exact g.val.injective ((ha g i).symm.trans ((congrArg f e).trans (ha g j)))
  let perm : ↥S → Equiv.Perm (Fin 3) := fun g =>
    Equiv.ofBijective (a g) (Finite.injective_iff_bijective.mp (inj g))
  have mono : Function.Injective perm := by
    intro g h e
    apply Subtype.ext
    apply Copy.ext
    intro i
    have q : a g i = a h i := congrArg (fun p : Equiv.Perm (Fin 3) => p i) e
    rw [← ha,← ha,q]
  have c := Fintype.card_le_of_injective perm mono
  rw [Fintype.card_coe,Fintype.card_perm,Fintype.card_fin] at c
  exact c

theorem lrEmbed {V : Type} [Fintype V] {n t : ℕ} (ht : 2 ≤ t)
    (G : SimpleGraph V) (free : (Bip 2 t).Free G) (le : Fintype.card V ≤ n) :
    (G.labelledCopyCount (Complete 3) : ℝ) ≤ 6 * extremal (Complete 3) (Bip 2 t) n := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin n) by simpa)
  have inc : ∀ x, ∃ y, (Bip 2 t).Adj x y := by
    rintro (x|x)
    · exact ⟨.inr ⟨0,by omega⟩,by simp [Bip]⟩
    exact ⟨.inl 0,by simp [Bip]⟩
  have fr := padIsolated6 inc free e
  let S := {w : ℕ | ∃ H : Gr n, (Bip 2 t).Free H ∧ H.copyCount (Complete 3) = w}
  have ub : BddAbove S := by
    have sub : S ⊆ Set.range (fun H : Gr n => H.copyCount (Complete 3)) := by
      rintro _ ⟨H,_,rfl⟩
      exact ⟨H,rfl⟩
    exact ((Set.finite_range _).subset sub).bddAbove
  have mx := le_csSup ub (show (G.map e).copyCount (Complete 3) ∈ S from ⟨_,fr,rfl⟩)
  let a : G.Copy (G.map e) := ⟨⟨e,fun {i j} h =>
      (map_adj e _ _ _).mpr ⟨i,j,h,rfl,rfl⟩⟩,e.injective⟩
  have inj : Function.Injective (fun f : (Complete 3).Copy G => a.comp f) := by
    intro f g eq
    exact Copy.ext fun i => a.injective (congrArg (fun z => z i) eq)
  have cnt : G.labelledCopyCount (Complete 3) ≤ (G.map e).labelledCopyCount (Complete 3) :=
    by rw [lrLab,lrLab]; exact Nat.card_le_card_of_injective _ inj
  unfold extremal
  exact_mod_cast (cnt.trans (lrUnlabel _ _)).trans (Nat.mul_le_mul_left 6 mx)


theorem prove_claim_16 : Audit.A7734.claim_16 := by
  intro t ht
  let k := t-1
  have hk : 1 ≤ k := by omega
  have kt : k+1 = t := by omega
  have ek : (t:ℝ) - 1 = (k:ℝ) := by
    unfold k
    rw [Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one]
  constructor
  · intro ε he
    let B := ((t:ℝ)-1)^(3/2:ℝ)
    have bt : 0 < B := Real.rpow_pos_of_pos (by rw [ek]; exact_mod_cast (by omega : 0 < k)) _
    filter_upwards [lrMainBound 3 2 t (by decide) (by decide) ht (ε/B) (div_pos he bt)] with n h
    have va : lost 3 2 = (3/2:ℝ) := by norm_num [lost,Nat.choose]
    have vb : powerK 3 2 = (3/2:ℝ) := by norm_num [powerK,va]
    rw [vb,va,show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial],add_mul,
      div_mul_cancel₀ _ bt.ne'] at h
    exact h
  intro ε he
  rw [ek]
  filter_upwards [lrAsymp k hk ε he] with n hn
  obtain ⟨q,prime,big,dv,room,est⟩ := hn
  let _ : Fact (Nat.Prime q) := ⟨prime⟩
  obtain ⟨V,f,G,card,free,count⟩ := lrConstruct big hk dv
  have space : Fintype.card V ≤ n :=
    Nat.le_of_mul_le_mul_right (card.le.trans room) hk
  rw [kt] at free
  have a := lrEmbed ht G free space
  have b : (((q-1-2*k : ℕ) : ℝ)^3) ≤ (G.labelledCopyCount (Complete 3) : ℝ) := by
    exact_mod_cast count
  exact est.trans ((div_le_iff₀' (by norm_num : (0:ℝ) < 6)).mpr (b.trans a))

end Sub.S11118
