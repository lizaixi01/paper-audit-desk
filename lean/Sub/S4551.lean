import Mathlib
import Audit.A4337
import Audit.A4337s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4551

open scoped Classical

def consFun (n : ℕ) (b : Bool) (f : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i => Fin.cases b f i

@[simp] theorem consFun_zero (n : ℕ) (b : Bool) (f : Fin n → Bool) :
    consFun n b f 0 = b := rfl

@[simp] theorem consFun_succ (n : ℕ) (b : Bool) (f : Fin n → Bool) (i : Fin n) :
    consFun n b f i.succ = f i := rfl

def tailFun {n : ℕ} (f : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => f i.succ

@[simp] theorem tailFun_consFun (n : ℕ) (b : Bool) (f : Fin n → Bool) :
    tailFun (consFun n b f) = f := by
  funext i
  rfl

def cubeToFun : (n : ℕ) → Audit.A4337.CubeVerts n → (Fin n → Bool)
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, x => consFun n x.2 (cubeToFun n x.1)

def cubeFromFun : (n : ℕ) → (Fin n → Bool) → Audit.A4337.CubeVerts n
  | 0, _ => ()
  | n + 1, f => (cubeFromFun n (tailFun f), f 0)

theorem cubeFrom_to (n : ℕ) : ∀ x : Audit.A4337.CubeVerts n,
    cubeFromFun n (cubeToFun n x) = x := by
  induction n with
  | zero => intro x; cases x; rfl
  | succ n ih =>
    rintro ⟨v, b⟩
    simp only [cubeFromFun, cubeToFun, tailFun_consFun, consFun_zero]
    rw [ih v]

theorem cubeTo_from (n : ℕ) : ∀ f : Fin n → Bool,
    cubeToFun n (cubeFromFun n f) = f := by
  induction n with
  | zero =>
    intro f; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro f; funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; exact congrFun (ih (tailFun f)) j

def cubeEquiv (n : ℕ) : Audit.A4337.CubeVerts n ≃ (Fin n → Bool) where
  toFun := cubeToFun n
  invFun := cubeFromFun n
  left_inv := cubeFrom_to n
  right_inv := cubeTo_from n

@[simp] theorem cubeEquiv_apply (n : ℕ) (x : Audit.A4337.CubeVerts n) :
    cubeEquiv n x = cubeToFun n x := rfl

theorem cubeAdj_symm {n : ℕ} {x y : Fin n → Bool}
    (h : Audit.A4337s15.cubeAdj (n := n) x y) :
    Audit.A4337s15.cubeAdj y x := by
  rcases h with ⟨i, hne, hall⟩
  exact ⟨i, Ne.symm hne, fun j hj => (hall j hj).symm⟩

theorem cubeAdj_irrefl {n : ℕ} (x : Fin n → Bool) :
    ¬ Audit.A4337s15.cubeAdj (n := n) x x := by
  rintro ⟨i, hne, _⟩
  exact hne rfl

theorem cube_iff (n : ℕ) (x y : Audit.A4337.CubeVerts n) :
    Audit.A4337.Cube n x y ↔
      Audit.A4337s15.cubeAdj (n := n) (cubeToFun n x) (cubeToFun n y) := by
  induction n with
  | zero =>
    constructor
    · intro h; exact False.elim h
    · rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ n ih =>
    rcases x with ⟨v, b⟩
    rcases y with ⟨w, d⟩
    change Audit.A4337.Prism (Audit.A4337.Cube n) (v, b) (w, d) ↔ _
    unfold Audit.A4337.Prism Audit.A4337s15.cubeAdj
    constructor
    · rintro (⟨hvw, hbd⟩ | ⟨hbd, hvw⟩)
      · subst hvw
        refine ⟨0, ?_, ?_⟩
        · simp only [cubeToFun, consFun_zero]
          exact hbd
        · intro j hj
          cases j using Fin.cases with
          | zero => exact absurd rfl hj
          | succ k => simp only [cubeToFun, consFun_succ]
      · subst hbd
        obtain ⟨i, hne, hall⟩ := (ih v w).mp hvw
        refine ⟨i.succ, ?_, ?_⟩
        · simp only [cubeToFun, consFun_succ, tailFun]
          exact hne
        · intro j hj
          cases j using Fin.cases with
          | zero => simp only [cubeToFun, consFun_zero]
          | succ k =>
            simp only [cubeToFun, consFun_succ]
            exact hall k (fun hk => hj (congrArg Fin.succ hk))
    · rintro ⟨i, hne, hall⟩
      cases i using Fin.cases with
      | zero =>
        left
        constructor
        · have hv : cubeToFun n v = cubeToFun n w := by
            funext k
            have hk := hall k.succ (by simp)
            simpa only [cubeToFun, consFun_succ, tailFun] using hk
          exact (cubeFrom_to n v).symm.trans ((congrArg (cubeFromFun n) hv).trans (cubeFrom_to n w))
        · simp only [cubeToFun, consFun_zero] at hne
          exact hne
      | succ k =>
        right
        constructor
        · have h0 := hall 0 (Fin.succ_ne_zero k).symm
          simpa only [cubeToFun, consFun_zero] using h0
        · have hnek : cubeToFun n v k ≠ cubeToFun n w k := by
            simpa only [cubeToFun, consFun_succ, tailFun] using hne
          apply (ih v w).mpr
          refine ⟨k, hnek, ?_⟩
          intro j hj
          have h := hall j.succ (fun he => hj (Fin.succ_injective _ he))
          simpa only [cubeToFun, consFun_succ, tailFun] using h

noncomputable def vertsFinset (n : ℕ) (D : List (Audit.A4337.CubeVerts n)) :
    Finset (Fin n → Bool) :=
  D.toFinset.image (cubeEquiv n)

noncomputable def funcList (n : ℕ) (S : Finset (Fin n → Bool)) : List (Audit.A4337.CubeVerts n) :=
  S.toList.map (cubeEquiv n).symm

theorem mem_vertsFinset (n : ℕ) {D : List (Audit.A4337.CubeVerts n)}
    {w : Fin n → Bool} :
    w ∈ vertsFinset n D ↔ ∃ v ∈ D, cubeEquiv n v = w := by
  simp [vertsFinset]

theorem card_vertsFinset (n : ℕ) {D : List (Audit.A4337.CubeVerts n)}
    (h : D.Nodup) : (vertsFinset n D).card = D.length := by
  unfold vertsFinset
  rw [Finset.card_image_of_injective _ (cubeEquiv n).injective]
  exact List.toFinset_card_of_nodup h

theorem mem_funcList (n : ℕ) {S : Finset (Fin n → Bool)}
    {v : Audit.A4337.CubeVerts n} :
    v ∈ funcList n S ↔ cubeEquiv n v ∈ S := by
  unfold funcList
  rw [List.mem_map]
  constructor
  · rintro ⟨w, hw, hvw⟩
    rw [Finset.mem_toList] at hw
    have hwv : w = cubeEquiv n v := by
      rw [← hvw]
      exact ((cubeEquiv n).apply_symm_apply w).symm
    rwa [hwv] at hw
  · intro hv
    exact ⟨cubeEquiv n v, by rwa [Finset.mem_toList], (cubeEquiv n).symm_apply_apply v⟩

theorem nodup_funcList (n : ℕ) (S : Finset (Fin n → Bool)) :
    (funcList n S).Nodup := by
  unfold funcList
  exact (Finset.nodup_toList S).map (cubeEquiv n).symm.injective

theorem length_funcList (n : ℕ) (S : Finset (Fin n → Bool)) :
    (funcList n S).length = S.card := by
  simp [funcList]


theorem isTDom_of_list (n : ℕ) {D : List (Audit.A4337.CubeVerts n)}
    (h : Audit.A4337.TotalDominates (Audit.A4337.Cube n) D) :
    Audit.A4337s15.IsTDom (Audit.A4337s15.cubeAdj (n := n)) (vertsFinset n D) := by
  intro w
  rcases h ((cubeEquiv n).symm w) with ⟨u, hu, huv⟩
  refine ⟨cubeEquiv n u, (mem_vertsFinset n).mpr ⟨u, hu, rfl⟩, ?_⟩
  have h1 := (cube_iff n ((cubeEquiv n).symm w) u).mp huv
  have hw : cubeToFun n ((cubeEquiv n).symm w) = w := cubeTo_from n w
  have h2 : Audit.A4337s15.cubeAdj (cubeToFun n u) w := by
    rw [hw] at h1
    exact cubeAdj_symm h1
  simpa only [cubeEquiv_apply] using h2

theorem totalDominates_of_finset (n : ℕ) {S : Finset (Fin n → Bool)}
    (h : Audit.A4337s15.IsTDom (Audit.A4337s15.cubeAdj (n := n)) S) :
    Audit.A4337.TotalDominates (Audit.A4337.Cube n) (funcList n S) := by
  intro v
  rcases h (cubeEquiv n v) with ⟨y, hyS, hyv⟩
  refine ⟨(cubeEquiv n).symm y, ?_, ?_⟩
  · apply (mem_funcList n).mpr
    simpa only [Equiv.apply_symm_apply] using hyS
  · have hsym : Audit.A4337s15.cubeAdj (cubeEquiv n v) y := cubeAdj_symm hyv
    rw [cubeEquiv_apply] at hsym
    have hcv : cubeToFun n ((cubeEquiv n).symm y) = y := cubeTo_from n y
    have hc := (cube_iff n v ((cubeEquiv n).symm y)).mpr (by simpa only [hcv] using hsym)
    simpa only [cubeEquiv_apply, hcv] using hc


theorem cube_symm (n : ℕ) {x y : Audit.A4337.CubeVerts n}
    (h : Audit.A4337.Cube n x y) : Audit.A4337.Cube n y x := by
  exact (cube_iff n y x).mpr (cubeAdj_symm ((cube_iff n x y).mp h))

theorem isPaired_of_list (n : ℕ) {D : List (Audit.A4337.CubeVerts n)}
    (h : Audit.A4337.Paired (Audit.A4337.Cube n) D) :
    Audit.A4337s15.IsPaired (Audit.A4337s15.cubeAdj (n := n)) (vertsFinset n D) := by
  obtain ⟨htot, f, hf⟩ := h
  let m : (Fin n → Bool) → (Fin n → Bool) :=
    fun w => cubeEquiv n (f ((cubeEquiv n).symm w))
  have hmadj : ∀ v ∈ D, Audit.A4337s15.cubeAdj (cubeEquiv n v) (m (cubeEquiv n v)) := by
    intro v hv
    have hcv : (cubeEquiv n).symm (cubeToFun n v) = v := cubeFrom_to n v
    have h1 := (cube_iff n v (f v)).mp (hf v hv).2.1
    simpa only [m, cubeEquiv_apply, hcv] using h1
  have hminv : ∀ v ∈ D, m (m (cubeEquiv n v)) = cubeEquiv n v := by
    intro v hv
    have hcv : (cubeEquiv n).symm (cubeEquiv n v) = v := (cubeEquiv n).symm_apply_apply v
    simp only [m, Equiv.symm_apply_apply, hcv, (hf v hv).2.2]
  refine ⟨isTDom_of_list n htot, m, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases (mem_vertsFinset n).mp hw with ⟨v, hv, rfl⟩
    exact (mem_vertsFinset n).mpr ⟨f v, (hf v hv).1, by
      have hcv : (cubeEquiv n).symm (cubeEquiv n v) = v := (cubeEquiv n).symm_apply_apply v
      simp only [m, hcv]⟩
  · intro w hw
    rcases (mem_vertsFinset n).mp hw with ⟨v, hv, rfl⟩
    exact hmadj v hv
  · intro w hw
    rcases (mem_vertsFinset n).mp hw with ⟨v, hv, rfl⟩
    exact hminv v hv
  · intro w hw
    rcases (mem_vertsFinset n).mp hw with ⟨v, hv, rfl⟩
    have hadj := hmadj v hv
    intro heq
    rw [heq] at hadj
    exact cubeAdj_irrefl _ hadj

theorem paired_of_finset (n : ℕ) {S : Finset (Fin n → Bool)}
    (h : Audit.A4337s15.IsPaired (Audit.A4337s15.cubeAdj (n := n)) S) :
    Audit.A4337.Paired (Audit.A4337.Cube n) (funcList n S) := by
  obtain ⟨htot, m, hmS, hmAdj, hmInv, hmNe⟩ := h
  let f : Audit.A4337.CubeVerts n → Audit.A4337.CubeVerts n :=
    fun v => (cubeEquiv n).symm (m (cubeEquiv n v))
  refine ⟨totalDominates_of_finset n htot, f, ?_⟩
  intro v hv
  have hvS : cubeEquiv n v ∈ S := (mem_funcList n).mp hv
  have hmember : f v ∈ funcList n S := by
    apply (mem_funcList n).mpr
    simpa only [f, Equiv.apply_symm_apply] using hmS (cubeEquiv n v) hvS
  have hadj : Audit.A4337.Cube n v (f v) := by
    apply (cube_iff n v (f v)).mpr
    have hcv : cubeToFun n (f v) = m (cubeEquiv n v) := cubeTo_from n (m (cubeEquiv n v))
    rw [hcv]
    simpa only [cubeEquiv_apply] using hmAdj (cubeEquiv n v) hvS
  have hinv : f (f v) = v := by
    simp only [f, Equiv.apply_symm_apply]
    rw [hmInv (cubeEquiv n v) hvS]
    exact (cubeEquiv n).symm_apply_apply v
  exact ⟨hmember, hadj, hinv⟩

theorem isRestrained_of_list (n : ℕ) {D : List (Audit.A4337.CubeVerts n)}
    (h : Audit.A4337.Restrained (Audit.A4337.Cube n) D) :
    Audit.A4337s15.IsRestrained (Audit.A4337s15.cubeAdj (n := n)) (vertsFinset n D) := by
  refine ⟨isTDom_of_list n h.1, ?_⟩
  intro w hw
  have hv : (cubeEquiv n).symm w ∉ D := by
    intro hvD
    apply hw
    exact (mem_vertsFinset n).mpr ⟨(cubeEquiv n).symm w, hvD, (cubeEquiv n).apply_symm_apply w⟩
  rcases h.2 ((cubeEquiv n).symm w) hv with ⟨z, hz, hG⟩
  refine ⟨cubeEquiv n z, ?_, ?_⟩
  · intro hzS
    rcases (mem_vertsFinset n).mp hzS with ⟨v, hvD, hevz⟩
    have hvz : v = z := (cubeEquiv n).injective hevz
    exact hz (hvz ▸ hvD)
  · have hadj := (cube_iff n ((cubeEquiv n).symm w) z).mp hG
    have hwv : cubeToFun n ((cubeEquiv n).symm w) = w := cubeTo_from n w
    have hadj2 : Audit.A4337s15.cubeAdj (n := n) w (cubeToFun n z) := by
      rwa [hwv] at hadj
    simpa only [cubeEquiv_apply] using cubeAdj_symm hadj2

theorem restrained_of_finset (n : ℕ) {S : Finset (Fin n → Bool)}
    (h : Audit.A4337s15.IsRestrained (Audit.A4337s15.cubeAdj (n := n)) S) :
    Audit.A4337.Restrained (Audit.A4337.Cube n) (funcList n S) := by
  refine ⟨totalDominates_of_finset n h.1, ?_⟩
  intro v hv
  have hvS : cubeEquiv n v ∉ S := by
    intro hs
    exact hv ((mem_funcList n).mpr hs)
  rcases h.2 (cubeEquiv n v) hvS with ⟨u, huS, hadj⟩
  refine ⟨(cubeEquiv n).symm u, ?_, ?_⟩
  · intro hw
    have hwS : cubeEquiv n ((cubeEquiv n).symm u) ∈ S := (mem_funcList n).mp hw
    rw [(cubeEquiv n).apply_symm_apply u] at hwS
    exact huS hwS
  · apply (cube_iff n v ((cubeEquiv n).symm u)).mpr
    have hcu : cubeToFun n ((cubeEquiv n).symm u) = u := cubeTo_from n u
    rw [hcu]
    simpa only [cubeEquiv_apply] using cubeAdj_symm hadj

def flipAt {n : ℕ} (i : Fin n) (w : Fin n → Bool) : Fin n → Bool :=
  fun j => if j = i then !(w j) else w j

theorem cubeAdj_flipAt {n : ℕ} (i : Fin n) (w : Fin n → Bool) :
    Audit.A4337s15.cubeAdj (n := n) (flipAt i w) w := by
  refine ⟨i, ?_, ?_⟩
  · simp only [flipAt, ↓reduceIte]
    cases w i <;> decide
  · intro j hj
    simp only [flipAt, hj, ↓reduceIte]

theorem flipAt_invol {n : ℕ} (i : Fin n) (w : Fin n → Bool) :
    flipAt i (flipAt i w) = w := by
  funext j
  by_cases h : j = i <;> simp [flipAt, h]

theorem flipAt_ne {n : ℕ} (i : Fin n) (w : Fin n → Bool) : flipAt i w ≠ w := by
  intro h
  have hi := congrFun h i
  simp only [flipAt, ↓reduceIte] at hi
  cases w i <;> simp at hi

theorem univ_isTDom {n : ℕ} (hn : 1 ≤ n) :
    Audit.A4337s15.IsTDom (Audit.A4337s15.cubeAdj (n := n)) Finset.univ := by
  let i : Fin n := ⟨0, by omega⟩
  intro w
  exact ⟨flipAt i w, Finset.mem_univ _, cubeAdj_flipAt i w⟩

theorem univ_isPaired {n : ℕ} (hn : 1 ≤ n) :
    Audit.A4337s15.IsPaired (Audit.A4337s15.cubeAdj (n := n)) Finset.univ := by
  let i : Fin n := ⟨0, by omega⟩
  refine ⟨univ_isTDom hn, flipAt i, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact Finset.mem_univ _
  · intro v hv
    exact cubeAdj_symm (cubeAdj_flipAt i v)
  · intro v hv
    exact flipAt_invol i v
  · intro v hv
    exact flipAt_ne i v

theorem univ_isRestrained {n : ℕ} (hn : 1 ≤ n) :
    Audit.A4337s15.IsRestrained (Audit.A4337s15.cubeAdj (n := n)) Finset.univ := by
  refine ⟨univ_isTDom hn, ?_⟩
  intro v hv
  exact False.elim (hv (Finset.mem_univ v))

theorem sInf_card_eq_of_minimum (n : ℕ)
    {P : List (Audit.A4337.CubeVerts n) → Prop}
    {Q : Finset (Fin n → Bool) → Prop} {m : ℕ}
    (hF : ∀ D, P D → Q (vertsFinset n D))
    (hB : ∀ S, Q S → P (funcList n S))
    (h : Audit.A4337.MinimumSize P m) :
    sInf {k : ℕ | ∃ S : Finset (Fin n → Bool), Q S ∧ S.card = k} = m := by
  have hm : m ∈ {k : ℕ | ∃ S : Finset (Fin n → Bool), Q S ∧ S.card = k} := by
    obtain ⟨D, hnd, hP, hlen⟩ := h.1
    exact ⟨vertsFinset n D, hF D hP, by rw [card_vertsFinset n hnd, hlen]⟩
  apply Nat.le_antisymm
  · exact Nat.sInf_le hm
  · have hmem := Nat.sInf_mem (s := {k : ℕ | ∃ S : Finset (Fin n → Bool), Q S ∧ S.card = k}) ⟨m, hm⟩
    rcases hmem with ⟨S, hQS, hcard⟩
    have hlow := h.2 (funcList n S) (nodup_funcList n S) (hB S hQS)
    rw [length_funcList] at hlow
    omega

theorem minimum_of_sInf_card_eq (n : ℕ)
    {P : List (Audit.A4337.CubeVerts n) → Prop}
    {Q : Finset (Fin n → Bool) → Prop} {m : ℕ}
    (hF : ∀ D, P D → Q (vertsFinset n D))
    (hB : ∀ S, Q S → P (funcList n S))
    (hne : ({k : ℕ | ∃ S : Finset (Fin n → Bool), Q S ∧ S.card = k} : Set ℕ).Nonempty)
    (hg : sInf {k : ℕ | ∃ S : Finset (Fin n → Bool), Q S ∧ S.card = k} = m) :
    Audit.A4337.MinimumSize P m := by
  have hmem := Nat.sInf_mem (s := {k : ℕ | ∃ S : Finset (Fin n → Bool), Q S ∧ S.card = k}) hne
  rw [hg] at hmem
  rcases hmem with ⟨S, hQS, hcard⟩
  refine ⟨⟨funcList n S, nodup_funcList n S, hB S hQS, ?_⟩, ?_⟩
  · rw [length_funcList]
    exact hcard
  · intro D hnd hPD
    have hmemD : (vertsFinset n D).card ∈ {k : ℕ | ∃ S : Finset (Fin n → Bool), Q S ∧ S.card = k} :=
      ⟨vertsFinset n D, hF D hPD, rfl⟩
    have hle := Nat.sInf_le hmemD
    rw [hg, card_vertsFinset n hnd] at hle
    exact hle

theorem gammaT_eq_of_minimum {n m : ℕ}
    (h : Audit.A4337.MinimumSize (Audit.A4337.TotalDominates (Audit.A4337.Cube n)) m) :
    Audit.A4337s15.gammaT (Audit.A4337s15.cubeAdj (n := n)) = m := by
  unfold Audit.A4337s15.gammaT
  exact sInf_card_eq_of_minimum n
    (fun D hD => isTDom_of_list n hD)
    (fun S hS => totalDominates_of_finset n hS) h

theorem minimum_of_gammaT_eq {n m : ℕ} (hn : 1 ≤ n)
    (hg : Audit.A4337s15.gammaT (Audit.A4337s15.cubeAdj (n := n)) = m) :
    Audit.A4337.MinimumSize (Audit.A4337.TotalDominates (Audit.A4337.Cube n)) m := by
  unfold Audit.A4337s15.gammaT at hg
  exact minimum_of_sInf_card_eq n
    (fun D hD => isTDom_of_list n hD)
    (fun S hS => totalDominates_of_finset n hS)
    ⟨(Finset.univ : Finset (Fin n → Bool)).card, Finset.univ, univ_isTDom hn, rfl⟩ hg

theorem gammaPR_eq_of_minimum {n m : ℕ}
    (h : Audit.A4337.MinimumSize (Audit.A4337.Paired (Audit.A4337.Cube n)) m) :
    Audit.A4337s15.gammaPR (Audit.A4337s15.cubeAdj (n := n)) = m := by
  unfold Audit.A4337s15.gammaPR
  exact sInf_card_eq_of_minimum n
    (fun D hD => isPaired_of_list n hD)
    (fun S hS => paired_of_finset n hS) h

theorem minimum_of_gammaPR_eq {n m : ℕ} (hn : 1 ≤ n)
    (hg : Audit.A4337s15.gammaPR (Audit.A4337s15.cubeAdj (n := n)) = m) :
    Audit.A4337.MinimumSize (Audit.A4337.Paired (Audit.A4337.Cube n)) m := by
  unfold Audit.A4337s15.gammaPR at hg
  exact minimum_of_sInf_card_eq n
    (fun D hD => isPaired_of_list n hD)
    (fun S hS => paired_of_finset n hS)
    ⟨(Finset.univ : Finset (Fin n → Bool)).card, Finset.univ, univ_isPaired hn, rfl⟩ hg

theorem gammaTR_eq_of_minimum {n m : ℕ}
    (h : Audit.A4337.MinimumSize (Audit.A4337.Restrained (Audit.A4337.Cube n)) m) :
    Audit.A4337s15.gammaTR (Audit.A4337s15.cubeAdj (n := n)) = m := by
  unfold Audit.A4337s15.gammaTR
  exact sInf_card_eq_of_minimum n
    (fun D hD => isRestrained_of_list n hD)
    (fun S hS => restrained_of_finset n hS) h

theorem minimum_of_gammaTR_eq {n m : ℕ} (hn : 1 ≤ n)
    (hg : Audit.A4337s15.gammaTR (Audit.A4337s15.cubeAdj (n := n)) = m) :
    Audit.A4337.MinimumSize (Audit.A4337.Restrained (Audit.A4337.Cube n)) m := by
  unfold Audit.A4337s15.gammaTR at hg
  exact minimum_of_sInf_card_eq n
    (fun D hD => isRestrained_of_list n hD)
    (fun S hS => restrained_of_finset n hS)
    ⟨(Finset.univ : Finset (Fin n → Bool)).card, Finset.univ, univ_isRestrained hn, rfl⟩ hg

theorem exists_minimumSize_dominates_cube (n : ℕ) :
    ∃ g : ℕ, Audit.A4337.MinimumSize (Audit.A4337.Dominates (Audit.A4337.Cube n)) g := by
  classical
  let s : Set ℕ := {k : ℕ | ∃ D : List (Audit.A4337.CubeVerts n),
    D.Nodup ∧ Audit.A4337.Dominates (Audit.A4337.Cube n) D ∧ D.length = k}
  let D0 : List (Audit.A4337.CubeVerts n) := funcList n Finset.univ
  have hD0nd : D0.Nodup := nodup_funcList n Finset.univ
  have hD0dom : Audit.A4337.Dominates (Audit.A4337.Cube n) D0 := by
    intro v
    exact Or.inl ((mem_funcList n).mpr (Finset.mem_univ (cubeEquiv n v)))
  have hne : s.Nonempty := ⟨D0.length, D0, hD0nd, hD0dom, rfl⟩
  refine ⟨sInf s, ?_, ?_⟩
  · have hm := Nat.sInf_mem hne
    rcases hm with ⟨D, hnd, hdom, hlen⟩
    exact ⟨D, hnd, hdom, hlen⟩
  · intro E hnd hdom
    exact Nat.sInf_le ⟨E, hnd, hdom, rfl⟩

theorem isDom_of_list (n : ℕ) {D : List (Audit.A4337.CubeVerts n)}
    (h : Audit.A4337.Dominates (Audit.A4337.Cube n) D) :
    Audit.A4337s15.IsDom (Audit.A4337s15.cubeAdj (n := n)) (vertsFinset n D) := by
  intro w
  rcases h ((cubeEquiv n).symm w) with hw | ⟨u, hu, huv⟩
  · left
    exact (mem_vertsFinset n).mpr ⟨(cubeEquiv n).symm w, hw, (cubeEquiv n).apply_symm_apply w⟩
  · right
    refine ⟨cubeEquiv n u, (mem_vertsFinset n).mpr ⟨u, hu, rfl⟩, ?_⟩
    have h1 := (cube_iff n ((cubeEquiv n).symm w) u).mp huv
    have hw : cubeToFun n ((cubeEquiv n).symm w) = w := cubeTo_from n w
    have h2 : Audit.A4337s15.cubeAdj (cubeToFun n u) w := by
      rw [hw] at h1
      exact cubeAdj_symm h1
    simpa only [cubeEquiv_apply] using h2

theorem dominates_of_finset (n : ℕ) {S : Finset (Fin n → Bool)}
    (h : Audit.A4337s15.IsDom (Audit.A4337s15.cubeAdj (n := n)) S) :
    Audit.A4337.Dominates (Audit.A4337.Cube n) (funcList n S) := by
  intro v
  rcases h (cubeEquiv n v) with hv | ⟨y, hyS, hyv⟩
  · left
    exact (mem_funcList n).mpr hv
  · right
    refine ⟨(cubeEquiv n).symm y, ?_, ?_⟩
    · apply (mem_funcList n).mpr
      simpa only [Equiv.apply_symm_apply] using hyS
    · have hsym : Audit.A4337s15.cubeAdj (cubeEquiv n v) y := cubeAdj_symm hyv
      rw [cubeEquiv_apply] at hsym
      have hcv : cubeToFun n ((cubeEquiv n).symm y) = y := cubeTo_from n y
      have hc := (cube_iff n v ((cubeEquiv n).symm y)).mpr (by simpa only [hcv] using hsym)
      simpa only [cubeEquiv_apply, hcv] using hc

theorem gamma_eq_of_minimum {n m : ℕ}
    (h : Audit.A4337.MinimumSize (Audit.A4337.Dominates (Audit.A4337.Cube n)) m) :
    Audit.A4337s15.gamma (Audit.A4337s15.cubeAdj (n := n)) = m := by
  unfold Audit.A4337s15.gamma
  exact sInf_card_eq_of_minimum n
    (fun D hD => isDom_of_list n hD)
    (fun S hS => dominates_of_finset n hS) h

theorem minimum_of_gamma_eq {n m : ℕ}
    (hg : Audit.A4337s15.gamma (Audit.A4337s15.cubeAdj (n := n)) = m) :
    Audit.A4337.MinimumSize (Audit.A4337.Dominates (Audit.A4337.Cube n)) m := by
  unfold Audit.A4337s15.gamma at hg
  exact minimum_of_sInf_card_eq n
    (fun D hD => isDom_of_list n hD)
    (fun S hS => dominates_of_finset n hS)
    ⟨(Finset.univ : Finset (Fin n → Bool)).card, Finset.univ, (fun w => Or.inl (Finset.mem_univ w)), rfl⟩ hg

theorem solution : Audit.A4337.claim_15 ↔ Audit.A4337s15.claim_1 := by
  constructor
  · intro h k hk
    obtain ⟨h1, h2⟩ := h k hk
    exact ⟨gamma_eq_of_minimum h1, gamma_eq_of_minimum h2⟩
  · intro h k hk
    obtain ⟨h1, h2⟩ := h k hk
    exact ⟨minimum_of_gamma_eq h1, minimum_of_gamma_eq h2⟩

end Sub.S4551
