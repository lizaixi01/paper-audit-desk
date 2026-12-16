import Mathlib
import Audit.A4346
import Audit.A4346s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4557

open Finset
open scoped symmDiff
open Audit.A4346 Audit.A4346s10

def toBool (n : ℕ) (A : Cube n) : paVertex n := fun i => decide (i ∈ A)
def toCube (n : ℕ) (x : paVertex n) : Cube n := Finset.univ.filter (fun i => x i = true)

lemma toCube_toBool (n : ℕ) (A : Cube n) : toCube n (toBool n A) = A := by
  ext i; simp [toCube, toBool]

lemma toBool_toCube (n : ℕ) (x : paVertex n) : toBool n (toCube n x) = x := by
  funext i; cases h : x i <;> simp [toBool, toCube, h]

lemma toBool_injective (n : ℕ) : Function.Injective (toBool n) := by
  intro a b h
  rw [← toCube_toBool n a, ← toCube_toBool n b, h]

lemma toCube_injective (n : ℕ) : Function.Injective (toCube n) := by
  intro a b h
  have hh := congrArg (toBool n) h
  simpa [toBool_toCube] using hh

lemma image_toBool_toCube (n : ℕ) (V : Finset (paVertex n)) :
    (V.image (fun a : paVertex n => toCube n a)).image (fun y : Cube n => toBool n y) = V := by
  rw [Finset.image_image]
  have hcomp : ((fun y : Cube n => toBool n y) ∘ (fun a : paVertex n => toCube n a)) = id := by
    funext a
    exact toBool_toCube n a
  rw [hcomp, Finset.image_id]

lemma image_toCube_toBool (n : ℕ) (V : Fam n) :
    (V.image (fun y : Cube n => toBool n y)).image (fun a : paVertex n => toCube n a) = V := by
  rw [Finset.image_image]
  have hcomp : ((fun a : paVertex n => toCube n a) ∘ (fun y : Cube n => toBool n y)) = id := by
    funext y
    exact toCube_toBool n y
  rw [hcomp, Finset.image_id]

lemma toggle_toBool (n : ℕ) (i : Fin n) (A : Cube n) :
    toBool n (toggle i A) = paFlip n i (toBool n A) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [toBool, paFlip, toggle, Finset.mem_symmDiff]
  · simp [toBool, paFlip, toggle, Finset.mem_symmDiff, h]

lemma toCube_paFlip (n : ℕ) (i : Fin n) (x : paVertex n) :
    toCube n (paFlip n i x) = toggle i (toCube n x) := by
  have h : paFlip n i x = toBool n (toggle i (toCube n x)) := by
    rw [toggle_toBool n i (toCube n x), toBool_toCube]
  rw [h, toCube_toBool]

lemma paFlip_flip (n : ℕ) (i : Fin n) (x : paVertex n) :
    paFlip n i (paFlip n i x) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [paFlip]
  · simp [paFlip, h]

lemma forward10 (n : ℕ) (V : Fam n) :
    (∃ x ∈ V, Spans V x) → ∃ C : Finset (paVertex n), paIsComponent n (V.image (fun y => toBool n y)) C ∧
      ∀ i : Fin n, ∃ x ∈ C, x i = false ∧ paFlip n i x ∈ C := by
  classical
  rintro ⟨x0, hx0, hsp⟩
  let VP : Finset (paVertex n) := V.image (fun y => toBool n y)
  have memVP : ∀ z : paVertex n, z ∈ VP ↔ toCube n z ∈ V := by
    intro z
    constructor
    · intro hz
      rw [Finset.mem_image] at hz
      obtain ⟨y, hy, hyz⟩ := hz
      rw [← hyz, toCube_toBool]
      exact hy
    · intro hz
      rw [Finset.mem_image]
      exact ⟨toCube n z, hz, toBool_toCube n z⟩
  have toV : ∀ {z : paVertex n}, z ∈ VP → toCube n z ∈ V := by
    intro z hz
    exact (memVP z).mp hz
  let C : Finset (paVertex n) := Finset.univ.filter (fun z => Reach V x0 (toCube n z))
  have memC : ∀ {y : Cube n}, Reach V x0 y → toBool n y ∈ C := by
    intro y hy
    simp [C, toCube_toBool, hy]
  have hCV : C ⊆ VP := by
    intro z hz
    rw [memVP]
    have hzreach : Reach V x0 (toCube n z) := (Finset.mem_filter.mp hz).2
    exact Reach.mem hzreach
  let R : paVertex n → paVertex n → Prop := fun a b => paAdj n a b ∧ a ∈ C ∧ b ∈ C
  have path_of_reach : ∀ {y : Cube n} (hy : Reach V x0 y),
      Relation.ReflTransGen R (toBool n x0) (toBool n y) := by
    intro y hy
    induction hy with
    | start _ => exact Relation.ReflTransGen.refl
    | step i hreach hmem ih =>
        exact ih.tail ⟨⟨i, toggle_toBool n i _⟩, memC hreach, memC (Reach.step i hreach hmem)⟩
  have symmR : ∀ {a b : paVertex n}, R a b → R b a := by
    rintro a b ⟨⟨i, hb⟩, ha, hbb⟩
    refine ⟨⟨i, ?_⟩, hbb, ha⟩
    rw [hb, paFlip_flip]
  have symmPath : ∀ {a b : paVertex n}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro a b hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.head (symmR hbc)
  have hconn : paConnected n C := by
    refine ⟨⟨toBool n x0, memC (Reach.start hx0)⟩, ?_⟩
    intro a ha b hb
    have hra : Reach V x0 (toCube n a) := (Finset.mem_filter.mp ha).2
    have hrb : Reach V x0 (toCube n b) := (Finset.mem_filter.mp hb).2
    have hpa : Relation.ReflTransGen R (toBool n x0) a := by
      simpa [R, toBool_toCube] using path_of_reach hra
    have hpb : Relation.ReflTransGen R (toBool n x0) b := by
      simpa [R, toBool_toCube] using path_of_reach hrb
    exact (symmPath hpa).trans hpb
  have hmax : ∀ D : Finset (paVertex n), C ⊆ D → D ⊆ VP → paConnected n D → D = C := by
    intro D hCD hDV hDconn
    apply Finset.Subset.antisymm ?_ hCD
    let RD : paVertex n → paVertex n → Prop := fun a b => paAdj n a b ∧ a ∈ D ∧ b ∈ D
    have lift : ∀ {a b : paVertex n}, Relation.ReflTransGen RD a b →
        Reach V x0 (toCube n a) → Reach V x0 (toCube n b) := by
      intro a b hp
      induction hp with
      | refl => intro h; exact h
      | tail _ hbc ih =>
          intro hrec
          have hb := ih hrec
          rcases hbc.1 with ⟨i, hci⟩
          rw [hci, toCube_paFlip]
          have hcV := toV (hDV hbc.2.2)
          rw [hci, toCube_paFlip] at hcV
          exact hb.step i hcV
    intro y hyD
    have hx0D : toBool n x0 ∈ D := hCD (memC (Reach.start hx0))
    have hp : Relation.ReflTransGen RD (toBool n x0) y := hDconn.2 (toBool n x0) hx0D y hyD
    have hstart : Reach V x0 (toCube n (toBool n x0)) := by
      rw [toCube_toBool]; exact Reach.start hx0
    have hry : Reach V x0 (toCube n y) := lift hp hstart
    have hcy := memC hry
    simpa [toBool_toCube] using hcy
  have hedge : ∀ i : Fin n, ∃ z ∈ C, z i = false ∧ paFlip n i z ∈ C := by
    intro i
    obtain ⟨y, hyreach, hiy⟩ := hsp i
    have hyC : toBool n y ∈ C := memC hyreach
    have hzC : toBool n (toggle i y) ∈ C := memC (Reach.step i hyreach hiy)
    by_cases hval : (toBool n y) i = false
    · refine ⟨toBool n y, hyC, hval, ?_⟩
      simpa [toggle_toBool] using hzC
    · have htrue : (toBool n y) i = true := by
        cases h : (toBool n y) i <;> simp_all
      refine ⟨paFlip n i (toBool n y), ?_, ?_, ?_⟩
      · simpa [toggle_toBool] using hzC
      · simp [paFlip, htrue]
      · simpa [paFlip_flip] using hyC
  exact ⟨C, ⟨hCV, hconn, hmax⟩, hedge⟩

lemma reverse10 (n : ℕ) (VP : Finset (paVertex n)) :
    (∃ C : Finset (paVertex n), paIsComponent n VP C ∧
      ∀ i : Fin n, ∃ x ∈ C, x i = false ∧ paFlip n i x ∈ C) →
      ∃ x ∈ VP.image (fun a : paVertex n => toCube n a), Spans (VP.image (fun a : paVertex n => toCube n a)) x := by
  rintro ⟨C, ⟨hCV, hconn, hmax⟩, hedge⟩
  let V : Fam n := VP.image (fun a : paVertex n => toCube n a)
  have memVO : ∀ x : Cube n, x ∈ V ↔ toBool n x ∈ VP := by
    intro x
    constructor
    · intro hx
      have hx' : x ∈ VP.image (fun a : paVertex n => toCube n a) := hx
      obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx'
      rw [← hax, toBool_toCube]
      exact ha
    · intro hx
      exact Finset.mem_image.mpr ⟨toBool n x, hx, toCube_toBool n x⟩
  have cubeVO : ∀ {a : paVertex n}, a ∈ VP → toCube n a ∈ V := by
    intro a ha
    exact (memVO (toCube n a)).mpr (by simpa [toBool_toCube] using ha)
  obtain ⟨a0, ha0⟩ := hconn.1
  let RC : paVertex n → paVertex n → Prop := fun a b => paAdj n a b ∧ a ∈ C ∧ b ∈ C
  have lift : ∀ {a b : paVertex n}, Relation.ReflTransGen RC a b →
      a ∈ C → Reach V (toCube n a) (toCube n b) := by
    intro a b hp
    induction hp with
    | refl => intro ha; exact Reach.start (cubeVO (hCV ha))
    | tail _ hbc ih =>
        intro ha
        have hb := ih ha
        rcases hbc.1 with ⟨i, hci⟩
        rw [hci, toCube_paFlip]
        have hcV := cubeVO (hCV hbc.2.2)
        rw [hci, toCube_paFlip] at hcV
        exact hb.step i hcV
  have hreach : ∀ {a : paVertex n}, a ∈ C → Reach V (toCube n a0) (toCube n a) := by
    intro a ha
    exact lift (hconn.2 a0 ha0 a ha) ha0
  refine ⟨toCube n a0, cubeVO (hCV ha0), ?_⟩
  intro i
  obtain ⟨a, haC, hafalse, hflipC⟩ := hedge i
  refine ⟨toCube n a, hreach haC, ?_⟩
  rw [← toCube_paFlip n i a]
  exact cubeVO (hCV hflipC)


theorem solution : Audit.A4346.claim_10 ↔ Audit.A4346s10.claim_1 := by
  constructor
  · intro h n hn VP hcard
    let VO : Fam n := VP.image (fun a : paVertex n => toCube n a)
    have hcardO : (2 : ℕ) ^ (n - 1) < VO.card := by
      have hc : VO.card = VP.card := by
        dsimp [VO]
        exact Finset.card_image_of_injective VP (toCube_injective n)
      rw [hc]
      exact hcard
    obtain ⟨x, hxV, hsp⟩ := h n hn VO hcardO
    have hres := forward10 n VO ⟨x, hxV, hsp⟩
    simpa only [VO, image_toBool_toCube] using hres
  · intro h n hn V hcard
    let VP : Finset (paVertex n) := V.image (fun y : Cube n => toBool n y)
    have hcardP : (2 : ℕ) ^ (n - 1) < VP.card := by
      have hc : VP.card = V.card := by
        dsimp [VP]
        exact Finset.card_image_of_injective V (toBool_injective n)
      rw [hc]
      exact hcard
    obtain ⟨C, hcomp, hedge⟩ := h n hn VP hcardP
    have hres := reverse10 n VP ⟨C, hcomp, hedge⟩
    simpa only [VP, image_toCube_toBool] using hres

end Sub.S4557
