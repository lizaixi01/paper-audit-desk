import Mathlib
import Audit.A2945
import Audit.A2945s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2945s4

open MeasureTheory Set Filter Audit.A2945
open scoped Topology
open Audit.A2945s4 (graphons triDensity rateFn entropyFn minimizers)

private abbrev j : UnitI → ℝ := Subtype.val
private abbrev pair := Prod.map j j
private theorem embed : MeasurableEmbedding j :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc

private theorem mp : MeasurePreserving j μ01 (volume.restrict (Icc (0:ℝ) 1)) :=
  ⟨measurable_subtype_coe,map_val_μ01⟩

private theorem scalar (p u : ℝ) : ipScalar p u = entropyFn p u := by
  unfold ipScalar entropyFn
  split_ifs <;> simp_all [mul_assoc]

private theorem rate {f : Graphon} {g : ℝ × ℝ → ℝ} (eq : g ∘ pair = f.toFun) (p : ℝ) :
    IpGraphon p f = rateFn p g := by
  have a := (mp.prod mp).integral_comp (embed.prodMap embed) (fun z => entropyFn p (g z))
  rw [Measure.prod_restrict] at a
  unfold IpGraphon
  simp only [← eq,Function.comp_apply,scalar]
  exact a

private theorem tri {f : Graphon} {g : ℝ × ℝ → ℝ} (eq : g ∘ pair = f.toFun) :
    triangleDensity f = triDensity g := by
  let F := fun q : UnitI × UnitI × UnitI =>
    f.toFun (q.1,q.2.1) * f.toFun (q.2.1,q.2.2) * f.toFun (q.2.2,q.1)
  have hi : Integrable F (μ01.prod (μ01.prod μ01)) := triangleDensity_integrable f
  have changeVar (u : ℝ → ℝ) :
      (∫ x in Icc (0:ℝ) 1, u x) = (∫ x, u (j x) ∂μ01) := (mp.integral_comp embed u).symm
  unfold triangleDensity triDensity
  congr 1
  change (∫ q, F q ∂μ01.prod (μ01.prod μ01)) = _
  rw [integral_prod _ hi,changeVar]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with x hx
  rw [integral_prod _ hx,changeVar]
  apply integral_congr_ae
  filter_upwards with y
  rw [changeVar]
  simp only [F,← eq,Function.comp_apply]
  rfl

private theorem restrictG {g : ℝ × ℝ → ℝ} (h : g ∈ graphons) :
    ∃ f : Graphon, g ∘ pair = f.toFun := by
  obtain ⟨m,s,r⟩ := h
  exact ⟨⟨g ∘ pair,m.comp (embed.prodMap embed).measurable,
      fun x y => s x x.property y y.property,
      fun q => (r q.1 q.1.property q.2 q.2.property).1,
      fun q => (r q.1 q.1.property q.2 q.2.property).2⟩,rfl⟩

private theorem extendG (f : Graphon) : ∃ g ∈ graphons, g ∘ pair = f.toFun := by
  obtain ⟨g,mg,eq⟩ := (embed.prodMap embed).exists_measurable_extend f.measurable (fun _ => inferInstance)
  have val (x y : UnitI) : g (j x,j y) = f.toFun (x,y) := congrFun eq (x,y)
  refine ⟨g,⟨mg,?_,?_⟩,eq⟩
  · intro x hx y hy
    exact (val ⟨x,hx⟩ ⟨y,hy⟩).trans
      ((f.symm _ _).trans (val ⟨y,hy⟩ ⟨x,hx⟩).symm)
  · intro x hx y hy
    change g (j ⟨x,hx⟩,j ⟨y,hy⟩) ∈ Icc _ _
    rw [val]
    exact ⟨f.nonneg _,f.le_one _⟩

private theorem allRates (p : ℝ) (P : ℝ → Prop) :
    {r : ℝ | ∃ f : Graphon, P (triangleDensity f) ∧ r = IpGraphon p f} =
    {r : ℝ | ∃ g ∈ graphons, P (triDensity g) ∧ rateFn p g = r} := by
  ext r
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨g,hg,e⟩ := extendG f
    exact ⟨g,hg,(tri e) ▸ hf,(rate e p).symm⟩
  · rintro ⟨g,hg,h,rfl⟩
    obtain ⟨f,e⟩ := restrictG hg
    exact ⟨f,(tri e).symm ▸ h,(rate e p).symm⟩

private theorem phiEq (p : ℝ) : phi p = Audit.A2945s4.phi p := by
  funext t
  exact congrArg sInf (allRates p (fun u => t ≤ u))

private theorem exactTri (p t : ℝ) :
    phi p t = sInf {r : ℝ | ∃ f : Graphon, triangleDensity f = t ∧ r = IpGraphon p f} ↔
    Audit.A2945s4.phi p t = sInf {r : ℝ | ∃ f ∈ graphons, triDensity f = t ∧ rateFn p f = r} := by
  have eq := allRates p (fun u => u = t)
  rw [eq,phiEq]

private theorem sequences (p t : ℝ) :
    (∀ s : ℕ → Graphon, (∀ n, t ≤ triangleDensity (s n)) →
      Tendsto (fun n => IpGraphon p (s n)) atTop (𝓝 (phi p t)) →
      Tendsto (fun n => triangleDensity (s n)) atTop (𝓝 t)) ↔
    (∀ s : ℕ → (ℝ × ℝ → ℝ), (∀ n, s n ∈ graphons) → (∀ n, t ≤ triDensity (s n)) →
      Tendsto (fun n => rateFn p (s n)) atTop (𝓝 (Audit.A2945s4.phi p t)) →
      Tendsto (fun n => triDensity (s n)) atTop (𝓝 t)) := by
  rw [phiEq]
  constructor
  · intro h g hg bound lim
    choose f eq using fun n => restrictG (hg n)
    have tr (n) := tri (eq n)
    have rt (n) := rate (eq n) p
    specialize h f (fun n => by simpa only [tr] using bound n) (by simpa only [rt] using lim)
    simpa only [tr] using h
  · intro h f bound lim
    choose g hg eq using fun n => extendG (f n)
    have tr (n) := tri (eq n)
    have rt (n) := rate (eq n) p
    simp only [tr,rt] at bound lim ⊢
    exact h g hg bound lim

private theorem optimal (p t : ℝ) :
    (∀ w ∈ FstarQuot p t, triangleDensityQuot w = t) ↔
      ∀ g ∈ minimizers p t, triDensity g = t := by
  constructor
  · rintro h g ⟨hg,bnd,val⟩
    obtain ⟨f,eq⟩ := restrictG hg
    have mem : f ∈ Fstar p t := ⟨by rwa [tri eq],by rwa [rate eq,phiEq]⟩
    rw [← tri eq,← triangleDensityQuot_mk]
    exact h _ ⟨f,mem,rfl⟩
  · rintro h w ⟨f,⟨bnd,val⟩,rfl⟩
    obtain ⟨g,hg,eq⟩ := extendG f
    rw [triangleDensityQuot_mk,tri eq]
    exact h g ⟨hg,by rwa [← tri eq],by rwa [← rate eq,← phiEq]⟩

theorem solution : Audit.A2945.claim_4 ↔ Audit.A2945s4.claim_1 := by
  constructor
  · intro H p hp
    obtain ⟨ct,⟨zero,inc,strict⟩,more⟩ := H p hp.1 hp.2
    rw [phiEq] at ct zero inc strict
    exact ⟨ct,zero,inc,strict,
      fun t h => (exactTri p t).mp (more t h.1 h.2).1,
      fun t h => (sequences p t).mp (more t h.1 h.2).2.1,
      fun t h => (optimal p t).mp (more t h.1 h.2).2.2⟩
  · intro H p pos lt
    obtain ⟨ct,zero,inc,strict,e,s,o⟩ := H p ⟨pos,lt⟩
    rw [← phiEq] at ct zero inc strict
    exact ⟨ct,⟨zero,inc,strict⟩,fun t lo hi => ⟨
      (exactTri p t).mpr (e t ⟨lo,hi⟩),
      (sequences p t).mpr (s t ⟨lo,hi⟩),
      (optimal p t).mpr (o t ⟨lo,hi⟩)⟩⟩

end Sub.S2945s4
