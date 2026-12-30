import Mathlib
import Audit.A3307
import Audit.A3307s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s10

open Filter Audit.A3307 Audit.A3307s10
open scoped Topology

private abbrev e : ℕ ≃o ℕ+ := OrderIso.pnatIsoNat.symm
private abbrev Wpos := ℕ+ → Finset ℕ+
private def matchesWin (F : Window ℕ+) (Φ : Wpos) := ∀ i, F i = Φ (e i)

private theorem goUp (F : Window ℕ+) : matchesWin F (F ∘ e.symm) := by
  intro i
  simp only [Function.comp_apply, OrderIso.symm_apply_apply]

private theorem goDown (Φ : Wpos) : matchesWin (Φ ∘ e) Φ := fun _ => rfl

private theorem folner {F : Window ℕ+} {Φ : Wpos} (h : matchesWin F Φ) :
    natWin F ↔ IsFolner Φ := by
  have pos : (∀ i, (F i).Nonempty) ↔ (∀ N, (Φ N).Nonempty) := by
    constructor
    · intro H j
      obtain ⟨i, rfl⟩ := e.surjective j
      exact h i ▸ H i
    · intro H i
      rw [h i]
      exact H (e i)
  unfold natWin IsFolner
  rw [pos]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro m
  let R := fun N => gapSet (Φ N) ((Φ N).image (· + m))
  have J : (fun n => gapSet (F n) ((F n).image (· + m))) = R ∘ e := by
    funext i
    rw [h i]
    rfl
  have deq : (fun a b : ℕ+ => Classical.propDecidable (a = b)) = instDecidableEqPNat :=
    Subsingleton.elim _ _
  have hh : stableShifts F (· + m) ↔ Tendsto R atTop (𝓝 0) := by
    have hj : Tendsto (fun n => gapSet (F n) ((F n).image (· + m))) atTop (𝓝 0) ↔ Tendsto R atTop (𝓝 0) := by
      rw [J, ← tendsto_map'_iff, e.map_atTop]
    unfold stableShifts
    rw [← deq] at hj
    exact hj
  rw [hh]
  have eq : R = fun N => let S := (Φ N).image (fun i => i + m)
                         (((S \ Φ N) ∪ (Φ N \ S)).card : ℝ) / ((Φ N).card : ℝ) := by
    funext N
    dsimp [R, gapSet]
    rw [← deq]
    letI : DecidableEq ℕ+ := fun a b => Classical.propDecidable (a = b)
    rw [Finset.union_comm]
  rw [eq]

private theorem subseq_iff {F H : Window ℕ+} {Φ Ψ : Wpos}
    (hf : matchesWin F Φ) (hh : matchesWin H Ψ) :
    subW F H ↔ IsSubsequence Ψ Φ := by
  constructor
  · rintro ⟨r,hr,h⟩
    refine ⟨e ∘ r ∘ e.symm, e.strictMono.comp (hr.comp e.symm.strictMono), ?_⟩
    intro N
    obtain ⟨n, rfl⟩ := e.surjective N
    simpa only [Function.comp_apply, OrderIso.symm_apply_apply] using
      (show Ψ (e n) = Φ (e (r n)) from (hh n).symm.trans
        ((congrFun h n).trans (hf (r n))))
  · rintro ⟨σ, hs, h⟩
    refine ⟨e.symm ∘ σ ∘ e, e.symm.strictMono.comp (hs.comp e.strictMono), ?_⟩
    funext i
    rw [hh i,h]
    simp only [Function.comp_apply]
    rw [hf _, OrderIso.apply_symm_apply]

private theorem free_iff (p : Ultrafilter ℕ+) : free p ↔ IsNonPrincipal p := by
  constructor
  · rintro h ⟨i,hi⟩
    have hx : ({i}ᶜ : Set ℕ+) ∈ p := h (by simp [mem_cofinite])
    exact (hi _).mp hx (Set.mem_singleton i)
  · intro h
    rcases p.le_cofinite_or_eq_pure with H | ⟨i,rfl⟩
    · exact H
    · exact (h ⟨i, fun _ => Ultrafilter.mem_pure⟩).elim


private theorem input_pos (f : ℕ+ → ℂ) : posF f ↔ IsNonNeg f :=
  ⟨fun h n => ⟨h.1 n,h.2 n⟩,fun h => ⟨fun n => (h n).1,fun n => (h n).2⟩⟩

private theorem scaled {F : Window ℕ+} {Φ : Wpos} (h : matchesWin F Φ)
    {f g : ℕ+ → ℂ} {a : ℂ} :
    ip F f g a ↔ Tendsto (besAvg f g Φ) atTop (𝓝 a) := by
  have heq : avr F (fun n => f n * star (g n)) = besAvg f g Φ ∘ e := by
    funext i
    unfold avr
    rw [h i]
    rfl
  unfold ip
  rw [heq, ← tendsto_map'_iff, e.map_atTop]

private theorem cvg {Φ : Wpos} {f g : ℕ+ → ℂ} (h : HasBilin f g Φ) :
    Tendsto (besAvg f g Φ) atTop (𝓝 (bilin f g Φ)) := by
  rw [bilin,dif_pos h]
  exact Classical.choose_spec h

private theorem bilin_eq {F : Window ℕ+} {Φ : Wpos} (h : matchesWin F Φ)
    {f g : ℕ+ → ℂ} {a : ℂ} (ht : ip F f g a) : bilin f g Φ = a :=
  tendsto_nhds_unique (cvg ⟨a,(scaled h).mp ht⟩) ((scaled h).mp ht)

private theorem ultra_at {p : Ultrafilter ℕ+} {g : ℕ+ → ℂ} {z : ℂ}
    (h : Tendsto g p.toFilter (𝓝 z)) : ulim p g = z := by
  have v : ∃ x : ℂ, ∀ U : Set ℂ, U ∈ nhds x → {n : ℕ+ | g n ∈ U} ∈ p :=
    ⟨z, tendsto_def.mp h⟩
  rw [ulim, dif_pos v]
  exact tendsto_nhds_unique (tendsto_def.mpr (Classical.choose_spec v)) h

private theorem ultra_shift {p : Ultrafilter ℕ+} {f g : ℕ+ → ℂ} (h : uShift f p g) :
    pushift p f = g := funext fun n => ultra_at (h n)

private theorem ultra_bdd (p : Ultrafilter ℕ+) {f : ℕ+ → ℂ} {M : ℝ}
    (h : ∀ i, ‖f i‖ ≤ M) : Tendsto f p.toFilter (𝓝 (ulim p f)) ∧ ‖ulim p f‖ ≤ M := by
  have hx : (p.map f).toFilter ≤ principal (Metric.closedBall (0:ℂ) M) := by
    apply le_principal_iff.mpr
    change ∀ᶠ n in p.toFilter, f n ∈ Metric.closedBall (0:ℂ) M
    exact Eventually.of_forall (fun n => by simpa using h n)
  obtain ⟨w,hw,hw'⟩ := (isCompact_closedBall (0:ℂ) M).ultrafilter_le_nhds (p.map f) hx
  have hw'' : Tendsto f p.toFilter (𝓝 w) := hw'
  rw [ultra_at hw'']
  exact ⟨hw'',by simpa using hw⟩

private theorem im_limit {l : Filter ℕ+} [l.NeBot] {g : ℕ+ → ℂ} {z : ℂ}
    (h : Tendsto g l (𝓝 z)) (hg : ∀ n, (g n).im = 0) : z.im = 0 := by
  have hv := (Complex.continuous_im.tendsto z).comp h
  have eq : Complex.im ∘ g = fun _ => (0:ℝ) := funext hg
  rw [eq] at hv
  exact tendsto_nhds_unique hv tendsto_const_nhds

private theorem as_real {z : ℂ} (h : z.im = 0) : (z.re : ℂ) = z :=
  Complex.ext rfl h.symm

private theorem bilin_real {Φ : Wpos} {f g : ℕ+ → ℂ} (h : HasBilin f g Φ)
    (hf : ∀ n, (f n).im = 0) (hg : ∀ n, (g n).im = 0) :
    ((bilin f g Φ).re : ℂ) = bilin f g Φ := by
  apply as_real
  apply im_limit (cvg h)
  intro i
  have he : besAvg f g Φ i =
      (((∑ n ∈ Φ i, (f n).re * (g n).re) / ((Φ i).card : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_sum]
    unfold besAvg
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.ofReal_mul,as_real (hf j),as_real (hg j)]
    have eq : star (g j) = g j := Complex.conj_eq_iff_im.mpr (hg j)
    rw [eq]
  exact (congrArg Complex.im he).trans (Complex.ofReal_im _)

private theorem bilin_bd {Φ : Wpos} {f g : ℕ+ → ℂ} {M : ℝ}
    (h : HasBilin f g Φ) (hp : ∀ i, (Φ i).Nonempty)
    (hf : ∀ i, ‖f i‖ ≤ M) (hg : ∀ i, ‖g i‖ ≤ M) : ‖bilin f g Φ‖ ≤ M * M := by
  apply le_of_tendsto (cvg h).norm
  apply Eventually.of_forall
  intro i
  unfold besAvg
  rw [norm_div,Complex.norm_natCast]
  have ht : 0 < ((Φ i).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (hp i)
  apply (div_le_iff₀ ht).mpr
  refine (norm_sum_le _ _).trans ?_
  have hw := Finset.sum_le_card_nsmul (Φ i) (fun j => ‖f j * star (g j)‖) (M * M)
    (fun j _ => by
      rw [norm_mul,norm_star]
      exact mul_le_mul (hf j) (hg j) (norm_nonneg _) ((norm_nonneg _).trans (hf j)))
  rw [nsmul_eq_mul,mul_comm] at hw
  exact hw

theorem solution : Audit.A3307.claim_10 ↔ Audit.A3307s10.claim_1 := by
  constructor
  · intro h f hf hb Φ hw hv ε hε
    have hr := bilin_real hv (fun _ => rfl) (fun n => (hf n).1)
    have hp := (scaled (goDown Φ)).mpr (cvg hv)
    have h0 : ip (Φ ∘ e) 1 f ((bilin 1 f Φ).re : ℂ) := by
      have eq : ((bilin 1 f Φ).re : ℂ) = bilin 1 f Φ := hr
      rw [eq]
      exact hp
    obtain ⟨B,p,g,v,z,hs,hp1,hu,ha,hv1,hv2,hle⟩ :=
      h f _ _ ((input_pos f).mpr hf) hb ((folner (goDown Φ)).mpr hw) h0 ε hε
    have j := goUp B
    refine ⟨B ∘ e.symm,p,(subseq_iff (goDown Φ) j).mp hs,(free_iff p).mp hp1,?_⟩
    rw [ultra_shift hu]
    refine ⟨fun m => ⟨_, (scaled j).mp (hv1 m)⟩,z,(bilin 1 f Φ).re,?_,bilin_eq j ha,hle⟩
    have hh : (fun m => bilin (rshift m f) g (B ∘ e.symm)) = fun m => (v m : ℂ) :=
      funext (fun m => bilin_eq j (hv1 m))
    rw [hh]
    exact ultra_at hv2.ofReal
  · intro h f F a hf hb hw ha ε hε
    obtain ⟨Ψ,p,hs,hp,hev,l,r,hl,hr,hlo⟩ :=
      h f ((input_pos f).mp hf) hb _ ((folner (goUp F)).mp hw) ⟨_, (scaled (goUp F)).mp ha⟩ ε hε
    have hsub := (subseq_iff (goUp F) (goDown Ψ)).mpr hs
    have hA : ip (Ψ ∘ e) 1 f a := by
      rcases hsub with ⟨σ,hσ,he⟩
      rw [he]
      exact ha.comp hσ.tendsto_atTop
    have hr' : r = a := Complex.ofReal_injective
      (hr.symm.trans (bilin_eq (goDown Ψ) hA))
    obtain ⟨M,hM⟩ := hb
    have hg : uShift f p (pushift p f) := fun n => (ultra_bdd p (fun m => hM (n+m))).1
    have hgi : ∀ n, (pushift p f n).im = 0 := fun n => im_limit (hg n) (fun m => hf.1 (n+m))
    have hgb : ∀ n, ‖pushift p f n‖ ≤ M := fun n => (ultra_bdd p (fun m => hM (n+m))).2
    have hψ : ∀ n, (Ψ n).Nonempty := by
      intro n
      obtain ⟨σ,_,hσ⟩ := hs
      rw [hσ]
      exact ((folner (goUp F)).mp hw).1 _
    let v := fun m => bilin (rshift m f) (pushift p f) Ψ
    have hvr : ∀ m, ((v m).re : ℂ) = v m :=
      fun m => bilin_real (hev m) (fun n => hf.1 (n+m)) hgi
    have hvb : ∀ m, ‖v m‖ ≤ M*M :=
      fun m => bilin_bd (hev m) hψ (fun n => hM (n+m)) hgb
    have ht : Tendsto v p.toFilter (𝓝 (l : ℂ)) := by
      rw [← hl]
      exact (ultra_bdd p hvb).1
    refine ⟨Ψ ∘ e,p,pushift p f,(fun m => (v m).re),l,hsub,(free_iff p).mpr hp,hg,hA,?_,?_,?_⟩
    · intro m
      rw [hvr m]
      exact (scaled (goDown Ψ)).mpr (cvg (hev m))
    · exact (Complex.continuous_re.tendsto _).comp ht
    · rw [← hr']
      exact hlo

end Sub.S3307s10
