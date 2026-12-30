import Mathlib
import Audit.A3307
import Audit.A3307s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s9

open Filter Audit.A3307 Audit.A3307s9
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
    subseq F H ↔ IsSubseq Ψ Φ := by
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

private theorem subNat {F H : Window ℕ+} (h : natWin F) (s : subseq F H) : natWin H := by
  rcases s with ⟨r,hr,rfl⟩
  exact ⟨fun i => h.1 (r i),fun m => (h.2 m).comp hr.tendsto_atTop⟩

private theorem free_iff (p : Ultrafilter ℕ+) : noAtom p ↔ ¬ IsPrincipal p := by
  constructor
  · rintro h ⟨i,hi⟩
    have hx : ({i}ᶜ : Set ℕ+) ∈ p := h (by simp [mem_cofinite])
    exact (hi _).mp hx (Set.mem_singleton i)
  · intro h
    rcases p.le_cofinite_or_eq_pure with H | ⟨i,rfl⟩
    · exact H
    · exact (h ⟨i, fun _ => Ultrafilter.mem_pure⟩).elim

private theorem density {F : Window ℕ+} {Φ : Wpos} (h : matchesWin F Φ)
    {A : Set ℕ+} {d : ℝ} :
    densAt F A d ↔ Tendsto (seqRatio Φ A) atTop (𝓝 d) := by
  have heq : (fun i => proportion A (F i)) = seqRatio Φ A ∘ e := by
    funext i
    rw [h i]
    rfl
  unfold densAt
  rw [heq, ← tendsto_map'_iff, e.map_atTop]

private theorem dense_converges {Φ : Wpos} {A : Set ℕ+} (h : densExists Φ A) :
    Tendsto (seqRatio Φ A) atTop (𝓝 (dens Φ A)) := by
  rw [Audit.A3307s9.dens,dif_pos h]
  exact h.choose_spec

private theorem dense_eq {F : Window ℕ+} {Φ : Wpos} (h : matchesWin F Φ)
    {A : Set ℕ+} {a : ℝ} (hd : densAt F A a) : dens Φ A = a :=
  tendsto_nhds_unique (dense_converges ⟨a,(density h).mp hd⟩) ((density h).mp hd)

private theorem rows (A : Set ℕ+) (p : Ultrafilter ℕ+) (m : ℕ+) :
    {b | b + m ∈ A ∧ {c | b + c ∈ A} ∈ p} = shiftSet A m ∩ ultraShiftSet A p := by
  ext b
  have K : {c | b + c ∈ A} = shiftSet A b := by
    ext c
    change b+c ∈ A ↔ c+b ∈ A
    rw [add_comm]
  simp only [Set.mem_ofPred_eq, K, Set.mem_inter_iff, ultraShiftSet]
  rfl

private theorem bounded {Φ : Wpos} {A : Set ℕ+} (h : densExists Φ A) :
    dens Φ A ∈ Set.Icc (0:ℝ) 1 := by
  classical
  apply isClosed_Icc.mem_of_tendsto (dense_converges h)
  apply Eventually.of_forall
  intro n
  have w := Finset.card_filter_le (Φ n) (fun i => i ∈ A)
  change ((↑((Φ n).filter (· ∈ A)).card : ℝ) / ((Φ n).card : ℝ)) ∈ Set.Icc (0:ℝ) 1
  exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast w) (by positivity)⟩

private theorem lim_spec (p : Ultrafilter ℕ+) (d : ℕ+ → ℝ)
    (hd : ∀ m, d m ∈ Set.Icc (0:ℝ) 1) : Tendsto d p.toFilter (𝓝 (ultraLim p d)) := by
  obtain ⟨L,_,h⟩ := isCompact_Icc.ultrafilter_le_nhds (p.map d)
    (le_principal_iff.mpr (show Set.Icc (0:ℝ) 1 ∈ (p.map d).toFilter from
       (show ∀ᶠ m in p.toFilter, d m ∈ Set.Icc (0:ℝ) 1 from Eventually.of_forall hd)))
  have t : ∃ x, Tendsto d p.toFilter (𝓝 x) := ⟨L, h⟩
  rw [ultraLim,dif_pos t]
  exact t.choose_spec

theorem solution : Audit.A3307.claim_9 ↔ Audit.A3307s9.claim_1 := by
  constructor
  · intro h A Φ hΦ hA ε hε
    have hf := (folner (goDown Φ)).mpr hΦ
    have ha := (density (goDown Φ)).mpr (dense_converges hA)
    obtain ⟨H,p,d,L,hH,hp,hAd,hR,hL,hLe⟩ := h A _ hf _ ha ε hε
    let Ψ := H ∘ e.symm
    have hw : matchesWin H Ψ := goUp H
    refine ⟨Ψ,p,(folner hw).mp (subNat hf hH), (subseq_iff (goDown Φ) hw).mp hH,
            (free_iff p).mp hp, ?_, ?_⟩
    · intro m
      rw [← rows]
      exact ⟨d m,(density hw).mp (hR m)⟩
    · have hd : (fun m => dens Ψ (shiftSet A m ∩ ultraShiftSet A p)) = d := by
        funext m
        rw [← rows]
        exact dense_eq hw (hR m)
      have hl : ∃ x, Tendsto d p.toFilter (𝓝 x) := ⟨L,hL⟩
      rw [hd,dense_eq hw hAd,ultraLim,dif_pos hl, tendsto_nhds_unique (Classical.choose_spec hl) hL]
      exact hLe
  · intro h A F hf a ha ε hε
    have hw := goUp F
    obtain ⟨Ψ,p,_,hs,hp,hr,hLe⟩ := h A _ ((folner hw).mp hf)
      ⟨a,(density hw).mp ha⟩ ε hε
    have hv := goDown Ψ
    have hsub := (subseq_iff hw hv).mpr hs
    let d := fun m => dens Ψ (shiftSet A m ∩ ultraShiftSet A p)
    have hAd : densAt (Ψ ∘ e) A a := by
      rcases hsub with ⟨r,hr,he⟩
      rw [he]
      exact ha.comp hr.tendsto_atTop
    refine ⟨Ψ ∘ e,p,d,ultraLim p d,hsub,(free_iff p).mpr hp,hAd,?_,
       lim_spec p d (fun m => bounded (hr m)),?_⟩
    · intro m
      change densAt (Ψ ∘ e) {b | b + m ∈ A ∧ {c | b + c ∈ A} ∈ p} (d m)
      rw [rows]
      exact (density hv).mpr (dense_converges (hr m))
    · rw [dense_eq hv hAd] at hLe
      exact hLe

end Sub.S3307s9
