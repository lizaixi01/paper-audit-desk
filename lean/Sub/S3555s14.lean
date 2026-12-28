import Mathlib
import Audit.A3555
import Audit.A3555s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3555s14

open Audit.A3555 Audit.A3555s14 Set Topology
open scoped Real

private noncomputable def pt (r t : ℝ) := (r:ℂ) * Complex.exp ((t:ℂ) * Complex.I)

private theorem normPt {r : ℝ} (hr : 0 < r) (t) : ‖pt r t‖ = r := by
  rw [pt,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,mul_one]

private theorem rotate (r s t : ℝ) :
    pt r (s+t) = pt r s * Complex.exp ((t:ℂ) * Complex.I) := by
  unfold pt
  rw [Complex.ofReal_add,add_mul,Complex.exp_add,mul_assoc]

private theorem strictArc {r a b : ℝ} (hr : 0 < r) (le : a ≤ b) (width : b-a < 2*π) :
    isClosedSubintervalOfCircle r (pt r '' Icc a b) := by
  have cont : Continuous (pt r) := by unfold pt;fun_prop
  have conn := (isConnected_Icc le).image (pt r) cont.continuousOn
  refine ⟨?_,conn.nonempty,(isCompact_Icc.image cont).isClosed,conn,?_⟩
  · rintro _ ⟨t,_,rfl⟩
    exact normPt hr _
  · intro eq
    let c := (a+b)/2
    have mem : -(pt r c) ∈ pt r '' Icc a b := by
      rw [eq]
      change ‖-(pt r c)‖ = r
      rw [norm_neg,normPt hr]
    obtain ⟨t,⟨h1,h2⟩,ht⟩ := mem
    have e : pt r (t-c) = ((-r:ℝ):ℂ) := by
      rw [sub_eq_add_neg,rotate,ht,neg_mul,← rotate,add_neg_cancel]
      simp [pt]
    have low : -π < t-c := by unfold c;linarith
    have high : t-c < π := by unfold c;linarith
    have arg : Complex.arg (pt r (t-c)) = t-c := by
      unfold pt
      rw [Complex.exp_mul_I]
      exact Complex.arg_mul_cos_add_sin_mul_I (θ:=t-c) hr ⟨low,high.le⟩
    rw [e,Complex.arg_ofReal_of_neg (by linarith)] at arg
    linarith

private theorem angleRange {r : ℝ} (hr : 0 < r) {s : Set ℂ} (h : isClosedSubintervalOfCircle r s) :
    ∃ a b : ℝ, a ≤ b ∧ b-a < 2*π ∧ s = pt r '' Icc a b := by
  obtain ⟨sub,ne,closed,conn,proper⟩ := h
  obtain ⟨p,hp,no⟩ : ∃ p ∈ circle1 r, p ∉ s := by
    by_contra! bad
    exact proper (Subset.antisymm sub bad)
  let c := Complex.arg (-p)
  have e : pt r c = -p := by
    have hyp := Complex.norm_mul_exp_arg_mul_I (-p)
    rw [norm_neg,show ‖p‖ = r from hp] at hyp
    exact hyp
  let f := fun z : ℂ => z * Complex.exp ((-c:ℝ) * Complex.I)
  have undo (z) : f z * Complex.exp ((c:ℂ) * Complex.I) = z := by
    unfold f
    rw [mul_assoc,← Complex.exp_add,Complex.ofReal_neg,neg_mul,neg_add_cancel,Complex.exp_zero,mul_one]
  have radius (z) (hz : z ∈ s) : ‖f z‖ = r := by
    unfold f
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact sub hz
  have slit (z) (hz : z ∈ s) : f z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra! neg
    have eq : f z = ((f z).re:ℂ) := Complex.ext rfl (by simpa using neg.2)
    have ev := radius z hz
    rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos neg.1] at ev
    have g : f z = -(r:ℂ) := by
      conv_lhs => rw [eq]
      rw [show (f z).re = -r by linarith,Complex.ofReal_neg]
    have back := undo z
    rw [g,neg_mul,← pt,e,neg_neg] at back
    exact no (back.symm ▸ hz)
  let ang := fun z => Complex.arg (f z) + c
  have cont : ContinuousOn ang s := by
    intro z hz
    exact (((Complex.continuousAt_arg (slit z hz)).comp
      (show ContinuousAt f z by unfold f;fun_prop)).add continuousAt_const).continuousWithinAt
  have compact : IsCompact s := by
    apply (isCompact_sphere (0:ℂ) r).of_isClosed_subset closed
    intro z hz
    simpa only [Metric.mem_sphere,dist_zero_right] using (show ‖z‖ = r from sub hz)
  have cp := compact.image_of_continuousOn cont
  have con := conn.image ang cont
  obtain ⟨a,ha⟩ := cp.exists_isLeast con.nonempty
  obtain ⟨b,hb⟩ := cp.exists_isGreatest con.nonempty
  have width : b-a < 2*π := by
    obtain ⟨z,hz,hza⟩ := ha.1
    obtain ⟨w,hw,hwb⟩ := hb.1
    have upper : Complex.arg (f w) < π := Complex.arg_lt_pi_iff.mpr
      ((Complex.mem_slitPlane_iff.mp (slit w hw)).imp_left le_of_lt)
    unfold ang at hza hwb
    linarith [Complex.neg_pi_lt_arg (f z)]
  have back (z) (hz : z ∈ s) : pt r (ang z) = z := by
    have hi := Complex.norm_mul_exp_arg_mul_I (f z)
    rw [radius z hz] at hi
    unfold ang
    rw [rotate,show pt r (Complex.arg (f z)) = f z from hi,undo]
  refine ⟨a,b,ha.2 hb.1,width,?_⟩
  ext z
  constructor
  · intro hz
    have mem := mem_image_of_mem ang hz
    exact ⟨ang z,⟨ha.2 mem,hb.2 mem⟩,back z hz⟩
  · rintro ⟨t,ht,rfl⟩
    have m := con.isPreconnected.ordConnected.out ha.1 hb.1 ht
    obtain ⟨z,hz,rfl⟩ := m
    rwa [back z hz]


private noncomputable def L : (Fin 2 → ℝ) ≃L[ℝ] ℂ :=
  (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv.trans Complex.equivRealProdCLM.symm

private theorem sqL (x : Fin 2 → ℝ) : ‖L x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [pow_two]
  rfl

private noncomputable def D {r : ℝ} (x : Disk2 r) := L x.val
private noncomputable def C {r : ℝ} (x : Circle2 r) := L x.val

private theorem closedD (r : ℝ) : IsClosedEmbedding (D (r:=r)) := by
  have h : IsClosed {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2} :=
    isClosed_le (by fun_prop) continuous_const
  exact L.toHomeomorph.isClosedEmbedding.comp h.isClosedEmbedding_subtypeVal

private theorem closedC (r : ℝ) : IsClosedEmbedding (C (r:=r)) := by
  have h : IsClosed {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = r ^ 2} :=
    isClosed_eq (by fun_prop) continuous_const
  exact L.toHomeomorph.isClosedEmbedding.comp h.isClosedEmbedding_subtypeVal

private theorem inD {r : ℝ} (hr : 0 < r) (x : Disk2 r) : D x ∈ disk2 r := by
  change ‖L x.val‖ ≤ r
  nlinarith [sqL x.val,x.property]

private theorem inC {r : ℝ} (hr : 0 < r) (x : Circle2 r) : C x ∈ circle1 r := by
  change ‖L x.val‖ = r
  nlinarith [sqL x.val,x.property,norm_nonneg (L x.val)]

private theorem ontoD {r : ℝ} {z : ℂ} (hz : z ∈ disk2 r) : ∃ x : Disk2 r, D x = z := by
  change ‖z‖ ≤ r at hz
  refine ⟨⟨L.symm z,?_⟩,L.apply_symm_apply _⟩
  rw [← sqL,L.apply_symm_apply]
  exact pow_le_pow_left₀ (norm_nonneg z) hz 2

private theorem ontoC {r : ℝ} {z : ℂ} (hz : z ∈ circle1 r) : ∃ x : Circle2 r, C x = z := by
  change ‖z‖ = r at hz
  refine ⟨⟨L.symm z,?_⟩,L.apply_symm_apply _⟩
  rw [← sqL,L.apply_symm_apply,hz]

private theorem eqPt {r : ℝ} (x : Circle2 r) (θ) :
    C x = pt r θ ↔ x.val 0 = r * Real.cos θ ∧ x.val 1 = r * Real.sin θ := by
  rw [Complex.ext_iff]
  simp only [pt,Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  rfl

private theorem arcEquiv {r : ℝ} (hr : 0 < r) (S : Set (Circle2 r)) :
    IsProperClosedSubinterval r S ↔ isClosedSubintervalOfCircle r (C '' S) := by
  constructor
  · rintro ⟨a,b,le,w,rfl⟩
    have e : C '' {x : Circle2 r | ∃ t ∈ Icc a b,
        x.val 0 = r * Real.cos t ∧ x.val 1 = r * Real.sin t} = pt r '' Icc a b := by
      ext z
      constructor
      · rintro ⟨x,⟨t,ht,hx⟩,rfl⟩
        exact ⟨t,ht,((eqPt x t).mpr hx).symm⟩
      · rintro ⟨t,ht,rfl⟩
        obtain ⟨x,hx⟩ := ontoC (r:=r) (z:=pt r t) (normPt hr t)
        exact ⟨x,⟨t,ht,(eqPt x t).mp hx⟩,hx⟩
    rw [e]
    exact strictArc hr le w
  · intro h
    obtain ⟨a,b,le,w,e⟩ := angleRange hr h
    refine ⟨a,b,le,w,?_⟩
    ext x
    constructor
    · intro hx
      have m := mem_image_of_mem C hx
      rw [e] at m
      obtain ⟨t,ht,eq⟩ := m
      exact ⟨t,ht,(eqPt x t).mp eq.symm⟩
    · rintro ⟨t,ht,hx⟩
      have m : C x ∈ pt r '' Icc a b := ⟨t,ht,((eqPt x t).mpr hx).symm⟩
      rw [← e] at m
      obtain ⟨y,hy,e⟩ := m
      exact (closedC r).injective e ▸ hy

theorem solution : Audit.A3555.claim_14 ↔ Audit.A3555s14.claim_1 := by
  constructor
  · intro h r hr J _ cl arcs
    let K : Set (Disk2 r × Circle2 r) := Prod.map D C ⁻¹' J
    have kc : IsClosed K := cl.preimage ((closedD r).prodMap (closedC r)).continuous
    have sub (x : Disk2 r) : IsProperClosedSubinterval r {ρ : Circle2 r | (x,ρ) ∈ K} := by
      apply (arcEquiv hr _).mpr
      have fibers : C '' {ρ : Circle2 r | (x,ρ) ∈ K} =
          {z : ℂ | z ∈ circle1 r ∧ (D x,z) ∈ J} := by
        ext z
        constructor
        · rintro ⟨ρ,hρ,rfl⟩
          exact ⟨inC hr ρ,hρ⟩
        · rintro ⟨hz,m⟩
          obtain ⟨ρ,rfl⟩ := ontoC hz
          exact ⟨ρ,m,rfl⟩
      rw [fibers]
      exact arcs (D x) (inD hr x)
    obtain ⟨ρ,m⟩ := h r hr K kc sub
    exact ⟨C ρ,inC hr ρ,m⟩
  · intro h r hr K kc arcs
    let J := Prod.map D C '' K
    have cl : IsClosed J := ((closedD r).prodMap (closedC r)).isClosed_iff_image_isClosed.mp kc
    have sub (p) (hp : p ∈ J) : p.1 ∈ disk2 r ∧ p.2 ∈ circle1 r := by
      obtain ⟨⟨x,y⟩,_,rfl⟩ := hp
      exact ⟨inD hr x,inC hr y⟩
    have fj (z) (hz : z ∈ disk2 r) :
        isClosedSubintervalOfCircle r {w : ℂ | w ∈ circle1 r ∧ (z,w) ∈ J} := by
      obtain ⟨x,rfl⟩ := ontoD hz
      have fibers : {w : ℂ | w ∈ circle1 r ∧ (D x,w) ∈ J} =
          C '' {ρ : Circle2 r | (x,ρ) ∈ K} := by
        ext w
        constructor
        · rintro ⟨_,⟨⟨y,ρ⟩,m,e⟩⟩
          have same : D y = D x := congrArg Prod.fst e
          obtain rfl := (closedD r).injective same
          exact ⟨ρ,m,congrArg Prod.snd e⟩
        · rintro ⟨ρ,m,rfl⟩
          exact ⟨inC hr ρ,⟨(x,ρ),m,rfl⟩⟩
      rw [fibers]
      exact (arcEquiv hr _).mp (arcs x)
    obtain ⟨w,hw,m⟩ := h r hr J sub cl fj
    obtain ⟨ρ,rfl⟩ := ontoC hw
    obtain ⟨p,hp,e⟩ := m
    have ep : p = (⟨ρ.1, le_of_eq ρ.2⟩,ρ) :=
      ((closedD r).prodMap (closedC r)).injective e
    exact ⟨ρ,ep ▸ hp⟩

end Sub.S3555s14
