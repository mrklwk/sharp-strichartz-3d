module

public import Strichartz.SharpExtractCube
import all Strichartz.SharpExtractCube
public import Strichartz.PuritySwapTensor
import all Strichartz.PuritySwapTensor
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import all Mathlib.Analysis.InnerProductSpace.Adjoint

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The normalized contraction of a large planar Gaussian component

For a given planar test p, the adjoint of v ↦ p ⊗ v determines the line
vector used for every test at that width. It also makes the residual
orthogonal to p ⊗ L². This does not assume global maximization over p.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss
open ProductL2
variable {F : H} {p : PlaneH} {v : LineH} {a : ℂ} {c : ℝ}

structure PlaneComponent (F : H) (a : ℂ) (p : PlaneH) (v : LineH) (c : ℝ) : Prop where
  plane : Width a p
  line : ‖v‖ = 1
  lower : 1 ≤ c
  upper : c^2 < 1000/639
  tests : ∀ q : LineH, (c:ℂ)*⟪F,separatedInput p q⟫_ℂ = ⟪v,q⟫_ℂ

private theorem scale_bounds {w : LineH} (hw : 639/1000 < ‖w‖^2) (hb : ‖w‖ ≤ 1) :
    0 < ‖w‖ ∧ 1 ≤ ‖w‖⁻¹ ∧ (‖w‖⁻¹)^2 < 1000/639 := by
  have hp : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) fun he => by rw [← he] at hw; norm_num at hw
  refine ⟨hp,(one_le_inv₀ hp).mpr hb,?_⟩
  rw [inv_pow,inv_lt_comm₀ (by positivity) (by norm_num)]
  norm_num
  exact hw

theorem Width.component (hp : Width a p) (hf : ‖F‖ = 1) {q : LineH}
    (hq : ‖q‖ = 1) (hb : 639/1000 < ‖⟪F,separatedInput p q⟫_ℂ‖^2) :
    ∃ (v : LineH) (c : ℝ), PlaneComponent F a p v c := by
  let i : LineH →ₗᵢ[ℂ] H :=
    { toLinearMap := joinL2.toLinearMap.comp (tensorMap volume volume p)
      norm_map' := fun y => (factor_norm p y).trans (by rw [hp.1,one_mul]) }
  let w := i.toContinuousLinearMap.adjoint F
  have hw (y : LineH) : ⟪F,separatedInput p y⟫_ℂ = ⟪w,y⟫_ℂ :=
    (i.toContinuousLinearMap.adjoint_inner_left y F).symm
  rw [hw] at hb
  have hs := norm_inner_le_norm (𝕜 := ℂ) w q
  rw [hq,mul_one] at hs
  have hu : 639/1000 < ‖w‖^2 := hb.trans_le (pow_le_pow_left₀ (norm_nonneg _) hs 2)
  have hj : ‖w‖ ≤ 1 := by
    have he := norm_inner_le_norm (𝕜 := ℂ) F (separatedInput p w)
    rw [hw,inner_self_eq_norm_sq_to_K,hf,factor_norm,hp.1,one_mul,one_mul,
      norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at he
    nlinarith only [he]
  obtain ⟨hw₀,hc,hc'⟩ := scale_bounds hu hj
  refine ⟨((‖w‖⁻¹:ℝ):ℂ) • w,‖w‖⁻¹,hp,?_,hc,hc',?_⟩
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hw₀.ne']
  · intro y
    rw [hw,inner_smul_left,Complex.conj_ofReal]

theorem PlaneLarge.component (h : PlaneLarge F) (hf : ‖F‖ = 1) :
    ∃ (a : ℂ) (p : PlaneH) (v : LineH) (c : ℝ), PlaneComponent F a p v c := by
  obtain ⟨a,p,q,hp,hq,hb⟩ := h
  exact ⟨a,p,hp.component hf hq hb⟩

theorem PlaneComponent.unit (h : PlaneComponent F a p v c) : ‖separatedInput p v‖ = 1 := by
  rw [factor_norm,h.plane.1,h.line,one_mul]

theorem PlaneComponent.pair (h : PlaneComponent F a p v c) :
    c*⟪F,separatedInput p v⟫_ℝ = 1 := by
  have he := h.tests v
  rw [inner_self_eq_norm_sq_to_K,h.line] at he
  have hi := congrArg Complex.re he
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    ] at hi
  norm_num at hi
  have hr (u w : H) : ⟪u,w⟫_ℝ = (⟪u,w⟫_ℂ).re := by
    have ht := norm_sub_sq (𝕜 := ℂ) u w
    change ‖u-w‖^2 = ‖u‖^2 - 2 * (⟪u,w⟫_ℂ).re + ‖w‖^2 at ht
    linarith only [ht,norm_sub_sq_real u w]
  rw [hr]
  exact hi

theorem PlaneComponent.orthogonal (h : PlaneComponent F a p v c) (q : LineH) :
    ⟪(c:ℂ) • F - separatedInput p v,separatedInput p q⟫_ℂ = 0 := by
  rw [inner_sub_left,inner_smul_left,Complex.conj_ofReal,h.tests,factor_inner,
    inner_self_eq_norm_sq_to_K,h.plane.1]
  norm_num

theorem PlaneComponent.line_bound (h : PlaneComponent F a p v c) (hn : ¬ Large F)
    {q : LineH} (hq : Width a q) :
    ‖⟪v,q⟫_ℂ‖^2 < 191/639 := by
  have hc : 0 ≤ c := zero_le_one.trans h.lower
  have hb : ‖⟪F,separatedInput p q⟫_ℂ‖^2 ≤ 191/1000 :=
    le_of_not_gt fun hgt => hn ⟨_,h.plane.product hq,hgt⟩
  rw [← h.tests,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_lt
    (by linarith only [h.upper])

theorem PlaneComponent.dominates (h : PlaneComponent F a p v c)
    {q : LineH} (hq : ‖q‖ = 1) :
    ‖⟪F,separatedInput p q⟫_ℂ‖^2 ≤ ‖⟪F,separatedInput p v⟫_ℂ‖^2 := by
  have hc : 0 < c := zero_lt_one.trans_le h.lower
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < ‖(c:ℂ)‖ by rw [Complex.norm_real,Real.norm_of_nonneg hc.le]; exact hc)
  rw [← norm_mul,← norm_mul,h.tests,h.tests,inner_self_eq_norm_sq_to_K,h.line]
  have hb := norm_inner_le_norm (𝕜 := ℂ) v q
  rw [h.line,hq] at hb
  norm_num at hb ⊢
  exact hb

/-- A component as close to optimal as desired in both variables.
Optimality in the line variable is exact. -/
theorem PlaneLarge.approx (h : PlaneLarge F) (hf : ‖F‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℂ) (p : PlaneH) (v : LineH) (c : ℝ), PlaneComponent F a p v c ∧
      ∀ (b : ℂ) (r : PlaneH) (q : LineH), Width b r → ‖q‖ = 1 →
        ‖⟪F,separatedInput r q⟫_ℂ‖^2 < ‖⟪F,separatedInput p v⟫_ℂ‖^2 + ε := by
  let S : Set ℝ := {x | ∃ (a : ℂ) (p : PlaneH) (v : LineH), Width a p ∧
    ‖v‖ = 1 ∧ x = ‖⟪F,separatedInput p v⟫_ℂ‖^2}
  have hs : BddAbove S := by
    refine ⟨1,?_⟩
    rintro _ ⟨a,p,q,hp,hq,rfl⟩
    have hb := norm_inner_le_norm (𝕜 := ℂ) F (separatedInput p q)
    rw [hf,factor_norm,hp.1,hq,one_mul,one_mul] at hb
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hb 2
  obtain ⟨b,r,w,hr,hw,hb⟩ := h
  have hmem : ‖⟪F,separatedInput r w⟫_ℂ‖^2 ∈ S := ⟨b,r,w,hr,hw,rfl⟩
  have hl : max (639/1000) (sSup S-ε) < sSup S :=
    max_lt (hb.trans_le (le_csSup hs hmem)) (sub_lt_self _ hε)
  obtain ⟨x,hx,hx'⟩ := exists_lt_of_lt_csSup (Set.nonempty_of_mem hmem) hl
  obtain ⟨a,p,q,hp,hq,rfl⟩ := hx
  obtain ⟨h₀,h₁⟩ := max_lt_iff.mp hx'
  obtain ⟨v,c,hv⟩ := hp.component hf hq h₀
  refine ⟨a,p,v,c,hv,fun b r z hr hz => ?_⟩
  have hl' : ‖⟪F,separatedInput r z⟫_ℂ‖^2 ≤ sSup S :=
    le_csSup hs ⟨b,r,z,hr,hz,rfl⟩
  linarith only [hl',h₁,hv.dominates hq]

end Strichartz.Free.Gauss
