module

public import Strichartz.Euler
import all Strichartz.Euler
public import Strichartz.LinearVersion
import all Strichartz.LinearVersion

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The supporting slope in every real direction -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free.Variational

/-- The input pairing A need not be positive or nonzero. -/
theorem slope {K W A I : ℝ}
    (h : ∀ r : ℝ, K + 10/3*r*I ≤ K * (1 + 2*r*A + r^2*W) ^ (5/3 : ℝ)) :
    I = K*A := by
  let F := fun r : ℝ => K * (1 + 2*r*A + r^2*W) ^ (5/3 : ℝ) - (K + 10/3*r*I)
  have hm : IsMinOn F Set.univ 0 := by
    rw [isMinOn_univ_iff]
    intro r
    have hzero : F 0 = 0 := by simp [F]
    rw [hzero]
    exact sub_nonneg.mpr (h r)
  have hmin : IsLocalMin F 0 := hm.isLocalMin Filter.univ_mem
  have hid := hasDerivAt_id' (0 : ℝ)
  have hq : HasDerivAt (fun r : ℝ => 1 + 2*r*A + r^2*W) (2*A) 0 := by
    have haux := (((hid.const_mul 2).mul_const A).const_add 1).add ((hid.pow 2).mul_const W)
    norm_num at haux
    exact haux
  have hpow := hq.rpow_const (Or.inr (by norm_num : (1:ℝ) ≤ 5/3))
  have hder := (hpow.const_mul K).sub (((hid.const_mul (10/3)).mul_const I).const_add K)
  have heq := hmin.hasDerivAt_eq_zero hder
  norm_num at heq
  linarith only [heq]

theorem euler_direction {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → ℂ} {K W A : ℝ}
    (hint : ∀ r : ℝ, Integrable (fun x => ‖u x + r • v x‖ ^ (10/3 : ℝ)) μ)
    (hmass : (∫ x, ‖u x‖ ^ (10/3 : ℝ) ∂μ) = K)
    (hmax : ∀ r : ℝ, (∫ x, ‖u x + r • v x‖ ^ (10/3 : ℝ) ∂μ) ≤
      K * (1 + 2*r*A + r^2*W) ^ (5/3 : ℝ)) :
    Integrable (fun x => ‖u x‖ ^ (4/3 : ℝ) * (star (u x) * v x).re) μ ∧
    (∫ x, ‖u x‖ ^ (4/3 : ℝ) * (star (u x) * v x).re ∂μ) = K*A := by
  have hu : Integrable (fun x => ‖u x‖ ^ (10/3 : ℝ)) μ := by simpa using hint 0
  have hv := euler_integrable hint
  refine ⟨hv,slope (W := W) ?_⟩
  intro r
  have hlo := hv.const_mul (10/3*r)
  have he := integral_mono (hu.add hlo) (hint r) (fun x => euler_support (u x) (v x) r)
  simp only [Pi.add_apply,integral_add hu hlo,integral_const_mul,hmass] at he
  exact he.trans (hmax r)

theorem U_mul (c : ℂ) (f : H) :
    U (c • f) =ᵐ[volume] fun z => c * U f z := by
  have hm : Measurable (fun z => c * U f z) := measurable_const.mul (measurable_U f)
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (measurable_U _) hm)).2
  refine Filter.Eventually.of_forall fun t => ?_
  have he : ∀ᵐ x ∂volume, flow t (c • f) x = c * flow t f x := by
    have heq := flow_linear t c 0 f f
    rw [zero_smul,add_zero,zero_smul,add_zero] at heq
    rw [heq]
    exact Lp.coeFn_smul c (flow t f)
  filter_upwards [U_slice t (c • f),U_slice t f,coord_volume.quasiMeasurePreserving.ae he]
    with x hx hy hz
  exact hx.trans (hz.trans (by rw [hy]))

end Strichartz.Free.Variational
