module

public import Strichartz.FactorFlowGroup
import all Strichartz.FactorFlowGroup

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Gaussian cutoffs and their Fourier conjugates -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.Smooth
open DimFlow

structure Weight (X : Type) [MeasurableSpace X] where
  val : X → ℝ
  meas : Measurable val
  bound : ∀ x, |val x| ≤ 1

namespace Weight
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

def applyWt (w : Weight X) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  MemLp.toLp (fun x => (w.val x : ℂ) * f x) (by
    refine (Lp.memLp f).mono (w.meas.complex_ofReal.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)) ?_
    filter_upwards with x
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (w.bound x))

private theorem applyWt_ae (w : Weight X) (f : Lp ℂ 2 μ) :
    ⇑(w.applyWt f) =ᵐ[μ] fun x => (w.val x : ℂ) * f x := MemLp.coeFn_toLp _

private theorem applyWt_le (w : Weight X) (f : Lp ℂ 2 μ) : ‖w.applyWt f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [w.applyWt_ae f] with x h
  rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (w.bound x)

def act (w : Weight X) (μ : Measure X) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    ({ toFun := w.applyWt
       map_add' := by
         intro f g
         apply Lp.ext
         filter_upwards [w.applyWt_ae (f+g),w.applyWt_ae f,w.applyWt_ae g,
           Lp.coeFn_add f g,Lp.coeFn_add (w.applyWt f) (w.applyWt g)] with x h a b c d
         simp only [h,a,b,c,d,Pi.add_apply,mul_add]
       map_smul' := by
         intro c f
         rw [RingHom.id_apply]
         apply Lp.ext
         filter_upwards [w.applyWt_ae (c • f),w.applyWt_ae f,
           Lp.coeFn_smul c f,Lp.coeFn_smul c (w.applyWt f)] with x h a b d
         simp only [h,a,b,d,Pi.smul_apply,smul_eq_mul,mul_left_comm] } :
      Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) 1 (fun f => by simpa using w.applyWt_le f)

theorem act_ae (w : Weight X) (f : Lp ℂ 2 μ) :
    ⇑(w.act μ f) =ᵐ[μ] fun x => (w.val x : ℂ) * f x := w.applyWt_ae f

theorem act_le (w : Weight X) (f : Lp ℂ 2 μ) : ‖w.act μ f‖ ≤ ‖f‖ := w.applyWt_le f

theorem act_inner (w : Weight X) (f g : Lp ℂ 2 μ) :
    ⟪w.act μ f,g⟫_ℂ = ⟪f,w.act μ g⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [w.act_ae f,w.act_ae g] with x hx hy
  simp only [RCLike.inner_apply,hx,hy,map_mul,Complex.conj_ofReal]
  ring
end Weight

variable {E : Type} [NormedAddCommGroup E]

def mask (n : ℕ) (x : E) : ℝ := Real.exp (-‖x‖^2 / ((n:ℝ)+1))

theorem continuous_mask (n : ℕ) : Continuous (mask n : E → ℝ) := by
  unfold mask
  fun_prop

theorem mask_pos (n : ℕ) (x : E) : 0 < mask n x := Real.exp_pos _

theorem mask_le (n : ℕ) (x : E) : mask n x ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (E) in
def cut (n : ℕ) : Input E →L[ℂ] Input E :=
  Weight.act ⟨mask n,(continuous_mask n).measurable,
    fun x => (abs_of_pos (mask_pos n x)).trans_le (mask_le n x)⟩ volume

theorem cut_ae (n : ℕ) (f : Input E) :
    ⇑(cut E n f) =ᵐ[volume] fun x => (mask n x : ℂ) * f x := by
  unfold cut
  exact Weight.act_ae _ f

theorem cut_le (n : ℕ) (f : Input E) : ‖cut E n f‖ ≤ ‖f‖ := by
  unfold cut
  exact Weight.act_le _ f

variable (E) in
def approx (n : ℕ) : Input E →L[ℂ] Input E :=
  (DimFlow.fourier E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((cut E n).comp ((DimFlow.fourier E).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (cut E n)))

theorem approx_apply (n : ℕ) (f : Input E) :
    approx E n f = (DimFlow.fourier E).symm (cut E n (DimFlow.fourier E (cut E n f))) := rfl

theorem approx_le (n : ℕ) (f : Input E) : ‖approx E n f‖ ≤ ‖f‖ := by
  rw [approx_apply,LinearIsometryEquiv.norm_map]
  exact (cut_le n _).trans (((DimFlow.fourier E).norm_map _).trans_le (cut_le n _))

end Strichartz.Free.Smooth
