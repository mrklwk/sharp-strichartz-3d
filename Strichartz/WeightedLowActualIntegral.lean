module

public import Strichartz.WeightedLowActualBound
import all Strichartz.WeightedLowActualBound

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Literal weighted integrals for the actual certified tensor blocks. -/
noncomputable section
open MeasureTheory Real Finset
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow

theorem gaussian_pair_integral (f : TensorH) :
    (⟪f,gaussianPairAct f⟫_ℂ).re=
      (25/9:ℝ)*∫ x,gaussianPairWeight.val x*‖f x‖^2 ∂((volume : Measure Plane₂).prod volume) := by
  have he : (⟪f,gaussianPairWeight.act _ f⟫_ℂ).re=
      ∫ x,gaussianPairWeight.val x*‖f x‖^2 ∂((volume : Measure Plane₂).prod volume) := by
    rw [L2.inner_def]
    calc
      _ = ∫ x,(⟪f x,gaussianPairWeight.act _ f x⟫_ℂ).re
          ∂((volume : Measure Plane₂).prod volume) :=
        (Complex.reCLM.integral_comp_comm
          (L2.integrable_inner (𝕜:=ℂ) f (gaussianPairWeight.act _ f))).symm
      _ = _ := ?_
    apply integral_congr_ae
    filter_upwards [gaussianPairWeight.act_ae f] with x hx
    rw [RCLike.inner_apply',hx]
    have hc : conj (f x)*((gaussianPairWeight.val x:ℂ)*f x)=
        (gaussianPairWeight.val x:ℂ)*(conj (f x)*f x) := by ring
    rw [hc,Complex.conj_mul']
    simp only [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [gaussianPairAct,_root_.smul_apply,inner_smul_right]
  norm_num [Complex.mul_re,he]

variable {p : PlaneH} {hp : Width (1:ℂ) p} (w : Coordinates hp)

theorem actual_tensor_integral_bound (hc : w.c=0) (hd : w.d=0)
    {H l : ℕ} (h : 2*H+2*l≤20) (s : Fin 2) (hs : ¬(l=0 ∧ s=1)) (b : ℕ → ℂ) :
    (25/9:ℝ)*(∫ x,gaussianPairWeight.val x*‖tensorBlock w H l s b x‖^2
      ∂((volume : Measure Plane₂).prod volume))≤
      (29/100:ℝ)*‖tensorBlock w H l s b‖^2 := by
  rw [← gaussian_pair_integral]
  exact actual_tensor_block_bound w hc hd h s hs b

end Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
