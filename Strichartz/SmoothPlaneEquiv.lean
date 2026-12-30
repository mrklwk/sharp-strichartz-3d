module

public import Strichartz.SmoothPlaneCut
import all Strichartz.SmoothPlaneCut
public import Strichartz.FactorFlowFourier
import all Strichartz.FactorFlowFourier
public import Strichartz.RotateFourier
import all Strichartz.RotateFourier

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Tensor factorization and rotation covariance of the approximants -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free.Smooth

theorem mask_factor (n : ℕ) (x : R3) :
    mask n x = mask n x.ofLp.1 * mask n x.ofLp.2 := by
  unfold mask
  rw [← Real.exp_add,WithLp.prod_norm_sq_eq_of_L2]
  congr 1
  rw [show WithLp.fst x = x.ofLp.1 from rfl, show WithLp.snd x = x.ofLp.2 from rfl]
  ring

theorem cut_factor (n : ℕ) (p : PlaneH) (v : LineH) :
    cut R3 n (separatedInput p v) = separatedInput (cut Plane₂ n p) (cut ℝ n v) := by
  apply Lp.ext
  have he := prodFn_congr (cut_ae n p) (cut_ae n v)
  filter_upwards [cut_ae n (separatedInput p v),factor_ae p v,
    factor_ae (cut Plane₂ n p) (cut ℝ n v),he] with x h₁ h₂ h₃ h₄
  unfold prodFn at h₄
  rw [h₁,h₂,h₃,h₄,mask_factor,Complex.ofReal_mul]
  ring

theorem approx_factor (n : ℕ) (p : PlaneH) (v : LineH) :
    approx R3 n (separatedInput p v) =
      separatedInput (approx Plane₂ n p) (approx ℝ n v) := by
  apply fourier.injective
  change fourier (fourier.symm (cut R3 n (fourier (cut R3 n (separatedInput p v))))) = _
  rw [fourier.apply_symm_apply,cut_factor,fourier_factor,cut_factor,fourier_factor,
    approx_apply,approx_apply,LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem cut_rotate (n : ℕ) (A : Rotation) (f : H) :
    cut R3 n (rotate A f) = rotate A (cut R3 n f) := by
  apply Lp.ext
  filter_upwards [cut_ae n (rotate A f),rotate_ae A f,rotate_congr A (cut_ae n f)]
    with x h k l
  simp only [h,k,l,Function.comp_apply,mask,A.norm_map]

theorem approx_rotate (n : ℕ) (A : Rotation) (f : H) :
    approx R3 n (rotate A f) = rotate A (approx R3 n f) := by
  change fourier.symm (cut R3 n (fourier (cut R3 n (rotate A f)))) = _
  rw [cut_rotate,fourier_rotate,cut_rotate,inverse_rotate]
  rfl

end Strichartz.Free.Smooth
