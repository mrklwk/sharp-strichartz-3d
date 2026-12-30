module

public import Strichartz.LineFockDiff
import all Strichartz.LineFockDiff
public import Strichartz.SliceSobolev
import all Strichartz.SliceSobolev
public import Strichartz.SliceFluxGradient
import all Strichartz.SliceFluxGradient
public import Strichartz.SliceCutoff
import all Strichartz.SliceCutoff

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Apply planar Sobolev to smooth cutoffs of the weighted squared
modulus of an entire function. -/
noncomputable section
open Real MeasureTheory
open scoped ComplexConjugate
namespace Strichartz.Slice
open Projection.Model

def grad (g : ℂ → ℝ) (z : ℂ) :=
  √((fderiv ℝ g z 1)^2+(fderiv ℝ g z Complex.I)^2)

theorem complex_sobolev {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (hn : ∀ z, 0 ≤ g z) :
    4*π*(∫ z, g z^2) ≤ (∫ z, grad g z)^2 := by
  let e := Complex.equivRealProdCLM.symm
  have h := sobolev (hg.comp e.contDiff) (hc.comp_homeomorph e.toHomeomorph) (fun x => hn _)
  have he (p : ℝ × ℝ) : slope (g ∘ e) p = grad g (e p) := by
    have hd := ((hg.differentiable one_ne_zero (e p)).hasFDerivAt.comp p e.hasFDerivAt).fderiv
    have h1 : e (1,0) = 1 := by simp [e,Complex.equivRealProdCLM_symm_apply]
    have hi : e (0,1) = Complex.I := by simp [e,Complex.equivRealProdCLM_symm_apply]
    simp only [slope,hd,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,h1,hi,grad]
  have hm (f : ℂ → ℝ) : (∫ p, f (e p)) = ∫ z, f z :=
    Complex.volume_preserving_equiv_real_prod.symm.integral_comp' f
  rw [← hm (fun z => g z^2),← hm (grad g)]
  simp only [he,Function.comp_apply] at h
  exact h

variable {A : ℂ → ℂ} {a b : ℝ}

theorem grad_step (hA : Differentiable ℂ A) (hab : a < b) (z : ℂ) :
    grad (fun w => cutoff a b (overlap A w)) z =
      2*(deriv (cutoff a b) (overlap A z)*overlap A z*‖deriv A z / A z - conj z‖) := by
  have hp := cutoff_deriv_nonneg hab (overlap A z)
  have hu := overlap_pos A z
  unfold grad
  rw [chain hA (cutoff_contDiff a b),chain hA (cutoff_contDiff a b),mul_one,Complex.mul_I_re]
  apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [sq_sqrt (by positivity)]
  simp only [mul_pow,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem step_compact (hk : ∀ t, 0 < t → IsCompact {z | t ≤ overlap A z}) (ha : 0 < a) (b : ℝ) :
    HasCompactSupport (fun z => cutoff a b (overlap A z)) := by
  refine HasCompactSupport.intro (hk a ha) fun z hz => ?_
  exact cutoff_zero (le_of_not_ge hz)

theorem step_sobolev (hA : Differentiable ℂ A)
    (hk : ∀ t, 0 < t → IsCompact {z | t ≤ overlap A z}) (ha : 0 < a) (hab : a < b) :
    π*(∫ z, (cutoff a b (overlap A z))^2) ≤
      (∫ z, deriv (cutoff a b) (overlap A z)*overlap A z*‖deriv A z / A z - conj z‖)^2 := by
  have hc : ContDiff ℝ 1 (fun z => cutoff a b (overlap A z)) :=
    (cutoff_contDiff a b).comp (smooth_overlap hA)
  have he := complex_sobolev hc (step_compact hk ha b) (fun _ => cutoff_nonneg hab _)
  simp only [grad_step hA hab,integral_const_mul] at he
  linarith only [he]

end Strichartz.Slice
