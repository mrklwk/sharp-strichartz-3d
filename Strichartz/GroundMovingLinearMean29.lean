module

public import Strichartz.GroundMovingLinearMatrix29
import all Strichartz.GroundMovingLinearMatrix29
public import Strichartz.OscTimePhase
import all Strichartz.OscTimePhase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Absolute summability and exact time cancellation of the actual
moving Gaussian linear functional for arbitrary L² data. -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.SpectralNextPlaneLimit
open Free Free.Gauss
set_option maxHeartbeats 1200000

def movingLinearCoeff {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) (n : ℕ) : ℂ :=
  (2/5:ℂ)^n*(angularBasis ha c d).repr g (n,n)

theorem moving_linear_coeff_bound {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) (n : ℕ) :
    ‖movingLinearCoeff ha c d g n‖≤(2/5:ℝ)^n*‖g‖ := by
  have h := norm_inner_le_norm (𝕜:=ℂ) (angularBasis ha c d (n,n)) g
  rw [(angularBasis ha c d).orthonormal.norm_eq_one,one_mul] at h
  rw [movingLinearCoeff,norm_mul,norm_pow]
  norm_num
  simpa only [HilbertBasis.repr_apply_apply] using h

theorem moving_linear_coeff_summable {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) :
    Summable (fun n => ‖movingLinearCoeff ha c d g n‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (moving_linear_coeff_bound ha c d g)
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤2/5) (by norm_num)).mul_right ‖g‖

theorem moving_linear_series {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) (t : ℝ) :
    HasSum (fun n => movingLinearCoeff ha c d g n*OscTime.ρ a t^n)
      (movingLinear ha c d t g) := by
  refine (moving_linear_hasSum ha c d t g).congr_fun fun n => ?_
  unfold movingLinearCoeff
  ring

theorem moving_linear_integrable {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) :
    Integrable (fun t : ℝ => (OscTime.μ a t:ℂ)*movingLinear ha c d t g) := by
  have hi := (moving_time_integrable ha c d (shiftedBasis ha c d (0,0)) g).const_mul (5/3:ℂ)
  convert hi using 1
  ext t
  unfold movingLinear
  ring

theorem moving_linear_mean {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) :
    (∫ t : ℝ,(OscTime.μ a t:ℂ)*movingLinear ha c d t g)=
      (angularBasis ha c d).repr g (0,0) := by
  let b := fun n => ‖movingLinearCoeff ha c d g n‖
  let F := fun n : ℕ => fun t : ℝ => movingLinearCoeff ha c d g n*
    ((OscTime.μ a t:ℂ)*OscTime.ρ a t^n)
  have hb : Summable b := moving_linear_coeff_summable ha c d g
  have ht (t : ℝ) : HasSum (fun n => F n t)
      ((OscTime.μ a t:ℂ)*movingLinear ha c d t g) := by
    refine ((moving_linear_series ha c d g t).mul_left (OscTime.μ a t:ℂ)).congr_fun fun n => ?_
    dsimp only [F]
    ring
  have hs : HasSum (fun n => ∫ t,F n t)
      (∫ t : ℝ,(OscTime.μ a t:ℂ)*movingLinear ha c d t g) := by
    refine hasSum_integral_of_dominated_convergence (F:=F) (fun n t => b n*OscTime.μ a t)
      (fun n => ((OscTime.power_integrable ha n).const_mul _).aestronglyMeasurable)
      ?_ (.of_forall fun t => hb.mul_right (OscTime.μ a t)) ?_ (.of_forall ht)
    · intro n
      filter_upwards with t
      simp only [F,b,norm_mul,norm_pow,OscTime.ρ_norm ha,one_pow,mul_one,
        Complex.norm_real,Real.norm_of_nonneg (OscTime.μ_pos ha t).le,le_refl]
    · simpa only [tsum_mul_right] using (OscTime.μ_integrable ha).const_mul (∑' n,b n)
  have he (n : ℕ) : (∫ t,F n t)=
      if n=0 then (angularBasis ha c d).repr g (0,0) else 0 := by
    dsimp only [F]
    erw [integral_const_mul,OscTime.power_mean ha]
    by_cases hn : n=0
    · simp [hn,movingLinearCoeff]
    · simp [hn,zero_pow hn]
  simp_rw [he] at hs
  exact hs.tsum_eq.symm.trans (by simp)

theorem moving_linear_mean_zero {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH)
    (h0 : (angularBasis ha c d).repr g (0,0)=0) :
    (∫ t : ℝ,(OscTime.μ a t:ℂ)*movingLinear ha c d t g)=0 := by
  rw [moving_linear_mean,h0]

end Strichartz.SpectralNextPlaneLimit
