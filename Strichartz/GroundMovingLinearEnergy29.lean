module

public import Strichartz.GroundMovingLinearMean29
import all Strichartz.GroundMovingLinearMean29
public import Strichartz.GroundAngularEven29
import all Strichartz.GroundAngularEven29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact coefficient energy budget for the moving source linear moment. -/
noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.SpectralNextPlaneLimit
open Free Free.Gauss
set_option maxHeartbeats 1200000

theorem moving_linear_coeff_sq {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) (n : ℕ) :
    ‖movingLinearCoeff ha c d g n‖^2=(4/25:ℝ)^n*‖(angularBasis ha c d).repr g (n,n)‖^2 := by
  rw [movingLinearCoeff,norm_mul,mul_pow,norm_pow,pow_right_comm]
  norm_num

theorem moving_linear_square_summable {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) :
    Summable (fun n => ‖movingLinearCoeff ha c d g n‖^2) := by
  have hm : Summable (fun n => (4/25:ℝ)^n*‖g‖^2) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤4/25) (by norm_num)).mul_right _
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hm
  intro n
  have h := pow_le_pow_left₀ (norm_nonneg _) (moving_linear_coeff_bound ha c d g n) 2
  have he : ((2/5:ℝ)^n)^2=(4/25:ℝ)^n := by rw [pow_right_comm]; norm_num
  rw [mul_pow,he] at h
  exact h

theorem radial_shell_single {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) (n : ℕ) :
    ‖(angularBasis ha c d).repr g (n,n)‖^2≤
      ∑ i : Fin (2*n+1),‖(angularBasis ha c d).repr g (2*n-i.val,i.val)‖^2 := by
  let j : Fin (2*n+1) := ⟨n,by omega⟩
  have h := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun i : Fin (2*n+1) => ‖(angularBasis ha c d).repr g (2*n-i.val,i.val)‖^2)
    (fun i hi => sq_nonneg _) (mem_univ j)
  simpa only [j,show 2*n-n=n by omega] using h

theorem moving_linear_shell_bound {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH)
    (h0 : (angularBasis ha c d).repr g (0,0)=0)
    (h1 : (angularBasis ha c d).repr g (1,1)=0)
    (h13 : (shiftedBasis ha c d).repr g (1,3)=0)
    (h22 : (shiftedBasis ha c d).repr g (2,2)=0)
    (h31 : (shiftedBasis ha c d).repr g (3,1)=0) (n : ℕ) :
    ‖movingLinearCoeff ha c d g n‖^2≤(12/625:ℝ)*
      ∑ i : Fin (2*n+1),‖(angularBasis ha c d).repr g (2*n-i.val,i.val)‖^2 := by
  rcases n with _ | n
  · simp only [moving_linear_coeff_sq,h0,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero]
    positivity
  rcases n with _ | n
  · simp only [moving_linear_coeff_sq,h1,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero]
    positivity
  rcases n with _ | n
  · have h := radial_four_angular_shell_bound ha c d g h13 h22 h31
    rw [moving_linear_coeff_sq]
    norm_num at h ⊢
    nlinarith only [h]
  · have hp : (4/25:ℝ)^(n+1+1+1)≤12/625 := by
      have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤4/25)
        (by norm_num : (4/25:ℝ)≤1) (show 3≤n+1+1+1 by omega)
      exact h.trans (by norm_num)
    rw [moving_linear_coeff_sq]
    exact (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (radial_shell_single ha c d g _) (by norm_num))

theorem moving_linear_energy {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH)
    (h0 : (angularBasis ha c d).repr g (0,0)=0)
    (h1 : (angularBasis ha c d).repr g (1,1)=0)
    (h13 : (shiftedBasis ha c d).repr g (1,3)=0)
    (h22 : (shiftedBasis ha c d).repr g (2,2)=0)
    (h31 : (shiftedBasis ha c d).repr g (3,1)=0) :
    (∑' n : ℕ,‖movingLinearCoeff ha c d g n‖^2)≤
      (12/625:ℝ)*evenMass (shiftedBasis ha c d) g := by
  rw [←angular_evenMass ha c d g]
  exact hasSum_le (moving_linear_shell_bound ha c d g h0 h1 h13 h22 h31)
    (moving_linear_square_summable ha c d g).hasSum
    ((evenMass_even_shell_hasSum (angularBasis ha c d) g).mul_left (12/625))

end Strichartz.SpectralNextPlaneLimit
