module

public import Strichartz.GroundMovingLinearEnergy29
import all Strichartz.GroundMovingLinearEnergy29
public import Strichartz.GroundMovingLinearActual29
import all Strichartz.GroundMovingLinearActual29
public import Strichartz.GroundParseval29
import all Strichartz.GroundParseval29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The actual linear source variance, including the degree-four axis
gain and the exact positive-frequency factor of one half. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.SpectralNextPlaneLimit
open Free Free.Gauss Free.Gauss.Line.Fock
set_option maxHeartbeats 1200000

theorem moving_linear_variance {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) (η : ℂ)
    (hη : ‖η‖=1)
    (h0 : (angularBasis ha c d).repr g (0,0)=0)
    (h1 : (angularBasis ha c d).repr g (1,1)=0)
    (h13 : (shiftedBasis ha c d).repr g (1,3)=0)
    (h22 : (shiftedBasis ha c d).repr g (2,2)=0)
    (h31 : (shiftedBasis ha c d).repr g (3,1)=0) :
    Integrable (fun t : ℝ => OscTime.μ a t*((7/3:ℝ)*(η*movingLinear ha c d t g).re)^2) ∧
    (∫ t : ℝ,OscTime.μ a t*((7/3:ℝ)*(η*movingLinear ha c d t g).re)^2)≤
      (229/1000:ℝ)^2*evenMass (shiftedBasis ha c d) g := by
  have hc : Summable (fun n => ‖η*movingLinearCoeff ha c d g n‖) := by
    simpa only [norm_mul,hη,one_mul] using moving_linear_coeff_summable ha c d g
  have hs (t : ℝ) : HasSum (fun n => (η*movingLinearCoeff ha c d g n)*OscTime.ρ a t^n)
      (η*movingLinear ha c d t g) := by
    simpa only [mul_assoc] using (moving_linear_series ha c d g t).mul_left η
  have hp := OscTime.positive_series_real_parseval ha (fun n => η*movingLinearCoeff ha c d g n)
    hc (by simp [movingLinearCoeff,h0]) (fun t => η*movingLinear ha c d t g) hs
  simp only [norm_mul,hη,one_mul] at hp
  have he : (fun t : ℝ => OscTime.μ a t*((7/3:ℝ)*(η*movingLinear ha c d t g).re)^2)=
      (fun t : ℝ => (49/9:ℝ)*(OscTime.μ a t*(η*movingLinear ha c d t g).re^2)) := by
    funext t
    ring
  rw [he]
  refine ⟨hp.1.const_mul _,?_⟩
  rw [integral_const_mul,hp.2]
  have hb := moving_linear_energy ha c d g h0 h1 h13 h22 h31
  have hn := evenMass_nonneg (shiftedBasis ha c d) g
  nlinarith only [hb,hn]

theorem source_linear_variance {a : ℂ} (ha : 0<a.re) (c z : ℂ) (p : LineH) (g : PlaneH)
    (hp : p=z • Basis.shifted ha c 0) (hz : ‖z‖=1)
    (h0 : (angularBasis ha c c).repr g (0,0)=0)
    (h1 : (angularBasis ha c c).repr g (1,1)=0)
    (h13 : (shiftedBasis ha c c).repr g (1,3)=0)
    (h22 : (shiftedBasis ha c c).repr g (2,2)=0)
    (h31 : (shiftedBasis ha c c).repr g (3,1)=0) :
    Integrable (fun t : ℝ => OscTime.μ a t*(sourceLinear a c p g t)^2) ∧
    (∫ t : ℝ,OscTime.μ a t*(sourceLinear a c p g t)^2)≤
      ((229/1000:ℝ)*evenAmplitude (shiftedBasis ha c c) g)^2 := by
  simp only [source_linear_phase ha c z p g hp]
  rw [mul_pow,evenAmplitude_sq]
  exact moving_linear_variance ha c c g (conj (z*z))
    (by rw [Complex.norm_conj,norm_mul,hz,one_mul]) h0 h1 h13 h22 h31

end Strichartz.SpectralNextPlaneLimit
