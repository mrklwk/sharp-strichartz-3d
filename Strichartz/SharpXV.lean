module

public import Strichartz.BasisColumnTest
import all Strichartz.BasisColumnTest
public import Strichartz.SharpXIV
import all Strichartz.SharpXIV
public import Strichartz.BasisIntegrals
import all Strichartz.BasisIntegrals

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The exact sharp constant under finite oscillator identities

The line Hermites, signed plane frame, exceptional directions and
passage to arbitrary L² inputs are all constructed in this project.
The two spacetime integrations for finite sums remain hypotheses. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ENNReal
namespace Strichartz.Free
open Gauss Lens Variational SmoothMax
namespace Gauss.Signed.Coordinates
open Projection.Schur
variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)
    {v : LineH} {F : H} {c : ℝ}

theorem square_cost (F : H) (p : PlaneH) (v : LineH) (c : ℝ) :
    square volume (Free.U F) (Free.U (separatedInput p v)) c Projection.A =
      cost (separatedInput p v) (input F p v c) := by
  apply integral_congr_ae
  filter_upwards [test_ae F p v c] with z hz
  rw [hz,test]

theorem signed (h : w.DenseBound) (hf : ‖F‖ = 1) (hc : PlaneComponent F a p v c)
    (hb : BestPlane F p v) (hv : SmallLine a v) : SignedPlane F p v c := by
  unfold SignedPlane
  rw [square_cost]
  refine (w.extend h hc.line _).trans ?_
  have hD := (Line.Fock.vacuum_bound hp.2.1 hc.line hv).le
  have hg : ‖project p (input F p v c)‖^2 = (1-Projection.A*c^2)^2 := by
    rw [project_input hc,norm_smul,Complex.norm_real,Real.norm_eq_abs,hc.line,mul_one,sq_abs]
  rw [bound,w.no_penalty hc hb,add_zero,bottomEnergy,difference_vacuum hc hp.2.1,
    mass hc hf,hg]
  have h₂ : R * ((1-Projection.A*c^2)^2+(c^2-1)) +
      (Q-R)*(1-Projection.A*c^2)^2 +
      (m+s-Q)*((1-Projection.A*c^2)^2 * ‖Line.Fock.vacuum hp.2.1 v‖^2) ≤
      Projection.coeff (468/1000)*(1-Projection.A*c^2)^2 + 511/1000*(c^2-1) := by
    unfold Projection.coeff R Q m s
    linarith only [mul_le_mul_of_nonneg_left hD (sq_nonneg (1-Projection.A*c^2))]
  refine (mul_le_mul_of_nonneg_left h₂ constant_pos.le).trans ?_
  rw [mul_comm constant]
  refine mul_le_mul_of_nonneg_left gaussian_le_value ?_
  have ht : 0 ≤ c^2-1 := by nlinarith only [hc.lower]
  unfold Projection.coeff
  have hu : 0 ≤ 1-(468/1000:ℝ) := by norm_num
  positivity

end Gauss.Signed.Coordinates

namespace Gauss

theorem signed_of_finite (h : Signed.FiniteOscillator) : SignedEstimate := by
  intro n F a p v c hm hc hb hv
  let w := Signed.Coordinates.standard hc.plane
  exact w.signed (w.dense_of_integrals (h a p hc.plane)) hm.1.1 hc hb hv

theorem range_of_finite (h : Signed.FiniteOscillator) : SignedRange := by
  intro n F a p v c hm hc hb ht _
  exact signed_of_finite h n F a p v c hm hc hb ht

end Gauss

theorem sharp_constant_of_modes
    (hm : PolynomialTest.FiniteTest) (hs : Signed.FiniteOscillator)
    (hd : Stability.Data) (ht : Stability.Table) (he : RefinedArc) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  sharp_constant_after_line hm (range_of_finite hs) hd ht he

theorem sharp_constant_of_even_columns
    (hm : PolynomialTest.FiniteTest) (hs : Signed.FiniteOscillator)
    (hd : Stability.Data) (hc : Stability.Hermite.EvenColumns)
    (ht : Stability.Hermite.ExactInput) (he : RefinedArc) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) :=
  sharp_constant_of_modes hm hs hd
    (Stability.Hermite.table_of_exact_input (Stability.Hermite.frames_of_even hc) ht) he

end Strichartz.Free
