module

public import Strichartz.OddMultiplierMoving
import all Strichartz.OddMultiplierMoving
public import Strichartz.MultiplierTimeBound
import all Strichartz.MultiplierTimeBound
public import Strichartz.HermiteMovingParity
import all Strichartz.HermiteMovingParity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The two parity multipliers combine to a single inequality on the
actual evolving L² function. The correction pairs with the full remainder. -/
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Real Polynomial
open scoped InnerProductSpace
namespace Strichartz.Schmidt.Replace
open Free Free.Gauss.Line.Fock Free.Gauss.Line.Fock.Basis GaussianMoments

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

def parityForm (t : ℝ) (b : LineH) : ℝ :=
  (evolvedForm evenPolynomial a c t (hermiteSelect ha c evenModes b)
    (hermiteSelect ha c evenModes b)).re+
  (evolvedForm oddPolynomial a c t (hermiteSelect ha c evenModesᶜ b)
    (hermiteSelect ha c evenModesᶜ b)).re

theorem multiplier_moving_form (t : ℝ) {X : ℝ} (hX : 0 ≤ X)
    (z : ℂ) (b : LineH) (hb : ⟪unitPacket ha c,b⟫_ℂ=0) :
    kappa*X^(2/3:ℝ)*(evolvedForm Polynomial.X a c t
      (z • unitPacket ha c+b) (z • unitPacket ha c+b)).re ≤
      (A*X+B)*‖z‖^2+E*X*‖b‖^2+parityForm ha c t b+
      2*(evolvedForm correctionPolynomial a c t (z • unitPacket ha c) b).re := by
  let be := hermiteSelect ha c evenModes b
  let bo := hermiteSelect ha c evenModesᶜ b
  have he (n : ℕ) (hn : ¬Even n) : (shifted ha c).repr be n=0 :=
    hermite_select_outside ha c evenModes b n hn
  have ho (n : ℕ) (hn : Even n) : (shifted ha c).repr bo n=0 :=
    hermite_select_outside ha c evenModesᶜ b n (by simpa only [Set.mem_compl_iff,not_not,evenModes,Set.mem_setOf_eq] using hn)
  have hge (n : ℕ) (hn : ¬Even n) :
      (shifted ha c).repr (z • unitPacket ha c+be) n=0 := by
    simp only [map_add,lp.coeFn_add,Pi.add_apply,ground_odd_coefficient ha c z n hn,he n hn,add_zero]
  have hbe : ⟪unitPacket ha c,be⟫_ℂ=0 := by
    have hz : (shifted ha c).repr b 0=0 := by
      simpa only [HilbertBasis.repr_apply_apply,shifted_zero] using hb
    simpa only [HilbertBasis.repr_apply_apply,shifted_zero] using
      hermite_select_zero ha c evenModes b 0 hz
  have hev := even_moving_form ha c t hX z be hbe
  have hod := odd_moving_form ha c t hX bo
  have hpair := evolved_form_even_odd ha c Polynomial.X t
    (z • unitPacket ha c+be) bo hge ho
  have hsplit := evolved_form_add_diagonal (a:=a) c Polynomial.X t
    (z • unitPacket ha c+be) bo hpair.1 hpair.2
  have hpart : be+bo=b := hermite_select_partition ha c evenModes b
  rw [add_assoc,hpart] at hsplit
  have hcross := (evolved_form_even_odd ha c correctionPolynomial t
    (z • unitPacket ha c) bo (ground_odd_coefficient ha c z) ho).1
  have hcor : evolvedForm correctionPolynomial a c t (z • unitPacket ha c) b=
      evolvedForm correctionPolynomial a c t (z • unitPacket ha c) be := by
    rw [← hpart,evolved_form_add_right,hcross,add_zero]
  have hnorm : ‖be‖^2+‖bo‖^2=‖b‖^2 := hermite_select_norms ha c evenModes b
  rw [hsplit,Complex.add_re,hcor]
  unfold parityForm
  change _ ≤ (A*X+B)*‖z‖^2+E*X*‖b‖^2+
    ((evolvedForm evenPolynomial a c t be be).re+(evolvedForm oddPolynomial a c t bo bo).re)+_
  rw [← hnorm]
  linarith only [hev,hod]

theorem multiplier_energy_form (t : ℝ) (b : LineH) :
    multiplierEnergy ha c b t=Free.Gauss.OscTime.μ a t*parityForm ha c t b := by
  simp only [multiplierEnergy,parityForm,evolved_form_quadratic,Complex.ofReal_re,
    movingWeight,even_polynomial_eval,odd_polynomial_eval,mul_add]

end Strichartz.Schmidt.Replace
