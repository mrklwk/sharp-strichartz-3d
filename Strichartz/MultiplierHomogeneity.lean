module

public import Strichartz.PlanarSectionParity
import all Strichartz.PlanarSectionParity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact scalar homogeneity of the parity multiplier. -/
noncomputable section
open MeasureTheory Real Polynomial
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Schmidt.Replace
open Free Free.Gauss.Line.Fock Free.Gauss.Line.Fock.Basis
variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

theorem evolved_form_smul (P : ℝ[X]) (t : ℝ) (z : ℂ) (f : LineH) :
    (evolvedForm P a c t (z • f) (z • f)).re=‖z‖^2*(evolvedForm P a c t f f).re := by
  simp only [evolved_form_operator,map_smul,inner_smul_left,inner_smul_right]
  rw [← mul_assoc,mul_comm z (conj z),Complex.conj_mul',← Complex.ofReal_pow,Complex.re_ofReal_mul]

theorem multiplier_energy_smul (z : ℂ) (f : LineH) (t : ℝ) :
    multiplierEnergy ha c (z • f) t=‖z‖^2*multiplierEnergy ha c f t := by
  have he (K : Set ℕ) : hermiteSelect ha c K (z • f)=z • hermiteSelect ha c K f :=
    map_smul (hermiteSelectLinear ha c K) z f
  simp only [multiplier_energy_form,parityForm,he,evolved_form_smul]
  ring

end Strichartz.Schmidt.Replace
