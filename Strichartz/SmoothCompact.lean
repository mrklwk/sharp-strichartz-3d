module

public import Strichartz.SmoothCompactKernel
import all Strichartz.SmoothCompactKernel
public import Strichartz.SmoothCompactWeight
import all Strichartz.SmoothCompactWeight
public import Strichartz.MomentumWave
import all Strichartz.MomentumWave

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Compactness of the Gaussian regularization in every finite dimension

After the final inverse Fourier transform is removed, the operator has
an explicit square-integrable kernel. Both masks are needed here.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Smooth

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem cutoff_integral (n : ℕ) (f : DimFlow.Input E) :
    ⇑(cut E n (DimFlow.fourier E (cut E n f))) =ᵐ[volume]
      fun y => ∫ x, cutoffKernel n (x,y) * f x := by
  have hi : Integrable (⇑(cut E n f)) :=
    ((cutoff_memLp E n).integrable_mul (Lp.memLp f)).congr (cut_ae n f).symm
  have h := Collision.wave_ae (J := (id : E → E)) measurable_id hi (cut E n f) (fun _ => rfl)
  filter_upwards [cut_ae n (DimFlow.fourier E (cut E n f)),h] with y hy hw
  change Collision.wave id (cut E n f) y = DimFlow.fourier E (cut E n f) y at hw
  rw [hy,← hw]
  refine Eq.trans (integral_const_mul (μ := volume) (mask n y : ℂ)
    (fun x => Complex.exp (↑(-2*π*⟪x,y⟫_ℝ) * Complex.I) * cut E n f x)).symm ?_
  apply integral_congr_ae
  filter_upwards [cut_ae n f] with x hx
  simp only [cutoffKernel,hx,mul_assoc]

variable (E) in
theorem compact_approx (n : ℕ) : IsCompactOperator (approx E n) := by
  have h := ProductL2.compact_of_integral_kernel
    (fun f => cut E n (DimFlow.fourier E (cut E n f)))
    (cutoffKernel_mem E n) (cutoff_integral n)
  exact h.continuous_comp (DimFlow.fourier E).symm.continuous

end Strichartz.Free.Smooth
