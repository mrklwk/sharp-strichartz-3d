module

public import Strichartz.WeightedLowMovingFinite
import all Strichartz.WeightedLowMovingFinite
public import Strichartz.CoordinatesOrigin29
import all Strichartz.CoordinatesOrigin29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The sharp finite moving Gaussian second-moment estimate, for every
width and center and with no abstract coordinate-frame premise. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.SpectralNextPlaneLimit
open Free Free.Gauss Signed Coordinates WeightedLow

theorem finite_angular_second {a : ℂ} (ha : 0<a.re) (c d : ℂ)
    (D : Finset Sector) (S : Sector → Finset ℕ) (b : Sector → ℕ → ℂ)
    (hD : ∀ j ∈ D,¬(j.1=0 ∧ j.2=1))
    (hb : ∀ j ∈ D,∀ n,2*n+j.1≤2 → b j n=0) :
    movingSecond a c d (∑ j ∈ D,∑ n ∈ S j,b j n •
      Angular.mode (shiftedBasis ha c d) (n,j))≤
      (3/10:ℝ)*‖∑ j ∈ D,∑ n ∈ S j,b j n •
        Angular.mode (shiftedBasis ha c d) (n,j)‖^4 :=
  moving_angular_second origin rfl rfl ha c d D S b hD hb

theorem finite_angular_second_integral {a : ℂ} (ha : 0<a.re) (c d : ℂ)
    (D : Finset Sector) (S : Sector → Finset ℕ) (b : Sector → ℕ → ℂ)
    (hD : ∀ j ∈ D,¬(j.1=0 ∧ j.2=1))
    (hb : ∀ j ∈ D,∀ n,2*n+j.1≤2 → b j n=0) :
    (25/9:ℝ)*(∫ t : ℝ,OscTime.μ a t*
      (∫ x : Lens.Plane,movingValue a c d t x*
        ‖planeRep (∑ j ∈ D,∑ n ∈ S j,b j n •
          Angular.mode (shiftedBasis ha c d) (n,j)) (t,x)‖^2)^2)≤
      (3/10:ℝ)*‖∑ j ∈ D,∑ n ∈ S j,b j n •
        Angular.mode (shiftedBasis ha c d) (n,j)‖^4 := by
  simpa only [moving_second_integral] using finite_angular_second ha c d D S b hD hb

end Strichartz.SpectralNextPlaneLimit
