module

public import Strichartz.SixDiskPlane
import all Strichartz.SixDiskPlane
public import Strichartz.SixDiskRadial
import all Strichartz.SixDiskRadial
public import Strichartz.SixSlotMoment
import all Strichartz.SixSlotMoment

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Conditional moment in the relative disk

The planar rotation projects a translated monomial onto its diagonal.
The beta law then averages the radial powers, including the two-slot
case with no further planes. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace Strichartz.Free.Stability.Six

variable (n a b : ℕ) (u v : ℂ)
  (hv : v * conj v = ((n:ℂ)+1)/((n:ℂ)+2))
  {f : ℝ → ℂ} (hf : Measurable f)
  (hi : ∀ j : ℕ, Integrable (fun z : Plane₂ × ℝ =>
    (↑‖z.1‖:ℂ)^j * f (‖z.1‖^2/2+z.2)) (V.prod (tailLaw n)))

private def diskCoeff (j : ℕ) : ℂ :=
  (a.choose j:ℂ)*(b.choose j:ℂ)*u^(a-j)*conj u^(b-j)*
    (((↑(n+2):ℂ)-1)/↑(n+2))^j

private def diskPower (j : ℕ) (s : ℝ) : ℂ :=
  (2*(s:ℂ))^j / (↑((n+j).choose j):ℂ)

private theorem disk_poly (s : ℝ) (w : ℂ) :
    momentPoly (n+2) a b u s * w =
    ∑ j ∈ range (min a b+1), diskCoeff n a b u j * (diskPower n j s * w) := by
  simp only [momentPoly,sum_mul,Nat.add_sub_cancel,diskCoeff,diskPower,mul_assoc]

include hf hi in
theorem disk_poly_integrable :
    Integrable (fun s => momentPoly (n+2) a b u s * f s) (law n) := by
  simp_rw [disk_poly]
  exact integrable_finsetSum _ (fun j _ =>
    (tail_radial_moment n j hf (hi (2*j))).1.const_mul _)

include hv hf hi in
theorem disk_moment :
    (∫ z : Plane₂ × ℝ, (u+v*zeta z.1)^a * conj (u+v*zeta z.1)^b *
      f (‖z.1‖^2/2+z.2) ∂V.prod (tailLaw n)) =
      ∫ s, momentPoly (n+2) a b u s * f s ∂law n := by
  have hC : ((↑(n+2):ℂ)-1)/↑(n+2) = v*conj v := by rw [hv]; push_cast; ring
  have hm (j : ℕ) : Integrable (fun s => diskCoeff n a b u j * (diskPower n j s * f s))
      (law n) := (tail_radial_moment n j hf (hi (2*j))).1.const_mul _
  rw [disk_angular a b u v hf hi]
  simp_rw [disk_poly]
  rw [integral_finsetSum _ (fun j _ => hm j)]
  apply sum_congr rfl
  intro j _
  rw [(tail_radial_moment n j hf (hi (2*j))).2,← hC]
  exact (integral_const_mul (diskCoeff n a b u j) (fun s => diskPower n j s * f s)).symm

end Strichartz.Free.Stability.Six
