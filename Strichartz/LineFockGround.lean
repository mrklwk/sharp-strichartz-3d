module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import all Mathlib.LinearAlgebra.Complex.FiniteDimensional

public import Strichartz.LineFockFrame
import all Strichartz.LineFockFrame

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact fourth moment formula as the mass in the difference Gaussian. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock
open Projection Projection.Model ProductL2

theorem dilation (f : ℂ → ℝ) :
    (∫ z, f (√2 • z) ∂area) = (1/2)*(∫ z, f z ∂area) := by
  rw [area,integral_smul_measure,integral_smul_measure
    ]
  erw [Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ) f (√2) (hR := sqrt_nonneg 2),
    Complex.finrank_real_complex,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp only [smul_eq_mul]
  ring

variable {a : ℂ} (ha : 0 < a.re)

def vacuum (ha : 0 < a.re) (v : LineH) : LineH :=
  Row.B (beam (tensor v v)) (unitPacket ha 0)

theorem vacuum_inner (v : LineH) (z : ℂ) :
    ⟪vacuum ha v,unitPacket ha (√2 • z)⟫_ℂ = ⟪v,unitPacket ha z⟫_ℂ^2 := by
  rw [vacuum,Row.inner_B,← unit_beam ha z,LinearIsometry.inner_map_map,inner_tensor,sq]

theorem vacuum_value (v : LineH) (z : ℂ) :
    b * overlap (transform a (vacuum ha v)) (√2 • z) = b^2 * (overlap (transform a v) z)^2 := by
  rw [← mul_pow,coherent ha,coherent ha,vacuum_inner,norm_pow]

theorem ground (v : LineH) :
    ‖vacuum ha v‖^2 = 2*b^2*(∫ z, (overlap (transform a v) z)^2 ∂area) := by
  have hb : b ≠ 0 := by norm_num [b]
  have he := congrArg (fun f : ℂ → ℝ => ∫ z, f z ∂area) (funext (vacuum_value ha v))
  rw [integral_const_mul,integral_const_mul,dilation,resolution ha] at he
  field_simp at he
  linarith only [he]

end Strichartz.Free.Gauss.Line.Fock
