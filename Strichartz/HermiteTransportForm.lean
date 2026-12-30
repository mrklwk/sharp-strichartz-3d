module

public import Strichartz.HermiteTransport
import all Strichartz.HermiteTransport
public import Strichartz.HermitePolynomialPair
import all Strichartz.HermitePolynomialPair
public import Strichartz.HermiteTimeEstimates
import all Strichartz.HermiteTimeEstimates

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The transported quadratic and bilinear forms are the actual
moving-coordinate multipliers, for arbitrary L² inputs. -/
noncomputable section
open MeasureTheory Real Polynomial Finset Filter
open scoped ComplexConjugate InnerProductSpace Topology
namespace Strichartz.Free.Gauss.Line.Fock.Basis

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ) (t : ℝ)

theorem transport_form_entry (P : ℝ[X]) (m n : ℕ) :
    ⟪hermiteTransport ha c t (shifted ha c m),
      polynomialAct P (hermiteTransport ha c t (shifted ha c n))⟫_ℂ =
      evolvedForm P a c t (shifted ha c m) (shifted ha c n) := by
  rw [hermite_transport_basis,hermite_transport_basis,map_smul,
    inner_smul_left,inner_smul_right,polynomial_act_entry,evolved_form_entry ha]
  simp only [map_pow]
  ring

theorem transport_form_finite (P : ℝ[X]) (S : Finset ℕ) (b d : ℕ → ℂ) :
    ⟪hermiteTransport ha c t (shiftedVector ha c S b),
      polynomialAct P (hermiteTransport ha c t (shiftedVector ha c S d))⟫_ℂ =
      evolvedForm P a c t (shiftedVector ha c S b) (shiftedVector ha c S d) := by
  rw [evolved_form_finite]
  simp only [shiftedVector,map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,
    inner_smul_right,Finset.mul_sum,transport_form_entry]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  ring

theorem transport_form (P : ℝ[X]) (f g : LineH) :
    evolvedForm P a c t f g =
      ⟪hermiteTransport ha c t f,polynomialAct P (hermiteTransport ha c t g)⟫_ℂ := by
  have hF := ((hermiteTransport ha c t).continuous.tendsto f).comp
    (hermite_partial_tendsto ha c f)
  have hG := ((hermiteTransport ha c t).continuous.tendsto g).comp
    (hermite_partial_tendsto ha c g)
  have hP := ((polynomialAct P).continuous.tendsto _).comp hG
  have hl := hF.inner (𝕜:=ℂ) hP
  have hl' : Tendsto (fun N => evolvedForm P a c t (hermitePartial ha c N f)
      (hermitePartial ha c N g)) atTop
      (𝓝 ⟪hermiteTransport ha c t f,polynomialAct P (hermiteTransport ha c t g)⟫_ℂ) := by
    simpa only [Function.comp_apply,hermitePartial,transport_form_finite] using hl
  exact tendsto_nhds_unique (partial_form_tendsto ha c P f g t) hl'

theorem transport_quadratic (P : ℝ[X]) (f : LineH) :
    (∫ x : ℝ, movingWeight P a c t x*‖lineFlow t f x‖^2) =
      ∫ x : ℝ, P.eval (GaussianMoments.coordinate x)*‖hermiteTransport ha c t f x‖^2 := by
  have h := transport_form ha c t P f f
  rw [evolved_form_quadratic,polynomial_act_quadratic] at h
  exact_mod_cast h

end Strichartz.Free.Gauss.Line.Fock.Basis
