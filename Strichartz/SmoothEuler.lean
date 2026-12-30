module

public import Strichartz.MassLaw
import all Strichartz.MassLaw
public import Strichartz.SmoothEulerSlope
import all Strichartz.SmoothEulerSlope

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Euler equation for arbitrary bounded complex-linear regularizers

The maximizing input is normalized before applying the regularizer. In particular,
the pairing on the right uses the original inputs. The derivative of the norm
factor is computed on the input sphere.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.Variational
open Lens
variable {S : H →L[ℂ] H} {f : H}

private theorem norm_test {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V} (hf : ‖f‖ = 1) (g : V) (r : ℝ) :
    ‖f + r • g‖^2 = 1 + 2*r*⟪f,g⟫_ℝ + r^2*‖g‖^2 := by
  rw [norm_add_sq_real,hf,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,one_pow,mul_assoc (2:ℝ) r]

private theorem map_test (S : H →L[ℂ] H) (f g : H) (r : ℝ) :
    S (f + r • g) = S f + r • S g := by
  rw [map_add]
  have hs : S (r • g) = r • S g := by
    simpa only [Complex.coe_smul] using S.map_smul (r:ℂ) g
  rw [hs]

private theorem test_values (S : H →L[ℂ] H) (f g : H) (r : ℝ) :
    (fun z => density (U (S (f + r • g)) z)) =ᵐ[volume]
      fun z => ‖U (S f) z + r • U (S g) z‖^(10/3:ℝ) := by
  rw [map_test]
  have hl := linear_U 1 r (S f) (S g)
  rw [one_smul] at hl
  filter_upwards [hl] with z hz
  have h : U (S f + r • S g) z = U (S f) z + r • U (S g) z := by
    exact hz.trans (congrArg (· + r • U (S g) z) (one_smul ℝ (U (S f) z)))
  exact congrArg density h

theorem smooth_euler (hm : SmoothMax.Maximizer J S f) (g : H) :
    Integrable (fun z => ‖U (S f) z‖^(4/3:ℝ) * (star (U (S f) z) * U (S g) z).re) ∧
    (∫ z, ‖U (S f) z‖^(4/3:ℝ) * (star (U (S f) z) * U (S g) z).re) =
      J (S f) * ⟪f,g⟫_ℝ := by
  have he := test_values S f g
  refine euler_direction (W := ‖g‖^2) (u := U (S f)) (v := U (S g))
    (fun r => (finite (S (f + r • g))).congr (he r)) rfl ?_
  intro r
  rw [← integral_congr_ae (he r)]
  have hb := law.maximizer_bound hm (f + r • g)
  have hn := norm_test hm.1 g r
  rw [← hn,← Real.rpow_natCast_mul (norm_nonneg _),
    show (↑(2:ℕ):ℝ)*(5/3:ℝ) = 10/3 by norm_num]
  exact hb

end Strichartz.Free.Variational
