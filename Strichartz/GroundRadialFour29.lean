module

public import Strichartz.SpectralNextTwoAngularBasis
import all Strichartz.SpectralNextTwoAngularBasis

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The radial degree-four coefficient lies in the two axis modes once
the Cartesian mixed coefficients vanish. Exact Krawtchouk endpoints give
the sharp factor 3/4 in the resulting mass estimate. -/
noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.SpectralNextPlaneLimit
open Free Free.Gauss Free.Gauss.Line.Fock.Basis Signed
open Free.Stability.Hermite

private theorem radial_four_place : angularPlace (2,2)=(2,0,0) := by
  simp [angularPlace,Angular.place,Angular.cart]

private theorem radial_four_edge : R 4 4 2=R 4 0 2 := by
  simp [R,K_last,K_first]

private theorem radial_four_edge_value : R 4 0 2=√6/4 := by
  have hs : √(96:ℝ)=4*√6 := by
    rw [show (96:ℝ)=16*6 by norm_num,Real.sqrt_mul (by norm_num : (0:ℝ)≤16)]
    norm_num
  norm_num [R,K_first,Nat.choose]
  rw [hs]
  have h6 : (√(6:ℝ))^2=6 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith only [h6]

/-- Exact coefficient identity under vanishing Cartesian mixed degree-four modes. -/
theorem radial_four_coefficient {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH)
    (h13 : (shiftedBasis ha c d).repr g (1,3)=0)
    (h22 : (shiftedBasis ha c d).repr g (2,2)=0)
    (h31 : (shiftedBasis ha c d).repr g (3,1)=0) :
    (angularBasis ha c d).repr g (2,2)=(√(6:ℝ)/4:ℂ)*
      ((shiftedBasis ha c d).repr g (4,0)+(shiftedBasis ha c d).repr g (0,4)) := by
  simp only [HilbertBasis.repr_apply_apply] at h13 h22 h31 ⊢
  rw [angular_basis_apply,radial_four_place]
  have hm : Angular.mode (shiftedBasis ha c d) (2,0,0)=
      Angular.mix (shiftedBasis ha c d) 4 (2:Fin 5) := by
    change (-1:ℂ)^2 • Angular.mix (shiftedBasis ha c d) 4 (2:Fin 5)=_
    norm_num
  rw [hm,Angular.mix,sum_inner]
  simp only [inner_smul_left,Complex.conj_ofReal]
  rw [Fin.sum_univ_five]
  norm_num [h13,h22,h31,radial_four_edge,Complex.I_sq,radial_four_edge_value]
  ring

/-- The two edge coefficients each have squared weight 3/8. -/
theorem radial_four_bound {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH)
    (h13 : (shiftedBasis ha c d).repr g (1,3)=0)
    (h22 : (shiftedBasis ha c d).repr g (2,2)=0)
    (h31 : (shiftedBasis ha c d).repr g (3,1)=0) :
    ‖(angularBasis ha c d).repr g (2,2)‖^2≤(3/4:ℝ)*
      (‖(shiftedBasis ha c d).repr g (4,0)‖^2+‖(shiftedBasis ha c d).repr g (0,4)‖^2) := by
  rw [radial_four_coefficient ha c d g h13 h22 h31,norm_mul,mul_pow]
  have hs : ‖(√(6:ℝ)/4:ℂ)‖^2=(3/8:ℝ) := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hs]
  have hn := norm_add_le ((shiftedBasis ha c d).repr g (4,0)) ((shiftedBasis ha c d).repr g (0,4))
  have he := sq_nonneg (‖(shiftedBasis ha c d).repr g (4,0)‖-‖(shiftedBasis ha c d).repr g (0,4)‖)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith only [hsq,he]

end Strichartz.SpectralNextPlaneLimit
