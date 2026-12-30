module

public import Strichartz.GroundRadialFour29
import all Strichartz.GroundRadialFour29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Homogeneous degree mass is identical in the Cartesian and angular
bases. The degree-four radial gain therefore uses the actual angular
shell mass occurring in the moving Gaussian linear estimate. -/
noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.SpectralNextPlaneLimit
open Free Free.Gauss Free.Gauss.Line.Fock.Basis Signed

theorem angular_shell_mass {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) (n : ℕ) :
    (∑ i : Fin (n+1),‖(angularBasis ha c d).repr g (n-i.val,i.val)‖^2)=
      ∑ i : Fin (n+1),‖(shiftedBasis ha c d).repr g (n-i.val,i.val)‖^2 := by
  have he (i : Fin (n+1)) :
      ‖(angularBasis ha c d).repr g (n-i.val,i.val)‖^2=
        ‖⟪g,Angular.mix (shiftedBasis ha c d) n i⟫_ℂ‖^2 := by
    have hi : angularPlace (n-i.val,i.val)=Angular.place ⟨n,i⟩ := by
      change Angular.place (Angular.cart.symm (Angular.cart ⟨n,i⟩))=_
      rw [Equiv.symm_apply_apply]
    rw [HilbertBasis.repr_apply_apply,angular_basis_apply,hi,Angular.mode,
      if_neg (Angular.occupied ⟨n,i⟩),Angular.index_place,inner_smul_left,
      norm_mul,Complex.norm_conj,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_inner_symm]
  simp only [he]
  convert Angular.energy (shiftedBasis ha c d) g n using 1
  apply sum_congr rfl
  intro i hi
  rw [HilbertBasis.repr_apply_apply,norm_inner_symm]
  rfl

theorem radial_four_cartesian_shell_bound {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH)
    (h13 : (shiftedBasis ha c d).repr g (1,3)=0)
    (h22 : (shiftedBasis ha c d).repr g (2,2)=0)
    (h31 : (shiftedBasis ha c d).repr g (3,1)=0) :
    ‖(angularBasis ha c d).repr g (2,2)‖^2≤(3/4:ℝ)*
      ∑ i : Fin 5,‖(shiftedBasis ha c d).repr g (4-i.val,i.val)‖^2 := by
  have he : (∑ i : Fin 5,‖(shiftedBasis ha c d).repr g (4-i.val,i.val)‖^2)=
      ‖(shiftedBasis ha c d).repr g (4,0)‖^2+‖(shiftedBasis ha c d).repr g (0,4)‖^2 := by
    rw [Fin.sum_univ_five]
    change ‖(shiftedBasis ha c d).repr g (4,0)‖^2+
      ‖(shiftedBasis ha c d).repr g (3,1)‖^2+
      ‖(shiftedBasis ha c d).repr g (2,2)‖^2+
      ‖(shiftedBasis ha c d).repr g (1,3)‖^2+
      ‖(shiftedBasis ha c d).repr g (0,4)‖^2=_
    rw [h13,h22,h31]
    simp
  rw [he]
  exact radial_four_bound ha c d g h13 h22 h31

theorem radial_four_angular_shell_bound {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH)
    (h13 : (shiftedBasis ha c d).repr g (1,3)=0)
    (h22 : (shiftedBasis ha c d).repr g (2,2)=0)
    (h31 : (shiftedBasis ha c d).repr g (3,1)=0) :
    ‖(angularBasis ha c d).repr g (2,2)‖^2≤(3/4:ℝ)*
      ∑ i : Fin 5,‖(angularBasis ha c d).repr g (4-i.val,i.val)‖^2 := by
  rw [angular_shell_mass]
  exact radial_four_cartesian_shell_bound ha c d g h13 h22 h31

end Strichartz.SpectralNextPlaneLimit
