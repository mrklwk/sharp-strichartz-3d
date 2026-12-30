module

public import Strichartz.WeightedLowFiniteIntegral
import all Strichartz.WeightedLowFiniteIntegral
public import Strichartz.SpectralNextTwoTransport
import all Strichartz.SpectralNextTwoTransport

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact finite angular transport of the moving Gaussian form. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
open Line.Fock.Basis
open Strichartz.SpectralNextPlaneLimit
set_option maxHeartbeats 1400000

variable {p : PlaneH} {hp : Width (1:ℂ) p} (w : Coordinates hp)

theorem centered_basis_gaussian (hc : w.c=0) (hd : w.d=0) (m n : ℕ × ℕ) :
    ⟪w.basis m,gaussianAct (w.basis n)⟫_ℂ=
      (5/3:ℂ)*Strichartz.SpectralNextIdentificationTwo.entry Polynomial.X m n := by
  rw [WeightedHigh.basis_standard w hc hd,WeightedHigh.basis_standard w hc hd,
    map_smul,inner_smul_left,inner_smul_right,WeightedHigh.cartPlane_entry]
  have he : conj w.phase*w.phase=1 := by
    rw [Complex.conj_mul',w.norm]
    norm_num
  change conj w.phase*(w.phase*((5/3:ℂ)*_))=_
  rw [←mul_assoc,he,one_mul]

theorem moving_mix_transport (hc : w.c=0) (hd : w.d=0)
    {a : ℂ} (ha : 0<a.re) (c d : ℂ) (t : ℝ)
    (N M : ℕ) (r : Fin (N+1)) (s : Fin (M+1)) :
    (5/3:ℂ)*movingForm a c d t
      (Angular.mix (shiftedBasis ha c d) N r)
      (Angular.mix (shiftedBasis ha c d) M s)=
    (conj (modePhase a t)^N*modePhase a t^M)*
      ⟪Angular.mix w.basis N r,gaussianAct (Angular.mix w.basis M s)⟫_ℂ := by
  simp only [Angular.mix,movingForm,map_sum,map_smul,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,Finset.mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have hm := moving_form_shifted ha c d t (N-i.val,i.val) (M-j.val,j.val)
  have hn : SpectralNextIdentificationTwo.pairDegree (N-i.val,i.val)=N := by
    change N-i.val+i.val=N
    omega
  have hk : SpectralNextIdentificationTwo.pairDegree (M-j.val,j.val)=M := by
    change M-j.val+j.val=M
    omega
  rw [hn,hk] at hm
  unfold movingForm at hm
  rw [hm,centered_basis_gaussian w hc hd]
  ring

theorem moving_mode_transport (hc : w.c=0) (hd : w.d=0)
    {a : ℂ} (ha : 0<a.re) (c d : ℂ) (t : ℝ)
    (m n : Projection.Schur.Mode) :
    (5/3:ℂ)*movingForm a c d t
      (Angular.mode (shiftedBasis ha c d) m)
      (Angular.mode (shiftedBasis ha c d) n)=
    (conj (modePhase a t)^(2*m.1+m.2.1)*modePhase a t^(2*n.1+n.2.1))*
      ⟪w.modes m,gaussianAct (w.modes n)⟫_ℂ := by
  simp only [Coordinates.modes,Angular.mode]
  split_ifs <;> try simp [movingForm]
  simp only [movingForm,map_smul,inner_smul_left,inner_smul_right]
  have he := moving_mix_transport w hc hd ha c d t
    (Angular.index m).1 (Angular.index n).1 (Angular.index m).2 (Angular.index n).2
  unfold movingForm at he
  change (5/3:ℂ)*_=((conj (modePhase a t)^(2*m.1+m.2.1))*
    modePhase a t^(2*n.1+n.2.1))*_ at he
  linear_combination conj ((-1:ℂ)^m.1)*((-1:ℂ)^n.1)*he

end Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
