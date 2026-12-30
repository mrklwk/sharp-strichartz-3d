module

public import Strichartz.SixRadialFrame
import all Strichartz.SixRadialFrame

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The radial frame coefficients are Hilbert-space inner products.
Our convention conjugates the Gaussian in the first slot. -/
noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Six.Radial

def atom (n : ℕ) (A B a b s : ℝ) : ℂ :=
  Complex.exp (-(↑(b*s):ℂ)*Complex.I) * (window n A B a s:ℂ)

variable (n : ℕ) (A B : ℝ) {a : ℝ} (b : ℝ)

theorem atom_eq (a s : ℝ) :
    atom n A B a b s =
      (↑√((2*a)^(n+2)*s^(n+1) / ((n+1).factorial:ℝ)):ℂ) *
        Complex.exp (-((a:ℂ)+b*Complex.I)*s) * ↑(A+B*(2*a*s)) := by
  rw [atom,window,
    show -((a:ℂ)+b*Complex.I)*s = -(↑(b*s):ℂ)*Complex.I + ↑(-(a*s)) by push_cast; ring,
    Complex.exp_add]
  simp only [Complex.ofReal_mul,Complex.ofReal_exp]
  ring

theorem atom_sq (a s : ℝ) :
    ‖atom n A B a b s‖^2 = window n A B a s ^ 2 := by
  rw [atom,norm_mul,Complex.norm_exp]
  simp [Complex.mul_re,Real.norm_eq_abs]

theorem atom_mem (ha : 0 < a) : MemLp (atom n A B a b) 2 halfLine := by
  have hc : Continuous (atom n A B a b) := by unfold atom window; fun_prop
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_
  simp only [atom_sq]
  exact (window_s n A B ha).1

def packet (n : ℕ) (A B a b : ℝ) : RadialH :=
  if ha : 0 < a then (atom_mem n A B b ha).toLp _ else 0

theorem packet_ae (ha : 0 < a) :
    ⇑(packet n A B a b) =ᵐ[halfLine] atom n A B a b := by
  rw [packet,dif_pos ha]
  exact (atom_mem n A B b ha).coeFn_toLp

theorem packet_norm (ha : 0 < a) : ‖packet n A B a b‖^2 = factor (n+1) A B := by
  rw [← energy,← (window_s n A B ha).2]
  refine integral_congr_ae ?_
  filter_upwards [packet_ae n A B b ha] with s hs
  rw [hs,atom_sq]

theorem coefficient_inner (ha : 0 < a) (f : RadialH) :
    coefficient n A B f a b = ⟪packet n A B a b,f⟫_ℂ := by
  rw [coefficient,chirp,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [packet_ae n A B b ha] with s hs
  rw [RCLike.inner_apply',hs,atom,sample,map_mul,← Complex.exp_conj]
  simp [mul_assoc]

theorem tangent_atom (a s : ℝ) :
    atom n (n+2) (-1) a b s = (↑((n:ℝ)+2-2*a*s):ℂ) * atom n 1 0 a b s := by
  simp only [atom,window,zero_mul,add_zero,mul_one,neg_one_mul,← sub_eq_add_neg,
    Complex.ofReal_mul]
  ring

end Strichartz.Free.Six.Radial
