module

public import Strichartz.PacketWaveMoment
import all Strichartz.PacketWaveMoment
public import Strichartz.PacketVariance
import all Strichartz.PacketVariance

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A recursion for the Gaussian moment polynomials

Differentiation of the overlap introduces one extra directional factor.
In normalized coordinates this sends a polynomial P of the shifted mean
to the polynomial t ↦ t P(t) + ‖u‖² P′(t).
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Frame
open PacketCancel

def shiftMean (b : ℝ) (q u y z : R3) : ℂ :=
  (-(↑(scale b):ℂ)/beta b) * (lin z y u + beta b * (X u z - X u q))

def shiftD (b : ℝ) (u : R3) : ℂ :=
  (-(↑(scale b):ℂ)/beta b) * (beta b - 1/2) * sq u

theorem mean_at_center (b : ℝ) (q u r : R3) :
    shiftMean b q u (q+r) q = coeff b * X u r := by
  rw [shiftMean,sub_self,mul_zero,add_zero,shift_lin,coeff,X]
  ring1

theorem mean_scale (b : ℝ) (q u y z : R3) :
    beta b * shiftMean b q u y z =
      -↑(scale b) * (lin z y u + beta b * (X u z - X u q)) := by
  rw [shiftMean,← mul_assoc,mul_div_cancel₀ _ (beta_ne b)]

theorem shiftD_scale (b : ℝ) (u : R3) :
    (↑(scale b):ℂ)*shiftD b u = -beta b * sq u := by
  unfold shiftD
  apply mul_left_cancel₀ (beta_ne b)
  calc
    _ = -(↑(scale b):ℂ)^2 * (beta b - 1/2) * sq u := by
      have he := mul_div_cancel₀ (-(↑(scale b):ℂ)) (beta_ne b)
      linear_combination (↑(scale b):ℂ) * (beta b-1/2) * sq u * he
    _ = _ := by rw [neg_mul,scale_var]; ring1

theorem deriv_mean (b : ℝ) (q u y z : R3) :
    HasDerivAt (fun t : ℝ => shiftMean b q u y (z+t • u)) (shiftD b u) 0 := by
  have hd := ((deriv_lin z y u).add (((deriv_inner z u).sub_const (X u q)).const_mul
    (beta b))).const_mul (-(↑(scale b):ℂ)/beta b)
  dsimp only [Pi.add_apply,Pi.add_def,X,sq] at hd
  unfold shiftMean shiftD X sq
  convert hd using 1
  ring1

variable {a : ℝ} (ha : 0 < a) (b : ℝ) (p q u y : R3) {γ : ℂ} (hγ : ‖γ‖ = 1)

def WickFormula (γ : ℂ) (j : ℕ) (P : ℂ → ℂ) : Prop :=
  ∀ z : R3, mixedMoment a b q u (wave ha b p y γ) (wave ha b p z γ) j 0 =
    wt z y * P (shiftMean b q u y z)

include hγ in
theorem wick_base : WickFormula ha b p q u y γ 0 (fun _ => 1) := by
  intro z
  rw [mixed_zero,moment_zero,wave_inner ha b p _ _ hγ,mul_one]
  rfl

include hγ in
theorem wick_step {j : ℕ} {P : ℂ → ℂ} (D Q : ℂ → ℂ)
    (hP : WickFormula ha b p q u y γ j P)
    (hD : ∀ z : R3, HasDerivAt (fun t : ℝ => P (shiftMean b q u y (z+t • u)))
      (D (shiftMean b q u y z)*shiftD b u) 0)
    (hQ : ∀ x, Q x = x*P x + sq u*D x) :
    WickFormula ha b p q u y γ (j+1) Q := by
  intro z
  have hd := deriv_mixed ha b p q u hγ z (wave ha b p y γ) j 0
  unfold WickFormula at hP
  simp_rw [hP] at hd
  have he := hd.unique ((deriv_wt z y u).mul (hD z))
  rw [zero_smul,add_zero] at he
  rw [mixed_next b q u a _ (wave_gaussian ha b p z hγ),hP,hQ]
  apply mul_left_cancel₀ (beta_ne b)
  linear_combination -(↑(scale b):ℂ) * he -
    wt z y * P (shiftMean b q u y z) * mean_scale b q u y z -
    wt z y * D (shiftMean b q u y z) * shiftD_scale b u

end Strichartz.Free.Gauss.Frame
