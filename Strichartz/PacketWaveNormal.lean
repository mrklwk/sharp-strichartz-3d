module

public import Strichartz.PacketWaveStep
import all Strichartz.PacketWaveStep

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Normalized directional moments of two Gaussian packets -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Frame
open PacketCancel

variable {a : ℝ} (ha : 0 < a) (b : ℝ) (p q u y : R3) {γ : ℂ} (hγ : ‖γ‖ = 1)

include hγ in
theorem wick_one : WickFormula ha b p q u y γ 1 (fun x => x) := by
  refine wick_step ha b p q u y hγ (fun _ => 0) _ (wick_base ha b p q u y hγ) ?_ ?_
  · intro z
    simpa only [zero_mul] using hasDerivAt_const (0:ℝ) (1:ℂ)
  · intro x
    ring1

include hγ in
theorem wick_two : WickFormula ha b p q u y γ 2 (fun x => x^2 + sq u) := by
  refine wick_step ha b p q u y hγ (fun _ => 1) _ (wick_one ha b p q u y hγ) ?_ ?_
  · intro z
    simpa only [one_mul] using deriv_mean b q u y z
  · intro x
    ring1

include hγ in
theorem wick_three :
    WickFormula ha b p q u y γ 3 (fun x => x^3 + 3*sq u*x) := by
  refine wick_step ha b p q u y hγ (fun x => 2*x) _ (wick_two ha b p q u y hγ) ?_ ?_
  · intro z
    have hd := ((deriv_mean b q u y z).pow 2).add_const (sq u)
    convert hd using 1
    simp only [zero_smul,add_zero]
    norm_num
  · intro x
    ring1

include hγ in
theorem wick_four :
    WickFormula ha b p q u y γ 4 (fun x => x^4 + 6*sq u*x^2 + 3*(sq u)^2) := by
  refine wick_step ha b p q u y hγ (fun x => 3*x^2 + 3*sq u) _
    (wick_three ha b p q u y hγ) ?_ ?_
  · intro z
    have hd := deriv_mean b q u y z
    convert (hd.pow 3).add (hd.const_mul (3*sq u)) using 1
    simp only [zero_smul,add_zero]
    norm_num
    ring1
  · intro x
    ring1

theorem wave_normal {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) {γ : ℂ} (hγ : ‖γ‖ = 1)
    (r : R3) :
    Normal (pair (wave ha b p (q+r) γ) (wave ha b p q γ)) (field a b q)
      (↑(Real.exp (-‖r‖^2/4))) (coeff b) r := by
  constructor
  · intro u k _
    have hi := mixed_integrable b q u a (wave ha b p (q+r) γ)
      (wave_gaussian ha b p q hγ) k 0
    unfold mixedPower at hi
    simpa only [pow_zero,mul_one] using hi
  · simpa only [mixedMoment,mixedPower,pow_zero,mul_one,shift_wt] using
      wick_base ha b p q 0 (q+r) hγ q
  · intro u
    simpa only [mixedMoment,mixedPower,pow_zero,pow_one,mul_one,shift_wt,mean_at_center] using
      wick_one ha b p q u (q+r) hγ q
  · intro u
    simpa only [mixedMoment,mixedPower,pow_zero,mul_one,shift_wt,mean_at_center] using
      wick_two ha b p q u (q+r) hγ q
  · intro u
    simpa only [mixedMoment,mixedPower,pow_zero,mul_one,shift_wt,mean_at_center] using
      wick_three ha b p q u (q+r) hγ q
  · intro u
    simpa only [mixedMoment,mixedPower,pow_zero,mul_one,shift_wt,mean_at_center] using
      wick_four ha b p q u (q+r) hγ q

end Strichartz.Free.Gauss.Frame
