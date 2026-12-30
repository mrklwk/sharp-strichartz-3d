module

public import Strichartz.RadialAssembly30Parameters
import all Strichartz.RadialAssembly30Parameters
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import all Mathlib.Analysis.Calculus.Deriv.MeanValue

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section
open Real Set
namespace Strichartz.Free.Stability.SixProbe.RadialWitness

theorem lineParameter_denominator_closed {x z : ℝ} (hx : 0≤x) (hx1 : x≤1)
    (hz : 0≤z) (hz1 : z<1) : 0<1+(1-2*z)*x^2 := by
  have hx2 : x^2≤1 := by nlinarith
  have hp : 0<(1-z)*(1+x^2) := mul_pos (sub_pos.mpr hz1) (by positivity)
  have hn := mul_nonneg hz (sub_nonneg.mpr hx2)
  nlinarith

theorem lineParameter_hasDerivAt {x z : ℝ} (hd : 1+(1-2*z)*x^2≠0) :
    HasDerivAt (fun a => lineParameter a z)
      ((1-x^2)*((2-z)*(1-x^2)+2*(1-z^2)*x^2)/(1+(1-2*z)*x^2)^2) x := by
  have hnum := (hasDerivAt_id x).mul ((hasDerivAt_const x (2-z)).sub
    (((hasDerivAt_id x).pow 2).const_mul z))
  have hden := (hasDerivAt_const x (1:ℝ)).add
    (((hasDerivAt_id x).pow 2).const_mul (1-2*z))
  convert! hnum.div hden hd using 1 <;> dsimp [lineParameter] <;> ring

theorem lineParameter_monotoneOn {z : ℝ} (hz : 0≤z) (hz1 : z<1) :
    MonotoneOn (fun x => lineParameter x z) (Icc 0 1) := by
  have hd (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : 1+(1-2*z)*x^2≠0 :=
    (lineParameter_denominator_closed hx.1 hx.2 hz hz1).ne'
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) 1)
    (fun x hx => (lineParameter_hasDerivAt (hd x hx)).continuousAt.continuousWithinAt)
    (fun x hx => (lineParameter_hasDerivAt (hd x (interior_subset hx))).hasDerivWithinAt)
  intro x hx
  have hx' := interior_subset hx
  have hx2 : x^2≤1 := by nlinarith [hx'.1,hx'.2]
  have hz2 : z^2≤1 := by nlinarith
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx2)
    (add_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hx2))
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hz2)) (sq_nonneg x))))
    (sq_nonneg _)

theorem lineParameter_box {x x₀ x₁ z : ℝ}
    (h₀ : 0≤x₀) (h₁ : x₁≤1) (hx₀ : x₀≤x) (hx₁ : x≤x₁) (hz : 0≤z) (hz1 : z<1) :
    lineParameter x₀ z≤lineParameter x z ∧ lineParameter x z≤lineParameter x₁ z :=
  ⟨lineParameter_monotoneOn hz hz1 ⟨h₀,hx₀.trans (hx₁.trans h₁)⟩
      ⟨h₀.trans hx₀,hx₁.trans h₁⟩ hx₀,
    lineParameter_monotoneOn hz hz1 ⟨h₀.trans hx₀,hx₁.trans h₁⟩
      ⟨h₀.trans (hx₀.trans hx₁),h₁⟩ hx₁⟩

theorem lineParameter_one {z : ℝ} (hz : z<1) : lineParameter 1 z=1 := by
  unfold lineParameter
  have hh : 1+(1-2*z)*(1:ℝ)^2≠0 := by nlinarith
  apply (div_eq_one_iff_eq hh).mpr
  ring

theorem planeParameter_box {x x₀ x₁ z : ℝ} (hx₀ : x₀≤x) (hx₁ : x≤x₁) (hz : 0≤z) :
    z*x₀≤z*x ∧ z*x≤z*x₁ :=
  ⟨mul_le_mul_of_nonneg_left hx₀ hz,mul_le_mul_of_nonneg_left hx₁ hz⟩

end Strichartz.Free.Stability.SixProbe.RadialWitness
