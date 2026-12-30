module

public import Strichartz.GroundPositiveFrequency29
import all Strichartz.GroundPositiveFrequency29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Finite positive phase sums have zero first and complex-square means. -/
noncomputable section
open MeasureTheory Finset
namespace Strichartz.Free.Gauss.OscTime

variable {ι : Type*}

theorem finite_positive_phase_mean {a : ℂ} (ha : 0<a.re)
    (S : Finset ι) (c : ι → ℂ) (n : ι → ℕ) (hn : ∀ i ∈ S,0<n i) :
    (∫ t : ℝ,(μ a t:ℂ)*(∑ i ∈ S,c i*ρ a t^(n i)))=0 := by
  have he : (fun t : ℝ => (μ a t:ℂ)*(∑ i ∈ S,c i*ρ a t^(n i)))=
      (fun t => ∑ i ∈ S,c i*((μ a t:ℂ)*ρ a t^(n i))) := by
    funext t
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  rw [he,integral_finsetSum _ (fun i _ => (power_integrable ha (n i)).const_mul (c i))]
  apply sum_eq_zero
  intro i hi
  erw [MeasureTheory.integral_const_mul,power_mean ha,zero_pow (hn i hi).ne',mul_zero]

theorem finite_positive_phase_square_mean {a : ℂ} (ha : 0<a.re)
    (S : Finset ι) (c : ι → ℂ) (n : ι → ℕ) (hn : ∀ i ∈ S,0<n i) :
    (∫ t : ℝ,(μ a t:ℂ)*(∑ i ∈ S,c i*ρ a t^(n i))^2)=0 := by
  classical
  have he (t : ℝ) : (∑ i ∈ S,c i*ρ a t^(n i))^2=
      ∑ ij ∈ S×ˢS,(c ij.1*c ij.2)*ρ a t^(n ij.1+n ij.2) := by
    rw [sq,sum_mul,sum_product]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [pow_add]
    ring
  simp_rw [he]
  exact finite_positive_phase_mean ha (S×ˢS) (fun ij => c ij.1*c ij.2)
    (fun ij => n ij.1+n ij.2) (fun ij hij => by
      have hh := hn ij.1 (mem_product.mp hij).1
      change 0<n ij.1+n ij.2
      omega)

end Strichartz.Free.Gauss.OscTime
