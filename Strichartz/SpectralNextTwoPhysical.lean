module

public import Strichartz.SpectralNextTwoFinite
import all Strichartz.SpectralNextTwoFinite
public import Strichartz.SpectralNextTwoAssembly
import all Strichartz.SpectralNextTwoAssembly

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The normalized planar Gaussian moment is exactly the positive
finite matrix form. The factor 5/3 cancels q=3/5. -/
noncomputable section
open MeasureTheory Real Polynomial Finset
open scoped ComplexConjugate
open Strichartz.Free.Gauss
namespace Strichartz.SpectralNextIdentificationTwo

def normalizedMoment (S : Finset Index) (c : Index → ℂ) (a : ℂ) : ℝ :=
  (5/3:ℝ)*∫ t : ℝ,OscTime.μ a t*
    (∫ x : Space,weight X x*‖finiteWave S c a t x‖^2)

theorem normalized_moment_gaussian (S : Finset Index) (c : Index → ℂ) (a : ℂ) :
    normalizedMoment S c a=(5/3:ℝ)*∫ t : ℝ,OscTime.μ a t*
      (∫ x : Space,exp (-(2/3:ℝ)*(x.1^2+x.2^2))*
        ‖finiteWave S c a t x‖^2) := by
  simp only [normalizedMoment,gaussian_weight]

theorem finite_square_integral (P : ℝ[X]) (S : Finset Index) (c : Index → ℂ)
    (a : ℂ) (t : ℝ) :
    (↑(∫ x : Space,weight P x*‖finiteWave S c a t x‖^2):ℂ)=
      ∫ x : Space,(weight P x:ℂ)*conj (finiteWave S c a t x)*finiteWave S c a t x := by
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.ofReal_mul,Complex.ofReal_pow,← Complex.conj_mul']
  ring

theorem finite_square_time_integral (P : ℝ[X]) (S : Finset Index) (c : Index → ℂ) (a : ℂ) :
    (↑(∫ t : ℝ,OscTime.μ a t*(∫ x : Space,weight P x*‖finiteWave S c a t x‖^2)):ℂ)=
      ∫ t : ℝ,(OscTime.μ a t:ℂ)*
        (∫ x : Space,(weight P x:ℂ)*conj (finiteWave S c a t x)*finiteWave S c a t x) := by
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with t
  rw [Complex.ofReal_mul,finite_square_integral]

theorem finite_square_time_integrable (P : ℝ[X]) (S : Finset Index) (c : Index → ℂ)
    {a : ℂ} (ha : 0<a.re) :
    Integrable (fun t : ℝ => OscTime.μ a t*(∫ x : Space,weight P x*‖finiteWave S c a t x‖^2)) := by
  have hi := (finite_time_integrable P S S c c ha).re
  apply hi.congr
  filter_upwards with t
  rw [← finite_square_integral]
  simp only [← Complex.ofReal_mul]
  rfl

theorem normalized_moment_block (S : Finset Index) (N : ℕ)
    (hN : ∀ i ∈ S,pairDegree i=N) (c : Index → ℂ) {a : ℂ} (ha : 0<a.re) :
    normalizedMoment S c a=pairForm S c := by
  have ht := congrArg Complex.re (finite_time_blocks X S S c c ha)
  rw [← finite_square_time_integral,Complex.ofReal_re] at ht
  rw [normalizedMoment,ht]
  simp only [Complex.re_sum,pairForm,mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have he : pairDegree i=pairDegree j := (hN i hi).trans (hN j hj).symm
  rw [if_pos he,equal_degree_entry i j he]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  ring

end Strichartz.SpectralNextIdentificationTwo
