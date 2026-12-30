module

public import Strichartz.SpectralNextTwoDegrees
import all Strichartz.SpectralNextTwoDegrees

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Unconditional Gaussian mean bounds for actual planar finite waves. -/
noncomputable section
open MeasureTheory Finset Real
open Strichartz.Free.Gauss
namespace Strichartz.SpectralNextIdentificationTwo

theorem normalized_moment_five_block (S : Finset Index) (N : ℕ)
    (hN : ∀ n ∈ S,pairDegree n=N) (hhigh : 5≤N)
    (c : Index → ℂ) {a : ℂ} (ha : 0<a.re) :
    normalizedMoment S c a≤(9/25:ℝ)*∑ n ∈ S,‖c n‖^2 := by
  rw [normalized_moment_block S N hN c ha]
  exact pairForm_degree_five S N hN hhigh c

theorem normalized_moment_six_block (S : Finset Index) (N : ℕ)
    (hN : ∀ n ∈ S,pairDegree n=N) (hhigh : 6≤N)
    (c : Index → ℂ) {a : ℂ} (ha : 0<a.re) :
    normalizedMoment S c a≤(161/500:ℝ)*∑ n ∈ S,‖c n‖^2 := by
  rw [normalized_moment_block S N hN c ha]
  exact pairForm_degree_six S N hN hhigh c

theorem normalized_moment_five (S : Finset Index)
    (hhigh : ∀ n ∈ S,5≤pairDegree n) (c : Index → ℂ) {a : ℂ} (ha : 0<a.re) :
    normalizedMoment S c a≤(9/25:ℝ)*∑ n ∈ S,‖c n‖^2 := by
  apply normalized_moment_of_degree_bounds S c ha (9/25)
  intro N hN
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hN
  exact normalized_moment_five_block _ _ (fun i hi => (mem_filter.mp hi).2) (hhigh n hn) c ha

theorem normalized_moment_six (S : Finset Index)
    (hhigh : ∀ n ∈ S,6≤pairDegree n) (c : Index → ℂ) {a : ℂ} (ha : 0<a.re) :
    normalizedMoment S c a≤(161/500:ℝ)*∑ n ∈ S,‖c n‖^2 := by
  apply normalized_moment_of_degree_bounds S c ha (161/500)
  intro N hN
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hN
  exact normalized_moment_six_block _ _ (fun i hi => (mem_filter.mp hi).2) (hhigh n hn) c ha

theorem gaussian_five_finite_wave (S : Finset Index)
    (hhigh : ∀ n ∈ S,5≤pairDegree n) (c : Index → ℂ) {a : ℂ} (ha : 0<a.re) :
    (5/3:ℝ)*(∫ t : ℝ,OscTime.μ a t*
      (∫ x : Space,exp (-(2/3:ℝ)*(x.1^2+x.2^2))*‖finiteWave S c a t x‖^2))≤
        (9/25:ℝ)*∑ n ∈ S,‖c n‖^2 := by
  rw [←normalized_moment_gaussian]
  exact normalized_moment_five S hhigh c ha

theorem gaussian_six_finite_wave (S : Finset Index)
    (hhigh : ∀ n ∈ S,6≤pairDegree n) (c : Index → ℂ) {a : ℂ} (ha : 0<a.re) :
    (5/3:ℝ)*(∫ t : ℝ,OscTime.μ a t*
      (∫ x : Space,exp (-(2/3:ℝ)*(x.1^2+x.2^2))*‖finiteWave S c a t x‖^2))≤
        (161/500:ℝ)*∑ n ∈ S,‖c n‖^2 := by
  rw [←normalized_moment_gaussian]
  exact normalized_moment_six S hhigh c ha

end Strichartz.SpectralNextIdentificationTwo
