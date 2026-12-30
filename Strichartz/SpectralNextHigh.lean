module

public import Strichartz.SpectralNextIdentificationSum
import all Strichartz.SpectralNextIdentificationSum
public import Strichartz.SpectralNextDegrees
import all Strichartz.SpectralNextDegrees

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Unconditional high-degree Gaussian estimates for actual finite
four-dimensional Hermite waves. All coefficient identification,
positive weights, and spectral bounds are supplied internally. -/
noncomputable section
open MeasureTheory Finset Real
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext
open Strichartz.SpectralNextIdentification

theorem normalized_moment_high_block (S : Finset Index) (N : ℕ)
    (hN : ∀ n ∈ S,degree n=N) (hhigh : 21≤N)
    (c : Index → ℂ) {a : ℂ} (ha : 0<a.re) :
    normalizedMoment S c a≤(3/10:ℝ)*∑ n ∈ S,‖c n‖^2 := by
  exact normalized_moment_high_of_identification S N hN hhigh
    (fun n hn m hm => positiveFour_gaussianBlock n m N (hN n hn) hm) c ha

theorem normalized_moment_high (S : Finset Index)
    (hhigh : ∀ n ∈ S,21≤degree n) (c : Index → ℂ) {a : ℂ} (ha : 0<a.re) :
    normalizedMoment S c a≤(3/10:ℝ)*∑ n ∈ S,‖c n‖^2 := by
  apply normalized_moment_of_degree_bounds S c ha (3/10)
  intro N hN
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hN
  exact normalized_moment_high_block _ _ (fun i hi => (mem_filter.mp hi).2) (hhigh n hn) c ha

theorem gaussian_high_finite_wave (S : Finset Index)
    (hhigh : ∀ n ∈ S,21≤degree n) (c : Index → ℂ) {a : ℂ} (ha : 0<a.re) :
    (25/9:ℝ)*(∫ t : ℝ,OscTime.μ a t*
      (∫ x : Space,exp (-(2/3:ℝ)*(x.1.1^2+x.1.2^2+x.2.1^2+x.2.2^2))*
        ‖finiteWave S c a t x‖^2))≤(3/10:ℝ)*∑ n ∈ S,‖c n‖^2 := by
  rw [←normalized_moment_gaussian]
  exact normalized_moment_high S hhigh c ha

end Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext
