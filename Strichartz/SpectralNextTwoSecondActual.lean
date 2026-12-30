module

public import Strichartz.SpectralNextTwoStandard
import all Strichartz.SpectralNextTwoStandard
public import Strichartz.SpectralNextTwoParity
import all Strichartz.SpectralNextTwoParity
public import Strichartz.WeightedLowMovingFinite
import all Strichartz.WeightedLowMovingFinite

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The unconditional squared moving Gaussian moment bound for arbitrary
L² inputs with low Hermite coefficients zero, and for the actual leading
tensor-square direction. The first and second moments use one common
Gaussian center and one common even amplitude. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.SpectralNextPlaneLimit
open Free Free.Gauss Signed.Coordinates.WeightedLow

theorem moving_second_spatial_integrable {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) :
    Integrable (fun t : ℝ => OscTime.μ a t*
      ((5/3:ℝ)*(∫ x : Lens.Plane,movingValue a c d t x*‖planeRep g (t,x)‖^2))^2) := by
  have hi := (moving_second_integrable ha c d g).const_mul (25/9:ℝ)
  convert hi using 1
  ext t
  rw [moving_form_real_integral]
  ring

theorem moving_second_low {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH)
    (hzero : ∀ i j : ℕ,i+j<3 → ⟪g,shiftedBasis ha c d (i,j)⟫_ℂ=0) :
    movingSecond a c d g≤(3/10:ℝ)*‖g‖^4 := by
  apply moving_second_le_of_approx ha c d (fun N => angularPartial ha c d N g) g
    (angular_partial_tendsto ha c d g) ‖g‖ (norm_nonneg _)
    (fun N => angular_partial_bound ha c d N g) (3/10)
  intro N
  simp only [angular_partial_expansion]
  exact moving_angular_second standardCoordinates rfl rfl ha c d
    (angularSectors N) (fun _ => range (N+1)) (angularCoefficients ha c d g)
    (fun j hj => (mem_filter.mp hj).2)
    (fun j hj n hn => angular_coefficients_low ha c d g hzero j n hn)

theorem moving_gaussian_second_low {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH)
    (hzero : ∀ i j : ℕ,i+j<3 → ⟪g,shiftedBasis ha c d (i,j)⟫_ℂ=0) :
    (25/9:ℝ)*(∫ t : ℝ,OscTime.μ a t*
      (∫ x : Lens.Plane,movingValue a c d t x*‖planeRep g (t,x)‖^2)^2)≤
        (3/10:ℝ)*‖g‖^4 := by
  rw [←moving_second_integral]
  exact moving_second_low ha c d g hzero

end Strichartz.SpectralNextPlaneLimit

namespace Strichartz.Free.Decomposition
open Gauss Gauss.Line.Fock SpectralNextPlaneLimit SpectralNextIdentificationTwo

theorem direction_gaussian_first_second {F : H} {ι : Type} (d : Decomposition F ι)
    {a : ℂ} {p : LineH} (hp : d.BestLine a p) (hu : 0<d.miss p) :
    ∃ c z : ℂ,‖z‖=1 ∧ p=z • Basis.shifted hp.1.2.1 c 0 ∧
      let ω := evenAmplitude (shiftedBasis hp.1.2.1 c c) (d.planeDirection p)
      0≤ω ∧ ω≤1 ∧
        movingMean a c c (d.planeDirection p)≤9/25-(19/500:ℝ)*ω^2 ∧
        movingSecond a c c (d.planeDirection p)≤3/10 := by
  obtain ⟨c,z,hz,he,hlo,haxis⟩ := d.direction_complete_support hp
  have hzero : ∀ i j : ℕ,i+j<3 →
      ⟪d.planeDirection p,shiftedBasis hp.1.2.1 c c (i,j)⟫_ℂ=0 := by
    intro i j hij
    simpa only [shiftedBasis,pairBasis_apply] using hlo i j hij
  have hhigh : ∀ n : ℕ × ℕ,(shiftedBasis hp.1.2.1 c c).repr (d.planeDirection p) n≠0 →
      3≤pairDegree n := by
    intro n hn
    by_contra h
    apply hn
    rw [HilbertBasis.repr_apply_apply]
    exact inner_eq_zero_symm.mp (hzero n.1 n.2 (by unfold pairDegree at h; omega))
  have ha : ∀ n : ℕ × ℕ,(shiftedBasis hp.1.2.1 c c).repr (d.planeDirection p) n≠0 →
      pairDegree n≤4 → n.1=0 ∨ n.2=0 := by
    intro n hn hdeg
    by_contra h
    have hi : 0<n.1 := by omega
    have hj : 0<n.2 := by omega
    apply hn
    rw [HilbertBasis.repr_apply_apply,shiftedBasis,pairBasis_apply]
    exact inner_eq_zero_symm.mp (haxis n.1 n.2 hi hj (by unfold pairDegree at hdeg; omega))
  refine ⟨c,z,hz,he,evenAmplitude_nonneg _ _,?_,?_,?_⟩
  · simpa only [d.direction_unit hp hu] using
      evenAmplitude_le_norm (shiftedBasis hp.1.2.1 c c) (d.planeDirection p)
  · simpa only [d.direction_unit hp hu,one_pow,mul_one,evenAmplitude_sq] using
      moving_mean_supported hp.1.2.1 c c (d.planeDirection p) hhigh ha
  · simpa only [d.direction_unit hp hu,one_pow,mul_one] using
      moving_second_low hp.1.2.1 c c (d.planeDirection p) hzero

theorem direction_gaussian_second {F : H} {ι : Type} (d : Decomposition F ι)
    {a : ℂ} {p : LineH} (hp : d.BestLine a p) (hu : 0<d.miss p) :
    ∃ c z : ℂ,‖z‖=1 ∧ p=z • Basis.shifted hp.1.2.1 c 0 ∧
      (25/9:ℝ)*(∫ t : ℝ,OscTime.μ a t*
        (∫ x : Lens.Plane,movingValue a c c t x*‖planeRep (d.planeDirection p) (t,x)‖^2)^2)≤3/10 := by
  obtain ⟨c,z,hz,he,hω,hω',hm,hs⟩ := d.direction_gaussian_first_second hp hu
  exact ⟨c,z,hz,he,by simpa only [moving_second_integral] using hs⟩

end Strichartz.Free.Decomposition
