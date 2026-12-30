module

public import Strichartz.SpectralNextTwoDirection
import all Strichartz.SpectralNextTwoDirection

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The even coefficient mass is a genuine squared amplitude in [0,1]
for the actual normalized planar direction. -/
noncomputable section
open MeasureTheory Finset Real
open scoped InnerProductSpace
namespace Strichartz.SpectralNextPlaneLimit
open Free Free.Gauss Free.Gauss.Line.Fock.Basis ProductL2 SpectralNextIdentificationTwo

theorem evenMass_nonneg (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (g : PlaneH) :
    0≤evenMass b g := by
  exact tsum_nonneg fun n => by split_ifs <;> positivity

theorem coefficient_square_hasSum (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (g : PlaneH) :
    HasSum (fun n => ‖b.repr g n‖^2) (‖g‖^2) := by
  refine (basis_tight b g).congr_fun fun n => ?_
  rw [HilbertBasis.repr_apply_apply,norm_inner_symm]

theorem evenMass_le_norm_sq (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (g : PlaneH) :
    evenMass b g≤‖g‖^2 := by
  rw [←(coefficient_square_hasSum b g).tsum_eq]
  exact (even_square_summable b g).tsum_le_tsum
    (fun n => by split_ifs <;> simp only [le_refl,sq_nonneg]) (coefficient_square_summable b g)

def evenAmplitude (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (g : PlaneH) : ℝ :=
  √(evenMass b g)

theorem evenAmplitude_nonneg (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (g : PlaneH) :
    0≤evenAmplitude b g := sqrt_nonneg _

theorem evenAmplitude_sq (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (g : PlaneH) :
    (evenAmplitude b g)^2=evenMass b g := sq_sqrt (evenMass_nonneg b g)

theorem evenAmplitude_le_norm (b : HilbertBasis (ℕ × ℕ) ℂ PlaneH) (g : PlaneH) :
    evenAmplitude b g≤‖g‖ := by
  have h := evenMass_le_norm_sq b g
  rw [←evenAmplitude_sq] at h
  nlinarith [evenAmplitude_nonneg b g,norm_nonneg g]

end Strichartz.SpectralNextPlaneLimit

namespace Strichartz.Free.Decomposition
open Gauss Gauss.Line.Fock SpectralNextPlaneLimit

theorem direction_gaussian_mean_amplitude {F : H} {ι : Type} (d : Decomposition F ι)
    {a : ℂ} {p : LineH} (hp : d.BestLine a p) (hu : 0<d.miss p) :
    ∃ c z : ℂ,‖z‖=1 ∧ p=z • Basis.shifted hp.1.2.1 c 0 ∧
      let ω := evenAmplitude (shiftedBasis hp.1.2.1 c c) (d.planeDirection p)
      0≤ω ∧ ω≤1 ∧
      (5/3:ℝ)*(∫ t : ℝ,OscTime.μ a t*
        (∫ x : Lens.Plane,movingValue a c c t x*‖planeRep (d.planeDirection p) (t,x)‖^2))≤
          9/25-(19/500:ℝ)*ω^2 := by
  obtain ⟨c,z,hz,he,hb⟩ := d.direction_gaussian_mean hp hu
  refine ⟨c,z,hz,he,evenAmplitude_nonneg _ _,?_,?_⟩
  · simpa only [d.direction_unit hp hu] using
      evenAmplitude_le_norm (shiftedBasis hp.1.2.1 c c) (d.planeDirection p)
  · simpa only [evenAmplitude_sq] using hb

end Strichartz.Free.Decomposition
