module

public import Strichartz.SpectralNextTwoInfinite
import all Strichartz.SpectralNextTwoInfinite
public import Strichartz.GroundSupport29
import all Strichartz.GroundSupport29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact weighted mean bound for the actual normalized planar
direction of the leading line tensor square. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Decomposition
open Gauss Gauss.Line.Fock SpectralNextPlaneLimit SpectralNextIdentificationTwo

theorem direction_gaussian_mean {F : H} {ι : Type} (d : Decomposition F ι)
    {a : ℂ} {p : LineH} (hp : d.BestLine a p) (hu : 0<d.miss p) :
    ∃ c z : ℂ,‖z‖=1 ∧ p=z • Basis.shifted hp.1.2.1 c 0 ∧
      (5/3:ℝ)*(∫ t : ℝ,OscTime.μ a t*
        (∫ x : Lens.Plane,movingValue a c c t x*‖planeRep (d.planeDirection p) (t,x)‖^2))≤
          9/25-(19/500:ℝ)*evenMass (shiftedBasis hp.1.2.1 c c) (d.planeDirection p) := by
  obtain ⟨c,z,hz,he,hlo,haxis⟩ := d.direction_complete_support hp
  refine ⟨c,z,hz,he,?_⟩
  have hhigh : ∀ n : ℕ × ℕ,(shiftedBasis hp.1.2.1 c c).repr (d.planeDirection p) n≠0 →
      3≤pairDegree n := by
    intro n hn
    by_contra h
    apply hn
    rw [HilbertBasis.repr_apply_apply,shiftedBasis,pairBasis_apply]
    apply inner_eq_zero_symm.mp
    exact hlo n.1 n.2 (by unfold pairDegree at h; omega)
  have ha : ∀ n : ℕ × ℕ,(shiftedBasis hp.1.2.1 c c).repr (d.planeDirection p) n≠0 →
      pairDegree n≤4 → n.1=0 ∨ n.2=0 := by
    intro n hn hdeg
    by_contra h
    push_neg at h
    apply hn
    rw [HilbertBasis.repr_apply_apply,shiftedBasis,pairBasis_apply]
    apply inner_eq_zero_symm.mp
    exact haxis n.1 n.2 (by omega) (by omega) (by unfold pairDegree at hdeg; omega)
  have h := moving_gaussian_mean_supported hp.1.2.1 c c (d.planeDirection p) hhigh ha
  simpa only [d.direction_unit hp hu,one_pow,mul_one] using h

end Strichartz.Free.Decomposition
