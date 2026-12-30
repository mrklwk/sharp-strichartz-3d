module

public import Strichartz.GroundRatioAssembly29
import all Strichartz.GroundRatioAssembly29
public import Strichartz.GroundBilinearCancellation29
import all Strichartz.GroundBilinearCancellation29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The complete source estimate for actual supported planar inputs,
and the full physical source-height estimate for the leading direction. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.LineVariation.GaussianRatio
open Free Free.Gauss Lens SpectralNextPlaneLimit

theorem source_supported_bound {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH) (hg : ‖g‖=1)
    (hzero : ∀ i j : ℕ,i+j<3 → ⟪g,shiftedBasis ha c d (i,j)⟫_ℂ=0)
    (haxis : ∀ i j : ℕ,0 < i → 0 < j → i+j≤4 → ⟪g,shiftedBasis ha c d (i,j)⟫_ℂ=0)
    {s : ℝ} (hs : 0≤s) (hs' : s≤1/3) :
    (∫ t,(max (sourceAverage ha c d g s t) 0)^(3/2:ℝ) ∂timeLaw ha)^(2/3:ℝ)≤
      Free.LineScalar.R s := by
  obtain ⟨hB0,hB2⟩ := source_square_cancellations_low ha c d g hzero
  exact source_supported_of_bilinear_cancellation ha c d g hg hzero haxis hB0 hB2 hs hs'

end Strichartz.LineVariation.GaussianRatio

namespace Strichartz.Free.Decomposition
open Gauss LineVariation.GaussianRatio

theorem direction_source_height_bound {F : H} {ι : Type} (D : Decomposition F ι)
    {a : ℂ} {p : LineH} (hp : D.BestLine a p) (hu : 0<D.miss p)
    {z : ℝ} (hz : 0<z) (hz' : z≤1/4) :
    Free.LineScalar.sourceHeight (D.planeCurve p z) (lineSquare p)≤
      (1-z)^(7/6:ℝ)*Free.LineScalar.R (z/(1-z)) := by
  obtain ⟨c,C,hC,hP,hg,hzero,haxis⟩ := D.rephased_direction_support hp hu
  have hz1 : z<1 := by linarith
  have hs : 0≤z/(1-z) := div_nonneg hz.le (sub_pos.mpr hz1).le
  have hs' : z/(1-z)≤1/3 := by
    apply (div_le_iff₀ (sub_pos.mpr hz1)).mpr
    linarith
  rw [D.direction_source_height hp c C hC hP hz.le hz1]
  exact mul_le_mul_of_nonneg_left
    (source_supported_bound hp.1.2.1 c c (conj (C^2) • D.planeDirection p)
      hg hzero haxis hs hs') (Real.rpow_nonneg (sub_pos.mpr hz1).le _)

end Strichartz.Free.Decomposition
