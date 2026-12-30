module

public import Strichartz.GroundBilinearBase29
import all Strichartz.GroundBilinearBase29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Actual source-square continuity under L2 approximation. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.LineVariation.GaussianRatio
open Free Free.Gauss Free.Gauss.Line.Fock.Basis Lens SpectralNextPlaneLimit
set_option maxHeartbeats 1500000
variable {a : ℂ} (ha : 0<a.re) (c d : ℂ)

theorem source_bilinear_bound (f g : PlaneH) (t : ℝ)
    (hf : MemLp (fun x => sourceRatio ha c d f (t,x)) 2 spatialLaw)
    (hg : MemLp (fun x => sourceRatio ha c d g (t,x)) 2 spatialLaw) :
    ‖sourceBilinear ha c d f g t‖≤(5/3:ℝ)*‖f‖*‖g‖ := by
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun x => norm_nonneg (sourceRatio ha c d f (t,x)))
    (.of_forall fun x => norm_nonneg (sourceRatio ha c d g (t,x)))
    (by simpa using hf.norm) (by simpa using hg.norm)
  simp only [Real.rpow_two,←Real.sqrt_eq_rpow] at hh
  have hnorm : ‖sourceBilinear ha c d f g t‖≤
      (∫ x,‖sourceRatio ha c d f (t,x)‖*‖sourceRatio ha c d g (t,x)‖ ∂spatialLaw) := by
    simpa only [sourceBilinear,norm_mul] using norm_integral_le_integral_norm
      (μ:=spatialLaw) (fun x => sourceRatio ha c d f (t,x)*sourceRatio ha c d g (t,x))
  have hs (v : PlaneH) :
      √(∫ x,‖sourceRatio ha c d v (t,x)‖^2 ∂spatialLaw)≤√(5/3:ℝ)*‖v‖ := by
    have h := Real.sqrt_le_sqrt (source_quadratic_norm_bound ha c d v t)
    simpa only [Real.sqrt_mul (by norm_num : (0:ℝ)≤5/3),Real.sqrt_sq (norm_nonneg _)] using h
  calc
    _ ≤ √(∫ x,‖sourceRatio ha c d f (t,x)‖^2 ∂spatialLaw)*
        √(∫ x,‖sourceRatio ha c d g (t,x)‖^2 ∂spatialLaw) := hnorm.trans hh
    _ ≤ (√(5/3:ℝ)*‖f‖)*(√(5/3:ℝ)*‖g‖) :=
      mul_le_mul (hs f) (hs g) (sqrt_nonneg _) (by positivity)
    _ = _ := by
      calc
        _ = (√(5/3:ℝ))^2*‖f‖*‖g‖ := by ring
        _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤5/3)]

theorem source_square_bound (g : PlaneH) (t : ℝ) :
    ‖sourceSquare ha c d g t‖≤(5/3:ℝ)*‖g‖^2 := by
  have hb := norm_integral_le_integral_norm (μ:=spatialLaw)
    (fun x => (sourceRatio ha c d g (t,x))^2)
  simp only [Complex.norm_pow] at hb
  exact hb.trans (source_quadratic_norm_bound ha c d g t)

theorem source_square_difference (f g : PlaneH) (t : ℝ)
    (hf : MemLp (fun x => sourceRatio ha c d f (t,x)) 2 spatialLaw)
    (hg : MemLp (fun x => sourceRatio ha c d g (t,x)) 2 spatialLaw) :
    sourceSquare ha c d f t-sourceSquare ha c d g t=
      sourceBilinear ha c d (f-g) (f+g) t := by
  have hi (v : PlaneH) (hv : MemLp (fun x => sourceRatio ha c d v (t,x)) 2 spatialLaw) :
      Integrable (fun x => (sourceRatio ha c d v (t,x))^2) spatialLaw := by
    simp only [sq]
    exact hv.integrable_mul hv
  rw [sourceSquare,sourceSquare,←integral_sub (hi f hf) (hi g hg)]
  apply integral_congr_ae
  have hsub := source_ratio_linear ha c d 1 (-1) f g t
  have hadd := source_ratio_linear ha c d 1 1 f g t
  simp only [one_smul,neg_one_smul,one_mul,neg_one_mul,←sub_eq_add_neg] at hsub
  simp only [one_smul,one_mul] at hadd
  filter_upwards [hsub,hadd] with x hx hy
  change _=sourceRatio ha c d (f-g) (t,x)*sourceRatio ha c d (f+g) (t,x)
  rw [hx,hy]
  ring

theorem source_square_lipschitz (f g : PlaneH) : ∀ᵐ t : ℝ ∂volume,
    ‖sourceSquare ha c d f t-sourceSquare ha c d g t‖≤
      (5/3:ℝ)*(‖f‖+‖g‖)*‖f-g‖ := by
  filter_upwards [source_ratio_memLp_two ha c d f,source_ratio_memLp_two ha c d g,
    source_ratio_memLp_two ha c d (f-g),source_ratio_memLp_two ha c d (f+g)] with t hf hg hd hs
  rw [source_square_difference ha c d f g t hf hg]
  calc
    _ ≤ (5/3:ℝ)*‖f-g‖*‖f+g‖ := source_bilinear_bound ha c d (f-g) (f+g) t hd hs
    _ ≤ (5/3:ℝ)*‖f-g‖*(‖f‖+‖g‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le f g) (by positivity)
    _ = _ := by ring

end Strichartz.LineVariation.GaussianRatio
