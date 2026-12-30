module

public import Strichartz.CubeFourier
import all Strichartz.CubeFourier

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The center part of the planar Gaussian frame

Frequency coordinates use the Fourier character with exponent
`2π i ⟪x, ξ⟫`. Both vectors and both windows in the polarized identity
are arbitrary elements of planar L². -/
noncomputable section
open MeasureTheory Real
open scoped FourierTransform InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Six

abbrev PhaseSpace := Plane₂ × Plane₂

/-- The windowed input, before Fourier transformation in the center. -/
def windowed (f w : PlaneH) (p : PhaseSpace) : ℂ := f p.2 * conj (w (p.2-p.1))

/-- The coefficient against the window translated by `p.1` and modulated
at frequency `p.2`. -/
def center (f w : PlaneH) (p : PhaseSpace) : ℂ :=
  𝓕 (fun x => windowed f w (p.1,x)) p.2

theorem center_integral (f w : PlaneH) (y ξ : Plane₂) :
    center f w (y,ξ) = ∫ x : Plane₂, Complex.exp (↑(-2*π*⟪x,ξ⟫_ℝ)*Complex.I) *
      (f x * conj (w (x-y))) := by
  rw [center,Real.fourier_eq']
  rfl

private theorem sq_int (v : PlaneH) : Integrable (fun x => ‖v x‖^2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)

private theorem windowed_meas (f w : PlaneH) : Measurable (windowed f w) :=
  ((Lp.stronglyMeasurable f).measurable.comp measurable_snd).mul
    (((Lp.stronglyMeasurable w).star.measurable).comp (measurable_snd.sub measurable_fst))

private theorem sq_windowed (f w : PlaneH) :
    Integrable (fun p : PhaseSpace => ‖windowed f w p‖^2)
      ((volume : Measure Plane₂).prod volume) := by
  apply (integrable_prod_iff' (((windowed_meas f w).norm.pow_const 2).aestronglyMeasurable)).mpr
  simp only [windowed,norm_mul,Complex.norm_conj,mul_pow]
  constructor
  · filter_upwards with x
    exact ((Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable
      (sq_int w)).const_mul _
  · simp only [Real.norm_of_nonneg (sq_nonneg (_:ℝ)),integral_const_mul,
      integral_sub_left_eq_self (fun z => ‖w z‖^2)]
    exact (sq_int f).mul_const _

private theorem windowed_mem (f w : PlaneH) : MemLp (windowed f w) 2
    ((volume : Measure Plane₂).prod volume) :=
  (memLp_two_iff_integrable_sq_norm (windowed_meas f w).aestronglyMeasurable).mpr
    (sq_windowed f w)

theorem windowed_integrable (f w : PlaneH) (y : Plane₂) :
    Integrable (fun x => windowed f w (y,x)) :=
  (Lp.memLp f).integrable_mul ((Lp.memLp w).star.comp_measurePreserving
    (measurePreserving_sub_right volume y))

private theorem windowed_mem_ae (f w : PlaneH) :
    ∀ᵐ y ∂volume, MemLp (fun x => windowed f w (y,x)) 2 volume := by
  filter_upwards [(sq_windowed f w).prod_right_ae] with y hy
  exact (memLp_two_iff_integrable_sq_norm (windowed_integrable f w y).1).mpr hy

theorem center_meas (f w : PlaneH) : StronglyMeasurable (center f w) := by
  have he : center f w = fun p => ∫ x : Plane₂,
      Complex.exp (↑(-2*π*⟪x,p.2⟫_ℝ)*Complex.I) * windowed f w (p.1,x) :=
    funext fun p => center_integral f w p.1 p.2
  rw [he]
  apply StronglyMeasurable.integral_prod_right
  have hc : Continuous (fun z : PhaseSpace × Plane₂ =>
      Complex.exp (↑(-2*π*⟪z.2,z.1.2⟫_ℝ)*Complex.I)) := by fun_prop
  exact hc.stronglyMeasurable.mul ((windowed_meas f w).comp
    (measurable_fst.fst.prodMk measurable_snd)).stronglyMeasurable

private theorem center_ae (f w : PlaneH) :
    ∀ᵐ y ∂volume, ∃ u : PlaneH,
      (⇑u =ᵐ[volume] fun x => windowed f w (y,x)) ∧
      (⇑(DimFlow.fourier Plane₂ u) =ᵐ[volume] fun ξ => center f w (y,ξ)) := by
  filter_upwards [windowed_mem_ae f w] with y hy
  refine ⟨hy.toLp _,hy.coeFn_toLp,?_⟩
  change ⇑(DimFlow.fourier Plane₂ (hy.toLp _)) =ᵐ[volume]
    𝓕 (fun x => windowed f w (y,x))
  exact Cube.forward_fourier_ae (hy.toLp _) (v := fun x => windowed f w (y,x))
    hy.coeFn_toLp (windowed_integrable f w y)

private theorem int_sq (v : PlaneH) : (∫ x, ‖v x‖^2) = ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem vertical (f w : PlaneH) :
    ∀ᵐ y ∂volume, Integrable (fun ξ => ‖center f w (y,ξ)‖^2) ∧
      (∫ ξ, ‖center f w (y,ξ)‖^2) = ∫ x, ‖windowed f w (y,x)‖^2 := by
  filter_upwards [center_ae f w] with y hy
  obtain ⟨u,hu,ht⟩ := hy
  have hh : (fun ξ => ‖DimFlow.fourier Plane₂ u ξ‖^2) =ᵐ[volume]
      (fun ξ => ‖center f w (y,ξ)‖^2) := by
    filter_upwards [ht] with ξ hξ
    simp only [hξ]
  refine ⟨(sq_int _).congr hh,?_⟩
  rw [← integral_congr_ae hh,int_sq,LinearIsometryEquiv.norm_map,← int_sq]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  simp only [hx]

theorem center_mem (f w : PlaneH) : MemLp (center f w) 2 volume := by
  rw [Measure.volume_eq_prod]
  apply (memLp_two_iff_integrable_sq_norm (center_meas f w).aestronglyMeasurable).mpr
  apply (integrable_prod_iff ((center_meas f w).measurable.norm.pow_const 2).aestronglyMeasurable).mpr
  refine ⟨(vertical f w).mono (fun _ h => h.1),?_⟩
  apply (sq_windowed f w).integral_prod_left.congr
  filter_upwards [vertical f w] with y hy
  simp only [Real.norm_of_nonneg (sq_nonneg (_:ℝ)),hy.2]

private theorem vertical_cross (f w g v : PlaneH) :
    ∀ᵐ y ∂volume, (∫ ξ, ⟪center f w (y,ξ),center g v (y,ξ)⟫_ℂ) =
      ∫ x, ⟪windowed f w (y,x),windowed g v (y,x)⟫_ℂ := by
  filter_upwards [center_ae f w,center_ae g v] with y hf hg
  obtain ⟨u,hu,hu'⟩ := hf
  obtain ⟨z,hz,hz'⟩ := hg
  refine Eq.trans (b := ⟪DimFlow.fourier Plane₂ u,DimFlow.fourier Plane₂ z⟫_ℂ) ?_ ?_
  · rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu',hz'] with ξ h₁ h₂
    simp only [h₁,h₂]
  · rw [LinearIsometryEquiv.inner_map_map,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu,hz] with x h₁ h₂
    simp only [h₁,h₂]

private theorem int_cross {X : Type} [MeasurableSpace X] {μ : Measure X} {u v : X → ℂ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun p => ⟪u p,v p⟫_ℂ) μ := by
  simp only [RCLike.inner_apply]
  exact hv.integrable_mul hu.star

theorem center_cross_integrable (f w g v : PlaneH) :
    Integrable (fun p => ⟪center f w p,center g v p⟫_ℂ) :=
  int_cross (center_mem f w) (center_mem g v)

/-- Polarized Moyal identity. The two signals and the two windows may all
differ. The order of the windows is reversed because the coefficient is
conjugate linear in the window. -/
theorem moyal (f w g v : PlaneH) :
    (∫ p, ⟪center f w p,center g v p⟫_ℂ) = ⟪f,g⟫_ℂ * ⟪v,w⟫_ℂ := by
  have hi := center_cross_integrable f w g v
  rw [Measure.volume_eq_prod] at hi ⊢
  have hi' := int_cross (windowed_mem f w) (windowed_mem g v)
  rw [integral_prod _ hi,integral_congr_ae (vertical_cross f w g v),← integral_prod _ hi',
    integral_prod_symm _ hi',L2.inner_def,L2.inner_def,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  erw [← integral_sub_left_eq_self (fun y => ⟪v y,w y⟫_ℂ) volume x,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [windowed,RCLike.inner_apply,map_mul,
    starRingEnd_self_apply]
  ring

theorem center_integrable (f w : PlaneH) :
    Integrable (fun p => ‖center f w p‖^2) :=
  (memLp_two_iff_integrable_sq_norm (center_meas f w).aestronglyMeasurable).mp
    (center_mem f w)

theorem center_norm (f w : PlaneH) :
    (∫ p, ‖center f w p‖^2) = ‖f‖^2 * ‖w‖^2 := by
  have h := moyal f w f w
  simp only [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_mul]
  simp only [Complex.ofReal_pow]
  exact h

end Strichartz.Free.Six
