module

public import Strichartz.OscFlowDefs
import all Strichartz.OscFlowDefs

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Compare the Fourier images of the initial packet and a Gaussian at
the evolved width. Taking a quotient of the two Fourier amplitudes keeps
the choice of the square root branch out of the evolution calculation. -/
noncomputable section
open MeasureTheory Real
open scoped FourierTransform SchwartzMap TemperedDistribution InnerProductSpace
namespace Strichartz.Free.Gauss.Line.Fock.Basis

private theorem forward_fourier_ae (f : LineH) {v : ℝ → ℂ}
    (he : ⇑f =ᵐ[volume] v) (hi : Integrable v) :
    ⇑(DimFlow.fourier ℝ f) =ᵐ[volume] 𝓕 v := by
  have hL : Continuous (fun p : ℝ × ℝ => (innerₗ ℝ) p.1 p.2) := continuous_inner
  have hc : Continuous (𝓕 v) :=
    VectorFourier.fourierIntegral_continuous continuous_fourierChar hL hi
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (DimFlow.fourier ℝ f)).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hd hg
  let φ : 𝓢(ℝ, ℂ) := (hg.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hd)
  change (∫ x, φ x • (𝓕 f) x) = ∫ x, φ x • (𝓕 v) x
  rw [← Lp.toTemperedDistribution_apply, ← Lp.fourier_toTemperedDistribution_eq,
    TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  refine Eq.trans (b := ∫ x, (𝓕 φ) x • v x) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  · have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume)
      continuous_fourierChar hL φ.integrable hi
    rw [flip_innerₗ] at h
    simp only [SchwartzMap.fourier_coe]
    exact h


def amp (a : ℂ) := ((π:ℂ) / -(-a/2))^(1/2:ℂ)

private theorem amp_ne {a : ℂ} (ha : 0 < a.re) : amp a ≠ 0 := by
  have hn : a ≠ 0 := by intro h; simp [h] at ha
  exact Complex.cpow_ne_zero_iff.mpr (.inl (div_ne_zero
    (Complex.ofReal_ne_zero.mpr pi_pos.ne') (by simp [hn])))

private def frequency (ξ : ℝ) : ℂ := 2 * (π:ℂ) * Complex.I * ξ

variable {a : ℂ} (ha : 0 < a.re)

private theorem packet_fourier (z : ℂ) :
    ∀ᵐ ξ : ℝ ∂volume, DimFlow.fourier ℝ (packet ha z) ξ =
      amp a * Complex.exp ((z * (↑(scale a):ℂ) - frequency ξ)^2 / (2*a)) := by
  have hn : (-a/2).re < 0 := by simp [Complex.div_ofNat_re]; linarith
  have hi : Integrable (kernel a z) := by
    refine (integrable_cexp_quadratic' hn (z * ↑(scale a)) 0).congr ?_
    filter_upwards with s
    rw [kernel,Complex.ofReal_mul]
    congr 1
    ring
  filter_upwards [forward_fourier_ae _ (packet_ae ha z) hi] with ξ hξ
  rw [hξ,Real.fourier_eq']
  let b := z * (↑(scale a):ℂ) - frequency ξ
  calc
    _ = ∫ s : ℝ, Complex.exp ((-a/2)*(↑s:ℂ)^2 + b*↑s + 0) := by
      apply integral_congr_ae
      filter_upwards with s
      rw [smul_eq_mul,kernel,← Complex.exp_add,show inner ℝ s ξ = ξ*s from rfl]
      unfold b frequency
      congr 1
      push_cast
      ring
    _ = _ := by
      rw [integral_cexp_quadratic hn,amp]
      change _ * Complex.exp (0-b^2/(4*(-a/2))) = _ * Complex.exp (b^2/(2*a))
      rw [show 4*(-a/2) = -(2*a) by ring,div_neg (b^2),zero_sub,neg_neg]

private theorem evolution_algebra {a T d : ℂ} (ha : a ≠ 0) (hd : d ≠ 0)
    (he : d = 1 + 2*T*a) (b q : ℂ) :
    T*q^2 + (b-q)^2/(2*a) = T*b^2/d + (b/d-q)^2/(2*(a/d)) := by
  field_simp
  rw [he]
  ring

private theorem phase_eq (t ξ : ℝ) :
    DimFlow.phase t ξ = Complex.exp (Complex.I * ↑t * frequency ξ ^ 2) := by
  rw [DimFlow.phase,Real.norm_eq_abs,sq_abs,frequency,mul_pow,mul_pow,Complex.I_sq]
  congr 1
  push_cast
  ring

theorem packet_flow (z : ℂ) (t : ℝ) :
    ∀ᵐ s : ℝ ∂volume, lineFlow t (packet ha z) s =
      (amp a / amp (a / denom a t)) * Complex.exp
        (Complex.I * ↑t * (z * (↑(scale a):ℂ))^2 / denom a t -
          (a / denom a t) * (↑s:ℂ)^2 / 2 + (z * ↑(scale a) / denom a t) * ↑s) := by
  let d := denom a t
  let b := z * (↑(scale a):ℂ)
  let A := a / d
  have hA : 0 < A.re := width_pos ha t
  let Z := b / d / (↑(scale A):ℂ)
  have hZ : Z * ↑(scale A) = b / d :=
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (scale_pos hA).ne')
  let C := amp a / amp A * Complex.exp (Complex.I * ↑t * b^2 / d)
  have he : lineFlow t (packet ha z) = C • packet hA Z := by
    apply (DimFlow.fourier ℝ).injective
    rw [lineFlow,DimFlow.flow,LinearIsometryEquiv.apply_symm_apply,map_smul]
    apply Lp.ext
    filter_upwards [DimFlow.mult_ae t (DimFlow.fourier ℝ (packet ha z)),packet_fourier ha z,
      Lp.coeFn_smul C (DimFlow.fourier ℝ (packet hA Z)),packet_fourier hA Z] with ξ hm hz hc hZ'
    rw [hm,hz,hc,Pi.smul_apply,smul_eq_mul,hZ',hZ,phase_eq]
    have hn : a ≠ 0 := by intro h; simp [h] at ha
    have hs : d = 1 + 2*(Complex.I*↑t)*a := by unfold d denom; ring
    change Complex.exp _ * (amp a * Complex.exp ((b-frequency ξ)^2/(2*a))) =
      amp a / amp A * Complex.exp _ * (amp A * Complex.exp _)
    rw [mul_left_comm (Complex.exp _),mul_mul_mul_comm (amp a / amp A),
      div_mul_cancel₀ _ (amp_ne hA),← Complex.exp_add,← Complex.exp_add,
      evolution_algebra hn (denom_ne ha t) hs b (frequency ξ)]
  rw [he]
  filter_upwards [Lp.coeFn_smul C (packet hA Z),packet_ae hA Z] with s hc hs
  rw [hc,Pi.smul_apply,smul_eq_mul,hs,kernel,Complex.ofReal_mul,← mul_assoc Z,hZ]
  unfold C
  rw [mul_assoc,← Complex.exp_add]
  change _ * Complex.exp _ = amp a / amp A *
    Complex.exp (Complex.I * ↑t * b^2 / d - A * (↑s:ℂ)^2 / 2 + b / d * ↑s)
  congr 2
  ring

end Strichartz.Free.Gauss.Line.Fock.Basis
