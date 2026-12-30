module

public import Strichartz.FactorFlowCoords
import all Strichartz.FactorFlowCoords
public import Strichartz.PropagatorFourier
import all Strichartz.PropagatorFourier

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # A product in plane and line coordinates under the Fourier integral -/
noncomputable section
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
namespace Strichartz.Free

def prodFn (g : Plane₂ → ℂ) (v : ℝ → ℂ) (x : R3) := g x.ofLp.1 * v x.ofLp.2

theorem prodFn_int {g : Plane₂ → ℂ} {v : ℝ → ℂ}
    (hg : Integrable g) (hv : Integrable v) : Integrable (prodFn g v) :=
  split_preserving.integrable_comp_of_integrable (hg.mul_prod hv)

theorem prodFn_congr {g g' : Plane₂ → ℂ} {v v' : ℝ → ℂ}
    (hg : g =ᵐ[volume] g') (hv : v =ᵐ[volume] v') :
    prodFn g v =ᵐ[volume] prodFn g' v' := by
  have h : ∀ᵐ z ∂((volume : Measure Plane₂).prod (volume : Measure ℝ)),
      g z.1*v z.2 = g' z.1*v' z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hg,
      Measure.quasiMeasurePreserving_snd.ae hv] with z h₁ h₂
    exact congrArg₂ (· * ·) h₁ h₂
  exact split_preserving.quasiMeasurePreserving.ae h

theorem fourier_prodFn (g : Plane₂ → ℂ) (v : ℝ → ℂ) :
    𝓕 (prodFn g v) = prodFn (𝓕 g) (𝓕 v) := by
  funext ξ
  rw [Real.fourier_eq',← join_preserving.integral_comp
      (MeasurableEquiv.toLp 2 (Plane₂ × ℝ)).measurableEmbedding]
  change _ = 𝓕 g ξ.ofLp.1 * 𝓕 v ξ.ofLp.2
  rw [Real.fourier_eq',Real.fourier_eq']
  refine Eq.trans ?_ (integral_prod_mul (L := ℂ) (μ := (volume:Measure Plane₂))
    (ν := (volume:Measure ℝ))
    (fun x => Complex.exp (↑(-2*π*inner ℝ x ξ.ofLp.1) * Complex.I) • g x)
    (fun y => Complex.exp (↑(-2*π*inner ℝ y ξ.ofLp.2) * Complex.I) • v y))
  apply integral_congr_ae
  filter_upwards with x
  rw [WithLp.prod_inner_apply,prodFn,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  change Complex.exp (↑(-2*π*(inner ℝ x.1 ξ.ofLp.1+inner ℝ x.2 ξ.ofLp.2))*Complex.I)
      * (g x.1 * v x.2) = _
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
  ring

set_option maxHeartbeats 700000 in
theorem schwartz_forward {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (g : 𝓢(E,ℂ)) :
    ⇑(Lp.fourierTransformₗᵢ E ℂ (g.toLp 2 volume)) =ᵐ[volume] 𝓕 (⇑g) := by
  have he : Lp.fourierTransformₗᵢ E ℂ (g.toLp 2 volume) = (𝓕 g).toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq g
  rw [he,← SchwartzMap.fourier_coe]
  exact (𝓕 g).coeFn_toLp (by norm_num : (2:ENNReal) ≠ 0) volume

end Strichartz.Free
