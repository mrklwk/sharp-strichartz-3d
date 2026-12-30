module

public import Strichartz.FactorFlowIsometry
import all Strichartz.FactorFlowIsometry
public import Strichartz.FactorFlowLens
import all Strichartz.FactorFlowLens

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Plancherel on tensor products of two line inputs -/
noncomputable section
open MeasureTheory Real
open scoped FourierTransform SchwartzMap TemperedDistribution InnerProductSpace
namespace Strichartz.Free.Cube
open Lens ProductL2

abbrev SplitH := Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))

theorem split_preserving :
    MeasurePreserving (WithLp.ofLp : Plane₂ → ℝ × ℝ)
      volume ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  rw [← Measure.volume_eq_prod]
  exact WithLp.volume_preserving_ofLp ℝ ℝ

theorem join_preserving :
    MeasurePreserving (WithLp.toLp 2 : ℝ × ℝ → Plane₂)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) volume := by
  rw [← Measure.volume_eq_prod]
  exact WithLp.volume_preserving_toLp ℝ ℝ

def joinL2 : SplitH ≃ₗᵢ[ℂ] PlaneH where
  toLinearMap := Lp.compMeasurePreservingₗ ℂ _ split_preserving
  invFun := Lp.compMeasurePreserving _ join_preserving
  left_inv f := by
    exact (Lp.compMeasurePreserving_comp_apply f split_preserving join_preserving).symm.trans
      (Lp.compMeasurePreserving_id_apply f)
  right_inv f := by
    exact (Lp.compMeasurePreserving_comp_apply f join_preserving split_preserving).symm.trans
      (Lp.compMeasurePreserving_id_apply f)
  norm_map' f := Lp.norm_compMeasurePreserving f split_preserving

theorem joinL2_ae (f : SplitH) :
    ∀ᵐ x ∂(volume : Measure Plane₂), joinL2 f x = f x.ofLp :=
  Lp.coeFn_compMeasurePreserving f split_preserving

def prodFn (g : ℝ → ℂ) (v : ℝ → ℂ) (x : Plane₂) := g x.ofLp.1 * v x.ofLp.2

theorem prodFn_int {g : ℝ → ℂ} {v : ℝ → ℂ}
    (hg : Integrable g) (hv : Integrable v) : Integrable (prodFn g v) :=
  split_preserving.integrable_comp_of_integrable (hg.mul_prod hv)

theorem prodFn_congr {g g' : ℝ → ℂ} {v v' : ℝ → ℂ}
    (hg : g =ᵐ[volume] g') (hv : v =ᵐ[volume] v') :
    prodFn g v =ᵐ[volume] prodFn g' v' := by
  have h : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure ℝ)),
      g z.1*v z.2 = g' z.1*v' z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hg,
      Measure.quasiMeasurePreserving_snd.ae hv] with z h₁ h₂
    exact congrArg₂ (· * ·) h₁ h₂
  exact split_preserving.quasiMeasurePreserving.ae h

theorem fourier_prodFn (g : ℝ → ℂ) (v : ℝ → ℂ) :
    𝓕 (prodFn g v) = prodFn (𝓕 g) (𝓕 v) := by
  funext ξ
  rw [Real.fourier_eq',← join_preserving.integral_comp
      (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding]
  change _ = 𝓕 g ξ.ofLp.1 * 𝓕 v ξ.ofLp.2
  rw [Real.fourier_eq',Real.fourier_eq']
  refine Eq.trans ?_ (integral_prod_mul (L := ℂ) (μ := (volume:Measure ℝ))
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

theorem forward_fourier_ae (f : PlaneH) {v : Plane₂ → ℂ}
    (he : ⇑f =ᵐ[volume] v) (hi : Integrable v) :
    ⇑(DimFlow.fourier Plane₂ f) =ᵐ[volume] 𝓕 v := by
  have hL : Continuous (fun p : Plane₂ × Plane₂ => (innerₗ Plane₂) p.1 p.2) := continuous_inner
  have hc : Continuous (𝓕 v) :=
    VectorFourier.fourierIntegral_continuous continuous_fourierChar hL hi
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (DimFlow.fourier Plane₂ f)).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hd hg
  let φ : 𝓢(Plane₂, ℂ) := (hg.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hd)
  change (∫ x, φ x • (𝓕 f) x) = ∫ x, φ x • (𝓕 v) x
  rw [← Lp.toTemperedDistribution_apply, ← Lp.fourier_toTemperedDistribution_eq,
    TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  refine Eq.trans (b := ∫ x, (𝓕 φ) x • v x) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  · have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ Plane₂) (μ := volume)
      continuous_fourierChar hL φ.integrable hi
    rw [flip_innerₗ] at h
    simp only [SchwartzMap.fourier_coe]
    exact h


def separatedInput (g : LineH) (v : LineH) : PlaneH := joinL2 (tensor g v)

theorem factor_ae (g : LineH) (v : LineH) :
    ∀ᵐ x ∂(volume : Measure Plane₂), separatedInput g v x = g x.ofLp.1 * v x.ofLp.2 := by
  filter_upwards [joinL2_ae (tensor g v), split_preserving.quasiMeasurePreserving.ae
    (tensor_ae g v)] with x ha hb
  exact ha.trans hb

theorem factor_norm (g : LineH) (v : LineH) : ‖separatedInput g v‖ = ‖g‖ * ‖v‖ :=
  (joinL2.norm_map _).trans (norm_tensor g v)

theorem continuous_factor : Continuous (fun z : LineH × LineH => separatedInput z.1 z.2) :=
  joinL2.continuous.comp (continuous_tensor volume volume)

set_option maxHeartbeats 800000 in
theorem schwartz_factor (g : 𝓢(ℝ,ℂ)) (v : 𝓢(ℝ,ℂ)) :
    DimFlow.fourier Plane₂ (separatedInput (g.toLp 2 volume) (v.toLp 2 volume)) =
    separatedInput (DimFlow.fourier ℝ (g.toLp 2 volume)) (DimFlow.fourier ℝ (v.toLp 2 volume)) := by
  have h₁ : ⇑(separatedInput (g.toLp 2 volume) (v.toLp 2 volume)) =ᵐ[volume]
      prodFn (⇑g) (⇑v) :=
    Filter.EventuallyEq.trans (factor_ae _ _)
      (prodFn_congr (g.coeFn_toLp (by norm_num : (2:ENNReal) ≠ 0) volume) (v.coeFn_toLp (by norm_num : (2:ENNReal) ≠ 0) volume))
  have h₂ := forward_fourier_ae _ h₁ (prodFn_int g.integrable v.integrable)
  rw [fourier_prodFn] at h₂
  apply Lp.ext
  exact h₂.trans ((Filter.EventuallyEq.trans (factor_ae _ _)
    (prodFn_congr (schwartz_forward g) (schwartz_forward v))).symm)

set_option maxHeartbeats 800000 in
theorem fourier_factor (g : LineH) (v : LineH) :
    DimFlow.fourier Plane₂ (separatedInput g v) =
      separatedInput (DimFlow.fourier ℝ g) (DimFlow.fourier ℝ v) := by
  have hg : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hv : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have ha : Continuous (fun z : LineH × LineH => DimFlow.fourier Plane₂ (separatedInput z.1 z.2)) :=
    (DimFlow.fourier Plane₂).continuous.comp continuous_factor
  have hb : Continuous (fun z : LineH × LineH =>
      separatedInput (DimFlow.fourier ℝ z.1) (DimFlow.fourier ℝ z.2)) :=
    continuous_factor.comp (((DimFlow.fourier ℝ).continuous.comp continuous_fst).prodMk
      ((DimFlow.fourier ℝ).continuous.comp continuous_snd))
  exact congrFun ((hg.prodMap hv).equalizer ha hb (funext fun z =>
    schwartz_factor z.1 z.2)) (g,v)

end Strichartz.Free.Cube
