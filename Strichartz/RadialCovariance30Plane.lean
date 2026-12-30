module

public import Strichartz.RadialCovariance30Line
import all Strichartz.RadialCovariance30Line
public import Strichartz.CubePlane
import all Strichartz.CubePlane
public import Strichartz.ProductTotal
import all Strichartz.ProductTotal

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Tensor density lifts the chirp covariance to every planar L2 input. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.RadialCovariance
open Gauss.Line.Fock Gauss.Line.Fock.Basis

theorem chirpPhase_plane (κ : ℝ) (x : Plane₂) :
    chirpPhase κ x=chirpPhase κ x.ofLp.1*chirpPhase κ x.ofLp.2 := by
  unfold chirpPhase
  rw [← Complex.exp_add,WithLp.prod_norm_sq_eq_of_L2]
  congr 1
  rw [show WithLp.fst x=x.ofLp.1 from rfl,show WithLp.snd x=x.ofLp.2 from rfl]
  push_cast
  ring

theorem chirp_factor (κ : ℝ) (f g : LineH) :
    chirp κ (Cube.separatedInput f g)=Cube.separatedInput (chirp κ f) (chirp κ g) := by
  apply Lp.ext
  have he := Cube.prodFn_congr (chirp_ae κ f) (chirp_ae κ g)
  filter_upwards [chirp_ae κ (Cube.separatedInput f g),Cube.factor_ae f g,
    Cube.factor_ae (chirp κ f) (chirp κ g),he] with x h₁ h₂ h₃ h₄
  change chirpVector κ (Cube.separatedInput f g) x=_
  rw [h₁,h₂,h₃]
  change (chirp κ f) x.ofLp.1*(chirp κ g) x.ofLp.2=_ at h₄
  rw [h₄,chirpPhase_plane]
  dsimp [Cube.prodFn]
  ring

theorem plane_dimension : Module.finrank ℝ Plane₂=2 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq,Module.finrank_prod,Module.finrank_self]

theorem dilate_factor {r : ℝ} (hr : r≠0) (f g : LineH) :
    dilate hr (Cube.separatedInput f g)=Cube.separatedInput (dilate hr f) (dilate hr g) := by
  apply Lp.ext
  have he := Cube.prodFn_congr (dilate_ae hr f) (dilate_ae hr g)
  have hf := (Measure.quasiMeasurePreserving_smul volume hr).ae (Cube.factor_ae f g)
  filter_upwards [dilate_ae hr (Cube.separatedInput f g),hf,
    Cube.factor_ae (dilate hr f) (dilate hr g),he] with x h₁ h₂ h₃ h₄
  change dilateVector hr (Cube.separatedInput f g) x=_
  rw [h₁,h₂,h₃]
  change (dilate hr f) x.ofLp.1*(dilate hr g) x.ofLp.2=_ at h₄
  rw [h₄]
  dsimp [Cube.prodFn]
  simp only [plane_dimension,Module.finrank_self,pow_one,WithLp.ofLp_smul,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  have hn : (Real.sqrt |r|:ℂ)^2=(↑|r|:ℂ) := by exact_mod_cast Real.sq_sqrt (abs_nonneg r)
  rw [abs_sq,Real.sqrt_sq_eq_abs]
  change (↑|r|:ℂ)*(f (r*x.ofLp.1)*g (r*x.ofLp.2))=
    ((Real.sqrt |r|:ℂ)*f (r*x.ofLp.1))*((Real.sqrt |r|:ℂ)*g (r*x.ofLp.2))
  rw [← hn]
  ring

theorem plane_factor_smul (c d : ℂ) (f g : LineH) :
    Cube.separatedInput (c • f) (d • g)=(c*d) • Cube.separatedInput f g := by
  apply Lp.ext
  have he := Cube.prodFn_congr (Lp.coeFn_smul c f) (Lp.coeFn_smul d g)
  filter_upwards [Cube.factor_ae (c • f) (d • g),Cube.factor_ae f g,
    Lp.coeFn_smul (c*d) (Cube.separatedInput f g),he] with x h₁ h₂ h₃ h₄
  rw [h₁,h₃,Pi.smul_apply,smul_eq_mul,h₂]
  change (c • f) x.ofLp.1*(d • g) x.ofLp.2=_ at h₄
  rw [h₄]
  simp only [Cube.prodFn,Pi.smul_apply,smul_eq_mul]
  ring

theorem plane_clm_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (S T : PlaneH →L[ℂ] F)
    (he : ∀ f g, S (Cube.separatedInput f g)=T (Cube.separatedInput f g)) : S=T := by
  let J := Cube.joinL2.toLinearIsometry.toContinuousLinearMap
  have hs : Dense (Submodule.span ℂ (Set.range
      (fun p : LineH × LineH => ProductL2.tensor p.1 p.2)) : Set Cube.SplitH) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (ProductL2.total volume volume)
  have hj : S.comp J=T.comp J := ContinuousLinearMap.ext_on hs (by
    rintro _ ⟨⟨f,g⟩,rfl⟩
    exact he f g)
  ext f
  obtain ⟨g,rfl⟩ := Cube.joinL2.surjective f
  exact congrArg (fun L : Cube.SplitH →L[ℂ] F => L g) hj

def planeTransport (κ t : ℝ) (hd : timeDenom κ t≠0) : PlaneH →ₗᵢ[ℂ] PlaneH :=
  (chirp (κ/timeDenom κ t)).toLinearIsometry.comp
    ((dilate (inv_ne_zero hd)).comp (DimFlow.evolve (newTime κ t)).toLinearIsometry)

theorem planeTransport_factor (κ t : ℝ) (hd : timeDenom κ t≠0) (f g : LineH) :
    planeTransport κ t hd (Cube.separatedInput f g)=
      Cube.separatedInput (lineTransport κ t hd f) (lineTransport κ t hd g) := by
  change chirp (κ/timeDenom κ t) (dilate (inv_ne_zero hd)
    (planeFlow (newTime κ t) (Cube.separatedInput f g)))=_
  rw [Cube.flow_factor,dilate_factor,chirp_factor]
  rfl

theorem plane_chirp_flow {a : ℂ} (ha : 0<a.re) (κ t : ℝ) (hd : timeDenom κ t≠0) (f : PlaneH) :
    planeFlow t (chirp κ f)=chirpAmplitude a κ t^2 • planeTransport κ t hd f := by
  let S : PlaneH →L[ℂ] PlaneH := (DimFlow.evolve t).toLinearIsometry.toContinuousLinearMap.comp
    (chirp κ).toLinearIsometry.toContinuousLinearMap
  let T : PlaneH →L[ℂ] PlaneH := chirpAmplitude a κ t^2 • (planeTransport κ t hd).toContinuousLinearMap
  have he : S=T := plane_clm_ext S T (by
    intro g h
    change planeFlow t (chirp κ (Cube.separatedInput g h))=
      chirpAmplitude a κ t^2 • planeTransport κ t hd (Cube.separatedInput g h)
    rw [chirp_factor,Cube.flow_factor,line_chirp_flow ha κ t hd,
      line_chirp_flow ha κ t hd,plane_factor_smul,planeTransport_factor,pow_two])
  exact congrArg (fun L : PlaneH →L[ℂ] PlaneH => L f) he

theorem planeTransport_ae (κ t : ℝ) (hd : timeDenom κ t≠0) (f : PlaneH) :
    ∀ᵐ x ∂volume, planeTransport κ t hd f x =
      chirpPhase (κ/timeDenom κ t) x*(↑|(timeDenom κ t)⁻¹|:ℂ)*
        planeFlow (newTime κ t) f ((timeDenom κ t)⁻¹ • x) := by
  filter_upwards [chirp_ae (κ/timeDenom κ t)
    (dilate (inv_ne_zero hd) (planeFlow (newTime κ t) f)),
    dilate_ae (inv_ne_zero hd) (planeFlow (newTime κ t) f)] with x h₁ h₂
  change chirpVector (κ/timeDenom κ t)
    (dilate (inv_ne_zero hd) (planeFlow (newTime κ t) f)) x=_
  change (dilate (inv_ne_zero hd) (planeFlow (newTime κ t) f)) x=_ at h₂
  rw [h₁,h₂]
  simp only [plane_dimension,abs_sq,Real.sqrt_sq_eq_abs,mul_assoc]

theorem plane_chirp_flow_norm (κ t : ℝ) (hd : timeDenom κ t≠0) (f : PlaneH) :
    ∀ᵐ x ∂volume, ‖planeFlow t (chirp κ f) x‖ =
      |(timeDenom κ t)⁻¹| *‖planeFlow (newTime κ t) f ((timeDenom κ t)⁻¹ • x)‖ := by
  have ha : 0<(1:ℂ).re := by norm_num
  rw [plane_chirp_flow ha κ t hd]
  filter_upwards [Lp.coeFn_smul (chirpAmplitude 1 κ t^2) (planeTransport κ t hd f),
    planeTransport_ae κ t hd f] with x h₁ h₂
  rw [h₁,Pi.smul_apply,smul_eq_mul,h₂,norm_mul,norm_pow,chirpAmplitude_norm ha κ t hd,
    one_pow,one_mul,norm_mul,norm_mul,chirpPhase_norm,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (abs_nonneg _)]

end Strichartz.Free.RadialCovariance
