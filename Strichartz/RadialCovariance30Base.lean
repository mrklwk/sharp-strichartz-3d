module

public import Strichartz.FactorFlowGroup
import all Strichartz.FactorFlowGroup
public import Strichartz.OscFlowPacket
import all Strichartz.OscFlowPacket
public import Mathlib.MeasureTheory.Group.Integral
import all Mathlib.MeasureTheory.Group.Integral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Physical multiplication by a quadratic phase on each actual L2 space. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.RadialCovariance

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def chirpPhase (κ : ℝ) (x : E) : ℂ :=
  Complex.exp (↑(κ*‖x‖^2/2:ℝ)*Complex.I)

theorem chirpPhase_norm (κ : ℝ) (x : E) : ‖chirpPhase κ x‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem chirpPhase_add (κ η : ℝ) (x : E) :
    chirpPhase (κ+η) x=chirpPhase κ x*chirpPhase η x := by
  rw [chirpPhase,chirpPhase,chirpPhase,← Complex.exp_add]
  congr 1
  push_cast
  ring

def chirpVector (κ : ℝ) (f : DimFlow.Input E) : DimFlow.Input E :=
  MemLp.toLp (fun x => chirpPhase κ x*f x) (by
    have hc : Continuous (chirpPhase κ : E → ℂ) := by unfold chirpPhase; fun_prop
    apply (Lp.memLp f).congr_norm (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    exact Filter.Eventually.of_forall fun x => by simp [chirpPhase_norm])

theorem chirp_ae (κ : ℝ) (f : DimFlow.Input E) :
    ∀ᵐ x ∂volume, chirpVector κ f x=chirpPhase κ x*f x := MemLp.coeFn_toLp _

theorem chirp_norm (κ : ℝ) (f : DimFlow.Input E) : ‖chirpVector κ f‖=‖f‖ := by
  have he : ∀ᵐ x ∂volume, ‖chirpVector κ f x‖=‖f x‖ := by
    filter_upwards [chirp_ae κ f] with x hx
    rw [hx,norm_mul,chirpPhase_norm,one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.ge))

theorem chirp_add (κ η : ℝ) (f : DimFlow.Input E) :
    chirpVector (κ+η) f=chirpVector κ (chirpVector η f) := by
  apply Lp.ext
  filter_upwards [chirp_ae (κ+η) f,chirp_ae κ (chirpVector η f),chirp_ae η f] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃,chirpPhase_add,mul_assoc]

theorem chirp_zero (f : DimFlow.Input E) : chirpVector 0 f=f := by
  apply Lp.ext
  filter_upwards [chirp_ae 0 f] with x hx
  simpa [chirpPhase] using hx

def chirp (κ : ℝ) : DimFlow.Input E ≃ₗᵢ[ℂ] DimFlow.Input E where
  toFun := chirpVector κ
  invFun := chirpVector (-κ)
  left_inv f := by rw [← chirp_add,neg_add_cancel,chirp_zero]
  right_inv f := by rw [← chirp_add,add_neg_cancel,chirp_zero]
  map_add' f g := by
    apply Lp.ext
    filter_upwards [chirp_ae κ (f+g),chirp_ae κ f,chirp_ae κ g,Lp.coeFn_add f g,
      Lp.coeFn_add (chirpVector κ f) (chirpVector κ g)] with x h₁ h₂ h₃ h₄ h₅
    simp only [h₁,h₂,h₃,h₄,h₅,Pi.add_apply,mul_add]
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [chirp_ae κ (z • f),chirp_ae κ f,Lp.coeFn_smul z f,
      Lp.coeFn_smul z (chirpVector κ f)] with x h₁ h₂ h₃ h₄
    simp only [h₁,h₂,h₃,h₄,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring
  norm_map' := chirp_norm κ

end Strichartz.Free.RadialCovariance
