module

public import Strichartz.RadialCovariance30Packets
import all Strichartz.RadialCovariance30Packets

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Physical translations and frequency modulations on the actual L2 spaces. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.RadialCovariance

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def modulationPhase (p : E) (x : E) : ℂ :=
  Complex.exp (↑⟪p,x⟫_ℝ*Complex.I)

theorem modulationPhase_norm (p : E) (x : E) : ‖modulationPhase p x‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem modulationPhase_add (p q : E) (x : E) :
    modulationPhase (p+q) x=modulationPhase p x*modulationPhase q x := by
  rw [modulationPhase,modulationPhase,modulationPhase,← Complex.exp_add,inner_add_left]
  congr 1
  push_cast
  ring

def modulationVector (p : E) (f : DimFlow.Input E) : DimFlow.Input E :=
  MemLp.toLp (fun x => modulationPhase p x*f x) (by
    have hc : Continuous (modulationPhase p : E → ℂ) := by unfold modulationPhase; fun_prop
    apply (Lp.memLp f).congr_norm (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    exact Filter.Eventually.of_forall fun x => by simp [modulationPhase_norm])

theorem modulation_ae (p : E) (f : DimFlow.Input E) :
    ∀ᵐ x ∂volume, modulationVector p f x=modulationPhase p x*f x := MemLp.coeFn_toLp _

theorem modulation_norm (p : E) (f : DimFlow.Input E) : ‖modulationVector p f‖=‖f‖ := by
  have he : ∀ᵐ x ∂volume, ‖modulationVector p f x‖=‖f x‖ := by
    filter_upwards [modulation_ae p f] with x hx
    rw [hx,norm_mul,modulationPhase_norm,one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.ge))

theorem modulation_add (p q : E) (f : DimFlow.Input E) :
    modulationVector (p+q) f=modulationVector p (modulationVector q f) := by
  apply Lp.ext
  filter_upwards [modulation_ae (p+q) f,modulation_ae p (modulationVector q f),modulation_ae q f] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃,modulationPhase_add,mul_assoc]

theorem modulation_zero (f : DimFlow.Input E) : modulationVector 0 f=f := by
  apply Lp.ext
  filter_upwards [modulation_ae 0 f] with x hx
  simpa [modulationPhase] using hx

def modulation (p : E) : DimFlow.Input E ≃ₗᵢ[ℂ] DimFlow.Input E where
  toFun := modulationVector p
  invFun := modulationVector (-p)
  left_inv f := by rw [← modulation_add,neg_add_cancel,modulation_zero]
  right_inv f := by rw [← modulation_add,add_neg_cancel,modulation_zero]
  map_add' f g := by
    apply Lp.ext
    filter_upwards [modulation_ae p (f+g),modulation_ae p f,modulation_ae p g,Lp.coeFn_add f g,
      Lp.coeFn_add (modulationVector p f) (modulationVector p g)] with x h₁ h₂ h₃ h₄ h₅
    simp only [h₁,h₂,h₃,h₄,h₅,Pi.add_apply,mul_add]
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [modulation_ae p (z • f),modulation_ae p f,Lp.coeFn_smul z f,
      Lp.coeFn_smul z (modulationVector p f)] with x h₁ h₂ h₃ h₄
    simp only [h₁,h₂,h₃,h₄,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring
  norm_map' := modulation_norm p

def translation (y : E) : DimFlow.Input E ≃ₗᵢ[ℂ] DimFlow.Input E where
  toLinearMap := Lp.compMeasurePreservingₗ ℂ (fun x => x-y) (measurePreserving_sub_right volume y)
  invFun := Lp.compMeasurePreserving (fun x => x+y) (measurePreserving_add_right volume y)
  left_inv f := by
    change Lp.compMeasurePreserving (fun x => x+y) (measurePreserving_add_right volume y)
      (Lp.compMeasurePreserving (fun x => x-y) (measurePreserving_sub_right volume y) f)=f
    rw [← Lp.compMeasurePreserving_comp_apply]
    convert Lp.compMeasurePreserving_id_apply f using 1
    simp [Function.comp_def]
    all_goals exact Lp.compMeasurePreserving_id_apply f
  right_inv f := by
    change Lp.compMeasurePreserving (fun x => x-y) (measurePreserving_sub_right volume y)
      (Lp.compMeasurePreserving (fun x => x+y) (measurePreserving_add_right volume y) f)=f
    rw [← Lp.compMeasurePreserving_comp_apply]
    convert Lp.compMeasurePreserving_id_apply f using 1
    simp [Function.comp_def]
    all_goals exact Lp.compMeasurePreserving_id_apply f
  norm_map' f := Lp.norm_compMeasurePreserving f (measurePreserving_sub_right volume y)

theorem translation_ae (y : E) (f : DimFlow.Input E) :
    ∀ᵐ x ∂volume, translation y f x=f (x-y) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume y)

def weyl (y p : E) : DimFlow.Input E ≃ₗᵢ[ℂ] DimFlow.Input E :=
  (translation y).trans (modulation p)

theorem weyl_ae (y p : E) (f : DimFlow.Input E) :
    ∀ᵐ x ∂volume, weyl y p f x=modulationPhase p x*f (x-y) := by
  filter_upwards [modulation_ae p (translation y f),translation_ae y f] with x h₁ h₂
  change modulationVector p (translation y f) x=_
  rw [h₁,h₂]

end Strichartz.Free.RadialCovariance
