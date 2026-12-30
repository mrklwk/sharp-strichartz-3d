module

public import Strichartz.RadialCovariance30Width
import all Strichartz.RadialCovariance30Width

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Inverse physical symmetries preserve the complete Gaussian test families. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.RadialCovariance
open Gauss
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem width_phase {a z : ℂ} {f : DimFlow.Input E} (hf : Width a f) (hz : ‖z‖=1) :
    Width a (z • f) := by
  obtain ⟨hn,ha,C,b,hC,h⟩ := hf
  have hz0 : z≠0 := by intro he; simpa [he] using hz
  refine ⟨by rw [norm_smul,hz,hn,one_mul],ha,z*C,b,mul_ne_zero hz0 hC,?_⟩
  filter_upwards [Lp.coeFn_smul z f,h] with x h₁ h₂
  rw [h₁,Pi.smul_apply,smul_eq_mul,h₂,mul_assoc]

theorem width_of_phase {a z : ℂ} {f : DimFlow.Input E} (hf : Width a (z • f))
    (hz : ‖z‖=1) : Width a f := by
  have hz0 : z≠0 := by intro he; simpa [he] using hz
  have h := width_phase hf (show ‖z⁻¹‖=1 by rw [norm_inv,hz,inv_one])
  simpa only [smul_smul,inv_mul_cancel₀ hz0,one_smul] using h

theorem weyl_neg_comp (y p : E) (f : DimFlow.Input E) :
    weyl (-y) (-p) (weyl y p f)=Complex.exp ((⟪p,y⟫_ℝ:ℂ)*Complex.I) • f := by
  apply Lp.ext
  have hw := (measurePreserving_add_right volume y).quasiMeasurePreserving.ae (weyl_ae y p f)
  filter_upwards [weyl_ae (-y) (-p) (weyl y p f),hw,
    Lp.coeFn_smul (Complex.exp ((⟪p,y⟫_ℝ:ℂ)*Complex.I)) f] with x h₁ h₂ h₃
  rw [h₁,sub_neg_eq_add,h₂,h₃,Pi.smul_apply,smul_eq_mul,add_sub_cancel_right,
    modulationPhase,modulationPhase,← mul_assoc,← Complex.exp_add]
  congr 2
  rw [inner_neg_left,inner_add_right]
  push_cast
  ring

theorem weyl_inverse (y p : E) (f : DimFlow.Input E) :
    (weyl y p).symm f=(Complex.exp ((⟪p,y⟫_ℝ:ℂ)*Complex.I))⁻¹ • weyl (-y) (-p) f := by
  have he := weyl_neg_comp y p ((weyl y p).symm f)
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  rw [he,smul_smul,inv_mul_cancel₀ (Complex.exp_ne_zero _),one_smul]

theorem width_weyl_symm {a : ℂ} {f : DimFlow.Input E} (hf : Width a f) (y p : E) :
    Width a ((weyl y p).symm f) := by
  rw [weyl_inverse]
  apply width_phase (width_weyl hf (-y) (-p))
  rw [norm_inv,Complex.norm_exp_ofReal_mul_I,inv_one]

theorem width_chirp_symm {a : ℂ} {f : DimFlow.Input E} (hf : Width a f) (κ : ℝ) :
    Width (a+Complex.I*κ) ((chirp κ).symm f) := by
  change Width (a+Complex.I*κ) (chirp (-κ) f)
  have h := width_chirp hf (-κ)
  simpa only [Complex.ofReal_neg,mul_neg,sub_neg_eq_add] using h

end Strichartz.Free.RadialCovariance
