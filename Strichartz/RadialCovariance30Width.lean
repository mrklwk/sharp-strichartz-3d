module

public import Strichartz.RadialCovariance30Tensor
import all Strichartz.RadialCovariance30Tensor
public import Strichartz.SharpExtractWidth
import all Strichartz.SharpExtractWidth
public import Mathlib.Analysis.InnerProductSpace.Dual
import all Mathlib.Analysis.InnerProductSpace.Dual

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Gaussian widths and exact removal of spatial centers and boosts. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.RadialCovariance
open Gauss
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def vectorLinear (y : E) : E →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ y)

theorem vectorLinear_apply (y x : E) : vectorLinear y x=(⟪y,x⟫_ℝ:ℂ) := rfl

def weylLinear (a : ℂ) (b : E →L[ℝ] ℂ) (y p : E) : E →L[ℝ] ℂ :=
  b+a • vectorLinear y+Complex.I • vectorLinear p

theorem weyl_gaussian_ae {a C : ℂ} {f : DimFlow.Input E} {b : E →L[ℝ] ℂ}
    (hf : ∀ᵐ x ∂volume, f x=C*Complex.exp (-a*(↑‖x‖:ℂ)^2/2+b x)) (y p : E) :
    ∀ᵐ x ∂volume, weyl y p f x=
      (C*Complex.exp (-a*(↑‖y‖:ℂ)^2/2-b y))*
        Complex.exp (-a*(↑‖x‖:ℂ)^2/2+weylLinear a b y p x) := by
  have hw := (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae hf
  filter_upwards [weyl_ae y p f,hw] with x h₁ h₂
  have hn : (↑‖x-y‖:ℂ)^2=(↑‖x‖:ℂ)^2-2*(⟪y,x⟫_ℝ:ℂ)+(↑‖y‖:ℂ)^2 := by
    exact_mod_cast (norm_sub_sq_real x y).trans (by rw [real_inner_comm])
  rw [h₁,h₂,modulationPhase]
  simp only [weylLinear,_root_.add_apply,_root_.smul_apply,
    vectorLinear_apply,smul_eq_mul,map_sub]
  calc
    _=C*(Complex.exp ((⟪p,x⟫_ℝ:ℂ)*Complex.I)*
      Complex.exp (-a*(↑‖x-y‖:ℂ)^2/2+(b x-b y))) := by ring
    _=C*(Complex.exp (-a*(↑‖y‖:ℂ)^2/2-b y)*
      Complex.exp (-a*(↑‖x‖:ℂ)^2/2+(b x+a*(⟪y,x⟫_ℝ:ℂ)+Complex.I*(⟪p,x⟫_ℝ:ℂ)))) := by
      rw [← Complex.exp_add,← Complex.exp_add,hn]
      congr 2
      ring
    _=_ := by ring

theorem width_chirp {a : ℂ} {f : DimFlow.Input E} (hf : Width a f) (κ : ℝ) :
    Width (a-Complex.I*κ) (chirp κ f) := by
  obtain ⟨hn,ha,C,b,hC,hf⟩ := hf
  refine ⟨by rw [LinearIsometryEquiv.norm_map,hn],chirp_width_pos ha κ,C,b,hC,?_⟩
  filter_upwards [chirp_ae κ f,hf] with x h₁ h₂
  change chirpVector κ f x=_
  rw [h₁,h₂,chirpPhase]
  rw [mul_left_comm (Complex.exp _) C,← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem width_weyl {a : ℂ} {f : DimFlow.Input E} (hf : Width a f) (y p : E) :
    Width a (weyl y p f) := by
  obtain ⟨hn,ha,C,b,hC,hf⟩ := hf
  refine ⟨by rw [LinearIsometryEquiv.norm_map,hn],ha,
    C*Complex.exp (-a*(↑‖y‖:ℂ)^2/2-b y),weylLinear a b y p,
    mul_ne_zero hC (Complex.exp_ne_zero _),weyl_gaussian_ae hf y p⟩

/-- Every complex linear Gaussian exponent can be removed by a physical
translation and a physical frequency modulation. -/
theorem weylLinear_zero {a : ℂ} (ha : 0<a.re) (b : E →L[ℝ] ℂ) :
    ∃ y p : E, weylLinear a b y p=0 := by
  let u : E := (InnerProductSpace.toDual ℝ E).symm (Complex.reCLM.comp b)
  let v : E := (InnerProductSpace.toDual ℝ E).symm (Complex.imCLM.comp b)
  let y : E := -(a.re)⁻¹ • u
  let p : E := -v-a.im • y
  refine ⟨y,p,?_⟩
  have hu (x : E) : ⟪u,x⟫_ℝ=(b x).re := InnerProductSpace.toDual_symm_apply
  have hv (x : E) : ⟪v,x⟫_ℝ=(b x).im := InnerProductSpace.toDual_symm_apply
  ext x
  have hy (x : E) : ⟪y,x⟫_ℝ=-(a.re)⁻¹*(b x).re := by
    simp [y,real_inner_smul_left,hu]
  have hp (x : E) : ⟪p,x⟫_ℝ=-(b x).im-a.im*⟪y,x⟫_ℝ := by
    simp [p,inner_sub_left,inner_neg_left,real_inner_smul_left,hv]
  change weylLinear a b y p x=0
  simp only [weylLinear,_root_.add_apply,_root_.smul_apply,
    vectorLinear_apply,smul_eq_mul]
  apply Complex.ext
  · simp [Complex.mul_re,hy]
    field_simp
    ring
  · simp [Complex.mul_im,hp]

/-- A unit Gaussian becomes pure after one Weyl isometry, without changing
its width. The amplitude is retained explicitly and is nonzero. -/
theorem width_center {a : ℂ} {f : DimFlow.Input E} (hf : Width a f) :
    ∃ (y p : E) (C : ℂ), C≠0 ∧ Width a (weyl y p f) ∧
      ∀ᵐ x ∂volume, weyl y p f x=C*Complex.exp (-a*(↑‖x‖:ℂ)^2/2) := by
  obtain ⟨hn,ha,C,b,hC,h⟩ := hf
  obtain ⟨y,p,he⟩ := weylLinear_zero ha b
  refine ⟨y,p,C*Complex.exp (-a*(↑‖y‖:ℂ)^2/2-b y),
    mul_ne_zero hC (Complex.exp_ne_zero _),width_weyl ⟨hn,ha,C,b,hC,h⟩ y p,?_⟩
  simpa only [he,_root_.zero_apply,add_zero] using weyl_gaussian_ae h y p

end Strichartz.Free.RadialCovariance
