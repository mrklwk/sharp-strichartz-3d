module

public import Strichartz.SpectralNextKernel
import all Strichartz.SpectralNextKernel
public import Strichartz.SmoothPlaneCut
import all Strichartz.SmoothPlaneCut
public import Strichartz.OscExtract
import all Strichartz.OscExtract
public import Strichartz.OscCircle
import all Strichartz.OscCircle
public import Strichartz.WeightedLowPolarEntries
import all Strichartz.WeightedLowPolarEntries

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The actual normalized planar Gaussian multiplier and its coherent
kernel at variance parameter 2/5. -/
noncomputable section
open MeasureTheory Real Polynomial
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
open Line.Fock.Basis Strichartz.GaussianMoments

def gaussianWeight : Smooth.Weight Plane₂ where
  val X := coordinate X.ofLp.1*coordinate X.ofLp.2
  meas := by
    have hm := WithLp.measurable_ofLp 2 (ℝ × ℝ)
    unfold coordinate
    fun_prop
  bound X := by
    rw [abs_of_nonneg (mul_nonneg (coordinate_pos _).le (coordinate_pos _).le)]
    exact mul_le_one₀ (coordinate_le_one _) (coordinate_pos _).le (coordinate_le_one _)

def gaussianAct : PlaneH →L[ℂ] PlaneH := (5/3:ℂ) • gaussianWeight.act volume

theorem gaussian_act_pair (f g : LineH) :
    gaussianWeight.act volume (Cube.separatedInput f g)=
      Cube.separatedInput (polynomialAct X f) (polynomialAct X g) := by
  apply Lp.ext
  have he := Cube.prodFn_congr (polynomial_act_ae X f) (polynomial_act_ae X g)
  filter_upwards [gaussianWeight.act_ae (Cube.separatedInput f g),Cube.factor_ae f g,
    Cube.factor_ae (polynomialAct X f) (polynomialAct X g),he] with x h₁ h₂ h₃ h₄
  dsimp only [Cube.prodFn] at h₄
  rw [h₁,h₂,h₃,h₄]
  simp only [gaussianWeight,Cube.prodFn,Polynomial.eval_X,Complex.ofReal_mul]
  ring

theorem gaussian_pair_inner (f g h k : LineH) :
    ⟪Cube.separatedInput f g,gaussianAct (Cube.separatedInput h k)⟫_ℂ=
      (5/3:ℂ)*⟪f,polynomialAct X h⟫_ℂ*⟪g,polynomialAct X k⟫_ℂ := by
  rw [gaussianAct,_root_.smul_apply,inner_smul_right,gaussian_act_pair,Cube.separatedInput,Cube.separatedInput,
    Cube.joinL2.inner_map_map,ProductL2.inner_tensor]
  ring

variable {p : PlaneH} {hp : Width (1:ℂ) p} (w : Coordinates hp)

theorem gaussian_pulse (hc : w.c=0) (hd : w.d=0) (x y u v : ℂ) :
    ⟪w.pulse x y,gaussianAct (w.pulse u v)⟫_ℂ=
      Complex.exp (SpectralNext.kernelExponent x u+SpectralNext.kernelExponent y v) := by
  rw [pulse,pulse,hc,hd,shift_origin,shift_origin,shift_origin,shift_origin,
    map_smul,inner_smul_left,inner_smul_right,gaussian_pair_inner]
  have hp₀ : conj w.phase*w.phase=1 := by rw [Complex.conj_mul',w.norm]; norm_num
  change conj w.phase*(w.phase*((5/3:ℂ)*
    ⟪SpectralNext.coherent x,polynomialAct X (SpectralNext.coherent u)⟫_ℂ*
    ⟪SpectralNext.coherent y,polynomialAct X (SpectralNext.coherent v)⟫_ℂ))=_
  rw [SpectralNext.coherent_gaussian_gram,SpectralNext.coherent_gaussian_gram]
  calc
    _ = (conj w.phase*w.phase)*(5/3:ℂ)*(polynomialMatrix X 0 0)^2*
        Complex.exp (SpectralNext.kernelExponent x u+SpectralNext.kernelExponent y v) := by
      rw [Complex.exp_add]
      ring
    _ = _ := by rw [hp₀,SpectralNext.gaussian_ground_square]; ring

theorem gaussian_pulse_circular (hc : w.c=0) (hd : w.d=0) (x y u v : ℂ) :
    ⟪w.pulse x y,gaussianAct (w.pulse u v)⟫_ℂ=
      Complex.exp ((1-(2/5:ℂ))*(conj (minus x y)*minus u v+
        conj (plus x y)*plus u v)-(2/5:ℂ)*conj (1:ℂ)*
          conj (minus x y)*conj (plus x y)-(2/5:ℂ)*(1:ℂ)*minus u v*plus u v) := by
  rw [gaussian_pulse w hc hd,circular_inner]
  congr 1
  rw [mul_assoc _ (conj (minus x y)),← map_mul,circular_square,
    mul_assoc _ (minus u v),circular_square]
  simp only [SpectralNext.kernelExponent,map_one,map_div₀,map_add,map_pow,map_ofNat]
  ring

theorem gaussian_polar_entry (hc : w.c=0) (hd : w.d=0) (i j k l : ℕ) :
    ⟪w.polar (i,j),gaussianAct (w.polar (k,l))⟫_ℂ=
      extract (↑(2/5:ℝ)) 1 i j k l := by
  apply w.polar_extract gaussianAct (↑(2/5:ℝ)) 1
  intro x y u v
  simpa only [Complex.ofReal_div,Complex.ofReal_ofNat] using
    gaussian_pulse_circular w hc hd x y u v

theorem gaussian_modes_entry (hc : w.c=0) (hd : w.d=0)
    (i l j k : ℕ) (s t : Fin 2) (hs : ¬(l=0 ∧ s=1)) (ht : ¬(k=0 ∧ t=1)) :
    ⟪w.modes (i,l,s),gaussianAct (w.modes (j,k,t))⟫_ℂ=
      if l=k ∧ s=t then (Projection.Schur.V (2/5) l i j:ℂ) else 0 := by
  simpa only [map_one,one_pow,one_mul] using
    modes_entry w gaussianAct (2/5) (r:=1) (by norm_num)
      (gaussian_polar_entry w hc hd) i l j k s t hs ht

end Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
