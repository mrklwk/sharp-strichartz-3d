module

public import Strichartz.HermitePolynomialPair
import all Strichartz.HermitePolynomialPair

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The generating kernel of the actual Gaussian Hermite matrix at
precision 5/3. This supplies the physical side of the remaining
coefficient identification with the radial Laplacian block. -/
noncomputable section
open MeasureTheory Real Polynomial
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext

def coherent (z : ℂ) : LineH := gen (a:=1) (by norm_num) z

theorem coherent_ground : coherent 0=standard 0 := by
  rw [coherent,gen_zero,standard,head]

theorem coherent_ae (z : ℂ) : ∀ᵐ x : ℝ ∂volume,
    coherent z x=standard 0 x*Complex.exp ((↑√2:ℂ)*(x:ℂ)*z-z^2/2) := by
  have h := shift_ae (a:=1) (by norm_num) 0 z
  rw [← coherent_ground]
  simpa only [coherent,shift_origin,scale,Complex.one_re,mul_one,
    map_zero,add_zero,sub_zero] using h

def kernelExponent (z w : ℂ) : ℂ :=
  (3/5:ℂ)*conj z*w-(1/5:ℂ)*((conj z)^2+w^2)

def gaussianIntegrand (z w : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-(5/3:ℂ)*(x:ℂ)^2+((↑√2:ℂ)*(conj z+w))*(x:ℂ)+(-((conj z)^2+w^2)/2))

theorem coherent_product (z w : ℂ) : ∀ᵐ x : ℝ ∂volume,
    (↑(Strichartz.GaussianMoments.coordinate x):ℂ)*conj (coherent z x)*coherent w x =
      (1/(↑√π:ℂ))*gaussianIntegrand z w x := by
  filter_upwards [coherent_ae z,coherent_ae w,standard_ground_density] with x hz hw hg
  rw [hz,hw,map_mul,← Complex.exp_conj]
  have hd : conj (standard 0 x)*standard 0 x=(Strichartz.GaussianMoments.density x:ℂ) := by
    rw [Complex.conj_mul',← Complex.ofReal_pow,hg]
  calc
    _ = (↑(Strichartz.GaussianMoments.coordinate x):ℂ)*
        (Strichartz.GaussianMoments.density x:ℂ)*
        (Complex.exp (conj ((↑√2:ℂ)*(x:ℂ)*z-z^2/2))*
          Complex.exp ((↑√2:ℂ)*(x:ℂ)*w-w^2/2)) := by rw [← hd]; ring
    _ = _ := by
      simp only [Strichartz.GaussianMoments.coordinate,Strichartz.GaussianMoments.density,
        Complex.ofReal_div,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,
        Complex.ofReal_pow,Complex.ofReal_ofNat,gaussianIntegrand,map_sub,map_div₀,map_mul,
        map_pow,map_ofNat,Complex.conj_ofReal]
      rw [show (Complex.exp (-(2/3:ℂ)*(x:ℂ)^2)*
          (Complex.exp (-(x:ℂ)^2)/(↑√π:ℂ)))*
            (Complex.exp ((↑√2:ℂ)*(x:ℂ)*conj z-(conj z)^2/2)*
              Complex.exp ((↑√2:ℂ)*(x:ℂ)*w-w^2/2)) =
          (1/(↑√π:ℂ))*(Complex.exp (-(2/3:ℂ)*(x:ℂ)^2)*
            Complex.exp (-(x:ℂ)^2)*Complex.exp ((↑√2:ℂ)*(x:ℂ)*conj z-(conj z)^2/2)*
              Complex.exp ((↑√2:ℂ)*(x:ℂ)*w-w^2/2)) by ring]
      simp only [← Complex.exp_add]
      congr 2
      ring

private theorem gaussian_complete (z w : ℂ) :
    -((conj z)^2+w^2)/2-((↑√2:ℂ)*(conj z+w))^2/(4*-(5/3:ℂ))=kernelExponent z w := by
  have hs : (↑√2:ℂ)^2=2 := by exact_mod_cast (sq_sqrt (by norm_num : (0:ℝ)≤2))
  rw [mul_pow,hs,kernelExponent]
  ring

private theorem coherent_gram_raw (z w : ℂ) :
    ⟪coherent z,polynomialAct X (coherent w)⟫_ℂ =
      ((1/(↑√π:ℂ))*((π:ℂ)/(5/3:ℂ))^(1/2:ℂ))*Complex.exp (kernelExponent z w) := by
  rw [polynomial_inner_integral]
  simp only [Polynomial.eval_X]
  rw [integral_congr_ae (coherent_product z w)]
  erw [integral_const_mul]
  unfold gaussianIntegrand
  erw [integral_cexp_quadratic (by norm_num : (-(5/3:ℂ)).re<0)
    ((↑√2:ℂ)*(conj z+w)) (-((conj z)^2+w^2)/2)]
  rw [neg_neg,gaussian_complete,← mul_assoc]

theorem coherent_gaussian_gram (z w : ℂ) :
    ⟪coherent z,polynomialAct X (coherent w)⟫_ℂ =
      polynomialMatrix X 0 0*Complex.exp (kernelExponent z w) := by
  have h₀ := coherent_gram_raw 0 0
  rw [coherent_ground,polynomial_act_entry] at h₀
  simp only [kernelExponent,map_zero,mul_zero,zero_pow (by decide : 2≠0),add_zero,
    sub_zero,Complex.exp_zero,mul_one] at h₀
  rw [coherent_gram_raw,h₀]

theorem gaussian_ground_square : polynomialMatrix X 0 0^2=(3/5:ℂ) := by
  have h₀ := coherent_gram_raw 0 0
  rw [coherent_ground,polynomial_act_entry] at h₀
  simp only [kernelExponent,map_zero,mul_zero,zero_pow (by decide : 2≠0),add_zero,
    sub_zero,Complex.exp_zero,mul_one] at h₀
  rw [h₀,mul_pow,div_pow,one_pow,← Complex.cpow_mul_nat,
    show (1/2:ℂ)*↑(2:ℕ)=1 by norm_num,Complex.cpow_one,
    ← Complex.ofReal_pow,sq_sqrt pi_pos.le]
  have hp : (π:ℂ)≠0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  field_simp

theorem gaussian_ground_fourth : polynomialMatrix X 0 0^4=(3/5:ℂ)^2 := by
  calc
    _ = (polynomialMatrix X 0 0^2)^2 := by ring
    _ = _ := by rw [gaussian_ground_square]

end Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext
