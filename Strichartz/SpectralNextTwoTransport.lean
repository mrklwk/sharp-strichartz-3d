module

public import Strichartz.SpectralNextTwoLimit
import all Strichartz.SpectralNextTwoLimit
public import Strichartz.SpectralNextTwoBasis
import all Strichartz.SpectralNextTwoBasis
public import Strichartz.CubePlane
import all Strichartz.CubePlane

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact transport of finite shifted Cartesian Hermite expansions
under the physical free flow to the standard Gaussian matrix. -/
noncomputable section
open MeasureTheory Real Polynomial Finset
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.SpectralNextPlaneLimit
open Free Free.Gauss Free.Gauss.Line.Fock.Basis Lens
set_option maxHeartbeats 1600000

theorem line_form_rep (a c : ℂ) (t : ℝ) (f g : LineH) :
    evolvedForm X a c t f g=
      ∫ x : ℝ,(movingWeight X a c t x:ℂ)*conj (lineRep f (t,x))*lineRep g (t,x) := by
  rw [evolved_form_integral]
  apply integral_congr_ae
  filter_upwards [lineRep_slice f t,lineRep_slice g t] with x hf hg
  rw [hf,hg]

theorem moving_form_pair (a c d : ℂ) (t : ℝ) (f₁ f₂ g₁ g₂ : LineH) :
    movingForm a c d t (Cube.separatedInput f₁ f₂) (Cube.separatedInput g₁ g₂)=
      evolvedForm X a c t f₁ g₁*evolvedForm X a d t f₂ g₂ := by
  rw [moving_form_integral]
  have he : (fun x : Plane => (movingValue a c d t x:ℂ)*
      conj (planeRep (Cube.separatedInput f₁ f₂) (t,x))*
        planeRep (Cube.separatedInput g₁ g₂) (t,x))=ᵐ[volume]
      (fun x : Plane =>
        ((movingWeight X a c t x.1:ℂ)*conj (lineRep f₁ (t,x.1))*lineRep g₁ (t,x.1))*
        ((movingWeight X a d t x.2:ℂ)*conj (lineRep f₂ (t,x.2))*lineRep g₂ (t,x.2))) := by
    filter_upwards [Cube.flow_factor_rep t f₁ f₂,Cube.flow_factor_rep t g₁ g₂] with x hf hg
    rw [hf,hg,movingValue,Complex.ofReal_mul,map_mul]
    ring
  rw [integral_congr_ae he,Measure.volume_eq_prod]
  have hp := integral_prod_mul (L:=ℂ) (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure ℝ))
    (fun x : ℝ => (movingWeight X a c t x:ℂ)*conj (lineRep f₁ (t,x))*lineRep g₁ (t,x))
    (fun x : ℝ => (movingWeight X a d t x:ℂ)*conj (lineRep f₂ (t,x))*lineRep g₂ (t,x))
  exact hp.trans (congrArg₂ (·*·) (line_form_rep a c t f₁ g₁).symm
    (line_form_rep a d t f₂ g₂).symm)

theorem moving_form_shifted {a : ℂ} (ha : 0<a.re) (c d : ℂ) (t : ℝ) (m n : ℕ × ℕ) :
    movingForm a c d t (shiftedBasis ha c d m) (shiftedBasis ha c d n)=
      (conj (modePhase a t)^SpectralNextIdentificationTwo.pairDegree m*
        modePhase a t^SpectralNextIdentificationTwo.pairDegree n)*
          SpectralNextIdentificationTwo.entry X m n := by
  simp only [shiftedBasis,pairBasis_apply,moving_form_pair,evolved_form_entry ha,
    SpectralNextIdentificationTwo.pairDegree,SpectralNextIdentificationTwo.entry,
    SpectralNext.entry₂,pow_add]
  ring

def finiteInput {a : ℂ} (ha : 0<a.re) (c d : ℂ) (S : Finset (ℕ × ℕ))
    (b : (ℕ × ℕ) → ℂ) : PlaneH := ∑ n ∈ S,b n • shiftedBasis ha c d n

theorem moving_form_finite {a : ℂ} (ha : 0<a.re) (c d : ℂ) (t : ℝ)
    (S : Finset (ℕ × ℕ)) (b e : (ℕ × ℕ) → ℂ) :
    movingForm a c d t (finiteInput ha c d S b) (finiteInput ha c d S e)=
      ∑ m ∈ S,∑ n ∈ S,conj (b m)*e n*
        movingForm a c d t (shiftedBasis ha c d m) (shiftedBasis ha c d n) := by
  unfold movingForm finiteInput
  simp only [map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,
    inner_smul_right,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  ring

theorem moving_mean_finite {a : ℂ} (ha : 0<a.re) (c d : ℂ)
    (S : Finset (ℕ × ℕ)) (b : (ℕ × ℕ) → ℂ) :
    movingMean a c d (finiteInput ha c d S b)=
      SpectralNextIdentificationTwo.normalizedMoment S b a := by
  unfold movingMean SpectralNextIdentificationTwo.normalizedMoment
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  congr 1
  rw [moving_form_finite]
  simp_rw [moving_form_shifted]
  rw [←SpectralNextIdentificationTwo.finite_integral X S S b b a t,
    ←SpectralNextIdentificationTwo.finite_square_integral,Complex.ofReal_re]

end Strichartz.SpectralNextPlaneLimit
