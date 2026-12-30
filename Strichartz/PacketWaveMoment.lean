module

public import Strichartz.PacketNormal
import all Strichartz.PacketNormal

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Directional moments in fixed Gaussian coordinates

The reference point of the affine coordinate stays fixed as the packet
is translated. An auxiliary power of the original coordinate lets us
differentiate every affine moment using the raw moment derivative.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Frame
open PacketCancel

def mixedPower (a b : ℝ) (q u : R3) (v g : H) (j k : ℕ) (x : R3) : ℂ :=
  pair v g x * X u (field a b q x)^j * X u x^k

def mixedMoment (a b : ℝ) (q u : R3) (v g : H) (j k : ℕ) : ℂ :=
  ∫ x, mixedPower a b q u v g j k x

variable {a : ℝ} (ha : 0 < a) (b : ℝ) (p q u : R3) {γ : ℂ} (hγ : ‖γ‖ = 1)

theorem mixedPower_next (a : ℝ) (v g : H) (j k : ℕ) (x : R3) :
    mixedPower a b q u v g (j+1) k x =
      (↑(scale b) * ↑a) * mixedPower a b q u v g j (k+1) x +
      (↑(scale b) * X u q) * mixedPower a b q u v g j k x := by
  have hx : X u (field a b q x) = ↑(scale b) * (↑a * X u x + X u q) := by
    simp only [X,field,real_inner_smul_right,inner_add_right,Complex.ofReal_mul,Complex.ofReal_add]
  unfold mixedPower
  rw [pow_succ,pow_succ (X u x),hx]
  ring1

theorem mixed_integrable (a : ℝ) (v : H) {g : H} (hg : Gaussian g) (j k : ℕ) :
    Integrable (mixedPower a b q u v g j k) := by
  induction j generalizing k with
  | zero =>
    unfold mixedPower
    simpa only [pow_zero,mul_one,pair,X] using moment_integrable v hg u k
  | succ j ih =>
    refine (((ih (k+1)).const_mul ((↑(scale b):ℂ) * ↑a)).add
      ((ih k).const_mul (↑(scale b) * X u q))).congr ?_
    filter_upwards with x
    exact (mixedPower_next b q u a v g j k x).symm

theorem mixed_next (a : ℝ) (v : H) {g : H} (hg : Gaussian g) (j k : ℕ) :
    mixedMoment a b q u v g (j+1) k =
      (↑(scale b)*↑a)*mixedMoment a b q u v g j (k+1) +
      (↑(scale b)*X u q)*mixedMoment a b q u v g j k := by
  have h₁ := (mixed_integrable b q u a v hg j (k+1)).const_mul ((↑(scale b):ℂ)*↑a)
  have h₂ := (mixed_integrable b q u a v hg j k).const_mul (↑(scale b)*X u q)
  calc
    mixedMoment a b q u v g (j+1) k = ∫ x,
        (↑(scale b)*↑a)*mixedPower a b q u v g j (k+1) x +
        (↑(scale b)*X u q)*mixedPower a b q u v g j k x := by
      exact integral_congr_ae (Filter.Eventually.of_forall
        (mixedPower_next b q u a v g j k))
    _ = _ := by
      rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul]
      rfl

theorem mixed_zero (a : ℝ) (v g : H) (k : ℕ) :
    mixedMoment a b q u v g 0 k = moment v g u k := by
  simp only [mixedMoment,mixedPower,pow_zero,mul_one,pair,X,moment]

include hγ in
theorem deriv_mixed (z : R3) (v : H) (j k : ℕ) :
    HasDerivAt (fun t : ℝ => mixedMoment a b q u v (wave ha b p (z+t • u) γ) j k)
      (-beta b * (X u z * mixedMoment a b q u v (wave ha b p z γ) j k +
        ↑a * mixedMoment a b q u v (wave ha b p z γ) j (k+1))) 0 := by
  induction j generalizing k with
  | zero =>
    simp_rw [mixed_zero]
    exact deriv_moment ha b p z hγ v u k
  | succ j ih =>
    have hg (y : R3) := wave_gaussian ha b p y hγ
    have hd := ((ih (k+1)).const_mul ((↑(scale b):ℂ) * ↑a)).add
      ((ih k).const_mul (↑(scale b) * X u q))
    simp_rw [mixed_next b q u a v (hg _) j]
    convert hd using 1
    ring1

end Strichartz.Free.Gauss.Frame
