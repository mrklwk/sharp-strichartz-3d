module

public import Strichartz.SharpGaussTangent
import all Strichartz.SharpGaussTangent

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Differentiating the overlap with a packet

We keep the free time shift arbitrary. The complex linear term in a
translated Gaussian is handled by an exponential tilt. The integrability
needed to differentiate at each order follows by induction on that order.
-/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.PacketCancel

def moment (v g : H) (u : R3) (k : ℕ) : ℂ :=
  ∫ x, ⟪v x,g x⟫_ℂ * (↑⟪u,x⟫_ℝ : ℂ)^k

theorem moment_zero (v g : H) (u : R3) : moment v g u 0 = ⟪v,g⟫_ℂ := by
  simp only [moment,pow_zero,mul_one,L2.inner_def]

private theorem moment_tilt (v : H) {g : H} (hg : Gaussian g) (u : R3) (k : ℕ) :
    ∀ᶠ z : ℂ in 𝓝 0, Integrable (fun x =>
      ⟪v x,g x⟫_ℂ * (↑⟪u,x⟫_ℝ : ℂ)^k * Complex.exp (z * ↑⟪u,x⟫_ℝ)) := by
  induction k with
  | zero =>
    have ht : Tiltable g (fun x => ⟪u,x⟫_ℝ) := by
      simpa only [zero_mul,zero_add,innerSL_apply_apply] using tiltable hg 0 (innerSL ℝ u)
    filter_upwards [ht] with z hz
    obtain ⟨w,_,hw⟩ := hz
    refine (L2.integrable_inner (𝕜 := ℂ) v w).congr ?_
    filter_upwards [hw] with x hx
    rw [hx,pow_zero,mul_one,RCLike.inner_apply',RCLike.inner_apply',mul_assoc]
  | succ k ih =>
    filter_upwards [ih.eventually_nhds] with z hz
    let F := fun x => ⟪v x,g x⟫_ℂ * (↑⟪u,x⟫_ℝ : ℂ)^k * Complex.exp (z * ↑⟪u,x⟫_ℝ)
    have hT : Measurable (fun x : R3 => ⟪u,x⟫_ℝ) := (innerSL ℝ u).continuous.measurable
    have ht : Tendsto (fun w : ℂ => z + w) (𝓝 0) (𝓝 z) := by
      simpa only [Pi.add_def,add_zero] using
        (continuous_const.add continuous_id : Continuous (fun w : ℂ => z+w)).tendsto 0
    have hi : ∀ᶠ w : ℂ in 𝓝 0, Integrable (fun x => F x * Complex.exp (w * ↑⟪u,x⟫_ℝ)) := by
      filter_upwards [ht.eventually hz] with w hw
      simpa only [F,add_mul,Complex.exp_add,mul_assoc] using hw
    refine (exp_derivative hT hi).1.congr ?_
    filter_upwards with x
    unfold F
    rw [pow_succ]
    ring1

theorem moment_integrable (v : H) {g : H} (hg : Gaussian g) (u : R3) (k : ℕ) :
    Integrable (fun x => ⟪v x,g x⟫_ℂ * (↑⟪u,x⟫_ℝ : ℂ)^k) := by
  simpa using (moment_tilt v hg u k).self_of_nhds

def beta (b : ℝ) : ℂ := 2*(π:ℂ)^2 / width b

theorem beta_ne (b : ℝ) : beta b ≠ 0 := by
  unfold beta
  exact div_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) (width_ne b)

theorem norm_shift (z u : R3) (t : ℝ) :
    (↑‖z + t • u‖:ℂ)^2 =
      (↑‖z‖:ℂ)^2 + 2*↑t*↑⟪u,z⟫_ℝ + (↑t:ℂ)^2*(↑‖u‖:ℂ)^2 := by
  rw [← Complex.ofReal_pow,norm_add_sq_real,real_inner_smul_right,
    real_inner_comm z u,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  push_cast
  ring1

theorem deriv_exp_poly (A B : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.exp (↑t*A + (↑t:ℂ)^2*B)) A 0 := by
  have hd := (hasDerivAt_id' (0:ℂ))
  have he := ((hd.mul_const A).add ((hd.pow 2).mul_const B)).cexp
  simpa using he.comp_ofReal

variable {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) {γ : ℂ}

private theorem shift_ae (γ : ℂ) (u : R3) (t : ℝ) :
    ∀ᵐ x ∂volume, wave ha b p (q+t • u) γ x =
      wave ha b p q γ x *
        Complex.exp (↑t*(-beta b * ↑⟪u,q⟫_ℝ) + (↑t:ℂ)^2*(-beta b * (↑‖u‖:ℂ)^2/2)) *
        Complex.exp (↑t*(-beta b * ↑a) * ↑⟪u,x⟫_ℝ) := by
  have hw (r : R3) := (wave_ae ha b p r γ).trans (move_congr ha p r γ (gaussian_flow b))
  filter_upwards [hw (q+t • u),hw q] with x hx hy
  rw [hx,hy,move,move,← add_assoc,norm_shift,inner_add_right,real_inner_smul_right]
  push_cast
  simp only [mul_assoc,← Complex.exp_add]
  congr 6
  unfold beta
  ring1

private theorem shift_integral (γ : ℂ) (v : H) (u : R3) (k : ℕ) (t : ℝ) :
    moment v (wave ha b p (q+t • u) γ) u k =
      Complex.exp (↑t*(-beta b * ↑⟪u,q⟫_ℝ) + (↑t:ℂ)^2*(-beta b * (↑‖u‖:ℂ)^2/2)) *
      ∫ x, ⟪v x,wave ha b p q γ x⟫_ℂ * (↑⟪u,x⟫_ℝ:ℂ)^k *
        Complex.exp (↑t*(-beta b * ↑a) * ↑⟪u,x⟫_ℝ) := by
  erw [moment,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [shift_ae ha b p q γ u t] with x hx
  rw [hx,RCLike.inner_apply',RCLike.inner_apply']
  ring1

theorem deriv_moment (hγ : ‖γ‖ = 1) (v : H) (u : R3) (k : ℕ) :
    HasDerivAt (fun t : ℝ => moment v (wave ha b p (q+t • u) γ) u k)
      (-beta b * (↑⟪u,q⟫_ℝ * moment v (wave ha b p q γ) u k +
        ↑a * moment v (wave ha b p q γ) u (k+1))) 0 := by
  let g := wave ha b p q γ
  let F := fun z : ℂ => ∫ x, ⟪v x,g x⟫_ℂ * (↑⟪u,x⟫_ℝ:ℂ)^k * Complex.exp (z * ↑⟪u,x⟫_ℝ)
  let w := -beta b * ↑a
  have hT : Measurable (fun x : R3 => ⟪u,x⟫_ℝ) := (innerSL ℝ u).continuous.measurable
  have hg : Gaussian g := wave_gaussian ha b p q hγ
  have hd : HasDerivAt F (moment v g u (k+1)) ((0:ℂ)*w) := by
    simpa only [F,moment,pow_succ,mul_assoc,zero_mul] using
      (exp_derivative hT (moment_tilt v hg u k)).2
  have hw : HasDerivAt (fun z : ℂ => F (z*w)) (moment v g u (k+1) * w) (↑(0:ℝ) : ℂ) := by
    simpa only [Function.comp_def,one_mul,Complex.ofReal_zero] using
      HasDerivAt.comp (h₂ := F) (h := fun z : ℂ => z*w) 0 hd ((hasDerivAt_id' (0:ℂ)).mul_const w)
  have de := deriv_exp_poly (-beta b * ↑⟪u,q⟫_ℝ) (-beta b * (↑‖u‖:ℂ)^2/2)
  have he : F 0 = moment v g u k := by simp [F,moment]
  simp_rw [shift_integral ha b p q γ v u k]
  convert de.mul hw.comp_ofReal using 1
  simp only [Complex.ofReal_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero,
    Complex.exp_zero,one_mul,he,w,g]
  ring1

end Strichartz.Free.Gauss.PacketCancel
