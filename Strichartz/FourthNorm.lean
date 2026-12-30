module

public import Strichartz.FourthGram
import all Strichartz.FourthGram
public import Strichartz.FourthMargin
import all Strichartz.FourthMargin

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Fourth
open Tensor PolynomialTest

def emb {ι : Type} [Fintype ι] (a : ι → ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i => (a i:ℂ))

theorem eip {ι : Type} [Fintype ι] (a b : ι → ℝ) : ⟪emb a,emb b⟫_ℂ = ↑(ip a b) := by
  simp only [ip,PiLp.inner_apply,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  change ⟪(a i:ℂ),(b i:ℂ)⟫_ℂ = _
  simp [RCLike.inner_apply,mul_comm]

variable (S : Finset R3) (z : R3 → ℂ)
def U := ∑ t ∈ S, z t • emb (vec t t)
def V := ∑ t ∈ S, ∑ u ∈ S, (z t*z u) • emb (inp t u)
def W := ∑ r ∈ S, z r • emb (out r)

theorem v_norm : ‖V S z‖ = ‖U S z‖^2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_pow]
  have hv : ⟪V S z,V S z⟫_ℂ = (↑‖V S z‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
  have hu : ⟪U S z,U S z⟫_ℂ = (↑‖U S z‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [← hv,← hu]
  rw [pow_two]
  simp only [V,U,sum_inner,inner_sum]
  simp only [inner_smul_left,inner_smul_right,eip,
    ii,vec_vec,sum_mul_sum]
  refine sum_congr rfl fun t _ => ?_
  refine sum_congr rfl fun u _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  simp only [map_mul,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem u_norm : ‖U S z‖^2 = 8 * degreeMass S z 2 := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, RCLike.re_to_complex]
  simp only [U,sum_inner,inner_sum]
  simp only [inner_smul_left,inner_smul_right,eip,vec_vec,Complex.re_sum]
  simp only [degreeMass,G,g,M,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  norm_num only [real_inner_comm s r,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im, Complex.ofReal_re,Complex.ofReal_im,Nat.factorial,pow_zero,mul_one,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem w_norm : ‖W S z‖^2 =
    6561 * 384 * degreeMass S z 4 +
    2187 * (M S (fun x => (z x).re) 0 2 + M S (fun x => (z x).im) 0 2) := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, RCLike.re_to_complex]
  simp only [W,sum_inner,inner_sum]
  simp only [inner_smul_left,inner_smul_right,eip,oo,Complex.re_sum]
  simp only [degreeMass,G,g,M,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  norm_num only [real_inner_comm s r,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im, Complex.ofReal_re,Complex.ofReal_im,Nat.factorial,pow_zero,mul_one,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem w_le : ‖W S z‖^2 ≤ 17496 * 384 * degreeMass S z 4 := by
  rw [w_norm]
  have hr := trace_bound S (fun x => (z x).re) 0 2
  have hi := trace_bound S (fun x => (z x).im) 0 2
  norm_num [degreeMass,G,g,Nat.factorial] at hr hi ⊢
  linarith

end Strichartz.Free.Gauss.Fourth
