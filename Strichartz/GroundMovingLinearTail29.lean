module

public import Strichartz.GroundMovingLinearMatrix29
import all Strichartz.GroundMovingLinearMatrix29
public import Strichartz.OrthogonalEnergy
import all Strichartz.OrthogonalEnergy

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The actual linear Gaussian functional has an exact radial tail
representer of squared norm 16/525 after its first two modes are removed. -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.SpectralNextPlaneLimit
open Free Free.Gauss
set_option maxHeartbeats 1200000

def linearTail {a : ℂ} (ha : 0<a.re) (c d : ℂ) (t : ℝ) : PlaneH :=
  ∑' n : ℕ,(conj (OscTime.ρ a t)*(2/5:ℂ))^(n+2) • angularBasis ha c d (n+2,n+2)

theorem linear_tail_hasSum {a : ℂ} (ha : 0<a.re) (c d : ℂ) (t : ℝ) :
    HasSum (fun n : ℕ => (conj (OscTime.ρ a t)*(2/5:ℂ))^(n+2) •
      angularBasis ha c d (n+2,n+2)) (linearTail ha c d t) := by
  apply Summable.hasSum
  apply Summable.of_norm
  have hq : ‖conj (OscTime.ρ a t)*(2/5:ℂ)‖=(2/5:ℝ) := by
    rw [norm_mul,Complex.norm_conj,OscTime.ρ_norm ha,one_mul]
    norm_num
  simp only [norm_smul,norm_pow,(angularBasis ha c d).orthonormal.norm_eq_one,mul_one,hq]
  exact (summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem linear_tail_norm_sq {a : ℂ} (ha : 0<a.re) (c d : ℂ) (t : ℝ) :
    ‖linearTail ha c d t‖^2=(16/525:ℝ) := by
  have ho := (angularBasis ha c d).orthonormal.comp (fun n : ℕ => (n+2,n+2))
    (fun i j h => by have hh : i+2=j+2 := congrArg Prod.fst h; omega)
  have hm := Space.orthogonal_energy ho (linear_tail_hasSum ha c d t)
  have hq : ‖conj (OscTime.ρ a t)*(2/5:ℂ)‖=(2/5:ℝ) := by
    rw [norm_mul,Complex.norm_conj,OscTime.ρ_norm ha,one_mul]
    norm_num
  have hs : HasSum (fun n : ℕ => ‖(conj (OscTime.ρ a t)*(2/5:ℂ))^(n+2)‖^2)
      (16/525:ℝ) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤4/25)
      (by norm_num : (4/25:ℝ)<1)).mul_left (16/625:ℝ)
    norm_num at h
    convert h using 1
    ext n
    rw [norm_pow,hq,pow_right_comm,pow_add]
    norm_num
    ring
  exact hm.unique hs

theorem moving_linear_eq_tail {a : ℂ} (ha : 0<a.re) (c d : ℂ) (t : ℝ) (g : PlaneH)
    (h0 : (angularBasis ha c d).repr g (0,0)=0)
    (h1 : (angularBasis ha c d).repr g (1,1)=0) :
    movingLinear ha c d t g=⟪linearTail ha c d t,g⟫_ℂ := by
  have hs := moving_linear_hasSum ha c d t g
  have hsum := hs.summable.sum_add_tsum_nat_add 2
  simp only [sum_range_succ,sum_range_zero,zero_add,h0,h1,mul_zero,add_zero] at hsum
  have ht : HasSum (fun n : ℕ => (OscTime.ρ a t)^(n+2)*(2/5:ℂ)^(n+2)*
      (angularBasis ha c d).repr g (n+2,n+2)) (movingLinear ha c d t g) := by
    rw [←hs.tsum_eq,←hsum]
    exact ((summable_nat_add_iff 2).mpr hs.summable).hasSum
  have hi := Complex.hasSum_conj'.mpr
    ((linear_tail_hasSum ha c d t).mapL (innerSL ℂ g))
  have hi' : HasSum (fun n : ℕ => (OscTime.ρ a t)^(n+2)*(2/5:ℂ)^(n+2)*
      (angularBasis ha c d).repr g (n+2,n+2)) ⟪linearTail ha c d t,g⟫_ℂ := by
    simpa only [innerSL_apply_apply,inner_smul_right,map_mul,map_pow,map_div₀,map_ofNat,
      Complex.conj_conj,inner_conj_symm,HilbertBasis.repr_apply_apply,mul_pow] using hi
  exact ht.unique hi'

theorem moving_linear_uniform {a : ℂ} (ha : 0<a.re) (c d : ℂ) (t : ℝ) (g : PlaneH)
    (h0 : (angularBasis ha c d).repr g (0,0)=0)
    (h1 : (angularBasis ha c d).repr g (1,1)=0) :
    (7/3:ℝ)*‖movingLinear ha c d t g‖≤(41/100:ℝ)*‖g‖ := by
  rw [moving_linear_eq_tail ha c d t g h0 h1]
  have hb := norm_inner_le_norm (𝕜:=ℂ) (linearTail ha c d t) g
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow,linear_tail_norm_sq] at hs
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ)≠0)).mp
  change ((7/3:ℝ)*‖⟪linearTail ha c d t,g⟫_ℂ‖)^2≤((41/100:ℝ)*‖g‖)^2
  nlinarith only [hs,sq_nonneg ‖g‖]

end Strichartz.SpectralNextPlaneLimit
