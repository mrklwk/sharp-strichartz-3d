module

public import Strichartz.SphExtractPower
import all Strichartz.SphExtractPower
public import Strichartz.SphAdd
import all Strichartz.SphAdd

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# The packet product representing one cubic block

A dilation of one packet records its degree in the scalar variable t.
The middle coefficient of the product then pairs the two degree-d
terms. Evaluating the expectation first gives the same coefficient
as the cubic block.
-/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Zonal
open Tensor

private theorem scale_packet (d : ℕ) (x : R3) (s t : ℝ) :
    packet d (t • x) (t^2*s) = t^d • packet d x s := by
  rw [packet,packet,Finset.smul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : 2*j ≤ d := by have := mem_range.mp hj; omega
  have ht : t^d = (t^2)^j * t^(d-2*j) := by rw [← pow_mul,← pow_add,Nat.add_sub_of_le hj']
  ext u z
  simp only [P,Pi.smul_apply,real_inner_smul_right,smul_eq_mul,
    show -(t^2*s)/4=t^2*(-s/4) by ring,mul_pow]
  rw [ht]
  ring

private theorem coeff_product (L : Shell →ₗ[ℝ] ℝ)
    (d : ℕ) (x y : R3) (s r : ℝ) :
    Extraction.coeff d (fun t : ℝ => L (packet (2*d) (t • y + x) (t^2*r+s))) =
      L (packet d x s * packet d y r) := by
  have he : (fun t : ℝ => L (packet (2*d) (t • y + x) (t^2*r+s))) =
      ∑ i ∈ range (2*d+1), fun t : ℝ =>
        L (packet i y r * packet (2*d-i) x s) * t^i := by
    ext t
    rw [packet_add,map_sum,Finset.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [scale_packet,smul_mul_assoc,map_smul,smul_eq_mul,mul_comm]
  rw [he,map_sum]
  simp only [Extraction.monomial,sum_ite_eq',mem_range,if_pos (by omega : d < 2*d+1),
    show 2*d-d=d by omega]
  rw [mul_comm]

theorem packet_block (μ : SphereMean) (ν : RadialMean) (d : ℕ) (x y z : R3) :
    Cubic.block z x y d =
      expectation μ ν (packet d (x+y) (R x + R y) * packet d z (R z)) := by
  rw [← coeff_product,← Extraction.block]
  simp_rw [packet_mean]

end Strichartz.Free.Gauss.Zonal
