module

public import Strichartz.SphHeat
import all Strichartz.SphHeat

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The addition law and exact expectation for the packet polynomials.
The Cauchy products below use only finite sums. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Zonal
open Tensor

private def prodSeq (f g : ℕ → ℝ) (d : ℕ) :=
  ∑ i ∈ range (d+1), f i * g (d-i)

private theorem prodSeq_comm (f g : ℕ → ℝ) : prodSeq f g = prodSeq g f := by
  ext d
  unfold prodSeq
  rw [← sum_range_reflect (fun i => f i * g (d-i))]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [Nat.add_sub_cancel,show d-(d-i)=i by omega,mul_comm]

private theorem prodSeq_assoc (f g h : ℕ → ℝ) :
    prodSeq (prodSeq f g) h = prodSeq f (prodSeq g h) := by
  ext d
  simp only [prodSeq,sum_mul,mul_sum]
  rw [sum_comm' (t' := range (d+1)) (s' := fun j => Ico j (d+1))
    (by simp only [mem_range,mem_Ico]; intros; omega)]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [sum_Ico_eq_sum_range,show d+1-j=d-j+1 by omega]
  apply sum_congr rfl
  intro i _
  rw [Nat.add_sub_cancel_left,Nat.sub_add_eq,mul_assoc]

private theorem prodSeq_exchange (f g h k : ℕ → ℝ) :
    prodSeq (prodSeq f g) (prodSeq h k) = prodSeq (prodSeq f h) (prodSeq g k) := by
  rw [prodSeq_assoc,prodSeq_assoc f h,← prodSeq_assoc g h,prodSeq_comm g h,prodSeq_assoc]

private def skipOdd (f : ℕ → ℝ) (d : ℕ) : ℝ := if d%2=0 then f (d/2) else 0

private theorem skipOdd_left (f g : ℕ → ℝ) (d : ℕ) :
    prodSeq (skipOdd f) g d = ∑ j ∈ range (d/2+1), f j * g (d-2*j) := by
  symm
  refine sum_of_injOn (fun j => 2*j) ?_ ?_ ?_ ?_
  · intro i _ j _ h
    change 2*i = 2*j at h
    omega
  · intro j hj
    simp only [mem_coe,mem_range] at hj ⊢
    omega
  · intro i hi hh
    have hi' : i%2 ≠ 0 := by
      intro h
      exact hh ⟨i/2,mem_range.mpr (by rw [mem_range] at hi; omega),by change 2*(i/2) = i; omega⟩
    rw [skipOdd,if_neg hi',zero_mul]
  · intro j _
    rw [skipOdd,if_pos (by omega : (2*j)%2=0),show 2*j/2=j by omega]

private theorem skipOdd_prod (f g : ℕ → ℝ) :
    skipOdd (prodSeq f g) = prodSeq (skipOdd f) (skipOdd g) := by
  ext d
  rw [skipOdd_left,skipOdd]
  split
  · rename_i he
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [skipOdd,if_pos (by omega : (d-2*j)%2=0),show (d-2*j)/2=d/2-j by omega]
  · rename_i ho
    symm
    apply sum_eq_zero
    intro j hj
    rw [mem_range] at hj
    rw [skipOdd,if_neg (by omega : (d-2*j)%2 ≠ 0),mul_zero]

private def eTerm (x : ℝ) (n : ℕ) := x^n / (n.factorial:ℝ)

private theorem eTerm_add (x y : ℝ) :
    eTerm (x+y) = prodSeq (eTerm x) (eTerm y) := by
  ext d
  unfold prodSeq eTerm
  rw [add_pow,Finset.sum_div]
  apply sum_congr rfl
  intro j hj
  have hh := congrArg (Nat.cast (R := ℝ))
    (Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hj)))
  simp only [Nat.cast_mul] at hh
  field_simp
  linear_combination x^j*y^(d-j)*hh

private theorem packet_eval (d : ℕ) (x z : R3) (s t : ℝ) :
    packet d x s t z = prodSeq (skipOdd (eTerm (-s/4))) (eTerm (t*⟪z,x⟫_ℝ/2)) d := by
  rw [packet,skipOdd_left,Finset.sum_apply,Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul,P,g,eTerm,div_pow,mul_pow]
  ring

/-- Addition in both the vector and scalar parameters gives convolution
in the degree. -/
theorem packet_add (d : ℕ) (x y : R3) (s r : ℝ) :
    packet d (x+y) (s+r) = ∑ i ∈ range (d+1), packet i x s * packet (d-i) y r := by
  ext t z
  simp only [Finset.sum_apply,Pi.mul_apply,packet_eval]
  rw [show -(s+r)/4 = -s/4 + -r/4 by ring,inner_add_right,mul_add,add_div,
    eTerm_add,eTerm_add (t*⟪z,x⟫_ℝ/2),skipOdd_prod,prodSeq_exchange]
  rfl

private theorem mean_even (μ : SphereMean) (ν : RadialMean) (d : ℕ) (x : R3) :
    expectation μ ν (fun t => t^(2*d) • P (2*d) x) = eTerm (3/5*R x/4) d := by
  have he (r : ℝ) : ν.m (fun t => t^(2*d) * r) = r * radMoment (2*d) := by
    rw [show (fun t : ℝ => t^(2*d) * r) = r • (fun t : ℝ => t^(2*d)) from
      funext fun t => mul_comm _ _,map_smul,ν.power,smul_eq_mul]
  change ν.m (fun t => μ.m (t^(2*d) • P (2*d) x)) = _
  simp only [map_smul,smul_eq_mul,he,μ.power,radMoment,if_pos (by omega : (2*d)%2=0),
    show 2*d/2=d by omega,eTerm]
  rw [show 3/5*R x/4 = 1/4*(3/5)*R x by ring,mul_pow,mul_pow]
  field_simp

/-- The spherical and radial averages combine to a single exponential
coefficient. -/
theorem packet_mean (μ : SphereMean) (ν : RadialMean) (d : ℕ) (x : R3) (s : ℝ) :
    expectation μ ν (packet (2*d) x s) = ((3/5*R x-s)/4)^d / (d.factorial:ℝ) := by
  change _ = eTerm _ d
  rw [show (3/5*R x-s)/4 = -s/4 + 3/5*R x/4 by ring,eTerm_add,packet,
    map_sum,show 2*d/2=d by omega]
  apply sum_congr rfl
  intro i _
  rw [← Nat.mul_sub,map_smul,mean_even]
  rfl

end Strichartz.Free.Gauss.Zonal
