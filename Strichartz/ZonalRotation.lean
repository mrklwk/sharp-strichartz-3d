module

public import Strichartz.ZonalEstimate
import all Strichartz.ZonalEstimate

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Sum and difference coordinates for the cubic kernel.
All coefficients are real and no square roots enter the expansion. -/
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Zonal
open Tensor Cubic

abbrev Pair := R3 × R3
def plus (p : Pair) := p.1+p.2
def minus (p : Pair) := p.1-p.2

theorem radial_rotate (p : Pair) :
    tripleRadial p.1 p.2 = (-1/40)*R (plus p) + (1/8)*R (minus p) := by
  unfold plus minus R tripleRadial
  rw [norm_add_sq_real,norm_sub_sq_real]
  ring

theorem split_dot (p q : Pair) :
    (⟪plus p,plus q⟫_ℝ + ⟪minus p,minus q⟫_ℝ)/2 =
    ⟪p.1,q.1⟫_ℝ + ⟪p.2,q.2⟫_ℝ := by
  simp only [plus,minus,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
  ring

theorem power_sum (d : ℕ) (x y : ℝ) :
    (∑ i ∈ range (d+1), (g i*x^i)*(g (d-i)*y^(d-i))) = g d*(x+y)^d := by
  rw [add_pow,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ d := Nat.le_of_lt_succ (mem_range.mp hi)
  have hh := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial hi')
  simp only [Nat.cast_mul] at hh
  have hp : (1/2:ℝ)^i * (1/2:ℝ)^(d-i) = (1/2:ℝ)^d := by
    rw [← pow_add,Nat.add_sub_of_le hi']
  unfold g
  field_simp
  rw [← hp]
  linear_combination -((1/2:ℝ)^i * (1/2:ℝ)^(d-i) * x^i * y^(d-i)) * hh

def pairK (d : ℕ) (p q : Pair) :=
  ∑ i ∈ range (d+1), P i p.1 q.1 * P (d-i) p.2 q.2

theorem pair_rotate (d : ℕ) (p q : Pair) :
    pairK d p q = (1/2:ℝ)^d * ∑ i ∈ range (d+1),
      P i (minus p) (minus q) * P (d-i) (plus p) (plus q) := by
  simp only [pairK,P,Pi.smul_apply,smul_eq_mul,power_sum]
  rw [← split_dot,div_eq_mul_inv,mul_pow,add_comm ⟪plus q,plus p⟫_ℝ]
  ring

def mix (d n k : ℕ) (r : R3) (p : Pair) :=
  R r^n * (R (plus p)^(n-k)*R (minus p)^k) * harmonic (d-2*n) r (plus p)

def piece (d n j k : ℕ) : ℝ :=
  (3/5:ℝ)^(d-2*j) * (1/10:ℝ)^j / (j.factorial:ℝ)^2 *
  beta (n-j) (d-2*n) * ((j.choose k:ℝ) * (1/8:ℝ)^k * (-1/40:ℝ)^(j-k))

def amp (d n k : ℕ) := ∑ j ∈ Ico k (n+1), piece d n j k

theorem mix_term (d n j k : ℕ) (r : R3) (p : Pair) (hj : j ≤ n) (hk : k ≤ j) :
    (3/5:ℝ)^(d-2*j) * (1/10:ℝ)^j / (j.factorial:ℝ)^2 *
    (R r^j * Z (n-j) (d-2*n) r (plus p)) *
    (((1/8)*R (minus p))^k * ((-1/40)*R (plus p))^(j-k) * (j.choose k:ℝ)) =
    piece d n j k * mix d n k r p := by
  have h₁ : R r^n = R r^j * R r^(n-j) := by rw [← pow_add,Nat.add_sub_of_le hj]
  have h₂ : R (plus p)^(n-k) = R (plus p)^(n-j) * R (plus p)^(j-k) := by
    rw [← pow_add,show n-j+(j-k)=n-k by omega]
  rw [Z_apply,piece,mix,h₁,h₂,mul_pow,mul_pow]
  ring

theorem mix_j (d j : ℕ) (hj : j ≤ d/2) (r : R3) (p : Pair) :
    ((3/10*⟪r,plus p⟫_ℝ)^(d-2*j)/((d-2*j).factorial:ℝ))*
      (((R r/10)*tripleRadial p.1 p.2)^j/(j.factorial:ℝ)^2) =
    ∑ n ∈ Ico j (d/2+1), ∑ k ∈ range (j+1), piece d n j k * mix d n k r p := by
  have hp : P (d-2*j) r (plus p) =
      ∑ n ∈ Ico j (d/2+1), Z (n-j) (d-2*n) r (plus p) := by
    rw [expand]
    simp only [Finset.sum_apply]
    rw [sum_Ico_eq_sum_range,show d/2+1-j=(d-2*j)/2+1 by omega]
    apply sum_congr rfl
    intro k _
    rw [Nat.add_sub_cancel_left,show d-2*(j+k)=d-2*j-2*k by omega]
  calc
    _ = (3/5:ℝ)^(d-2*j) * (1/10:ℝ)^j / (j.factorial:ℝ)^2 *
        (R r^j * P (d-2*j) r (plus p)) * (tripleRadial p.1 p.2)^j := by
          rw [P_comm]
          simp only [P,Pi.smul_apply,smul_eq_mul,g,show (3/10:ℝ)=(3/5)*(1/2) by norm_num,
            show R r/10=(1/10)*R r by ring,mul_pow]
          ring
    _ = _ := by
      rw [hp,radial_rotate,add_comm ((-1/40)*_),add_pow,mul_sum _ _ (R r^j),mul_sum _ _ ((3/5:ℝ)^(d-2*j) * (1/10:ℝ)^j / (j.factorial:ℝ)^2),sum_mul_sum]
      refine sum_congr rfl fun n hn => sum_congr rfl fun k hk => ?_
      exact mix_term d n j k r p (mem_Ico.mp hn).1 (Nat.le_of_lt_succ (mem_range.mp hk))

theorem mix_block (d : ℕ) (r : R3) (p : Pair) :
    block r p.1 p.2 d = ∑ n ∈ range (d/2+1),
      ∑ k ∈ range (n+1), amp d n k * mix d n k r p := by
  unfold block seriesBlock
  refine Eq.trans (sum_congr rfl fun j hj => mix_j d j (Nat.le_of_lt_succ (mem_range.mp hj)) r p) ?_
  rw [sum_comm' (t' := range (d/2+1)) (s' := fun n => range (n+1))
    (by simp only [mem_range,mem_Ico]; intros; omega)]
  refine sum_congr rfl fun n _ => ?_
  simp only [amp,sum_mul]
  apply sum_comm' (f := fun j k => piece d n j k * mix d n k r p)
  simp only [mem_range,mem_Ico]
  intros
  omega

end Strichartz.Free.Gauss.Zonal
