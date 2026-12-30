module

public import Strichartz.RadialLineGaussian
import all Strichartz.RadialLineGaussian
public import Mathlib.Data.Nat.Choose.Basic
import all Mathlib.Data.Nat.Choose.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact even Hermite coefficients of the physical line Gaussian disk. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialLine
open Gauss.Line.Fock Gauss.Line.Fock.Basis RadialWitness Strichartz.TripleBlock

/-- The positive coefficient of the signed even Hermite mode. -/
def factor (n : ℕ) : ℝ := √((2*n).factorial:ℝ)/(2^n*(n.factorial:ℝ))

theorem factor_nonneg (n : ℕ) : 0≤factor n := by unfold factor; positivity

theorem factor_binomial (n : ℕ) : factor n=√((2*n).choose n:ℝ)/2^n := by
  have hn : 0≤(n.factorial:ℝ) := by positivity
  have hc := Nat.choose_mul_factorial_mul_factorial (show n≤2*n by omega)
  rw [show 2*n-n=n by omega] at hc
  have hr : ((2*n).factorial:ℝ)=((2*n).choose n:ℝ)*(n.factorial:ℝ)^2 := by
    simpa only [sq,mul_assoc,Nat.cast_mul] using (congrArg (Nat.cast (R := ℝ)) hc.symm)
  rw [factor,hr,Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hn]
  field_simp

theorem factor_le_one (n : ℕ) : factor n≤1 := by
  have hc := Nat.choose_le_two_pow (2*n) n
  have hr : ((2*n).choose n:ℝ)≤(2^n:ℝ)^2 := by
    norm_cast
    simpa only [←pow_mul,mul_comm n 2] using hc
  rw [factor_binomial,div_le_one (by positivity)]
  exact (Real.sqrt_le_iff).mpr ⟨by positivity,hr⟩

private theorem disk_recurrence {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) :
    let f := lineCoeff (shifted ha 0) (disk ha hz)
    ∀ i : ℕ, ((i:ℂ)+1)*f (i+1) =
      -z*(if i=0 then 0 else f (i-1)) := by
  have hh (w : ℂ) : ⟪disk ha hz,shift ha 0 w⟫_ℂ =
      1*Complex.exp (0*w+(-conj z/2)*w^2) := by
    rw [shift_origin,disk_gen]
    congr 1
    ring
  have he := line_recurrence_explicit ha 0 (disk ha hz) 1 0 (-conj z/2) hh
  simpa only [map_zero,zero_mul,zero_add,map_div₀,map_neg,map_ofNat,
    starRingEnd_self_apply,show 2*(-z/2)=-z by ring] using he

private theorem disk_lineCoeff_zero {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) :
    lineCoeff (shifted ha 0) (disk ha hz) 0=1 := by
  have he := disk_gen ha hz 0
  simp only [zero_pow (by norm_num : 2≠0),mul_zero,zero_div,Complex.exp_zero,
    gen_zero] at he
  rw [lineCoeff,shifted_zero,←inner_conj_symm,he]
  simp

private theorem disk_lineCoeff {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) (n : ℕ) :
    lineCoeff (shifted ha 0) (disk ha hz) (2*n)=(-z)^n/(2^n*(n.factorial:ℂ)) ∧
    lineCoeff (shifted ha 0) (disk ha hz) (2*n+1)=0 := by
  let f := lineCoeff (shifted ha 0) (disk ha hz)
  have hr := disk_recurrence ha hz
  change ∀i : ℕ, ((i:ℂ)+1)*f (i+1)=-z*(if i=0 then 0 else f (i-1)) at hr
  change f (2*n)=_ ∧ f (2*n+1)=0
  induction n with
  | zero =>
    constructor
    · simpa only [f,Nat.mul_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one]
        using disk_lineCoeff_zero ha hz
    · simpa using hr 0
  | succ n ih =>
    have h1 := hr (2*n+1)
    have h2 := hr (2*n+2)
    simp only [show 2*n+1≠0 by omega,show 2*n+2≠0 by omega,ite_false,
      show 2*n+1-1=2*n by omega,show 2*n+2-1=2*n+1 by omega,ih.1,ih.2,mul_zero] at h1 h2
    constructor
    · rw [show 2*(n+1)=2*n+1+1 by omega]
      apply mul_left_cancel₀ (show (2*n+1:ℂ)+1≠0 by exact_mod_cast (by omega : 2*n+1+1≠0))
      have hn : (n.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
      have hn1 : (n:ℂ)+1≠0 := by exact_mod_cast (by omega : n+1≠0)
      calc
        _ = -z*((-z)^n/(2^n*(n.factorial:ℂ))) := by
          simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using h1
        _ = _ := by
          rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ,pow_succ]
          field_simp
          ring
    · rw [show 2*(n+1)+1=2*n+2+1 by omega]
      exact (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast (by omega : 2*n+2+1≠0))

theorem disk_coeff_even {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) (n : ℕ) :
    ⟪h ha (2*n),disk ha hz⟫_ℂ = (factor n:ℂ)*(-z)^n := by
  have he := (disk_lineCoeff ha hz n).1
  rw [lineCoeff,shifted_origin] at he
  have hs : (√((2*n).factorial:ℝ):ℂ)≠0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
  have hn : (n.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [factor]
  push_cast
  field_simp at he ⊢
  linear_combination he

theorem disk_coeff_odd {a z : ℂ} (ha : 0<a.re) (hz : ‖z‖<1) (n : ℕ) :
    ⟪h ha (2*n+1),disk ha hz⟫_ℂ = 0 := by
  have he := (disk_lineCoeff ha hz n).2
  rw [lineCoeff,shifted_origin] at he
  exact (div_eq_zero_iff.mp he).resolve_right (by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne')

end Strichartz.Free.Stability.SixProbe.RadialLine
