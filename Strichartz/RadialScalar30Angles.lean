module

public import Strichartz.RadialScalar30Line
import all Strichartz.RadialScalar30Line
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import all Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.Real.Pi.Bounds
import all Mathlib.Analysis.Real.Pi.Bounds

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Rational arc coefficients and finite arctangent enclosures. -/
noncomputable section
open Real
namespace Strichartz.Free.Stability.SixProbe.RadialScalar30

def angle (x : ℝ) : ℝ := π/2+2*arctan x
def phase (x : ℝ) : ℂ := ⟨-2*x/(1+x^2),(1-x^2)/(1+x^2)⟩

theorem angle_cos (x : ℝ) : cos (angle x)=-2*x/(1+x^2) := by
  have hd : 0<1+x^2 := by positivity
  have hs : 0<√(1+x^2) := sqrt_pos.mpr hd
  have he := sq_sqrt hd.le
  simp only [angle,cos_add,cos_pi_div_two,sin_pi_div_two,zero_mul,one_mul,zero_sub,
    sin_two_mul,sin_arctan,cos_arctan]
  field_simp
  rw [he]

theorem angle_sin (x : ℝ) : sin (angle x)=(1-x^2)/(1+x^2) := by
  have hd : 0<1+x^2 := by positivity
  have hs : 0<√(1+x^2) := sqrt_pos.mpr hd
  have he := sq_sqrt hd.le
  simp only [angle,sin_add,sin_pi_div_two,cos_pi_div_two,one_mul,zero_mul,add_zero,
    cos_two_mul,cos_arctan]
  field_simp
  nlinarith [he]

theorem phase_exponential (x : ℝ) : Complex.exp ((angle x:ℂ)*Complex.I)=phase x := by
  apply Complex.ext
  · simpa only [Complex.exp_ofReal_mul_I_re,phase] using angle_cos x
  · simpa only [Complex.exp_ofReal_mul_I_im,phase] using angle_sin x

theorem sine_multiple (x : ℝ) (n : ℕ) : sin ((n:ℝ)*angle x)=(phase x^n).im := by
  have hh := congrArg Complex.im (Complex.exp_natCast_mul n ((angle x:ℂ)*Complex.I))
  rw [phase_exponential] at hh
  have he : (n:ℂ)*((angle x:ℂ)*Complex.I)=(((n:ℝ)*angle x:ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [he,Complex.exp_ofReal_mul_I_im] at hh
  exact hh

theorem arc_coefficient_rational (x : ℝ) {n : ℕ} (hn : 0<n) :
    (ArcBounds.arcCoefficient (angle x) n).re=(phase x^n).im/((n:ℝ)*π) := by
  rw [ArcBounds.arcCoefficient_pos _ hn,Complex.ofReal_re,sine_multiple]

def atanPartial (x : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N,(-1:ℝ)^n*x^(2*n+1)/(2*n+1:ℕ)

theorem atan_error {x : ℝ} (hx : |x|<1) (N : ℕ) :
    |arctan x-atanPartial x N|≤|x|^(2*N+1)/(1-x^2) := by
  have hs := Real.hasSum_arctan (by simpa only [Real.norm_eq_abs] using hx)
  have ht : HasSum (fun n : ℕ => (-1:ℝ)^(n+N)*x^(2*(n+N)+1)/(2*(n+N)+1:ℕ))
      (arctan x-atanPartial x N) := by
    rw [hasSum_nat_add_iff (f:=fun n : ℕ => (-1:ℝ)^n*x^(2*n+1)/(2*n+1:ℕ)) N]
    convert hs using 1
    dsimp only [atanPartial]
    ring
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg x) (square_lt_one hx)).mul_left
    (|x|^(2*N+1))
  rw [←div_eq_mul_inv] at hg
  have hh := ht.norm_le_of_bounded hg (fun n => ?_)
  · simpa only [Real.norm_eq_abs] using hh
  · rw [Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_pow,abs_of_nonneg (by positivity : (0:ℝ)≤(2*(n+N)+1:ℕ))]
    calc
      _ ≤ |x|^(2*(n+N)+1) := div_le_self (by positivity) (by
        exact_mod_cast (by omega : 1≤2*(n+N)+1))
      _ = |x|^(2*N+1)*(x^2)^n := by
        rw [show 2*(n+N)+1=(2*N+1)+2*n by omega,pow_add,pow_mul,sq_abs]

theorem atan_shift {x : ℝ} (hx : 0≤x) :
    arctan x=π/4+arctan ((x-1)/(x+1)) := by
  have hd : 0<x+1 := by linarith
  have ht : (1:ℝ)*((x-1)/(x+1))<1 := by
    rw [one_mul,div_lt_one hd]
    linarith
  have h := Real.arctan_add ht
  rw [arctan_one] at h
  have he : (1+(x-1)/(x+1))/(1-1*((x-1)/(x+1)))=x := by
    field_simp
    ring
  rw [he] at h
  exact h.symm

end Strichartz.Free.Stability.SixProbe.RadialScalar30
