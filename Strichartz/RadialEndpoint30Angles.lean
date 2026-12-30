module

public import Strichartz.RadialEndpoint30Interval
import all Strichartz.RadialEndpoint30Interval

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Arctangent and all retained Fourier coefficients have rational
enclosures. The sine values are evaluated algebraically on the rational
unit circle; no numerical trigonometric routine is trusted. -/
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
open RadialScalar30 Interval

def atanPartialQ (x : ℚ) (N : ℕ) : ℚ :=
  ∑ n ∈ Finset.range N,(-1:ℚ)^n*x^(2*n+1)/(2*n+1:ℕ)

theorem atanPartialQ_cast (x : ℚ) (N : ℕ) :
    (atanPartialQ x N:ℝ)=atanPartial (x:ℝ) N := by
  simp only [atanPartialQ,atanPartial,Rat.cast_sum,Rat.cast_div,Rat.cast_mul,
    Rat.cast_pow,Rat.cast_neg,Rat.cast_one,Rat.cast_natCast]

def atanSmall (x : ℚ) : Interval :=
  let p := atanPartialQ x 24
  let e := |x|^49/(1-x^2)
  ⟨p-e,p+e⟩

theorem atanSmall_mem {x : ℚ} (hx : |x|<1) :
    (atanSmall x).Contains (Real.arctan (x:ℝ)) := by
  have hh := atan_error (x:=(x:ℝ)) (by exact_mod_cast hx) 24
  rw [abs_le] at hh
  dsimp only [atanSmall,Contains]
  push_cast
  rw [atanPartialQ_cast]
  norm_num only [show 2*24+1=49 by decide] at hh
  exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩

def atan (x : ℚ) : Interval :=
  if x≤1/2 then atanSmall x else
    (Interval.div Interval.pi (Interval.point 4)).add (atanSmall ((x-1)/(x+1)))

theorem atan_mem {x : ℚ} (hx : 0≤x) (hx1 : x≤1) :
    (atan x).Contains (Real.arctan (x:ℝ)) := by
  unfold atan
  split
  · rename_i h
    exact atanSmall_mem (by rw [abs_of_nonneg hx]; linarith)
  · rename_i h
    have hx' : (1:ℚ)/2<x := lt_of_not_ge h
    have hd : 0<x+1 := by linarith
    have he : |(x-1)/(x+1)|<1 := by
      rw [abs_lt]
      constructor
      · rw [lt_div_iff₀ hd]; linarith
      · rw [div_lt_one hd]; linarith
    have hh := (pi_mem.div (point_mem 4) (Or.inl (by norm_num [Interval.point]))).add
      (atanSmall_mem he)
    rw [atan_shift (by exact_mod_cast hx)]
    convert hh using 1 <;> push_cast <;> norm_num

def mass (x : ℚ) : Interval :=
  (Interval.point (1/2)).add ((Interval.point 2).mul (Interval.div (atan x) Interval.pi))

theorem mass_mem {x : ℚ} (hx : 0≤x) (hx1 : x≤1) :
    (mass x).Contains (RadialScalar30.angle (x:ℝ)/Real.pi) := by
  have hh := (point_mem (1/2)).add ((point_mem 2).mul
    ((atan_mem hx hx1).div pi_mem (Or.inl (by norm_num [Interval.pi]))))
  convert! hh using 1
  push_cast
  dsimp only [RadialScalar30.angle]
  field_simp
  <;> ring

def phaseQ (x : ℚ) : ℚ×ℚ := (-2*x/(1+x^2),(1-x^2)/(1+x^2))
def cmul (a b : ℚ×ℚ) : ℚ×ℚ := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def phasePower (x : ℚ) : ℕ → ℚ×ℚ
  | 0 => (1,0)
  | n+1 => cmul (phasePower x n) (phaseQ x)
def complexQ (z : ℚ×ℚ) : ℂ := ⟨z.1,z.2⟩

theorem cmul_cast (a b : ℚ×ℚ) : complexQ (cmul a b)=complexQ a*complexQ b := by
  apply Complex.ext <;> simp only [complexQ,cmul,Complex.mul_re,Complex.mul_im,
    Rat.cast_add,Rat.cast_sub,Rat.cast_mul]

theorem phaseQ_cast (x : ℚ) : complexQ (phaseQ x)=RadialScalar30.phase (x:ℝ) := by
  apply Complex.ext <;> simp [complexQ,phaseQ,RadialScalar30.phase]

theorem phasePower_cast (x : ℚ) (n : ℕ) : complexQ (phasePower x n)=RadialScalar30.phase (x:ℝ)^n := by
  induction n with
  | zero => apply Complex.ext <;> simp [phasePower,complexQ]
  | succ n ih => rw [phasePower,cmul_cast,ih,phaseQ_cast,pow_succ]

def coefficient (x : ℚ) (n : ℕ) : Interval :=
  Interval.div (Interval.point (phasePower x n).2) ((Interval.point (n:ℚ)).mul Interval.pi)

theorem coefficient_mem (x : ℚ) {n : ℕ} (hn : 0<n) :
    (coefficient x n).Contains ((ArcBounds.arcCoefficient (RadialScalar30.angle (x:ℝ)) n).re) := by
  have hd : 0<((Interval.point (n:ℚ)).mul Interval.pi).lo := by
    dsimp only [Interval.mul,Interval.point,Interval.pi]
    have hh : (0:ℚ)<n := by exact_mod_cast hn
    positivity
  have hh := (point_mem (phasePower x n).2).div
    ((point_mem (n:ℚ)).mul pi_mem) (Or.inl hd)
  rw [arc_coefficient_rational _ hn]
  have he := congrArg Complex.im (phasePower_cast x n)
  dsimp only [complexQ] at he
  rw [←he]
  simpa only [coefficient,Rat.cast_natCast] using hh

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
