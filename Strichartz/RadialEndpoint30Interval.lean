module

public import Strichartz.RadialScalar30Angles
import all Strichartz.RadialScalar30Angles

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Rational intervals used by the radial endpoint certificates. All
arithmetic bounds below are proved over the reals; the finite certificate
checker only supplies rational comparisons. -/
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30

structure Interval where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

namespace Interval
def Contains (a : Interval) (x : ℝ) : Prop := (a.lo:ℝ)≤x ∧ x≤(a.hi:ℝ)
def point (q : ℚ) : Interval := ⟨q,q⟩
def add (a b : Interval) : Interval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : Interval) : Interval := ⟨-a.hi,-a.lo⟩
def sub (a b : Interval) : Interval := add a (neg b)
def mul (a b : Interval) : Interval :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def inv (a : Interval) : Interval := ⟨a.hi⁻¹,a.lo⁻¹⟩
def div (a b : Interval) : Interval := mul a (inv b)
def pow (a : Interval) : ℕ → Interval
  | 0 => point 1
  | n+1 => mul (pow a n) a

theorem point_mem (q : ℚ) : (point q).Contains (q:ℝ) := ⟨le_rfl,le_rfl⟩
theorem Contains.add {a b : Interval} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (add a b).Contains (x+y) := by
  simpa only [Contains,Interval.add,Rat.cast_add] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)
theorem Contains.neg {a : Interval} {x : ℝ} (hx : a.Contains x) : (neg a).Contains (-x) := by
  simpa only [Contains,Interval.neg,Rat.cast_neg] using And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)
theorem Contains.sub {a b : Interval} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (sub a b).Contains (x-y) := by simpa only [Interval.sub,sub_eq_add_neg] using hx.add hy.neg

private theorem linear_bounds {a b x z : ℝ} (ha : a≤x) (hb : x≤b) :
    min (a*z) (b*z)≤x*z ∧ x*z≤max (a*z) (b*z) := by
  rcases le_total 0 z with h|h
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha h),
      (mul_le_mul_of_nonneg_right hb h).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb h),
      (mul_le_mul_of_nonpos_right ha h).trans (le_max_left _ _)⟩

theorem Contains.mul {a b : Interval} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (mul a b).Contains (x*y) := by
  have ha := linear_bounds hy.1 hy.2 (z:=(a.lo:ℝ))
  have hb := linear_bounds hy.1 hy.2 (z:=(a.hi:ℝ))
  have hh := linear_bounds hx.1 hx.2 (z:=y)
  dsimp only [Contains,Interval.mul]
  push_cast
  simp only [mul_comm _ (a.lo:ℝ),mul_comm _ (a.hi:ℝ)] at ha hb
  exact ⟨(min_le_min ha.1 hb.1).trans hh.1,hh.2.trans (max_le_max ha.2 hb.2)⟩

theorem Contains.inv {a : Interval} {x : ℝ} (hx : a.Contains x)
    (ha : 0<a.lo ∨ a.hi<0) : (inv a).Contains x⁻¹ := by
  dsimp only [Contains,Interval.inv]
  push_cast
  rcases ha with h|h
  · have hl : 0<(a.lo:ℝ) := by exact_mod_cast h
    have hp := hl.trans_le hx.1
    exact ⟨inv_anti₀ hp hx.2,inv_anti₀ hl hx.1⟩
  · have hu : (a.hi:ℝ)<0 := by exact_mod_cast h
    have hp := hx.2.trans_lt hu
    exact ⟨(inv_le_inv_of_neg hu hp).mpr hx.2,(inv_le_inv_of_neg hp (hx.1.trans_lt hp)).mpr hx.1⟩

theorem Contains.div {a b : Interval} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y)
    (hb : 0<b.lo ∨ b.hi<0) : (div a b).Contains (x/y) := by
  simpa only [Interval.div,div_eq_mul_inv] using hx.mul (hy.inv hb)

theorem Contains.pow {a : Interval} {x : ℝ} (hx : a.Contains x) (n : ℕ) :
    (pow a n).Contains (x^n) := by
  induction n with
  | zero => simpa only [Interval.pow,pow_zero,Rat.cast_one] using point_mem 1
  | succ n ih => simpa only [Interval.pow,pow_succ] using ih.mul hx

theorem Contains.weaken {a b : Interval} {x : ℝ} (hx : a.Contains x)
    (hl : b.lo≤a.lo) (hu : a.hi≤b.hi) : b.Contains x :=
  ⟨(show (b.lo:ℝ)≤a.lo by exact_mod_cast hl).trans hx.1,
    hx.2.trans (show (a.hi:ℝ)≤b.hi by exact_mod_cast hu)⟩

theorem Contains.sqrt {a b : Interval} {x : ℝ} (hx : a.Contains x)
    (hl : 0≤b.lo) (hl' : b.lo^2≤a.lo) (hu : 0≤b.hi) (hu' : a.hi≤b.hi^2) :
    b.Contains (Real.sqrt x) := by
  have hb : (0:ℝ)≤b.lo := by exact_mod_cast hl
  have hc : (0:ℝ)≤b.hi := by exact_mod_cast hu
  have h₀ : (b.lo:ℝ)^2≤x := (show (b.lo:ℝ)^2≤a.lo by exact_mod_cast hl').trans hx.1
  have h₁ : x≤(b.hi:ℝ)^2 := hx.2.trans (by exact_mod_cast hu')
  exact ⟨(Real.le_sqrt hb ((sq_nonneg _).trans h₀)).mpr h₀,(Real.sqrt_le_iff).mpr ⟨hc,h₁⟩⟩

def pi : Interval := ⟨314159265358979323846/100000000000000000000,
  314159265358979323847/100000000000000000000⟩

theorem pi_mem : pi.Contains Real.pi := by
  constructor
  · exact le_of_lt (by convert Real.pi_gt_d20 using 1 <;> norm_num [pi])
  · exact le_of_lt (by convert Real.pi_lt_d20 using 1 <;> norm_num [pi])

end Interval
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
