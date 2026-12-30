module

public import Strichartz.LineScalarMixed
import all Strichartz.LineScalarMixed

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The scalar differential comparison for the planar variation.
Splitting at 13/40 suffices for the two Bernstein expansions. -/
noncomputable section
namespace Strichartz.Free.LineScalar

def g (z : ℝ) := 47/100 - 16/5*z + 113/10*z^2 - 13*z^3
def dg (z : ℝ) := -16/5 + 113/5*z - 39*z^2
def taylor (z : ℝ) := 1-2*z/3-z^2/9-4*z^3/81
def poly (z X : ℝ) :=
  (1-z)^2+2/5*z*(1-z)+17/100*z*(1-z)*X*(1+5*z/8)+107/500*z^2

def remainder (X : ℝ) :=
   -17*X^11/648 - 91*X^10 - 323*X^9/4320 + 460487*X^8/2025 -
   901*X^7/2592 - 1494797*X^6/8100 + 119*X^5/288 + 106781*X^4/2025 +
   85*X^3/96 - 4651*X^2/900 - 17*X/20 + 59/150

set_option maxHeartbeats 2000000

theorem positive {X : ℝ} (hx : 0 ≤ X) (hu : X ≤ 1/2) : 0 ≤ remainder X := by
  have f {a b : ℝ} (ha : a ≤ X) (hb : X ≤ b) (i : ℕ) :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr ha) i)
      (pow_nonneg (sub_nonneg.mpr hb) (11-i))
  unfold remainder
  rcases le_total X (13/40) with h|h
  · have j := f hx h
    linarith only [j 0,j 1,j 2,j 3,j 4,j 5,j 6,j 7,j 8,j 9,j 10,j 11]
  have j := f h hu
  linarith only [j 0,j 1,j 2,j 3,j 4,j 5,j 6,j 7,j 8,j 9,j 10,j 11]

theorem polynomial {z X : ℝ} (hx : 0 ≤ X) (hu : X ≤ 1/2) (hz : z=X^2) :
    z*(1-z)^2*(2*g z-3*z*dg z) ≤ 5*((1-z)^2-taylor z*poly z X) := by
  rw [hz]
  unfold taylor poly g dg
  have h := mul_nonneg (sq_nonneg X) (positive hx hu)
  unfold remainder at h
  linarith only [h]

theorem taylor_bound {t z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/4)
    (ht : 0 ≤ t) (he : t^3 = (1-z)^2) : t ≤ taylor z := by
  have hf (i : ℕ) := pow_le_pow_left₀ hz hu i
  have hc : 0 ≤ 45927 - (64*z^5+432*z^4+3564*z^3+8505*z^2+30618*z) := by
    linarith only [hf 1,hf 2,hf 3,hf 4,hf 5]
  have hp : 0 ≤ taylor z := by unfold taylor; linarith only [hf 1,hf 2,hf 3]
  by_contra! hh
  have h := pow_lt_pow_left₀ hh hp (by decide : (3:ℕ) ≠ 0)
  unfold taylor at h
  linarith only [he,h,mul_nonneg (pow_nonneg hz 4) hc]

theorem sqrt_bound {a z X s : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/4)
    (hx : 0 ≤ X) (he : X^2 = z) (hs : s*(1-z)=z) (ha : a^2=s) :
    a ≤ X*(1+5*z/8) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,he,ha]
  apply le_of_mul_le_mul_right _ (show 0 < 1-z by linarith only [hu])
  rw [hs]
  have h : 0 ≤ 16-25*z^2-55*z := by
    linarith only [hu,pow_le_pow_left₀ hz hu 2]
  linarith only [mul_nonneg (sq_nonneg z) h]

theorem amgm {a b s : ℝ} (ha : 0 ≤ a) (he : a^2=s) (hb : b^3 = s^2) :
    3*b ≤ 283/200*a + 2*s := by
  let x := Real.sqrt 2 * a
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x^2 = 2*s := by
    rw [show x = Real.sqrt 2*a from rfl,mul_pow,Real.sq_sqrt (by norm_num),he]
  have hi : x ≤ 283/200*a := by
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]) ha
  refine le_trans ?_ (add_le_add_left hi (2*s))
  have hh : s=x^2/2 := by linarith only [hx']
  by_contra! h
  have hp : 0 ≤ x+2*s := by rw [hh]; positivity
  have h' := pow_lt_pow_left₀ h hp (by decide : (3:ℕ) ≠ 0)
  rw [mul_pow,hb,hh] at h'
  linarith only [h',show 0 ≤ x^3*(x+4)*(2*x-1)^2 by positivity]


def R (s : ℝ) := 1+s*(2/5+97/500*s+39/250*Real.sqrt s+73/2500*s^(2/3:ℝ))

private theorem cube_two_thirds {s : ℝ} (hs : 0 ≤ s) :
    (s^(2/3:ℝ))^3 = s^2 := by
  rw [← Real.rpow_mul_natCast hs, show (2/3:ℝ)*↑(3:ℕ)=↑(2:ℕ) by norm_num,
    Real.rpow_natCast]

theorem differential {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/4) :
    z*(2*g z-3*z*dg z) ≤ 5*(1-(1-z)^(2/3:ℝ)*R (z/(1-z))) := by
  let s := z/(1-z)
  let X := Real.sqrt z
  have hx : 0 ≤ X := Real.sqrt_nonneg _
  have he : X^2=z := Real.sq_sqrt hz
  have hx' : X ≤ 1/2 := by nlinarith only [he,hu]
  have hl : 0 < 1-z := by linarith only [hu]
  have hs : 0 ≤ s := by unfold s; positivity
  have hs' : s*(1-z)=z := div_mul_cancel₀ z hl.ne'
  have ha := Real.sqrt_nonneg s
  have hb := amgm ha (Real.sq_sqrt hs) (cube_two_thirds hs)
  have hc := sqrt_bound hz hu hx he hs' (Real.sq_sqrt hs)
  have hi : R s ≤ 1+s*(2/5+17/100*X*(1+5*z/8)+107/500*s) := by
    unfold R
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hs
    linarith only [hb,hc,ha,hs]
  have hP : R s*(1-z)^2 ≤ poly z X := by
    refine (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans_eq ?_
    unfold poly s
    field_simp
    ring
  have hR : 0 ≤ R s := by unfold R; positivity
  have ht : 0 ≤ (1-z)^(2/3:ℝ) := by positivity
  have hT := taylor_bound hz hu ht (cube_two_thirds hl.le)
  have hh := mul_le_mul hT hP (mul_nonneg hR (sq_nonneg _)) (ht.trans hT)
  have hi' := polynomial hx hx' he.symm
  change _ ≤ 5*(1-(1-z)^(2/3:ℝ)*R s)
  apply le_of_mul_le_mul_right _ (pow_pos hl 2)
  linarith only [hi',hh]

end Strichartz.Free.LineScalar
