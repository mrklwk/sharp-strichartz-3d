module

public import Strichartz.ArcJointThree
import all Strichartz.ArcJointThree
public import Strichartz.MultiplierCoefficient
import all Strichartz.MultiplierCoefficient

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Signed comparison with the Gaussian in the line variable.
Use s = u/(1-u). The mixed error can be optimized by completing one
square, so no auxiliary choice of a Young parameter is needed. -/
noncomputable section
namespace Strichartz.Schmidt.Replace
set_option maxHeartbeats 2500000

def a : ℝ := 9/100
def β : ℝ := 1321/100000
def C : ℝ := 84131/100000
def σ : ℝ := (4-14*a+10*(a^2+β))/3
theorem support : SupportingLine a β C σ := by
  unfold a β C σ
  unfold a β
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro z hz
  have h (i : ℕ) := mul_nonneg (sq_nonneg (z-1)) (mul_nonneg
    (sq_nonneg (z-3363/2500)) (pow_nonneg hz i))
  linarith only [h 0,h 1,h 2,h 3,h 4,h 5,h 6,sq_nonneg (z-1),
    mul_nonneg (sq_nonneg (z-1)) hz]

def F : ℝ := 271/1000
def H : ℝ := 201/1000
def W (t s : ℝ) := w t*(1+s)
def q (t s : ℝ) := 1-a*W t s

def upper (t s D x : ℝ) :=
  (q t s)^2*(A*(1-D)+B) + E*(t^2*x*(1+s)+s*(1-D)) + F*t^2*(1+s) + H*s

/-- Reduced form of the two error terms after the projection bound. -/
def Error (t s D x z : ℝ) :=
  ∃ b I : ℝ, 0 ≤ b ∧ b ≤ 1/2-x ∧ 0 ≤ I ∧ I^2 ≤ D*s*b ∧
    z ≤ upper t s D x + 2*(A*q t s-E)*t*I - 128/1000*t^2*b

def factor (e : ℝ) := 128/1000+e*E
def cost (t e : ℝ) := (A*(1-a*w t)-E)^2/factor e
def slope (t : ℝ) := -2*a*w t+2044/1000*a^2*(w t)^2
def bound (t s : ℝ) := (1-a*w t)^2+s*slope t
def root (t : ℝ) := 1+t^2/3-(t^2)^2/9+(t^2)^3/20

def line (t s e D x : ℝ) :=
  bound t s*(A*(1-D)+B) + E*(t^2*(1+s)*((1-e)*x+e/2)+s*(1-D)) +
    F*t^2*(1+s) + H*s + cost t e*s*D +
    947/1000*β*(w t)^2*(1+2044/1000*s) -
    999999/1000000*root t*(1+328/1000*s)*C

variable {s t e D x b I z : ℝ}

theorem error_bound (h : Error t s D x z) (ht : 0 < t) (hs : 0 ≤ s) (hd : 0 ≤ D) (he : 0 ≤ e) :
    z ≤ upper t s D x + cost t e*s*D + e*E*t^2*(1+s)*(1/2-x) := by
  obtain ⟨b,I,hb,hx,hi,hi',hz⟩ := h
  have hf : 0 < factor e := by unfold factor E; positivity
  have hA : A*q t s ≤ A*(1-a*w t) := by
    unfold q W
    linarith only [show 0 ≤ A*a*w t*s by unfold A a w; positivity]
  have hc : 2*(A*(1-a*w t)-E)*t*I ≤ cost t e*s*D + factor e*t^2*b := by
    apply le_of_mul_le_mul_left _ hf
    rw [mul_add,← mul_assoc (factor e) (cost t e * s),← mul_assoc (factor e) (cost t e),
      cost,mul_div_cancel₀ _ hf.ne']
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [sq_nonneg ((A*(1-a*w t)-E)^2*s*D-(factor e)^2*t^2*b),
      mul_le_mul_of_nonneg_left hi' (sq_nonneg (factor e*(A*(1-a*w t)-E)*t))]
  have he' : 0 ≤ e*E*t^2 := by unfold E; positivity
  have he'' := mul_le_mul_of_nonneg_left hx he'
  have hh := mul_nonneg (mul_nonneg he' hs) (hb.trans hx)
  unfold factor at hc
  linarith only [hc,hz,he'',hh,mul_le_mul_of_nonneg_right hA (mul_nonneg ht.le hi)]

end Strichartz.Schmidt.Replace
