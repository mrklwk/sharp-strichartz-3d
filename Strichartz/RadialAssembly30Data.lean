module

public import Strichartz.RadialAssembly30Box
import all Strichartz.RadialAssembly30Box

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The table parameters define the actual two-arc data, with the Gaussian
conversion factor and tangent slope fixed explicitly. -/
noncomputable section
open Real
namespace Strichartz.Free.TwoArcs

def fromParameters (c : Center.Coefficients) (a β j p q₀ q₁ t : ℝ) : Data where
  a := a
  β := β
  C := (1-a)^2+β
  σ := (4-14*a+10*(a^2+β))/3
  k := j*(1-a*Schmidt.w t)
  p := p
  c₀ := c.c₀
  c₁ := c.c₁
  c₂ := c.c₂
  c₃ := c.c₃
  c₄ := c.c₄*(805/1000)
  q₀ := q₀
  q₁ := q₁

theorem fromParameters_match (c : Center.Coefficients) (a β j p q₀ q₁ t : ℝ) :
    Decomposition.CoefficientsMatch (fromParameters c a β j p q₀ q₁ t) c :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem fromParameters_amp (c : Center.Coefficients) (a β j p q₀ q₁ t : ℝ) :
    (fromParameters c a β j p q₀ q₁ t).amp t=
      2*t*(1-a*Schmidt.w t)*(1-j) := by
  unfold Data.amp Schmidt.Joint.A fromParameters
  ring

theorem fromParameters_coef (c : Center.Coefficients) (a β j p q₀ q₁ t : ℝ) :
    (fromParameters c a β j p q₀ q₁ t).coef t=
      (1-j^2)*(1-a*Schmidt.w t)^2-c.c₀*(2*t*(1-a*Schmidt.w t)*(1-j))+
        β*(Schmidt.w t)^2 := by
  unfold Data.coef Data.amp Schmidt.Joint.Q Schmidt.Joint.A fromParameters
  ring

theorem fromParameters_admissible {c : Center.Coefficients} (hc : c.Valid)
    {a β j p q₀ q₁ t : ℝ}
    (hsupport : Strichartz.SupportingLine a β ((1-a)^2+β) ((4-14*a+10*(a^2+β))/3))
    (ha : a<1) (hβ : 0≤β) (ht : 0≤t) (hj : j≤1) (hp : 0<p) (hq₀ : 0<q₀) (hq : q₀≤q₁)
    (hr : 0≤1-a*Schmidt.w t)
    (hH : 0≤(1-j^2)*(1-a*Schmidt.w t)^2-c.c₀*(2*t*(1-a*Schmidt.w t)*(1-j))+
      β*(Schmidt.w t)^2) : (fromParameters c a β j p q₀ q₁ t).Admissible t := by
  let r := fromParameters c a β j p q₀ q₁ t
  have hA : 0≤r.amp t := by
    rw [show r=fromParameters c a β j p q₀ q₁ t from rfl,fromParameters_amp]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht) hr) (sub_nonneg.mpr hj)
  have hQ : 0≤r.coef t := by
    rw [show r=fromParameters c a β j p q₀ q₁ t from rfl,fromParameters_coef]
    exact hH
  have hc₂ : 0≤c.c₂ := hc.c₂_nonneg
  have hc₃ : 0≤c.c₃ := hc.c₃_pos.le
  have hc₄ : 0≤c.c₄ := hc.c₄_nonneg
  have hq₁ : 0≤q₁ := (hq₀.trans_le hq).le
  refine ⟨hsupport,?_,?_,hp,hA,hQ,?_,?_,?_⟩
  · change 0<(1-a)^2+β
    have hh : 0<(1-a)^2 := sq_pos_of_pos (sub_pos.mpr ha)
    linarith
  · change 3*((4-14*a+10*(a^2+β))/3)≤10*((1-a)^2+β)
    nlinarith
  · change 0≤α*(r.amp t*q₁*2*c.c₂+2*p*t^2)
    unfold α
    positivity
  · change 0≤α*(r.amp t*q₀⁻¹^2*c.c₃+p⁻¹^2*r.k^2)
    unfold α
    positivity
  · change 0≤r.coef t/3+α*r.amp t*q₀⁻¹^2*(c.c₄*(805/1000))
    unfold α
    positivity

end Strichartz.Free.TwoArcs
