module

public import Strichartz.RadialAssembly30Root
import all Strichartz.RadialAssembly30Root
public import Strichartz.RadialPolynomial30
import all Strichartz.RadialPolynomial30

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact monotonicity and the cube-root replacement used to pass from
the interval polynomial certificates to the original endpoint tests. -/
noncomputable section
namespace Strichartz.ArcBounds

theorem halfSign_mono {J J' B B' X X' D : ℝ}
    (hD : 0≤D) (hJ : J≤J') (hB : B'≤B) (hX : X≤X')
    (h : halfSign J' B' X' D) : halfSign J B X D := by
  unfold halfSign at *
  nlinarith only [h,hJ,hX,mul_nonneg (sub_nonneg.mpr hB) hD]

theorem planarSign_mono {t J J' B B' X X' D : ℝ}
    (hD : 0≤D) (hJ : J≤J') (hB : B'≤B) (hX : X≤X')
    (h : planarSign t J' B' X' D) : planarSign t J B X D := by
  have hQ : 0≤2*t^2*(1+t^2) := by positivity
  have hR : 0≤D+3/2*t^4 := by positivity
  have hA : -J'+B'*D≤-J+B*D := by
    nlinarith only [hJ,mul_nonneg (sub_nonneg.mpr hB) hD]
  unfold planarSign at *
  linarith only [h,mul_le_mul_of_nonneg_right hA hQ,mul_le_mul_of_nonneg_right hX hR]

theorem pairSign_mono {t J J' B B' X X' D : ℝ}
    (hD : 0≤D) (hJ : J≤J') (hB : B'≤B) (hX : X≤X')
    (h : pairSign t J' B' X' D) : pairSign t J B X D := by
  have hQ : 0≤9*t^2 := by positivity
  have hR : 0≤7*D := by positivity
  have hA : -J'+B'*D≤-J+B*D := by
    nlinarith only [hJ,mul_nonneg (sub_nonneg.mpr hB) hD]
  unfold pairSign at *
  linarith only [h,mul_le_mul_of_nonneg_right hA hQ,mul_le_mul_of_nonneg_right hX hR]

theorem crossSign_mono {t J J' B B' X X' : ℝ}
    (hJ : J≤J') (hB : B'≤B) (hX : X≤X')
    (h : crossSign t J' B' X') : crossSign t J B X := by
  have hQ : 0≤10+28*t^2 := by positivity
  have hR : 0≤27*t^4 := by positivity
  have hS : 0≤21*t^2 := by positivity
  unfold crossSign at *
  nlinarith only [h,mul_le_mul_of_nonneg_right hJ hQ,
    mul_le_mul_of_nonneg_right hB hR,mul_le_mul_of_nonneg_right hX hS]

theorem Checks.mono {t J J' B B' X X' : ℝ} (hlo : 0≤lo t)
    (hJ : J≤J') (hB : B'≤B) (hX : X≤X')
    (h : Checks t J' B' X') : Checks t J B X := by
  have hhi : 0≤hi := by norm_num [hi]
  rcases h with h|h|h|h
  · exact Or.inl ⟨halfSign_mono hlo hJ hB hX h.1,halfSign_mono hhi hJ hB hX h.2⟩
  · exact Or.inr (Or.inl ⟨planarSign_mono hlo hJ hB hX h.1,
      planarSign_mono hhi hJ hB hX h.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨pairSign_mono hlo hJ hB hX h.1,
      pairSign_mono hhi hJ hB hX h.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨pairSign_mono hlo hJ hB hX h.1,
      planarSign_mono hhi hJ hB hX h.2.1,crossSign_mono hJ hB hX h.2.2⟩))

theorem lo_nonneg_radial {t : ℝ} (ht : 0≤t) (hu : t≤281/500) : 0≤lo t := by
  have hh := pow_le_pow_left₀ ht hu 2
  unfold lo
  nlinarith

end Strichartz.ArcBounds
namespace Strichartz.Free.TwoArcs

theorem Data.base_antitone_root (c : Data) {t y z : ℝ} (hC : 0≤c.C) (hz : z≤y) :
    c.base t y≤c.base t z := by
  unfold Data.base
  nlinarith only [mul_nonneg hC (sub_nonneg.mpr hz)]

theorem Data.base_le_tangent (d : Data) {t c Z y : ℝ} (hC : 0≤d.C)
    (ht : 0≤t) (ht1 : t≤1) (hc : 0≤c) (hc1 : c≤1)
    (hZ : 0<Z) (hZ3 : Z^3=1+c^2) (hy : 0≤y) (hy3 : y^3=1+t^2) :
    d.base t y≤d.base t (Z+2*c*(t-c)/(3*Z^2)) :=
  d.base_antitone_root hC (cube_root_affine_lower ht ht1 hc hc1 hZ hZ3 hy hy3)

end Strichartz.Free.TwoArcs
