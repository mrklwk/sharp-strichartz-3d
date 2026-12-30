module

public import Strichartz.RadialScalar30Plane
import all Strichartz.RadialScalar30Plane

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Finite comparison for the actual even-Hermite line norm. The
central-binomial weights and pure-square contribution are exact. -/
noncomputable section
open Real
namespace Strichartz.Free.Stability.SixProbe.RadialScalar30
open RadialLine

def lineCorrection (A c₃ c₄ φ k z : ℝ) (n : ℕ) : ℝ :=
  lineTailCoeff A c₃ c₄ φ k z n^2-
    RadialLine.factor (n+2)^2*(k*√(√(1-z^2))*z^(n+2))^2

def lineUpper (A c₃ c₄ φ k z : ℝ) : ℝ :=
  k^2*(1-√(1-z^2)*(1+z^2/2))+
    (∑ n ∈ Finset.range 17,lineCorrection A c₃ c₄ φ k z n)+
    remainder (2/3) |z| k (A*(6*c₃+10*c₄))

theorem line_norm_sq_le {A c₃ c₄ k z : ℝ} (hA : 0≤A) (hc₃ : 0≤c₃)
    (hc₄ : 0≤c₄) (hk : 0≤k) (hz : |z|<1) (φ : ℝ) :
    (∑' n : ℕ,lineTailCoeff A c₃ c₄ φ k z n^2)≤lineUpper A c₃ c₄ φ k z := by
  let f : ℕ → ℝ := fun n => -(A*(6*c₃*(2/3)^n+10*c₄*(2/5)^n)*
    (ArcBounds.arcCoefficient φ n).re)
  let g : ℕ → ℝ := fun n => k*√(√(1-z^2))*z^n
  have he (n : ℕ) : RadialLine.factor (n+2)^2*(f (n+2)+g (n+2))^2=
      lineTailCoeff A c₃ c₄ φ k z n^2 := by
    simp only [f,g,lineTailCoeff,lineTestCoeff,show n+2≠0 by omega,if_false,mul_zero,zero_sub]
    ring
  have hs : Summable (fun n => RadialLine.factor (n+2)^2*(f (n+2)+g (n+2))^2) := by
    simp_rw [he]
    exact RadialWitness.real_square_summable (lineTailCoeff_summable A c₃ c₄ φ k hz)
  have hp : HasSum (fun n => RadialLine.factor (n+2)^2*g (n+2)^2)
      (k^2*(1-√(1-z^2)*(1+z^2/2))) := line_pure_square hz k
  have hf (n : ℕ) : |f (n+19)|≤(A*(6*c₃+10*c₄))/(19*π)*(2/3)^(n+19) := by
    have hh := weighted_arc_high (U:=A*6*c₃) (V:=A*10*c₄) (r:=2/3) (q:=2/5)
      (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) φ n
    have he' : f (n+19)=-((A*6*c₃*(2/3)^(n+19)+A*10*c₄*(2/5)^(n+19))*
        (ArcBounds.arcCoefficient φ (n+19)).re) := by dsimp [f]; ring
    rw [he',abs_neg]
    convert hh using 1 <;> ring
  have hg (n : ℕ) : |g (n+19)|≤k*|z|^(n+19) :=
    multiplier_high hk (sqrt_nonneg _)
      (sqrt_le_one.mpr (sqrt_le_one.mpr (by nlinarith [sq_nonneg z]))) n
  have hc (n : ℕ) : 0≤RadialLine.factor (n+19)^2 ∧ RadialLine.factor (n+19)^2≤1 := by
    refine ⟨sq_nonneg _,?_⟩
    simpa only [one_pow] using pow_le_pow_left₀ (factor_nonneg (n+19)) (factor_le_one (n+19)) 2
  have hh := finite_remainder (c:=fun n => RadialLine.factor n^2) (r:=2/3)
    (by norm_num) (by norm_num) (abs_nonneg z) hz.le hk (by positivity) hf hg hc hs hp
  have he' (n : ℕ) : RadialLine.factor (n+2)^2*(f (n+2)^2+2*f (n+2)*g (n+2))=
      lineCorrection A c₃ c₄ φ k z n := by
    dsimp only [lineCorrection]
    rw [←he]
    dsimp only [g]
    ring
  simpa only [he,he',lineUpper] using hh

theorem line_norm_le {A c₃ c₄ k z N : ℝ} (hA : 0≤A) (hc₃ : 0≤c₃)
    (hc₄ : 0≤c₄) (hk : 0≤k) (hz : |z|<1) (φ : ℝ) (hN : 0≤N)
    (h : lineUpper A c₃ c₄ φ k z≤N^2) :
    √(∑' n : ℕ,lineTailCoeff A c₃ c₄ φ k z n^2)≤N :=
  sqrt_le_iff.mpr ⟨hN,(line_norm_sq_le hA hc₃ hc₄ hk hz φ).trans h⟩

end Strichartz.Free.Stability.SixProbe.RadialScalar30
