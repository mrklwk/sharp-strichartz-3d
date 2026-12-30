module

public import Strichartz.BernsteinElevation
import all Strichartz.BernsteinElevation
public import Strichartz.MultiplierInterpolation
import all Strichartz.MultiplierInterpolation

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A compact multiplier quotient is reduced to finite Bernstein data.
This theorem has no numerical or integrability hypotheses left implicit. -/
noncomputable section
open Finset Real MeasureTheory
namespace Strichartz.GaussianMoments

/-- A finite exact inequality controls the full Gaussian quotient.
The supplied coefficient identities are ordinary polynomial identities. -/
theorem compact_quotient (n : ℕ) (p d : ℕ → ℝ) (P D : ℝ → ℝ) (a b : ℝ)
    (hp : ∀ j ≤ n, 0 < p j)
    (hP : ∀ v, P v = polynomial n p v)
    (hD : ∀ v, D v = polynomial n d v)
    (hfinite : a + ∑ j ∈ range (n+1), weight n j*(d j)^2/p j ≤ b) :
    a + average (fun x => (D (coordinate x))^2/P (coordinate x)) ≤ b := by
  simp_rw [hP,hD]
  have h := integrated_quotient n p d hp
  linarith only [h,hfinite]

/-- The sampling margin used by the compact multiplier certificate.
The coefficients c and d are the nonnegative quadratic masses after
fixing a test function; e collects the parameter-independent terms. -/
theorem sample_interval {i : ℕ} {t c d e : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₀ : c*((i:ℝ)/100)^2 ≤
      d*(((i:ℝ)/100)^3-3*((i:ℝ)/100+1/100)/40000)+e)
    (h₁ : c*(((i:ℝ)+1)/100)^2 ≤
      d*((((i:ℝ)+1)/100)^3-3*(((i:ℝ)+1)/100+1/100)/40000)+e) :
    c*(((i:ℝ)+t)/100)^2 ≤ d*(((i:ℝ)+t)/100)^3+e := by
  have h := Strichartz.MultiplierInterpolation.interval_bound
    (a:=(i:ℝ)/100) (h:=1/100) (t:=t) (c:=c) (d:=d) (e:=e)
    (by positivity) (by norm_num) ht ht' hc hd
  have he₀ : c*((i:ℝ)/100)^2 ≤
      d*(((i:ℝ)/100)^3-3*((i:ℝ)/100+1/100)*(1/100)^2/4)+e := by
    convert h₀ using 1 <;> ring
  have he₁ : c*((i:ℝ)/100+1/100)^2 ≤
      d*(((i:ℝ)/100+1/100)^3-3*((i:ℝ)/100+2*(1/100))*(1/100)^2/4)+e := by
    convert h₁ using 1 <;> ring
  convert h he₀ he₁ using 1 <;> ring

end Strichartz.GaussianMoments
