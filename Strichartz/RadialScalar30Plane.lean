module

public import Strichartz.RadialScalar30Remainder
import all Strichartz.RadialScalar30Remainder

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A finite formula bounding the actual planar radial coefficient norm.
The seventeen retained terms keep their signed cross terms. -/
noncomputable section
open Real
namespace Strichartz.Free.Stability.SixProbe.RadialScalar30
open RadialWitness

def planeCorrection (A φ k z : ℝ) (n : ℕ) : ℝ :=
  planeTailCoeff A φ k z n^2-(k*√(1-z^2)*z^(n+2))^2

def planeUpper (A φ k z : ℝ) : ℝ :=
  k^2*z^4+(∑ n ∈ Finset.range 17,planeCorrection A φ k z n)+
    remainder (1/2) |z| k (4*A)

theorem plane_norm_sq_le {A k z : ℝ} (hA : 0≤A) (hk : 0≤k)
    (hz : |z|<1) (φ : ℝ) :
    (∑' n : ℕ,planeTailCoeff A φ k z n^2)≤planeUpper A φ k z := by
  let f : ℕ → ℝ := fun n => 4*A*(1/2)^n*(ArcBounds.arcCoefficient φ n).re
  let g : ℕ → ℝ := fun n => k*√(1-z^2)*z^n
  have he (n : ℕ) : 1*(f (n+2)+g (n+2))^2=planeTailCoeff A φ k z n^2 := by
    simp only [one_mul,f,g,planeTailCoeff,planeTestCoeff]
  have hs : Summable (fun n => (1:ℝ)*(f (n+2)+g (n+2))^2) := by
    simp_rw [he]
    exact real_square_summable (planeTailCoeff_summable A φ k hz)
  have hp : HasSum (fun n => (1:ℝ)*g (n+2)^2) (k^2*z^4) := by
    simpa only [one_mul,g] using plane_pure_square hz k
  have hf (n : ℕ) : |f (n+19)|≤(4*A)/(19*π)*(1/2)^(n+19) := by
    have hh := weighted_arc_high (U:=4*A) (V:=0) (r:=1/2) (q:=0)
      (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) φ n
    simpa only [zero_mul,add_zero,f] using hh
  have hg (n : ℕ) : |g (n+19)|≤k*|z|^(n+19) :=
    multiplier_high hk (sqrt_nonneg _) (sqrt_le_one.mpr (by nlinarith [sq_nonneg z])) n
  have hh := finite_remainder (c:=fun _ => 1) (r:=1/2)
    (by norm_num) (by norm_num) (abs_nonneg z) hz.le hk (by positivity)
    hf hg (fun _ => by norm_num) hs hp
  have hc (n : ℕ) : (1:ℝ)*(f (n+2)^2+2*f (n+2)*g (n+2))=
      planeCorrection A φ k z n := by
    dsimp only [planeCorrection,planeTailCoeff,planeTestCoeff,f,g]
    ring
  simpa only [he,hc,planeUpper] using hh

theorem plane_norm_le {A k z N : ℝ} (hA : 0≤A) (hk : 0≤k)
    (hz : |z|<1) (φ : ℝ) (hN : 0≤N) (h : planeUpper A φ k z≤N^2) :
    √(∑' n : ℕ,planeTailCoeff A φ k z n^2)≤N :=
  (sqrt_le_iff).mpr ⟨hN,(plane_norm_sq_le hA hk hz φ).trans h⟩

end Strichartz.Free.Stability.SixProbe.RadialScalar30
