module

public import Strichartz.PlanarMixedHomogeneity
import all Strichartz.PlanarMixedHomogeneity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import all Mathlib.Analysis.SpecialFunctions.Sqrt

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact differentiation along the normalized two-component curve.
The proof uses homogeneity and the affine first variation. -/
noncomputable section
open MeasureTheory Real Filter Topology
namespace Strichartz.Free.LineScalar
open Lens Variational
set_option maxHeartbeats 1400000

def normalizedCurve (p q : PlaneH) (z : ℝ) : PlaneH :=
  (↑√(1-z):ℂ) • p+(↑√z:ℂ) • q

theorem normalizedCurve_factor (p q : PlaneH) {z : ℝ} (hz : 0<z) :
    normalizedCurve p q z=(↑√z:ℂ) • (q+((√(1-z)/√z:ℝ):ℂ) • p) := by
  have hn := (Real.sqrt_pos.mpr hz).ne'
  have he : √z*(√(1-z)/√z)=√(1-z) := by field_simp
  rw [normalizedCurve,smul_add,smul_smul,← Complex.ofReal_mul,he,add_comm]

theorem normalized_moment_factor (p q : PlaneH) {z : ℝ} (hz : 0<z) :
    moment (normalizedCurve p q z)=(√z)^5*moment (q+((√(1-z)/√z:ℝ):ℂ) • p) := by
  rw [normalizedCurve_factor p q hz,moment_smul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]

theorem normalized_ratio_deriv {z : ℝ} (hz : 0<z) (hz' : z<1) :
    HasDerivAt (fun s:ℝ => √(1-s)/√s) (-1/(2*√(1-z)*(√z)^3)) z := by
  have ha := ((hasDerivAt_id z).const_sub 1).sqrt (by linarith : 1-z≠0)
  have hb := Real.hasDerivAt_sqrt hz.ne'
  have hn := (Real.sqrt_pos.mpr hz).ne'
  have hm := (Real.sqrt_pos.mpr (sub_pos.mpr hz')).ne'
  have hd := ha.div hb hn
  dsimp only [id_eq] at hd
  have hvalue : (-1/(2*√(1-z))*√z-√(1-z)*(1/(2*√z)))/(√z)^2 =
      -1/(2*√(1-z)*(√z)^3) := by
    have h₁ := Real.sq_sqrt hz.le
    have h₂ := Real.sq_sqrt (sub_nonneg.mpr hz'.le)
    field_simp [hn,hm]
    nlinarith [h₁,h₂]
  rw [hvalue] at hd
  simpa only [Pi.div_def] using hd

theorem normalized_moment_deriv (p q : PlaneH) {z : ℝ} (hz : 0<z) (hz' : z<1) :
    ∃ v:ℝ, HasDerivAt (fun s => moment (normalizedCurve p q s)) v z ∧
      2*z*v=5*(moment (normalizedCurve p q z)-
        firstVariation (normalizedCurve p q z) p/√(1-z)) := by
  let A := √(1-z)
  let B := √z
  let w := q+((A/B:ℝ):ℂ) • p
  have hA : 0<A := Real.sqrt_pos.mpr (sub_pos.mpr hz')
  have hB : 0<B := Real.sqrt_pos.mpr hz
  have hB₂ : B^2=z := Real.sq_sqrt hz.le
  have hd := (moment_deriv q p (A/B)).comp_of_eq z (normalized_ratio_deriv hz hz') rfl
  have hh := ((Real.hasDerivAt_sqrt hz.ne').pow 5).mul hd
  let v := (5*B^4*(1/(2*B)))*moment w+B^5*(5*firstVariation w p*(-1/(2*A*B^3)))
  have hv : HasDerivAt (fun s => moment (normalizedCurve p q s)) v z := by
    apply hh.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hz] with s hs
    exact normalized_moment_factor p q hs
  refine ⟨v,hv,?_⟩
  have hm : moment (normalizedCurve p q z)=B^5*moment w := normalized_moment_factor p q hz
  have hV : firstVariation (normalizedCurve p q z) p=B^4*firstVariation w p := by
    rw [normalizedCurve_factor p q hz]
    exact firstVariation_smul_pos hB w p
  rw [hm,hV]
  change 2*z*((5*B^4*(1/(2*B)))*moment w+B^5*(5*firstVariation w p*(-1/(2*A*B^3))))=
    5*(B^5*moment w-B^4*firstVariation w p/A)
  rw [← hB₂]
  field_simp
  ring

end Strichartz.Free.LineScalar
