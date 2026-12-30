module

public import Strichartz.PlanarMixedDerivative
import all Strichartz.PlanarMixedDerivative

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Homogeneity and positivity of the mixed moment and its first variation. -/
noncomputable section
open MeasureTheory Real Filter
namespace Strichartz.Free.LineScalar
open Lens Variational
set_option maxHeartbeats 1200000

theorem moment_smul (c : ℂ) (p : PlaneH) : moment (c • p)=‖c‖^5*moment p := by
  rw [moment_integral,integral_congr_ae (density_smul_ae c p),integral_const_mul,moment_integral]
  ring

theorem firstVariation_smul_pos {c : ℝ} (hc : 0<c) (p q : PlaneH) :
    firstVariation ((c:ℂ) • p) q=c^4*firstVariation p q := by
  have he (r:ℝ) : moment ((c:ℂ) • p+(r:ℂ) • q)=c^5*moment (p+((r/c:ℝ):ℂ) • q) := by
    calc
      moment ((c:ℂ) • p+(r:ℂ) • q)=moment ((c:ℂ) • (p+((r/c:ℝ):ℂ) • q)) := by
        congr 1
        rw [smul_add,smul_smul,← Complex.ofReal_mul,mul_div_cancel₀ _ hc.ne']
      _ = ‖(c:ℂ)‖^5*moment (p+((r/c:ℝ):ℂ) • q) := moment_smul _ _
      _ = _ := by rw [Complex.norm_real,Real.norm_of_nonneg hc.le]
  have hd := (moment_deriv_zero p q).comp_of_eq (0:ℝ)
    ((hasDerivAt_id (0:ℝ)).div_const c) (by simp)
  have hh := (hd.const_mul (c^5)).congr_of_eventuallyEq (Eventually.of_forall he)
  have hh' : HasDerivAt (fun r:ℝ => moment ((c:ℂ) • p+(r:ℂ) • q))
      (5*(c^4*firstVariation p q)) 0 := by
    convert hh using 1
    field_simp <;> ring
  have h := (moment_deriv_zero ((c:ℂ) • p) q).unique hh'
  linarith only [h]

theorem density_pos_ae {p : PlaneH} (hp : p≠0) : ∀ᵐ t ∂volume, 0<density p t := by
  filter_upwards [spatial_integrable_ae p] with t ht
  have hn : 0 ≤ Strichartz.mass volume (fun x => planeRep p (t,x)) := integral_nonneg fun _ => by positivity
  have hm : 0 < Strichartz.mass volume (fun x => planeRep p (t,x)) := by
    apply lt_of_le_of_ne hn
    intro h
    have hz := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) ht).mp h.symm
    have h₂ : (fun x:Plane => ‖planeRep p (t,x)‖^2)=ᵐ[volume] 0 := by
      filter_upwards [hz] with x hx
      have he : ‖planeRep p (t,x)‖=0 :=
        (Real.rpow_eq_zero (norm_nonneg _) (by norm_num : (10/3:ℝ)≠0)).mp hx
      simp [he]
    have he := (free_plane_mass p t).2
    rw [integral_congr_ae h₂] at he
    simp only [Pi.zero_apply,integral_zero] at he
    exact hp (norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm))
  exact Real.rpow_pos_of_pos hm _

theorem moment_pos {p : PlaneH} (hp : p≠0) : 0<moment p := by
  rw [moment_integral]
  apply div_pos _ constant_pos
  have hn : 0 ≤ ∫ t, density p t := integral_nonneg fun _ => by unfold density Strichartz.mass; positivity
  apply lt_of_le_of_ne hn
  intro h
  have hz := (integral_eq_zero_iff_of_nonneg
    (fun t => by unfold density Strichartz.mass; positivity) (density_integrable p)).mp h.symm
  have hfalse : ∀ᵐ t:ℝ ∂volume, False := by
    filter_upwards [density_pos_ae hp,hz] with t ht hzero
    exact ht.ne' hzero
  rcases hfalse.exists with ⟨t,ht⟩
  exact ht

end Strichartz.Free.LineScalar
