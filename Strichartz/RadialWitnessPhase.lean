module

public import Strichartz.RadialWitnessTail
import all Strichartz.RadialWitnessTail

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Phase-normalized actual planar radial coefficients

A unit phase of the closest Gaussian makes the zeroth coefficient
nonnegative. Its width, center and maximal overlap are unchanged, and
the physical first mode and tail statements then have exactly the
normalization used in the radial arc argument. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe.RadialWitness
open Gauss

theorem plane_width_unit_phase {a c : ℂ} {p : PlaneH}
    (hp : Width a p) (hc : ‖c‖=1) : Width a (c • p) := by
  obtain ⟨hn,ha,C,L,hC,hp⟩ := hp
  refine ⟨by rw [norm_smul,hc,hn,mul_one],ha,c*C,L,?_,?_⟩
  · exact mul_ne_zero (fun he => by simp [he] at hc) hC
  filter_upwards [Lp.coeFn_smul c p,hp] with x hx hp'
  rw [hx,Pi.smul_apply,smul_eq_mul,hp',mul_assoc]

theorem centered_unit_phase {p : PlaneH} {r : ℝ} {y : Plane₂} {c : ℂ}
    (h : centered p r y) (hc : ‖c‖=1) : centered (c • p) r y := by
  filter_upwards [Lp.coeFn_smul c p,h] with x hx hp
  rw [hx,Pi.smul_apply,smul_eq_mul,norm_mul,hc,one_mul,hp]

end Strichartz.Free.Stability.SixProbe.RadialWitness
namespace Strichartz.Free.Decomposition
open Gauss Stability Stability.SixProbe Stability.SixProbe.RadialWitness
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} {p : PlaneH}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

/-- Phase alignment is available even when the overlap is zero. -/
theorem best_plane_phase (hp : d.BestPlane a p) :
    ∃ q : PlaneH, d.BestPlane a q ∧ d.planeHit q = d.planeHit p ∧
      ⟪d.g o₁,q⟫_ℂ = (d.planeHit p:ℂ) := by
  let z := ⟪d.g o₁,p⟫_ℂ
  obtain ⟨c,hc,he⟩ : ∃ c : ℂ, ‖c‖=1 ∧ c*z=(‖z‖:ℂ) := by
    by_cases hz : z=0
    · exact ⟨1,by norm_num,by simp [hz]⟩
    refine ⟨(‖z‖:ℂ)/z,?_,div_mul_cancel₀ _ hz⟩
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]
  have hq := plane_width_unit_phase hp.1 hc
  have hh : d.planeHit (c • p)=d.planeHit p := by
    rw [planeHit,inner_smul_right,norm_mul,hc,one_mul]
    rfl
  refine ⟨c • p,⟨hq,?_⟩,hh,?_⟩
  · rw [hh]
    exact hp.2
  · rw [inner_smul_right]
    exact he

/-- Actual coefficients with the manuscript's ground, zero first mode and
full complex tail mass, all obtained from the original closest Gaussian. -/
theorem physical_planar_radial_coefficients (hp : d.BestPlane a p) :
    ∃ (q : PlaneH) (y : Plane₂) (W : ℝ),
      d.BestPlane a q ∧ centered q a.re y ∧ d.planeHit q=d.planeHit p ∧
      d.planeRadialCoeff q a.re y 0 = (d.planeHit p:ℂ) ∧
      d.planeRadialCoeff q a.re y 1 = 0 ∧
      HasSum (fun n : ℕ => ‖d.planeRadialCoeff q a.re y (n+2)‖^2) W ∧
      0≤W ∧ W≤1-d.planeHit p^2 := by
  obtain ⟨q,hq,hh,he⟩ := d.best_plane_phase hp
  obtain ⟨y,hy⟩ := exists_center hq.1
  obtain ⟨W,hW,hW0,hW1⟩ := d.planeRadialCoeff_tail hq hy
  refine ⟨q,y,W,hq,hy,hh,?_,d.planeRadialCoeff_one hq hy,hW,hW0,?_⟩
  · rw [planeRadialCoeff,radialMode_zero hy hq.1.2.1]
    exact he
  · simpa only [hh] using hW1

end Strichartz.Free.Decomposition
