module

public import Strichartz.OscSlice
import all Strichartz.OscSlice
public import Strichartz.SharpXV
import all Strichartz.SharpXV

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The signed inequality is valid at any exact best plane product.
The variational margin enters its application to concentration. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology ENNReal
namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax

theorem signed_estimate : SignedEstimate := signed_of_finite Signed.finite_oscillator

variable {a : ℂ} {p : PlaneH} {v : LineH} {F : H} {c : ℝ}

theorem PlaneComponent.signed (hc : PlaneComponent F a p v c)
    (hb : BestPlane F p v) (hf : ‖F‖ = 1) (hv : SmallLine a v) : SignedPlane F p v c :=
  let w := Signed.Coordinates.standard hc.plane
  w.signed (w.dense_of_integrals w.integrals) hf hc hb hv

theorem PlaneLarge.large (ho : PlaneLarge F) (hf : ‖F‖ = 1)
    (hd : value J - J F ≤ value J/10^14) : Large F := by
  by_contra hn
  obtain ⟨a,p,v,c,hp,ht⟩ := ho.attain hf
  have hv : SmallLine a v := fun _ hq => hp.line_bound hn hq
  have h₁ := Line.Fock.concentration.product hp.plane hp.line hv
  have h₂ := hp.signed ht hf hv
  unfold SignedPlane at h₂
  let r := (c^2)^((3:ℝ)⁻¹)
  have hc : 0 < c := zero_lt_one.trans_le hp.lower
  have hu : c ≤ 2 := by nlinarith only [hp.upper]
  have hr : 0 < r := by unfold r; positivity
  have hr' : r^3 = c^2 := by
    simpa [r] using Real.rpow_inv_natCast_pow (n := 3) (sq_nonneg c) (by decide)
  have hl := signed_margin hf hd hp.unit Projection.support
    (by norm_num [Projection.A,Projection.β,Projection.C])
    (by norm_num [Projection.A,Projection.β,Projection.C,Projection.slope])
    hc.le hu hr hr' hp.pair
  have hw : 1 ≤ c^2 := by nlinarith only [hp.lower]
  have hb := mul_lt_mul_of_pos_right (Projection.projected_margin hw hp.upper.le hr') law.value_pos
  unfold Projection.upper at hb
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ Projection.β*(c^2)^2 by unfold Projection.β; positivity)
  linarith only [hl,hb,h₂,h₃]

theorem PlaneLarge.sharp_of_grid (ho : PlaneLarge F) (hf : ‖F‖ = 1)
    (hd : value J - J F ≤ value J/10^14) (hm : PolynomialTest.FiniteTest) :
    J F ≤ constant ∧ (J F = constant ↔ Gaussian F) := by
  obtain ⟨h,h'⟩ := JointTests.close (PolynomialTest.tests_of_finite hm).joint hf (ho.large hf hd) hd
  exact ⟨h,h',fun hg => hg.value_eq⟩

namespace Signed.Coordinates
open Projection.Schur
variable {hp : Width a p} (w : Coordinates hp)

include w in
theorem cost_upper (hf : ‖F‖ = 1) (hc : PlaneComponent F a p v c)
    (hb : BestPlane F p v) {D : ℝ} (hD : ‖Line.Fock.vacuum hp.2.1 v‖^2 ≤ D)
    (hd : 0 ≤ D) (hu : D ≤ 1) :
    square volume (Free.U F) (Free.U (separatedInput p v)) c Projection.A ≤
      (Projection.coeff D*(1-Projection.A*c^2)^2 + 511/1000*(c^2-1))*value J := by
  rw [square_cost]
  refine (w.extend (w.dense_of_integrals w.integrals) hc.line _).trans ?_
  have hg : ‖project p (input F p v c)‖^2 = (1-Projection.A*c^2)^2 := by
    rw [project_input hc,norm_smul,Complex.norm_real,Real.norm_eq_abs,hc.line,mul_one,sq_abs]
  rw [bound,w.no_penalty hc hb,add_zero,bottomEnergy,difference_vacuum hc hp.2.1,
    mass hc hf,hg]
  have h₂ : R * ((1-Projection.A*c^2)^2+(c^2-1)) +
      (Q-R)*(1-Projection.A*c^2)^2 +
      (m+s-Q)*((1-Projection.A*c^2)^2 * ‖Line.Fock.vacuum hp.2.1 v‖^2) ≤
      Projection.coeff D*(1-Projection.A*c^2)^2 + 511/1000*(c^2-1) := by
    unfold Projection.coeff R Q m s
    linarith only [mul_le_mul_of_nonneg_left hD (sq_nonneg (1-Projection.A*c^2))]
  refine (mul_le_mul_of_nonneg_left h₂ constant_pos.le).trans ?_
  rw [mul_comm constant]
  refine mul_le_mul_of_nonneg_left gaussian_le_value ?_
  have ht : 0 ≤ c^2-1 := by nlinarith only [hc.lower]
  unfold Projection.coeff
  have h₁ := sub_nonneg.mpr hu
  positivity

end Signed.Coordinates
end Strichartz.Free.Gauss
