module

public import Strichartz.LineCurve
import all Strichartz.LineCurve

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Cartesian coefficients of the plane variation associated with a
nearest line Gaussian. The first two positive Hermite degrees disappear
in both coordinates, and the pure axes have an explicit total mass. -/
noncomputable section
open scoped InnerProductSpace
namespace Strichartz.Free.Decomposition
open Gauss Gauss.Line.Fock Real
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} {p : LineH}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)
set_option maxHeartbeats 1600000

theorem curve_pair (p q r : LineH) (z : ℝ) :
    ⟪Cube.separatedInput q r,d.planeCurve p z⟫_ℂ =
      (↑√(1-z):ℂ) * (⟪q,p⟫_ℂ * ⟪r,p⟫_ℂ) +
      (↑√z:ℂ) * ((↑√(1-(1-d.miss p)^2):ℂ)⁻¹ *
        (⟪q,d.v o₁⟫_ℂ * ⟪r,d.v o₁⟫_ℂ -
        ((1-d.miss p:ℝ):ℂ) * (⟪q,p⟫_ℂ * ⟪r,p⟫_ℂ))) := by
  simp only [planeCurve,planeDirection,lineSquare,inner_add_right,inner_smul_right,
    inner_sub_right,Cube.inner_pair]

theorem curve_cartesian (hp : d.BestLine a p) (hu : 0 < d.miss p)
    (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1) :
    ∃ c : ℂ, let e := Basis.shifted hp.1.2.1 c
             let g := fun i : ℕ × ℕ => ⟪Cube.separatedInput (e i.1) (e i.2),d.planeCurve p z⟫_ℂ
             (∀ i, (i.1=1 ∨ i.1=2 ∨ i.2=1 ∨ i.2=2) → g i = 0) ∧
             ‖g (0,0)‖^2 = 1-z ∧
             HasSum (fun n : ℕ => ‖g (n+3,0)‖^2 + ‖g (0,n+3)‖^2)
               (z*(2*(1-d.miss p)/(1+(1-d.miss p)))) := by
  obtain ⟨c,w,hw,he,hl,_,ht⟩ := d.line_tangent_tail hp
  let e := Basis.shifted hp.1.2.1 c
  have h₀ : ⟪e 0,p⟫_ℂ = w := by
    rw [show p = w • e 0 from he,inner_smul_right,inner_self_eq_norm_sq_to_K,
      e.orthonormal.1,RCLike.ofReal_one,one_pow,mul_one]
  have ho (i : ℕ) (hi : i ≠ 0) : ⟪e i,p⟫_ℂ = 0 := by
    have hh : ⟪e i,e 0⟫_ℂ = 0 := e.orthonormal.2 hi
    rw [show p = w • e 0 from he,inner_smul_right,hh,mul_zero]
  have hv (i : ℕ) : ⟪e i,d.v o₁⟫_ℂ =
      ⟪e i,d.lineRemainder p⟫_ℂ + (d.lineHit p:ℂ)*⟪e i,p⟫_ℂ := by
    rw [lineRemainder,inner_sub_right,inner_smul_right,sub_add_cancel]
  have hv₀ : ⟪e 0,d.v o₁⟫_ℂ = (d.lineHit p:ℂ) * w := by
    rw [hv,h₀,inner_eq_zero_symm.mp (hl 0 (by decide)),zero_add]
  have hvl (i : ℕ) (hi : i ≠ 0) (hi' : i < 3) : ⟪e i,d.v o₁⟫_ℂ = 0 := by
    rw [hv,ho i hi,inner_eq_zero_symm.mp (hl i hi'),mul_zero,zero_add]
  let g := fun i : ℕ × ℕ => ⟪Cube.separatedInput (e i.1) (e i.2),d.planeCurve p z⟫_ℂ
  refine ⟨c,?_,?_,?_⟩
  · rintro ⟨i,j⟩ hh
    change i=1 ∨ i=2 ∨ j=1 ∨ j=2 at hh
    change ⟪Cube.separatedInput (e i) (e j),d.planeCurve p z⟫_ℂ = 0
    rw [d.curve_pair]
    rcases hh with rfl|rfl|rfl|rfl <;>
      simp [ho 1 (by decide),ho 2 (by decide),hvl 1 (by decide) (by decide),
        hvl 2 (by decide) (by decide)]
  · change ‖⟪Cube.separatedInput (e 0) (e 0),d.planeCurve p z⟫_ℂ‖^2 = 1-z
    have hh : ((d.lineHit p:ℂ)*w)*((d.lineHit p:ℂ)*w) =
        ((1-d.miss p:ℝ):ℂ)*(w*w) := by
      rw [miss,sub_sub_cancel,Complex.ofReal_pow]
      ring
    rw [d.curve_pair,h₀,hv₀,hh,sub_self,mul_zero,mul_zero,add_zero,norm_mul,norm_mul,
      hw,mul_one,mul_one,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
      Real.sq_sqrt (sub_nonneg.mpr hz')]
  · let m := 1-d.miss p
    have hm : 0 ≤ m := by unfold m; rw [miss,sub_sub_cancel]; positivity
    have hx : 0 < 1-m^2 := d.direction_pos p hu
    have hy : d.lineHit p ^ 2 = m := by unfold m; rw [miss,sub_sub_cancel]
    have hc : (2*(z*((1-m^2)⁻¹*m))) * d.miss p = z*(2*m/(1+m)) := by
      have hu' : d.miss p = 1-m := by unfold m; ring
      rw [hu']
      field_simp
      ring
    change HasSum (fun n : ℕ => ‖g (n+3,0)‖^2 + ‖g (0,n+3)‖^2) (z*(2*m/(1+m)))
    rw [←hc]
    refine (ht.mul_left _).congr_fun fun n => ?_
    have hi : ⟪e (n+3),p⟫_ℂ = 0 := ho _ (by omega)
    have hj : ⟪e (n+3),d.v o₁⟫_ℂ = ⟪e (n+3),d.lineRemainder p⟫_ℂ := by
      rw [hv,hi,mul_zero,add_zero]
    simp only [g,d.curve_pair,hi,hj,hv₀,zero_mul,mul_zero,sub_zero,zero_add,
      norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
      Real.norm_of_nonneg (d.best_line_pos hp).le,hw,mul_pow,inv_pow,hy,
      Real.sq_sqrt hz.le,Real.sq_sqrt (d.direction_pos p hu).le]
    rw [norm_inner_symm (d.lineRemainder p) (e (n+3))]
    unfold m
    ring

end Strichartz.Free.Decomposition
