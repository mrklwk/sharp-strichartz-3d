module

public import Strichartz.NormalizedMixedDerivative
import all Strichartz.NormalizedMixedDerivative

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact derivative identity for the normalized mixed height. -/
noncomputable section
open Real
namespace Strichartz.Free.LineScalar
open Lens
set_option maxHeartbeats 1000000

theorem height_eq_rpow (p : PlaneH) : height p=(moment p)^(2/3:ℝ) := by
  rw [height,← Real.rpow_natCast_mul (moment_nonneg p)]
  norm_num

theorem normalized_height_deriv (p q : PlaneH) {z : ℝ}
    (hz : 0<z) (hz' : z<1) (hn : normalizedCurve p q z≠0) :
    ∃ v:ℝ, HasDerivAt (fun s => height (normalizedCurve p q s)) v z ∧
      z*v=5/3*(height (normalizedCurve p q z)-
        firstVariation (normalizedCurve p q z) p/
          (√(1-z)*(moment (normalizedCurve p q z))^(1/3:ℝ))) := by
  obtain ⟨v,hd,hv⟩ := normalized_moment_deriv p q hz hz'
  let M := moment (normalizedCurve p q z)
  let C := M^(1/3:ℝ)
  have hM : 0<M := moment_pos hn
  have hC : 0<C := Real.rpow_pos_of_pos hM _
  have he : M^(-(1/3:ℝ))=C⁻¹ := Real.rpow_neg hM.le _
  have hH : C*height (normalizedCurve p q z)=M := by
    rw [height_eq_rpow]
    change M^(1/3:ℝ)*M^(2/3:ℝ)=M
    rw [← Real.rpow_add hM]
    norm_num
  let u := v*(2/3:ℝ)*M^(-(1/3:ℝ))
  have hu : HasDerivAt (fun s => height (normalizedCurve p q s)) u z := by
    have h := hd.rpow_const (p:=(2/3:ℝ)) (Or.inl hM.ne')
    convert h using 1
    · ext s
      exact height_eq_rpow _
    · dsimp only [u,M]
      norm_num
  refine ⟨u,hu,?_⟩
  calc
    z*u=(1/(3*C))*(2*z*v) := by dsimp only [u]; rw [he]; ring
    _ = (1/(3*C))*(5*(M-firstVariation (normalizedCurve p q z) p/√(1-z))) := by rw [hv]
    _ = 5/3*(height (normalizedCurve p q z)-firstVariation (normalizedCurve p q z) p/(√(1-z)*C)) := by
      rw [← hH]
      field_simp

end Strichartz.Free.LineScalar
