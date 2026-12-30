module

public import Strichartz.ZonalRigidity
import all Strichartz.ZonalRigidity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A unit phase of the residual leaves its quadratic moment and
its admissibility conditions unchanged. Maximizing the real part
of the cubic therefore gives the same joint estimate for its norm. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss
open Lens Variational

theorem stat_smul (g v : H) (c A B : ℂ) (L : R3 →L[ℝ] ℂ) (k : ℕ) :
    stat g (c • v) A B L k = conj c * stat g v A B L k := by
  unfold stat
  erw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c v] with x hx
  rw [hx,Pi.smul_apply,inner_smul_left,mul_assoc]

theorem residual_phase {g v : H} (ht : TangentZero g v) (hc : Curvature g v)
    {c : ℂ} (hu : ‖c‖ = 1) :
    TangentZero g (c • v) ∧ Curvature g (c • v) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [stat_smul,ht.1,mul_zero]
  · intro a L
    rw [stat_smul,ht.2,mul_zero]
  · intro A B L
    rw [stat_smul,norm_mul,Complex.norm_conj,hu,one_mul]
    exact hc A B L

theorem quad_phase {g : H} (hg : Gaussian g) (v : H) {c : ℂ} (hu : ‖c‖ = 1) :
    quad g (c • v) = quad g v := by
  unfold quad second
  apply integral_congr_ae
  filter_upwards [rel_add_ae hg (c • v),rel_add_ae hg v,U_mul c v] with p h₁ h₂ h₃
  rw [h₁,h₂,h₃,mul_div_assoc,norm_mul,hu,one_mul]

theorem joint_phase {g v : H} (hg : Gaussian g) (ht : TangentZero g v) (hc : Curvature g v)
    (h : ∀ w, TangentZero g w → Curvature g w → Bounds g w) :
    9/8*‖v‖*quad g v + 172/1000*‖∫ p, cubicField g v p‖ ≤
      ‖v‖*(4459/10000*‖v‖^2 + 86/1000*(3/5))*constant := by
  obtain ⟨c,hu,he⟩ := Strichartz.Projection.Model.phase (∫ p, cubicField g v p)
  obtain ⟨ht',hc'⟩ := residual_phase ht hc hu
  have hn : ‖c • v‖ = ‖v‖ := by rw [norm_smul,hu,one_mul]
  have htri : |tri g (c • v)| = ‖∫ p, cubicField g v p‖ := by
    rw [← cubicField_phase hg v hu,he,Complex.ofReal_re,abs_of_nonneg (norm_nonneg _)]
  rw [← htri,← quad_phase hg v hu,← hn]
  exact (h (c • v) ht' hc').2

end Strichartz.Free.Gauss
