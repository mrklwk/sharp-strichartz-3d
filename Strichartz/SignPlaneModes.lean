module

public import Strichartz.SignPlaneVariation
import all Strichartz.SignPlaneVariation
public import Strichartz.SignPlaneIntegrals
import all Strichartz.SignPlaneIntegrals

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Passing from the full three-dimensional function to the coefficient
of a planar mode, retaining the line variable. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Signed
open Projection.Schur ProductL2
variable {F : H} {p : PlaneH} {v : LineH} {a : ℂ} {c : ℝ}

def embed (e : PlaneH) : LineH →L[ℂ] H :=
  (joinL2.toLinearMap.comp (tensorMap volume volume e)).mkContinuous ‖e‖
    (fun v => (factor_norm e v).le)

def project (e : PlaneH) (G : H) : LineH := (embed e).adjoint G

theorem project_inner (e : PlaneH) (G : H) (w : LineH) :
    ⟪project e G,w⟫_ℂ = ⟪G,separatedInput e w⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem project_zero (G : H) : project 0 G = 0 := by
  apply ext_inner_right ℂ
  intro w
  have he : separatedInput 0 w = 0 := norm_eq_zero.mp (by rw [factor_norm,norm_zero,zero_mul])
  rw [project_inner,he,inner_zero_right,inner_zero_left]

theorem project_input (hc : PlaneComponent F a p v c) :
    project p (input F p v c) = ((1-Projection.A*c^2:ℝ):ℂ) • v := by
  apply ext_inner_right ℂ
  intro w
  erw [project_inner,input,← Complex.coe_smul c F,← Complex.coe_smul _ (separatedInput p v),inner_sub_left,
    inner_smul_left,inner_smul_left,inner_smul_left,Complex.conj_ofReal,
    Complex.conj_ofReal,Complex.conj_ofReal,hc.tests,factor_inner,inner_self_eq_norm_sq_to_K,
    hc.plane.1,Complex.ofReal_sub]
  norm_num
  ring

theorem project_tangent (hc : PlaneComponent F a p v c) (hb : BestPlane F p v)
    {e : PlaneH} (he : ⟪p,e⟫_ℂ = 0)
    (hv : Velocity p v (separatedInput e v))
    (hi : Velocity p v (Complex.I • separatedInput e v)) :
    ⟪project e (input F p v c),v⟫_ℂ = 0 := by
  erw [project_inner,input,← Complex.coe_smul c F,← Complex.coe_smul _ (separatedInput p v),inner_sub_left,
    inner_smul_left,inner_smul_left,Complex.conj_ofReal,velocity_zero hc hb hv hi,
    factor_inner,he,zero_mul,mul_zero,sub_zero]

theorem difference_vacuum (hc : PlaneComponent F a p v c) (ha : 0 < a.re) :
    ‖Row.B (Line.Fock.beam (tensor (project p (input F p v c)) v))
        (Line.Fock.unitPacket ha 0)‖^2 =
      (1-Projection.A*c^2)^2 * ‖Line.Fock.vacuum ha v‖^2 := by
  rw [project_input hc,← tensorMap_apply,map_smul,LinearMap.smul_apply,map_smul,
    Row.B,map_smul,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

/-- The listed modes are orthogonal to the constant mode except for the
single ground vector. Zero frequency uses only the positive sign. -/
structure Frame (p : PlaneH) (v : LineH) where
  mode : Mode → PlaneH
  head : mode (0,0,0) = p
  vacant : mode (0,0,1) = 0
  tight : ∀ G : H, HasSum (fun d => ‖project (mode d) G‖^2) (‖G‖^2)
  tangent : ∀ d, twice d.1 d.2.1 = 2 →
    ⟪p,mode d⟫_ℂ = 0 ∧ Velocity p v (separatedInput (mode d) v) ∧
      Velocity p v (Complex.I • separatedInput (mode d) v)

namespace Frame
variable (e : Frame p v)

theorem head_sum (hc : PlaneComponent F a p v c) (e : Frame p v) :
    HasSum (fun d => groundW d * ‖project (e.mode d) (input F p v c)‖^2)
      ((1-Projection.A*c^2)^2) := by
  refine (hasSum_ite_eq ((0,0,0) : Mode) _).congr_fun ?_
  rintro ⟨i,l,r⟩
  by_cases h : 2*i+l = 0
  · have hi : i = 0 := by omega
    have hl : l = 0 := by omega
    subst i l
    have hr : r = 0 ∨ r = 1 := by omega
    rcases hr with rfl|rfl
    · rw [e.head,project_input hc,norm_smul,Complex.norm_real,Real.norm_eq_abs,hc.line,mul_one,sq_abs]
      simp [groundW]
    · simp [groundW,e.vacant,project_zero]
  · have he : ((0,0,0):Mode) ≠ (i,l,r) := by
      intro h'
      have hi := congrArg Prod.fst h'
      have hl := congrArg (fun x : Mode => x.2.1) h'
      simp only at hi hl
      omega
    simp only [groundW,h,if_false,Ne.symm he,zero_mul]

end Frame
end Strichartz.Free.Gauss.Signed
