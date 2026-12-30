module

public import Strichartz.BasisTangentCurve
import all Strichartz.BasisTangentCurve

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The two normalized plane Gaussian variations needed by the signed frame.
Each polynomial tangent orthogonal to the ground state gives both real and
imaginary velocities, for every fixed line vector. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Strichartz.Free.Gauss.Signed
open Projection.Schur ProductL2

variable {a : ℂ} {p e : PlaneH}

theorem TangentForm.zero (p : PlaneH) : TangentForm p 0 := by
  refine ⟨0,0,0,?_⟩
  simp

theorem TangentForm.add {f : PlaneH} (h : TangentForm p e) (k : TangentForm p f) :
    TangentForm p (e+f) := by
  obtain ⟨α,β,L,he⟩ := h
  obtain ⟨α',β',L',hf⟩ := k
  refine ⟨α+α',β+β',L+L',?_⟩
  filter_upwards [he,hf,Lp.coeFn_add e f] with x hx hy hs
  rw [hs,Pi.add_apply,hx,hy,_root_.add_apply]
  ring

theorem TangentForm.smul (h : TangentForm p e) (c : ℂ) : TangentForm p (c • e) := by
  obtain ⟨α,β,L,he⟩ := h
  refine ⟨c*α,c*β,c • L,?_⟩
  filter_upwards [he,Lp.coeFn_smul c e] with x hx hs
  rw [hs,Pi.smul_apply,smul_eq_mul,hx,_root_.smul_apply,smul_eq_mul]
  ring

private def insertLine (v : LineH) : PlaneH →L[ℂ] H :=
  (joinL2.toLinearMap.comp ((tensorMap volume volume).flip v)).mkContinuous ‖v‖
    (fun e => by rw [mul_comm]; exact (factor_norm e v).le)

/-- Taking the tensor product with a fixed line factor carries the plane
derivative to the derivative of the full three-dimensional input. -/
theorem TangentForm.velocity (h : TangentForm p e) (hp : Width a p) (he : ⟪p,e⟫_ℂ = 0)
    (v : LineH) : Velocity p v (separatedInput e v) := by
  obtain ⟨r,h0,hw,hd⟩ := h.curve hp he
  refine ⟨r,h0,hw,?_⟩
  letI : LinearMap.CompatibleSMul PlaneH H ℝ ℂ :=
    ⟨fun f t x => by erw [← Complex.coe_smul t x,map_smul,Complex.coe_smul]⟩
  exact ((insertLine v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) hd

theorem TangentForm.velocities (h : TangentForm p e) (hp : Width a p) (he : ⟪p,e⟫_ℂ = 0)
    (v : LineH) : Velocity p v (separatedInput e v) ∧
      Velocity p v (Complex.I • separatedInput e v) := by
  refine ⟨h.velocity hp he v,?_⟩
  change Velocity p v (Complex.I • insertLine v e)
  rw [← map_smul]
  exact (h.smul Complex.I).velocity hp (by rw [inner_smul_right,he,mul_zero]) v

/-- It suffices to verify a pointwise polynomial identity and orthogonality
at each distinguished mode. No velocity hypotheses are required. -/
def Frame.ofTangentForm (hp : Width a p) (v : LineH) (mode : Mode → PlaneH)
    (head : mode (0,0,0) = p) (vacant : mode (0,0,1) = 0)
    (tight : ∀ G : H, HasSum (fun d => ‖project (mode d) G‖^2) (‖G‖^2))
    (tangent : ∀ d, twice d.1 d.2.1 = 2 → ⟪p,mode d⟫_ℂ = 0 ∧ TangentForm p (mode d)) :
    Frame p v where
  mode := mode
  head := head
  vacant := vacant
  tight := tight
  tangent d hd := ⟨(tangent d hd).1,(tangent d hd).2.velocities hp (tangent d hd).1 v⟩

end Strichartz.Free.Gauss.Signed
