module

public import Strichartz.LineTangentPair
import all Strichartz.LineTangentPair

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A leading line factor and a closest Gaussian. At the correct
translation and modulation, both the linear and quadratic Hermite
coefficients of the line input vanish. -/
noncomputable section
open scoped InnerProductSpace
namespace Strichartz.Free.Decomposition
open Gauss Stability Gauss.Line.Fock
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} {p : LineH}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem best_line_pos (hp : d.BestLine a p) : 0 < d.lineHit p :=
  positive_packet hp.1.2.1 (d.line.norm_eq_one o₁)
    (fun z => hp.2.2 (unit_width hp.1.2.1 z))

theorem line_tangent (hp : d.BestLine a p) :
    ∃ c z : ℂ, ‖z‖ = 1 ∧ p = z • Basis.shifted hp.1.2.1 c 0 ∧
      ⟪d.v o₁,Basis.shifted hp.1.2.1 c 1⟫_ℂ = 0 ∧
      ⟪d.v o₁,Basis.shifted hp.1.2.1 c 2⟫_ℂ = 0 := by
  obtain ⟨c,z,hz,he⟩ := packet_rep hp.1
  let e := Basis.shifted hp.1.2.1 c
  have he' : p = z • e 0 := by rw [show e 0 = _ from Basis.shifted_zero hp.1.2.1 c]; exact he
  have ht : ‖⟪d.v o₁,e 0⟫_ℂ‖ = d.lineHit p := by
    unfold lineHit
    conv => rhs; rw [he',inner_smul_right,norm_mul,hz,one_mul]
  have hu : Width a (e 0) := by
    rw [show e 0 = _ from Basis.shifted_zero hp.1.2.1 c]
    exact unit_width _ _
  refine ⟨c,z,hz,he',two_modes e (Basis.shifted_low _ _) hu _
    ((d.best_line_pos hp).trans_eq ht.symm) ?_⟩
  intro b P hP
  obtain ⟨u,v,hu,hv,rfl⟩ := plane_lift hP
  simp only [overlap,lineSquare,Cube.inner_pair,norm_mul,ht]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (hp.2.2 hu) (hp.2.2 hv) (norm_nonneg _) (norm_nonneg _)) 2

def lineRemainder (p : LineH) := d.v o₁ - (d.lineHit p : ℂ) • p

theorem line_remainder_perp (hp : d.BestLine a p) : ⟪d.lineRemainder p,p⟫_ℂ = 0 := by
  rw [lineRemainder,inner_sub_left,hp.2.1,inner_smul_left,inner_self_eq_norm_sq_to_K,
    hp.1.1,RCLike.ofReal_one,one_pow,mul_one,Complex.conj_ofReal,sub_self]

theorem line_remainder_sq (hp : d.BestLine a p) : ‖d.lineRemainder p‖^2 = d.miss p := by
  rw [lineRemainder,norm_sub_sq (𝕜:=ℂ),d.line.norm_eq_one o₁,inner_smul_right,
    hp.2.1,norm_smul,hp.1.1,Complex.norm_real,Real.norm_of_nonneg (d.best_line_pos hp).le]
  change 1^2 - 2 * ((d.lineHit p:ℂ)*(d.lineHit p:ℂ)).re + _ = _
  rw [← Complex.ofReal_mul,Complex.ofReal_re,miss]
  ring

end Strichartz.Free.Decomposition
