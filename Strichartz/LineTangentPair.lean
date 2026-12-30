module

public import Strichartz.LineTangentPacket
import all Strichartz.LineTangentPacket

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The tangent at a closest product Gaussian contains one linear
coordinate and the sum of the two pure quadratic Hermite modes.
On a tensor square the two quadratic contributions agree. -/
noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace Strichartz.Free.Gauss.Line.Fock
open Signed Stability

private theorem at_best {a : ℂ} {p g e : PlaneH} (hp : Width a p)
    (hm : below g (overlap g p)) (hpos : 0 < overlap g p)
    (he : ⟪p,e⟫_ℂ = 0) (ht : TangentForm p e) : ⟪g,e⟫_ℂ = 0 := by
  by_contra hn
  let c := ⟪g,p⟫_ℂ / ⟪g,e⟫_ℂ
  obtain ⟨r,h0,hw,hd⟩ := (ht.smul c).curve hp (by rw [inner_smul_right,he,mul_zero])
  have hx : IsLocalMax (fun t => ‖⟪g,r t⟫_ℂ‖^2) 0 := by
    filter_upwards [hw] with t h
    obtain ⟨A,hA⟩ := h
    rw [h0]
    exact hm hA
  have hder := ((hasDerivAt_const (0:ℝ) g).inner ℂ hd).norm_sq
  rw [inner_zero_left,add_zero,inner_smul_right,show c * ⟪g,e⟫_ℂ = ⟪g,p⟫_ℂ from
    div_mul_cancel₀ _ hn,h0,real_inner_self_eq_norm_sq] at hder
  exact (mul_pos (by norm_num : (0:ℝ) < 2) hpos).ne' (hx.hasDerivAt_eq_zero hder)

theorem two_modes {a : ℂ} (e : HilbertBasis ℕ ℂ LineH) {s : ℝ} {u : ℂ}
    (he : Low s u e) (hp : Width a (e 0)) (v : LineH)
    (hh : 0 < ‖⟪v,e 0⟫_ℂ‖)
    (hm : below (lineSquare v) (overlap (lineSquare v) (lineSquare (e 0)))) :
    ⟪v,e 1⟫_ℂ = 0 ∧ ⟪v,e 2⟫_ℂ = 0 := by
  have hn : ⟪v,e 0⟫_ℂ ≠ 0 := norm_pos_iff.mp hh
  have h₁ : ⟪e 0,e 1⟫_ℂ = 0 := e.orthonormal.2 (by decide : (0:ℕ) ≠ 1)
  have h₂ : ⟪e 0,e 2⟫_ℂ = 0 := e.orthonormal.2 (by decide : (0:ℕ) ≠ 2)
  have hpos : 0 < overlap (lineSquare v) (lineSquare (e 0)) := by
    rw [overlap,lineSquare,lineSquare,Cube.inner_pair,norm_mul]
    positivity
  have hc := cartesian_low 1 he he
  simp only [cartesian,one_smul] at hc
  have hl := at_best (hp.pair hp) hm hpos
    (by rw [Cube.inner_pair,h₁,zero_mul]) hc.1
  have hq := at_best (hp.pair hp) hm hpos
    (by rw [inner_add_right,Cube.inner_pair,Cube.inner_pair,h₂]; ring) hc.2.2
  rw [lineSquare,Cube.inner_pair] at hl
  rw [lineSquare,inner_add_right,Cube.inner_pair,Cube.inner_pair,mul_comm ⟪v,e 0⟫_ℂ,
    ← two_mul] at hq
  exact ⟨(mul_eq_zero.mp hl).resolve_right hn,
    (mul_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left two_ne_zero)).resolve_right hn⟩

end Strichartz.Free.Gauss.Line.Fock
