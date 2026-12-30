module

public import Strichartz.OscTraceFlow
import all Strichartz.OscTraceFlow
public import Strichartz.SignPlaneKernel
import all Strichartz.SignPlaneKernel

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Restriction to the zero difference coordinate

Odd Hermites vanish. The central binomial coefficient gives the exact
absolute normalization of every even trace, with phase determined by
the propagated packet.
-/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Gauss.Line.Fock.Basis
open Projection.Schur (b b_pos)

private theorem root_b (j : ℕ) :
    (↑√((2*j).factorial:ℝ):ℂ) / (2^j * (j.factorial:ℂ)) = ↑√(b j) := by
  have hf : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have he : ((2*j).factorial:ℝ) = ((2*j).choose j : ℝ) * (j.factorial:ℝ)^2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2*j by omega)
    rw [show 2*j-j = j by omega,mul_assoc,← sq] at h
    exact_mod_cast h.symm
  have hr : √((2*j).factorial:ℝ) / (2^j * (j.factorial:ℝ)) = √(b j) := by
    apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [div_pow,sq_sqrt (by positivity),sq_sqrt (b_pos j).le,b,he,mul_pow,
      ← pow_mul,Nat.mul_comm j 2,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
    field_simp
  exact_mod_cast hr

variable {a : ℂ} (ha : 0 < a.re) (t : ℝ)

theorem traceFn_zero : traceFn ha t 0 = traceBase ha t := by
  funext s
  simp [traceFn,tracePoly,quadCoeff]

theorem traceFn_sq : ‖traceFn ha t 0 0‖^2 = nu a t / √π := by
  rw [traceFn_zero,traceBase_sq]

theorem traceFn_odd (j : ℕ) : traceFn ha t (2*j+1) 0 = 0 := by
  rw [traceFn,show traceLinear a t 0 = 0 by simp [traceLinear],tracePoly_zero,quad_odd]
  simp

theorem traceFn_even (j : ℕ) : traceFn ha t (2*j) 0 =
    traceFn ha t 0 0 * ((-1:ℂ)^j * OscTime.ρ a t ^ j * ↑√(b j)) := by
  rw [traceFn_zero,traceFn,show traceLinear a t 0 = 0 by simp [traceLinear],
    tracePoly_zero,quad_even,← root_b,div_pow,neg_pow]
  ring

theorem trace_family : ∃ F : ℕ → ℝ → ℂ,
    (∀ n, Continuous (F n) ∧ ⇑(lineFlow t (h ha n)) =ᵐ[volume] F n) ∧
    ‖F 0 0‖^2 = nu a t / √π ∧
    (∀ j, F (2*j+1) 0 = 0) ∧
    ∀ j, F (2*j) 0 = F 0 0 * ((-1:ℂ)^j * OscTime.ρ a t ^ j * ↑√(b j)) :=
  ⟨traceFn ha t,fun n => ⟨traceFn_cont ha t n,traceFn_ae ha t n⟩,
    traceFn_sq ha t,traceFn_odd ha t,traceFn_even ha t⟩

end Strichartz.Free.Gauss.Line.Fock.Basis
