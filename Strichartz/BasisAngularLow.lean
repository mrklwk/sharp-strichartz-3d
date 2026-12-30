module

public import Strichartz.BasisTangent
import all Strichartz.BasisTangent
public import Strichartz.BasisAngular
import all Strichartz.BasisAngular

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# The angular modes tangent to the Gaussian family

At energy one both modes are combinations of the two Cartesian tangents.
For the radial mode at energy two the middle Krawtchouk coefficient vanishes.
The sign of the last coefficient cancels the phase i², leaving the trace.
-/
noncomputable section
namespace Strichartz.Free.Gauss.Signed.Angular
open Stability.Hermite
open Strichartz.Projection.Schur (Mode twice)

variable (b : ℕ × ℕ → PlaneH)

private theorem mix_linear (h₁ : TangentForm (b (0,0)) (b (1,0)))
    (h₂ : TangentForm (b (0,0)) (b (0,1))) (r : Fin 2) :
    TangentForm (b (0,0)) (mix b 1 r) := by
  rw [mix,Fin.sum_univ_two]
  exact ((h₁.smul _).smul _).add ((h₂.smul _).smul _)

private theorem middle_zero : R 2 1 1 = 0 := by
  have hk : K 2 1 1 = 0 := by
    have h : gen 2 1 = 1 - (Polynomial.X : Polynomial ℝ)^2 := by
      norm_num [gen]
      ring
    simp [K,h,Polynomial.coeff_X_pow,Polynomial.coeff_one]
  simp [R,hk]

theorem mix_trace : mix b 2 1 = (R 2 0 1 : ℂ) • (b (2,0)+b (0,2)) := by
  have hr : R 2 2 1 = -R 2 0 1 := by simp [R,K_last,K_first,neg_div]
  rw [mix,Fin.sum_univ_three]
  norm_num [middle_zero,hr,Complex.I_sq,smul_add]

theorem low (hl : TangentForm (b (0,0)) (b (1,0)) ∧ TangentForm (b (0,0)) (b (0,1)) ∧
    TangentForm (b (0,0)) (b (2,0)+b (0,2))) (d : Mode) (hd : twice d.1 d.2.1 = 2) :
    TangentForm (b (0,0)) (mode b d) := by
  rcases d with ⟨i,l,r⟩
  change twice i l = 2 at hd
  have h : i = 0 ∧ l = 1 ∨ i = 1 ∧ l = 0 := by
    unfold twice at hd
    split at hd <;> omega
  unfold mode
  split
  · exact TangentForm.zero _
  · apply TangentForm.smul
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact mix_linear b hl.1 hl.2.1 _
    · have hh : index (1,0,r) = ⟨2,1⟩ := by simp [index]
      rw [hh]
      change TangentForm _ (mix b 2 1)
      rw [mix_trace]
      exact hl.2.2.smul _

end Strichartz.Free.Gauss.Signed.Angular
