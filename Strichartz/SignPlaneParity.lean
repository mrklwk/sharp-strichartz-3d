module

public import Strichartz.SignPlaneReduction
import all Strichartz.SignPlaneReduction

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The even-mode Parseval identity follows from ordinary two-variable
Parseval and the parity of the difference modes. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Signed
open Projection.Schur ProductL2 Line.Fock

structure ParityBasis {a : ℂ} (ha : 0 < a.re) where
  h : ℕ → LineH
  head : h 0 = unitPacket ha 0
  tight : ∀ w : LineH, HasSum (fun i => ‖⟪w,h i⟫_ℂ‖^2) (‖w‖^2)
  pair : ∀ q : Row.K, HasSum (fun k : ℕ × ℕ =>
    ‖⟪q,tensor (h k.2) (h k.1)⟫_ℂ‖^2) (‖q‖^2)
  swap : ∀ u v : LineH, ∀ i j : ℕ,
    ⟪beam (tensor v u),tensor (h j) (h i)⟫_ℂ =
      (-1:ℂ)^i * ⟪beam (tensor u v),tensor (h j) (h i)⟫_ℂ

namespace ParityBasis
variable {a : ℂ} {ha : 0 < a.re} (b : ParityBasis ha) (u v : LineH)

theorem projection (i j : ℕ) :
    ⟪beam (evenPart u v),tensor (b.h j) (b.h i)⟫_ℂ =
      (1+(-1:ℂ)^i)/2 * ⟪beam (tensor u v),tensor (b.h j) (b.h i)⟫_ℂ := by
  change ⟪beam ((↑(1/2:ℝ):ℂ) • (tensor u v + tensor v u)),tensor (b.h j) (b.h i)⟫_ℂ = _
  rw [map_smul,map_add,inner_smul_left,inner_add_left,
    b.swap u v,Complex.conj_ofReal]
  push_cast
  ring

private def double (k : ℕ × ℕ) := (2*k.1,k.2)

private theorem injective : Function.Injective double := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simp [double] at h
  exact Prod.ext (by omega) h.2

theorem even : HasSum (fun k : ℕ × ℕ =>
    ‖⟪beam (tensor u v),tensor (b.h k.2) (b.h (2*k.1))⟫_ℂ‖^2)
    (‖evenPart u v‖^2) := by
  have hs := b.pair (beam (evenPart u v))
  rw [LinearIsometry.norm_map] at hs
  have ho : ∀ k : ℕ × ℕ, k ∉ Set.range double →
      ‖⟪beam (evenPart u v),tensor (b.h k.2) (b.h k.1)⟫_ℂ‖^2 = 0 := by
    rintro ⟨i,j⟩ hk
    have he : i ≠ 2*(i/2) := fun h => hk ⟨(i/2,j),Prod.ext h.symm rfl⟩
    have hp : (-1:ℂ)^i = -1 := by
      conv_lhs => rw [show i = 2*(i/2)+1 by omega,pow_succ,pow_mul]
      norm_num
    simp [b.projection,hp]
  refine ((injective.hasSum_iff ho).mpr hs).congr_fun fun k => ?_
  simp only [Function.comp_apply,double,b.projection,pow_mul]
  norm_num

def hermites : Hermites ha :=
  ⟨b.h,b.head,b.tight,b.even⟩

end ParityBasis
end Strichartz.Free.Gauss.Signed
