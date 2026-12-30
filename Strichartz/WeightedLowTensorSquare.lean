module

public import Strichartz.WeightedLowActualIntegral
import all Strichartz.WeightedLowActualIntegral
public import Strichartz.WeightedLowSupport
import all Strichartz.WeightedLowSupport
public import Strichartz.PuritySwapTensor
import all Strichartz.PuritySwapTensor

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Tensor-square coefficients and the precise support condition needed
by the certified low-degree blocks. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
open ProductL2
open Projection.Schur.WeightedLow (indices low)
variable {p : PlaneH} {hp : Width (1:ℂ) p} (w : Coordinates hp)

def angularFinite (S : Finset ℕ) (l : ℕ) (s : Fin 2) (c : ℕ → ℂ) : PlaneH :=
  ∑ i ∈ S,c i • w.modes (i,l,s)

theorem angular_tensor_square (S : Finset ℕ) (l : ℕ) (s : Fin 2) (c : ℕ → ℂ) :
    tensor (angularFinite w S l s c) (angularFinite w S l s c)=
      ∑ i ∈ S,∑ j ∈ S,(c i*c j) • tensorMode w (i+j) l s i := by
  rw [angularFinite,tensor_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  simp only [tensorMode,Nat.add_sub_cancel_left]

/-- Exact admissibility of a nonzero tensor-square coefficient. -/
theorem product_support {l H i : ℕ} {c : ℕ → ℂ}
    (hc : ∀ n,2*n+l≤2 → c n=0) (hi : i≤H) (hne : c i*c (H-i)≠0) :
    i ∈ indices H l := by
  have hi₀ : c i≠0 := left_ne_zero_of_mul hne
  have hj₀ : c (H-i)≠0 := right_ne_zero_of_mul hne
  have hd₁ : 3≤2*i+l := by by_contra hh; exact hi₀ (hc i (by omega))
  have hd₂ : 3≤2*(H-i)+l := by by_contra hh; exact hj₀ (hc (H-i) (by omega))
  have hl₁ := Angular.radial_lower_of_degree hd₁
  have hl₂ := Angular.radial_lower_of_degree hd₂
  simp only [indices,mem_filter,mem_range]
  exact ⟨by omega,hl₁,by omega⟩

def squareCoeff (S : Finset ℕ) (H : ℕ) (c : ℕ → ℂ) (i : ℕ) : ℂ :=
  if i∈S ∧ H-i∈S then c i*c (H-i) else 0

end Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
