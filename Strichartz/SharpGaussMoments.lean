module

public import Strichartz.SharpGaussScale
import all Strichartz.SharpGaussScale
public import Strichartz.SharpGaussMargin
import all Strichartz.SharpGaussMargin

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The second and third moments in the closest Gaussian test

The relative error already contains the factor √s. Thus the two moments
used here have the extra factors s and s^(3/2), respectively. This
formulation also makes sense at s = 0 and involves no division by s.
-/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Gauss
open Lens Variational

def purePower (f g : H) (c : ℝ) (k : ℕ) :=
  ∫ p, density (U g p) * ((rel f g c p)^k).re

def second (f g : H) (c : ℝ) :=
  ∫ p, density (U g p) * ‖rel f g c p‖^2

def third (f g : H) (c : ℝ) :=
  ∫ p, density (U g p) * (‖rel f g c p‖^2 * (rel f g c p).re)

structure Moments (f g : H) (c s : ℝ) : Prop where
  vanishing : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → purePower f g c k = 0
  quadratic : s ≤ 3/5 → second f g c ≤ 4656/10000*s*constant
  cubic : s ≤ 3/5 → |third f g c| ≤ √s*s*constant
  joint : 3/5 < s → 9/8*√s*second f g c + 172/1000*|third f g c| ≤
    √s*(4459/10000*s+86/1000*(3/5))*constant

variable {f g : H} {c s : ℝ}

theorem Moments.low (m : Moments f g c s) (hs : 0 ≤ s) (hu : s ≤ 3/5) :
    991/1000*constant+1125/1000*second f g c+9/100*third f g c ≤ upper s * constant := by
  have hv : √s ≤ (775/1000:ℝ) := (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hu]⟩)
  have h := mul_le_mul_of_nonneg_right hv (mul_nonneg hs constant_pos.le)
  rw [upper,if_pos hu]
  linarith only [m.quadratic hu,m.cubic hu,le_abs_self (third f g c),h]

theorem Moments.high (m : Moments f g c s) (hs : 3/5 < s) (hu : s ≤ 809/191) :
    104/100*constant+10806/10000*second f g c+802/10000*third f g c ≤ upper s * constant := by
  have hp : 0 < √s := Real.sqrt_pos.mpr (by linarith only [hs])
  have hv : √s ≤ (2059/1000:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hu]⟩
  have hc : √s * (802/10000)*third f g c ≤
      (5403/5000/(9/8))*(172/1000)*|third f g c| := by
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hv]) (abs_nonneg _))
  rw [upper,if_neg (not_le_of_gt hs)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [m.joint hs,hc]

end Strichartz.Free.Gauss
