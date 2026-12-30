module

public import Strichartz.FourBlockLow
import all Strichartz.FourBlockLow
public import Strichartz.OrbitAction
import all Strichartz.OrbitAction
public import Strichartz.BasisCollisionNorm
import all Strichartz.BasisCollisionNorm

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Cartesian to circular coordinates for the four-coordinate estimate. -/
noncomputable section
open Finset Real
open scoped InnerProductSpace
namespace Strichartz.Free.Stability.Hermite.Four
open Gauss.Signed

def turn (g : Index → ℂ) (i : Index) :=
  ∑ j ∈ range (i.1+i.2+1), (R (i.1+i.2) j i.2 : ℂ) *
    ((-Complex.I)^j * g (i.1+i.2-j,j))

theorem turn_eq {a : ℂ} {p : PlaneH} {hp : Gauss.Width a p} (w : Coordinates hp)
    (v : PlaneH) (i : Index) :
    ⟪w.polar i,v⟫_ℂ = turn (fun k => ⟪w.basis k,v⟫_ℂ) i := by
  rw [w.polar_mix,Angular.mix,sum_inner,turn,← Fin.sum_univ_eq_sum_range]
  simp only [inner_smul_left,Complex.conj_ofReal,map_pow,Complex.conj_I]

theorem ends_symm (n b : ℕ) (hb : b ≤ n) :
    R n b 0 = R n 0 b ∧ R n b n = R n n b := by
  have h : 0 < (n.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hb
  have he : K n b n = (-1:ℝ)^b := by
    simpa [K0] using K_flip n b 0 hb (Nat.zero_le _)
  simp only [R,K0,he,K_first,K_last,Nat.choose_zero_right,Nat.choose_self,
    Nat.cast_one,mul_one,sqrt_one,one_mul,sqrt_mul (by positivity : (0:ℝ) ≤ 2^n)]
  constructor <;> field_simp <;> rw [sq_sqrt h.le]

end Strichartz.Free.Stability.Hermite.Four
