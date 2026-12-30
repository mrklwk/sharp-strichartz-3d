module

public import Strichartz.RadialEndpoint30Interval
import all Strichartz.RadialEndpoint30Interval
public import Strichartz.ArcBounds
import all Strichartz.ArcBounds

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact root enclosures used by the time tangent and chord constants. -/
noncomputable section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30

theorem Interval.Contains.cube_root {a b : Interval} {x y : ℝ}
    (hx : a.Contains x) (hy : 0≤y) (he : y^3=x)
    (hl : 0≤b.lo) (hl' : b.lo^3≤a.lo) (hu : 0≤b.hi) (hu' : a.hi≤b.hi^3) :
    b.Contains y := by
  have hb : (0:ℝ)≤b.lo := by exact_mod_cast hl
  have hc : (0:ℝ)≤b.hi := by exact_mod_cast hu
  have h₀ : (b.lo:ℝ)^3≤y^3 := by
    rw [he]
    exact (show (b.lo:ℝ)^3≤a.lo by exact_mod_cast hl').trans hx.1
  have h₁ : y^3≤(b.hi:ℝ)^3 := by
    rw [he]
    exact hx.2.trans (by exact_mod_cast hu')
  exact ⟨(pow_le_pow_iff_left₀ hb hy (by decide : (3:ℕ)≠0)).mp h₀,
    (pow_le_pow_iff_left₀ hy hc (by decide : (3:ℕ)≠0)).mp h₁⟩

theorem cube_root_exists {x : ℝ} (hx : 0<x) : ∃y : ℝ,0<y ∧ y^3=x := by
  refine ⟨x^((3:ℝ)⁻¹),Real.rpow_pos_of_pos hx _,?_⟩
  exact Real.rpow_inv_natCast_pow (n:=3) hx.le (by decide)

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
