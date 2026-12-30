module

public import Strichartz.BasisSlope
import all Strichartz.BasisSlope
public import Strichartz.BasisLineLow
import all Strichartz.BasisLineLow
public import Strichartz.BasisLine
import all Strichartz.BasisLine
public import Strichartz.BasisPairLow
import all Strichartz.BasisPairLow

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The Cartesian Hermites for any complex linear term of the Gaussian.
We identify the linear and quadratic terms by taking the L² limit along
a sequence for which the pointwise limits agree almost everywhere. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

def shifted (ha : 0 < a.re) (c : ℂ) : HilbertBasis ℕ ℂ LineH :=
  basis (shift ha c) (shift_gram ha c) (shift_total ha c)

theorem shifted_zero : shifted ha c 0 = unitPacket ha c :=
  (basis_head _ _ _).trans (shift_zero ha c)

set_option maxHeartbeats 500000 in
theorem low_one : ∀ᵐ x : ℝ ∂volume, shifted ha c 1 x =
    shift ha c 0 x * ((↑(scale a):ℂ) * ↑x - (c + conj c)) := by
  have hf : Tendsto (fun t : ℂ => t⁻¹ • (shift ha c t - shift ha c 0))
      (𝓝[≠] 0) (𝓝 (shifted ha c 1)) := by
    unfold shifted
    exact first (shift ha c) (shift_gram ha c) (shift_total ha c)
  let U := fun (t : ℂ) (x : ℝ) => shift ha c 0 x *
    (t⁻¹ * (wave ((↑(scale a):ℂ)*↑x - (c+conj c)) t - 1))
  let V := fun x : ℝ => shift ha c 0 x * ((↑(scale a):ℂ) * ↑x - (c + conj c))
  have hu : ∀ t : ℂ, ∀ᵐ x : ℝ ∂volume,
      (t⁻¹ • (shift ha c t - shift ha c 0)) x = U t x := by
    intro t
    filter_upwards [Lp.coeFn_smul t⁻¹ (shift ha c t - shift ha c 0),
      Lp.coeFn_sub (shift ha c t) (shift ha c 0),shift_ae ha c t] with x hx hy hz
    dsimp only [U]
    rw [hx,Pi.smul_apply,smul_eq_mul,hy,Pi.sub_apply,hz,wave]
    ring
  have hv : ∀ x : ℝ, Tendsto (fun t => U t x) (𝓝[≠] 0) (𝓝 (V x)) := by
    intro x
    dsimp only [U,V]
    exact (wave_first _).const_mul _
  exact identify hf hu hv

theorem low_two : ∀ᵐ x : ℝ ∂volume, ((↑(Real.sqrt 2) : ℂ) • shifted ha c 2) x =
    shift ha c 0 x * (((↑(scale a):ℂ) * ↑x - (c + conj c))^2-1) := by
  let u := fun x : ℝ => ((↑(scale a):ℂ) * ↑x - (c + conj c))
  refine identify (g := (↑(Real.sqrt 2):ℂ) • shifted ha c 2)
    (f := fun t => (t^2)⁻¹ • (shift ha c t + shift ha c (-t) - (2:ℂ) • shift ha c 0))
    (second (shift ha c) (shift_gram ha c) (shift_total ha c))
    (u := fun t x => shift ha c 0 x * ((t^2)⁻¹ * (wave (u x) t + wave (u x) (-t) - 2)))
    (v := fun x => shift ha c 0 x * ((u x)^2-1)) ?_ ?_
  · intro t
    filter_upwards [Lp.coeFn_smul (t^2)⁻¹
        (shift ha c t + shift ha c (-t) - (2:ℂ) • shift ha c 0),
      Lp.coeFn_sub (shift ha c t + shift ha c (-t)) ((2:ℂ) • shift ha c 0),
      Lp.coeFn_add (shift ha c t) (shift ha c (-t)),
      Lp.coeFn_smul (2:ℂ) (shift ha c 0),shift_ae ha c t,shift_ae ha c (-t)]
      with x hx hy hz hw hp hm
    rw [hx,Pi.smul_apply,smul_eq_mul,hy,Pi.sub_apply,hz,Pi.add_apply,hw,
      Pi.smul_apply,smul_eq_mul,hp,hm,wave,wave]
    unfold u
    ring
  · intro x
    exact (wave_second _).const_mul _

theorem shifted_low : Signed.Low (scale a) (c + conj c) (shifted ha c) := by
  have hn : (↑(Real.sqrt 2):ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt 2 ≠ 0 by positivity)
  have he : shifted ha c 0 = shift ha c 0 := basis_head _ _ _
  unfold Signed.Low
  filter_upwards [low_one ha c,low_two ha c,
      Lp.coeFn_smul (↑(Real.sqrt 2):ℂ) (shifted ha c 2)] with x hx hy hz
  rw [hz,Pi.smul_apply,smul_eq_mul,mul_comm] at hy
  rw [he]
  exact ⟨hx,(eq_div_iff hn).mpr hy⟩

end Strichartz.Free.Gauss.Line.Fock.Basis
