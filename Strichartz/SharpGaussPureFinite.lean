module

public import Strichartz.SharpGaussPureSpan
import all Strichartz.SharpGaussPureSpan
public import Strichartz.SharpGaussPureMean
import all Strichartz.SharpGaussPureMean

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Exact pure moments for a finite span of translates -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss
open Lens Variational

theorem pure_span {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) {γ : ℂ} (hγ : ‖γ‖ = 1)
    {f : H} (hf : f ∈ Submodule.span ℂ (Set.range (fun r : R3 => wave ha b p r γ)))
    (c : ℝ) {k : ℕ} (hk : k ≤ 3) :
    purePower f (wave ha b p q γ) c k =
      constant * (((c:ℂ)*⟪wave ha b p q γ, f⟫_ℂ - 1)^k).re := by
  let g := wave ha b p q γ
  let B := ((c:ℂ)*⟪g,f⟫_ℂ - 1)^k
  let P := fun z => density (U g z) * ((rel f g c z)^k).re - density (U g z)*B.re
  have hi : Integrable P := (real_power f g c hk).sub ((finite g).mul_const B.re)
  obtain ⟨L,hL,hLd,hLp,hLz,hLu⟩ := packet_extension ha b p q hγ hf
  let F := fun x z => ((c:ℂ)*L x z-1)^k - B
  have hm : Measurable (fun z : ℝ × Lens.Space => F z.2 (diskPoint z.1)) :=
    (((measurable_const.mul hL).sub measurable_const).pow_const k).sub measurable_const
  have hd (x) : Differentiable ℂ (F x) := by
    unfold F
    fun_prop
  have hp (x z) : F (-x) z = F x (-z) := by simp only [F,hLp]
  have hz (x) : F x 0 = 0 := by simp only [F,hLz,B,g,sub_self]
  have he : (∫ z, P z) = 0 := by
    apply disk_vanish ha b p q hγ hi hm hd hp hz
    intro θ hθ
    filter_upwards [hLu θ hθ,packet_norm ha b p q hγ hθ] with x hx hu
    have hc := cos_pos_of_mem_Ioo hθ
    have hn : U g (back a b θ,x) ≠ 0 := by
      apply norm_pos_iff.mp
      rw [show g = wave ha b p q γ from rfl,hu,ground_norm]
      positivity
    have hr : rel f g c (back a b θ,x) =
        (c:ℂ)*L (loc a b p q θ x) (diskPoint θ)-1 := by
      rw [rel,hx]
      change (c:ℂ)*(U g _ * _) / U g _ - 1 = _
      rw [mul_left_comm,mul_div_cancel_left₀ _ hn]
    dsimp only [P,F]
    rw [hr,Complex.sub_re,mul_sub]
    rfl
  have hg : J g = constant := (wave_gaussian ha b p q hγ).value_eq
  unfold P at he
  rw [integral_sub (real_power f g c hk) ((finite g).mul_const B.re),integral_mul_const] at he
  change purePower f g c k - J g * B.re = 0 at he
  rw [hg] at he
  exact sub_eq_zero.mp he

end Strichartz.Free.Gauss
