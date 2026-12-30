module

public import Strichartz.ReplaceNearest
import all Strichartz.ReplaceNearest
public import Strichartz.BasisPolar
import all Strichartz.BasisPolar

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Every normalized line Gaussian is a phase times a translated
ground state. The best overlap is positive for every unit input. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Line.Fock
variable {a : ℂ}

theorem packet_rep {q : LineH} (hq : Width a q) :
    ∃ c z : ℂ, ‖z‖ = 1 ∧ q = z • unitPacket hq.2.1 c := by
  obtain ⟨h₀,ha,D,L,_,h⟩ := hq
  let c : ℂ := L 1 / (scale a:ℂ)
  have hs : (scale a:ℂ) ≠ 0 := by exact_mod_cast (scale_pos ha).ne'
  have hl (t : ℝ) : L t = c * ↑(scale a*t) := by
    have h₁ : L t = (t:ℂ) * L 1 := by
      rw [← Complex.real_smul,← map_smul,smul_eq_mul,mul_one]
    rw [h₁,Complex.ofReal_mul]
    unfold c
    field_simp
  have hp : q = D • packet ha c := by
    apply Lp.ext
    filter_upwards [h,Lp.coeFn_smul D (packet ha c),packet_ae ha c] with t ht hu hv
    rw [ht,hu,Pi.smul_apply,smul_eq_mul,hv,kernel,hl,Real.norm_eq_abs,
      ← Complex.ofReal_pow |t|,sq_abs,Complex.ofReal_pow]
  let z : ℂ := D * ‖packet ha c‖
  have he : q = z • unitPacket ha c := by
    have hn : (↑‖packet ha c‖:ℂ) ≠ 0 := by exact_mod_cast packet_ne ha c
    rw [hp,unitPacket,smul_smul]
    unfold z
    rw [mul_assoc,mul_inv_cancel₀ hn,mul_one]
  refine ⟨c,z,?_,he⟩
  rw [he,norm_smul,(unit_width ha c).1,mul_one] at h₀
  exact h₀

theorem positive_packet (ha : 0 < a.re) {v q : LineH} (hv : ‖v‖ = 1)
    (hm : ∀ z : ℂ, ‖⟪v,unitPacket ha z⟫_ℂ‖ ≤ ‖⟪v,q⟫_ℂ‖) : 0 < ‖⟪v,q⟫_ℂ‖ := by
  by_contra! hn
  have h : v = 0 := by
    apply Basis.total ha
    intro z
    have he := norm_eq_zero.mp (le_antisymm ((hm z).trans hn) (norm_nonneg _))
    rw [unitPacket,inner_smul_right] at he
    have hz := (mul_eq_zero.mp he).resolve_left (by simp [packet_ne ha z])
    rw [Basis.gen,inner_smul_right,hz,mul_zero]
  rw [h,norm_zero] at hv
  exact zero_ne_one hv

end Strichartz.Free.Gauss.Line.Fock
