module

public import Strichartz.LeaderScalar
import all Strichartz.LeaderScalar

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Center

def a := (4:ℝ) ^ ((3:ℝ)⁻¹)
def c := (2*√3:ℝ) ^ ((3:ℝ)⁻¹)
def C := (a^2*c)⁻¹

theorem a_pos : 0 < a := by unfold a; positivity
theorem c_pos : 0 < c := by unfold c; positivity
theorem C_pos : 0 < C := by unfold C; have := a_pos; have := c_pos; positivity

theorem a_cube : a^3 = 4 := by
  simpa [a] using Real.rpow_inv_natCast_pow (n:=3) (by norm_num : (0:ℝ) ≤ 4) (by decide)
theorem c_cube : c^3 = 2*√3 := by
  simpa [c] using Real.rpow_inv_natCast_pow (n:=3) (by positivity : (0:ℝ) ≤ 2*√3) (by decide)

def P (z : ℂ) := a*‖z‖^(2/3:ℝ)
def V (z : ℂ) := c*‖z‖^(4/3:ℝ)
theorem P_cube (z : ℂ) : P z ^ 3 = 4*‖z‖^2 := by
  unfold P
  rw [mul_pow,a_cube,← Real.rpow_mul_natCast (norm_nonneg _)]
  norm_num
theorem V_cube (z : ℂ) : V z ^ 3 = 2*√3*‖z‖^4 := by
  unfold V
  rw [mul_pow,c_cube,← Real.rpow_mul_natCast (norm_nonneg _)]
  norm_num

theorem V_pos (z : ℂ) (hz : z ≠ 0) : 0 < V z := by
  exact mul_pos c_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _)
theorem V_nn (z : ℂ) : 0 ≤ V z :=
  mul_nonneg c_pos.le (by positivity)
theorem P_nn (z : ℂ) : 0 ≤ P z :=
  mul_nonneg a_pos.le (by positivity)

theorem cpv (g v : ℂ) : C*P g^2*V v = ‖g*v‖^(4/3:ℝ) := by
  unfold P V C
  rw [norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _),mul_pow,
      ← Real.rpow_mul_natCast (norm_nonneg _),show (2/3:ℝ)*↑(2:ℕ) = 4/3 by norm_num]
  have ha := a_pos
  have hc := c_pos
  field_simp

def mean (v : ℝ → ℂ) := ∫ y, V (v y)*‖v y‖^2
def variance (v : ℝ → ℂ) := ∫ y, (V (v y)-mean v)^2 * ‖v y‖^2
def third (v : ℝ → ℂ) := ∫ y, 2*√3*‖v y‖^4*‖v y‖^2

theorem mean_eq (v : ℝ → ℂ) : mean v = c*Strichartz.mass volume v := by
  unfold mean Strichartz.mass V
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [mul_assoc,← Real.rpow_natCast _ 2,← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]; norm_num

set_option maxHeartbeats 900000 in
theorem moments {v : ℝ → ℂ} (hv : Measurable v) (hi : Integrable (fun y => ‖v y‖^2))
    (he : (∫ y, ‖v y‖^2) = 1)
    (ht : Integrable (fun y => 2*√3*‖v y‖^4*‖v y‖^2)) :
    Integrable (fun y => (V (v y)-mean v)^2*‖v y‖^2) ∧
    0 < mean v ∧ 0 ≤ variance v ∧ (variance v + mean v^2)^2 ≤ mean v * third v := by
  have h₃ : Integrable (fun y => V (v y)^3*‖v y‖^2) := by simpa only [V_cube] using ht
  have hm : Measurable (fun y => V (v y)) := by unfold V; fun_prop
  have h₁ : Integrable (fun y => V (v y)*‖v y‖^2) := by
    apply (h₃.add hi).mono' (by fun_prop)
    filter_upwards with y
    have h := V_nn (v y)
    simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h (sq_nonneg _))]
    linarith only [mul_nonneg (show 0 ≤ (V (v y)-1)^2*(V (v y)+2) by positivity) (sq_nonneg ‖v y‖),
      mul_nonneg (pow_nonneg h 3) (sq_nonneg ‖v y‖),sq_nonneg ‖v y‖]
  have h₂ : Integrable (fun y => V (v y)^2*‖v y‖^2) := by
    apply (h₃.add hi).mono' (by fun_prop)
    filter_upwards with y
    have h := V_nn (v y)
    simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg (V (v y))) (sq_nonneg _))]
    linarith only [mul_nonneg (show 0 ≤ (V (v y)-1)^2*(V (v y)+1) by positivity) (sq_nonneg ‖v y‖),
      mul_nonneg h (sq_nonneg ‖v y‖)]
  have hB : 0 < mean v := by
    have hnn : 0 ≤ᵐ[volume] (fun y => V (v y)*‖v y‖^2) :=
      ae_of_all _ fun y => mul_nonneg (V_nn _) (sq_nonneg _)
    apply lt_of_le_of_ne (integral_nonneg_of_ae hnn)
    intro h
    have hh := (integral_eq_zero_iff_of_nonneg_ae hnn h₁).mp h.symm
    have hz : (∫ y, ‖v y‖^2) = 0 := by
      apply (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hi).mpr
      filter_upwards [hh] with y hy
      by_cases hy' : v y = 0
      · simp [hy']
      · exact ((mul_pos (V_pos _ hy') (pow_pos (norm_pos_iff.mpr hy') 2)).ne' hy).elim
    linarith only [he,hz]
  have hx : (fun y => (V (v y)-mean v)^2*‖v y‖^2) =
      (fun y => V (v y)^2*‖v y‖^2 - 2*mean v*(V (v y)*‖v y‖^2) + mean v^2*‖v y‖^2) := by
    ext y; ring
  have hi' := h₂.sub (h₁.const_mul (2*mean v))
  refine ⟨hx.symm ▸ hi'.add (hi.const_mul (mean v^2)),hB,integral_nonneg fun _ => by positivity,?_⟩
  let m := ∫ y, V (v y)^2*‖v y‖^2
  have hs : variance v + mean v^2 = m := by
    unfold variance
    rw [hx,integral_add _ (hi.const_mul _),integral_sub h₂ (h₁.const_mul _),integral_const_mul,
      integral_const_mul,he]
    · unfold m mean; ring
    · exact hi'
  have hh : 0 ≤ ∫ y, mean v^2*(V (v y)^3*‖v y‖^2) - 2*mean v*m*(V (v y)^2*‖v y‖^2) +
      m^2*(V (v y)*‖v y‖^2) := by
    apply integral_nonneg
    intro y
    simp only [Pi.zero_apply]
    linarith only [mul_nonneg (sq_nonneg (mean v*V (v y)-m)) (mul_nonneg (V_nn (v y)) (sq_nonneg ‖v y‖))]
  rw [integral_add _ (h₁.const_mul _),
    integral_sub (h₃.const_mul _) (h₂.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul] at hh
  rw [hs]
  apply le_of_mul_le_mul_left _ hB
  simp only [V_cube] at hh
  unfold m mean at hh ⊢
  unfold third
  linarith only [hh]
  · exact (h₃.const_mul _).sub (h₂.const_mul _)

end Strichartz.Free.Center
