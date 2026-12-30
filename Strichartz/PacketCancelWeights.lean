module

public import Strichartz.PacketCancelEval
import all Strichartz.PacketCancelEval

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Weighted cancellations from vanishing derivatives -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.PacketCancel

theorem parseval (r : R3) :
    ∑ i, (↑⟪stdOrthonormalBasis ℝ R3 i,r⟫_ℝ:ℂ)^2 = (↑‖r‖:ℂ)^2 := by
  have hr := (stdOrthonormalBasis ℝ R3).sum_sq_norm_inner_right r
  simp only [Real.norm_eq_abs,sq_abs] at hr
  simpa using congrArg Complex.ofReal hr

theorem moment_trace (v : H) {g : H} (hg : Gaussian g) :
    ∑ i, moment v g (stdOrthonormalBasis ℝ R3 i) 2 =
      ∫ x, ⟪v x,g x⟫_ℂ * (↑‖x‖:ℂ)^2 := by
  unfold moment
  erw [← integral_finsetSum _ (fun i _ => moment_integrable v hg (stdOrthonormalBasis ℝ R3 i) 2)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← Finset.mul_sum,parseval]

def weight (d : R3 → ℂ) (r : R3) : ℂ := d r * ↑(Real.exp (-‖r‖^2/4))

theorem conj_weight (d : R3 → ℂ) (q r : R3) :
    conj (weight d r) = conj (d r) * wt q (q+r) := by
  rw [weight,map_mul,Complex.conj_ofReal,shift_wt]

variable {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) {γ : ℂ} (hγ : ‖γ‖ = 1)
  (v : H) (S : Finset R3) (d : R3 → ℂ) (he : expansion ha b p q γ v S d)
  (hz : ∀ u : R3, moment v (wave ha b p q γ) u 0 = 0)
  (hl : ∀ u : R3, moment v (wave ha b p q γ) u 1 = 0)
  (ht : (∫ x, ⟪v x,wave ha b p q γ x⟫_ℂ * (↑‖x‖:ℂ)^2) = 0)

include he hz in
theorem mass : ∑ r ∈ S, conj (weight d r) = 0 := by
  simpa only [conj_weight d q] using (he q 0).symm.trans (hz 0)

include he hγ hz hl in
theorem first (u : R3) : ∑ r ∈ S, conj (weight d r) * ↑⟪u,r⟫_ℝ = 0 := by
  have h := slope_eval ha b p q hγ v S d he q u
  simp only [slope,hz,hl,mul_zero,add_zero,shift_lin,← conj_weight,
    ← mul_div_assoc,← Finset.sum_div] at h
  exact (div_eq_zero_iff.mp h.symm).resolve_right (by norm_num)

include he hγ hz hl in
theorem second (u : R3) :
    ∑ r ∈ S, conj (weight d r) * (↑⟪u,r⟫_ℝ:ℂ)^2 =
      4 * ((beta b * ↑a)^2 * moment v (wave ha b p q γ) u 2) := by
  have h := (slope_deriv ha b p q hγ v u (hz u) (hl u)).unique
    (slope_deriv_eval ha b p q hγ v S d he u)
  have h0 := mass ha b p q v S d he hz
  simp only [← conj_weight,mul_sub,← mul_div_assoc,Finset.sum_sub_distrib,
    ← Finset.sum_div,← Finset.sum_mul,h0,zero_mul,zero_div,sub_zero] at h
  rw [h]
  ring1

include he hγ hz hl ht in
theorem trace : ∑ r ∈ S, conj (weight d r) * (↑‖r‖:ℂ)^2 = 0 := by
  simp_rw [← parseval,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [second ha b p q hγ v S d he hz hl]
  rw [← Finset.mul_sum,← Finset.mul_sum,moment_trace v (wave_gaussian ha b p q hγ),ht,
    mul_zero,mul_zero]

end Strichartz.Free.Gauss.PacketCancel
