module

public import Strichartz.MassLaw
import all Strichartz.MassLaw
public import Strichartz.SmoothClose
import all Strichartz.SmoothClose
public import Strichartz.SmoothCompact
import all Strichartz.SmoothCompact
public import Strichartz.SmoothCompactLimit
import all Strichartz.SmoothCompactLimit

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Exact extremizers for the compact regularizations in dimension three -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Strichartz.Free.Variational
open Lens SmoothMax
local instance : Fact (1 ≤ ENNReal.ofReal (10/3:ℝ)) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩

abbrev A (n : ℕ) : H →L[ℂ] H := Smooth.approx R3 n

/-- A genuine maximizer at every individual scale. -/
theorem exists_regularized (n : ℕ) : ∃ x : H, Maximizer J (A n) x :=
  law.attains (A n) (Smooth.compact_approx R3 n)

theorem limits {f : ℕ → H} (h : ∀ n, Maximizer J (A n) (f n)) :
    Tendsto (fun n => J (A n (f n))) atTop (𝓝 (value J)) ∧
    Tendsto (fun n => ‖A n (f n)‖) atTop (𝓝 1) ∧
    Tendsto (fun n => ‖f n - A n (f n)‖) atTop (𝓝 0) ∧
    Tendsto (fun n => J (f n)) atTop (𝓝 (value J)) := by
  obtain ⟨ht,hn⟩ := law.tendsto_maximizers (S := A)
    (fun n v => Smooth.approx_le n v) (fun v => Smooth.approx_tendsto v) h
  have hc : Tendsto (fun n => ‖f n - A n (f n)‖) atTop (𝓝 0) :=
    Smooth.approx_close (fun n => (h n).1) hn
  refine ⟨ht,hn,hc,?_⟩
  have hu : Tendsto (fun n => f n - A n (f n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hc
  have he := (continuous_sol.continuousAt.tendsto.comp hu).norm
  have h0 : ‖sol 0‖ = 0 := by rw [norm_sol,law.zero,Real.zero_rpow (by norm_num)]
  simp only [Function.comp_def,h0,sol_sub] at he
  have hr : Tendsto (fun n => ‖sol (f n)‖ - ‖sol (A n (f n))‖) atTop (𝓝 0) := by
    exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _) he
  have hs : Tendsto (fun n => ‖sol (A n (f n))‖) atTop (𝓝 ((value J)^(3/10:ℝ))) := by
    simp only [norm_sol]
    exact ht.rpow_const (Or.inr (by norm_num))
  have hh := hr.add hs
  simp only [sub_add_cancel,zero_add] at hh
  have hj := hh.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 10/3))
  simp only [norm_power,← Real.rpow_mul law.value_pos.le,
    show (3/10:ℝ)*(10/3) = 1 by norm_num,Real.rpow_one] at hj
  exact hj

theorem regularized_sequence :
    ∃ f : ℕ → H, (∀ n, Maximizer J (A n) (f n)) ∧
      Tendsto (fun n => J (A n (f n))) atTop (𝓝 (value J)) ∧
      Tendsto (fun n => ‖A n (f n)‖) atTop (𝓝 1) ∧
      Tendsto (fun n => ‖f n - A n (f n)‖) atTop (𝓝 0) ∧
      Tendsto (fun n => J (f n)) atTop (𝓝 (value J)) := by
  choose f h using exists_regularized
  exact ⟨f,h,limits h⟩

end Strichartz.Free.Variational
