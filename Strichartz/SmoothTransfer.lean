module

public import Strichartz.MassLaw
import all Strichartz.MassLaw

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Transfer of positive spacetime mass to an approximating sequence

The error is estimated with the variational supremum itself. This gives
a positive lower bound whenever its eventual L² norm stays strictly below one.
-/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Strichartz.Free.Variational
open SmoothMax
local instance : Fact (1 ≤ ENNReal.ofReal (10/3:ℝ)) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩

theorem transfer_bound (f p : H) :
    ‖sol f‖ - ‖f-p‖ * (value J)^(3/10:ℝ) ≤ ‖sol p‖ := by
  have ht := (le_abs_self _).trans (abs_norm_sub_norm_le (sol f) (sol p))
  rw [← sol_sub,norm_sol (f-p)] at ht
  have hu := Real.rpow_le_rpow (nonneg _) (law.bound (f-p)) (by norm_num : (0:ℝ) ≤ 3/10)
  rw [Real.mul_rpow (by positivity) law.value_pos.le,← Real.rpow_mul (norm_nonneg _),
    show (10/3:ℝ)*(3/10) = 1 by norm_num,Real.rpow_one] at hu
  linarith only [ht,hu]

variable {g p : ℕ → H} {ρ η : ℝ}

theorem transfer_mass_eventually
    (ht : Tendsto (fun n => J (g n)) atTop (𝓝 (value J)))
    (hρ : ρ < 1) (hd : ∀ᶠ n in atTop, ‖g n-p n‖ ≤ ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ J (p n) := by
  let a := value J ^ (3/10:ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos law.value_pos _
  let δ := (1-ρ)*a/2
  have hδ : 0 < δ := half_pos (mul_pos (sub_pos.mpr hρ) ha)
  have hh : δ + ρ*a < a := by unfold δ; nlinarith
  have hs : Tendsto (fun n => ‖sol (g n)‖) atTop (𝓝 a) := by
    simp only [norm_sol]
    exact ht.rpow_const (Or.inr (by norm_num))
  refine ⟨δ^(10/3:ℝ),Real.rpow_pos_of_pos hδ _,?_⟩
  filter_upwards [hs.eventually (lt_mem_nhds hh),hd] with n hn hn'
  rw [← norm_power]
  apply Real.rpow_le_rpow hδ.le _ (by norm_num)
  apply le_trans _ (transfer_bound (g n) (p n))
  change δ ≤ ‖sol (g n)‖ - ‖g n-p n‖ * a
  linarith only [hn,mul_le_mul_of_nonneg_right hn' ha.le]

theorem transfer_mass (ht : Tendsto (fun n => J (g n)) atTop (𝓝 (value J)))
    (hρ : ρ < 1) (hd : ∀ n, ‖g n-p n‖ ≤ ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ J (p n) :=
  transfer_mass_eventually ht hρ (.of_forall hd)

theorem transfer_mass_sq_eventually
    (ht : Tendsto (fun n => J (g n)) atTop (𝓝 (value J)))
    (hη : 0 < η) (hd : ∀ᶠ n in atTop, ‖g n-p n‖^2 + η ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ J (p n) := by
  have hr : Real.sqrt (1-η) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  exact transfer_mass_eventually ht hr (hd.mono fun n hn => Real.le_sqrt_of_sq_le
    (by linarith only [hn]))

theorem transfer_mass_sq (ht : Tendsto (fun n => J (g n)) atTop (𝓝 (value J)))
    (hη : 0 < η) (hd : ∀ n, ‖g n-p n‖^2 + η ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ J (p n) :=
  transfer_mass_sq_eventually ht hη (.of_forall hd)

end Strichartz.Free.Variational
