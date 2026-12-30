module

public import Strichartz.SmoothTests
import all Strichartz.SmoothTests
public import Strichartz.SmoothEuclidean
import all Strichartz.SmoothEuclidean
public import Strichartz.SmoothTransfer
import all Strichartz.SmoothTransfer

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Uniform conclusions along every sequence of optimal splittings

The exact Gaussian example supplies the strict slack needed to pass to
eventual estimates, whether or not a free maximizer is known to exist.
-/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology InnerProductSpace
namespace Strichartz.Free
open Lens Variational SmoothMax

def LateMaximum (n : ℕ) (F : H) : Prop :=
  Maximizer J (A n) F ∧ OptimalPlane F ∧ 0 < oscValue (A n F) ∧
    1391/2000 < 4*√3*(π*oscValue (A n F))^3 ∧ value J-J F ≤ value J/10^14

theorem late_maxima {f : ℕ → H} (hm : ∀ n, Maximizer J (A n) (f n))
    (ho : ∀ n, OptimalPlane (f n)) : ∀ᶠ n in atTop, LateMaximum n (f n) := by
  have hp : 0 < value J := law.value_pos
  have hd : Tendsto (fun n => value J - J (f n)) atTop (𝓝 0) := by
    simpa using (limits hm).2.2.2.const_sub (value J)
  filter_upwards [coefficient_eventually hm, hd.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < value J/10^14))] with n hn he
  exact ⟨hm n,ho n,hn.1,hn.2,le_of_lt he⟩

namespace Decomposition
variable {F : H} {ι : Type} [Countable ι] (d : Decomposition F ι) {n : ℕ}

theorem late_concentration (h : LateMaximum n F) :
    543/1000 < d.first^2 ∧ d.fourthRatio < 83/200 ∧ 29/40 < d.headPlane :=
  d.concentration h.1 h.2.1 h.2.2.1 h.2.2.2.1

theorem late_signed (h : LateMaximum n F) {y : ℝ} (hy : 0 < y) (he : y^3 = Schmidt.w d.t) :
    (999999/1000000:ℝ)*value J*y*Schmidt.T 1 <
      square volume (U F) (U d.G) d.first⁻¹ (3/20) +
      (81/2000*(Schmidt.w d.t)^2)*J d.G := by
  have hp := d.first_pos
  have hb : d.first⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith only [hp,(d.late_concentration h).1]
  have hs : Schmidt.w d.t = (d.first⁻¹)^2 := by
    rw [Schmidt.w,d.tail_ratio_sq,inv_pow]
    field_simp
    ring
  have hi : ⟪F,d.G⟫_ℝ = d.first := d.direction_pair (.inl ())
  rw [hs] at he ⊢
  exact signed_margin d.unit h.2.2.2.2 d.G_unit Schmidt.support
    (by rw [Schmidt.constants.1]; norm_num)
    (by rw [Schmidt.constants.1,Schmidt.constants.2.1]; norm_num)
    (inv_nonneg.mpr hp.le) hb hy he (by rw [hi,inv_mul_cancel₀ hp.ne'])

end Decomposition

theorem concentration_eventually {f : ℕ → H} (hm : ∀ n, Maximizer J (A n) (f n))
    (ho : ∀ n, OptimalPlane (f n)) :
    ∀ᶠ n in atTop, ∀ (ι : Type) [Countable ι] (d : Decomposition (f n) ι),
      543/1000 < d.first^2 ∧ d.fourthRatio < 83/200 ∧ 29/40 < d.headPlane ∧
      (Nonempty ι → 7/5 < d.ratioZ ∧
        d.mixedPlane ≤ min (1/2) (7*(1-d.headPlane)/(9*d.t^2))) := by
  filter_upwards [late_maxima hm ho] with n h
  intro ι hi d
  obtain ⟨h₁,h₂,h₃⟩ := d.late_concentration h
  refine ⟨h₁,h₂,h₃,fun hn => ?_⟩
  have he := d.deficit_at_max h.1 h.2.1 h.2.2.1 h.2.2.2.1
  exact ⟨he.1,he.2.1⟩

theorem product_mass_eventually {f : ℕ → H} (hm : ∀ n, Maximizer J (A n) (f n))
    (ho : ∀ n, OptimalPlane (f n)) {ι : ℕ → Type} [∀ n, Countable (ι n)]
    (d : ∀ n, Decomposition (f n) (ι n)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ J (d n).G := by
  refine transfer_mass_sq_eventually (limits hm).2.2.2
    (by norm_num : (0:ℝ) < 2/5) ?_
  filter_upwards [late_maxima hm ho] with n h
  have hi : ⟪f n,(d n).G⟫_ℝ = (d n).first := (d n).direction_pair (.inl ())
  rw [norm_sub_sq_real,hi,(d n).G_unit,(d n).unit]
  nlinarith only [((d n).late_concentration h).1,(d n).first_pos]

end Strichartz.Free
