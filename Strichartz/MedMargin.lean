module

public import Strichartz.MedProfile
import all Strichartz.MedProfile

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Interior weights in the two strips are controlled using the
more eccentric of the two summands in a fixed bidegree. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Row
open Medium

theorem interior_swap (r : Row) (i j : Index) : r.interior i j = r.interior j i := by
  rw [interior,interior,add_comm (r.x i)]
  ring

variable (r : Row) (hr : r.check = true) (hp : r.profile = true)
include hr hp

theorem gain (i j : Index) {k : ℕ} (hk : r.c ≤ k)
    (hx : k ≤ (r.read j).1) (hy : (r.read j).2 ≤ r.diag) :
    (r.bound:ℝ)/27 + r.lo*((k:ℝ)/10^6-(r.c:ℝ)/10^6) ≤ r.interior i j := by
  have ho : 0 ≤ (r.lo:ℝ) := by exact_mod_cast (r.ok hr).2.1
  have hi := (r.bounds hp).2.1
  have hh : r.h j ≤ (r.diag:ℝ)/10^21 := by
    unfold h
    gcongr
  have hf : (k:ℝ)/10^6 ≤ r.x j := by unfold x; gcongr
  have hl : (r.c:ℝ)/10^6 ≤ (k:ℝ)/10^6 := by gcongr
  have hh' := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hl)
  have he := (r.read_bound hr i).2
  unfold interior envelope weight at *
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp he
  rw [← sub_le_iff_le_add,le_sub_iff_add_le,le_sub_iff_add_le]
  refine le_min ?_ ?_
  · linarith only [h₁,hh,mul_le_mul_of_nonneg_left hf ho]
  · linarith only [h₂,hh,hh',mul_le_mul_of_nonneg_left hf (ho.trans hi)]

theorem medium (i j : Index) (hl : 2 ≤ max j.1 j.2) (hw : Wide 4 j.1 j.2) :
    (r.bound:ℝ)/27 ≤ r.interior i j := by
  have hj : r.c ≤ (r.read j).1 ∧ (r.read j).2 ≤ r.diag := by
    rcases lt_or_ge (j.1+j.2) r.cutoff with h|h
    · exact (r.spec hp hl h).2.1 hw
    rw [r.constant_from hr h]
    exact ⟨le_rfl,le_rfl⟩
  simpa only [sub_self,mul_zero,add_zero] using r.gain hr hp i j le_rfl hj.1 hj.2

theorem strong (i j : Index) (hl : 2 ≤ max j.1 j.2) (hu : j.1+j.2 < r.cutoff)
    (hw : Wide 7 j.1 j.2) : 3/10 ≤ r.interior i j := by
  have hj := r.spec hp hl hu
  exact (r.bounds hp).2.2.2.1.trans
    (r.gain hr hp i j (r.bounds hp).2.2.1 (hj.2.2 hw)
      (hj.2.1 (wide_mono (by decide) hw)).2)

theorem edge_early {a b : ℕ} (hl : 15 ≤ a+b) (hu : a+b < r.cutoff) :
    1/20 ≤ 1-r.z (a,b) := by
  have h := (r.spec hp (a:=a) (b:=b) (by omega) hu).1 hl
  have hx : r.x (a,b) ≤ (r.ceilingX:ℝ)/10^6 := by unfold x; gcongr
  have he := (r.bounds hp).2.2.2.2
  have hh : 0 ≤ (r.l:ℝ) := by exact_mod_cast (r.ok hr).2.2.2.1
  have hq := mul_nonneg (sq_nonneg ((r.l:ℝ)/2)) (p_nn (a+b) b)
  rw [le_sub_comm,z,div_le_iff₀ (by positivity)]
  dsimp only
  linarith only [hx,he,hq]

end Strichartz.Free.Stability.Hermite.Row
