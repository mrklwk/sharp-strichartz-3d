module

public import Strichartz.ArcJointSigns
import all Strichartz.ArcJointSigns

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A supporting inequality which keeps the joint lower bound on the
two deficits of the leading line factor. -/
noncomputable section
namespace Strichartz.Schmidt.Joint
open Free
set_option maxHeartbeats 2500000

def Rate (a β t k q : ℝ) :=
  32/25 * (Q a β t k / 3 + 112867/300000 * A a t k * Center.lineRate q *
    (9987/10000) * (805/1000)) ≤
  112867/300000 * (A a t k * Center.lineRate q * (7047/10000) + k^2)

theorem Cert.exclude_rate {a β C t k q δ L σ : ℝ}
    (hc : Cert a β C t k q 0 δ L)
    (hs : SupportingLine a β C σ) (hC : 0 < C) (hs' : 3*σ ≤ 10*C) (hq : 0 < q)
    {F : Free.H} {ι : Type} [Countable ι] [Nonempty ι] (d : Decomposition F ι) {n : ℕ}
    (h : LateMaximum n F) (he : t = d.t) (hm : d.MixedLimit) (hl : L ≤ 1-d.headPlane)
    (hr : Rate a β d.t k q) (hd : δ ≤ d.gap₁₀ + 32/25*d.gap₆) : False := by
  subst t
  have ha := hc.first
  have hb := hc.second
  have hu := d.joint_arc h hs hC hs' ha hb hq le_rfl (I:=∅) MeasurableSet.empty
  simp only [Decomposition.planeSaving,Decomposition.lineSaving,sub_self,zero_mul,add_zero] at hu
  have ht : 0 < d.t := div_pos d.tail_pos d.first_pos
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hm
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp h₂
  have h₄ := hc.bound _ _ hl h₁ (by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp h₂) (by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp h₃)
  have hq' : 0 ≤ Center.lineRate q := sq_nonneg _
  unfold base B X loss at h₄
  unfold loss at hu
  unfold Rate at hr
  linarith only [hu,h₄,mul_le_mul_of_nonneg_left hd hb,
    mul_le_mul_of_nonneg_left hd (mul_nonneg ha hq'),
    mul_le_mul_of_nonneg_right hr d.gap₆_nonneg]

end Strichartz.Schmidt.Joint
