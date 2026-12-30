module

public import Strichartz.ArcJoint
import all Strichartz.ArcJoint

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Eliminate the planar deficit and the cross term by linear combinations
of the three inequalities for x. All endpoint tests are polynomials. -/
noncomputable section
namespace Strichartz.Schmidt.Joint
open Free

set_option maxHeartbeats 2000000

theorem low_support : SupportingLine (11/100) (2107/100000) (81317/100000)
    ((4-14*(11/100)+10*(3317/100000))/3) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro s hs
  have h (i : ℕ) := mul_nonneg (sq_nonneg (s-1)) (mul_nonneg
    (sq_nonneg (s-11859/10000)) (pow_nonneg hs i))
  linarith only [h 0,h 1,h 2,h 3,h 4,h 5,h 6,sq_nonneg (s-1),
    mul_nonneg (sq_nonneg (s-1)) hs]

def B (a β t k q : ℝ) :=
  Q a β t k * (71722/100000) + 112867/300000*(A a t k*q*(3397/1000)+2*k^2)
def X (a t k q : ℝ) := 112867/300000*(A a t k*q*(516/10000)+2*t^2)
def base (a β C t k q V δ : ℝ) := loss a β C t k 0 0 V δ q q 0

def Enough (t M B X L : ℝ) :=
  ∀ D x : ℝ, L ≤ D → x ≤ 1/2 → 2*t^2*(1+t^2)*x ≤ D+3/2*t^4 →
    9*t^2*x ≤ 7*D → M-B*D+X*x ≤ 0

variable {t M b x L : ℝ}
theorem half (hb : 0 ≤ b) (hx : 0 ≤ x) (h : M-b*L+x/2 ≤ 0) : Enough t M b x L := by
  intro D y hd hy _ _
  linarith only [h,mul_le_mul_of_nonneg_left hd hb,mul_le_mul_of_nonneg_left hy hx]

theorem planar (ht : 0 < t) (hx : 0 ≤ x) (hm : x ≤ 2*t^2*(1+t^2)*b)
    (h : 2*t^2*(1+t^2)*(M-b*L)+x*(L+3/2*t^4) ≤ 0) : Enough t M b x L := by
  intro D y hd _ hy _
  apply nonpos_of_mul_nonpos_right _ (show 0 < 2*t^2*(1+t^2) by positivity)
  linarith only [h,mul_le_mul_of_nonneg_left hy hx,
    mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hd)]

theorem meet (ht : 0 < t) (hm : x ≤ 2*t^2*(1+t^2)*b) (hu : 9*t^2*b ≤ 7*x)
    (h : (10+28*t^2)*M-b*(27*t^4)+x*21*t^2 ≤ 0) : Enough t M b x L := by
  intro D y _ _ hy hz
  apply nonpos_of_mul_nonpos_right _ (show 0 < t^2*(10+28*t^2) by positivity)
  linarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hm),mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) h]

structure Cert (a β C t k q V δ L : ℝ) : Prop where
  first : 0 ≤ A a t k
  second : 0 ≤ Q a β t k
  bound : Enough t (base a β C t k q V δ) (B a β t k q) (X a t k q) L

theorem Cert.exclude {a β C t k q V δ L σ : ℝ}
    (hc : Cert a β C t k q V δ L)
    (hs : SupportingLine a β C σ) (hC : 0 < C) (hs' : 3*σ ≤ 10*C) (hq : 0 < q)
    {F : Free.H} {ι : Type} [Countable ι] [Nonempty ι] (d : Decomposition F ι) {n : ℕ}
    (h : LateMaximum n F) (he : t = d.t) (hm : d.MixedLimit) (hl : L ≤ 1-d.headPlane)
    (hv : V ≤ d.gap₆) (hd : δ ≤ d.gap₁₀) : False := by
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
  linarith only [hu,h₄,mul_le_mul_of_nonneg_left hd hb,
    mul_le_mul_of_nonneg_left hd (mul_nonneg ha hq'),
    mul_le_mul_of_nonneg_left hv (mul_nonneg ha hq'),
    mul_le_mul_of_nonneg_left hv (sq_nonneg k)]

end Strichartz.Schmidt.Joint
