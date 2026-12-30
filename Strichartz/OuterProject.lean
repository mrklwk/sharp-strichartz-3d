module

public import Strichartz.OuterUniform
import all Strichartz.OuterUniform

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The integer calculation gives the original reciprocal inequality. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Outer

variable {u : Plan} {w : Band} {r : Row}

theorem projection (hr : r.check = true) (hv : model w r) (a b : ℕ)
    (hn : 2*r.cutoff ≤ a+b) :
    r.z (a,b) = w.Z (p (a+b) b) := by
  obtain ⟨_,hg,h₁,h₂⟩ := hv
  have hl : (0:ℝ) ≤ r.l := by exact_mod_cast (r.ok hr).2.2.2.1
  have hh := congrArg (Rat.cast (K:=ℝ)) h₁
  have hj := congrArg (Rat.cast (K:=ℝ)) h₂
  push_cast at hh hj
  simp only [Row.z,Row.x,r.constant_from hr (i:=(a,b)) (by dsimp; omega),Band.Z]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linarith only [hh,congrArg (· * (1-p (a+b) b)) hj]

theorem outer (hr : r.check = true) (hv : Valid r u w) (hh : verify r u = true)
    (hf : Strip u r w) : r.Outer := by
  intro a b hn _ _
  have he := from_strip hv hh hf hn (show b ≤ a+b by omega)
  have hc := hv.2.2.2.1
  have hd := hc.1
  have hp := (p_lt (show 3 ≤ a+b by omega) b).le
  have hz : 0 ≤ w.Z (p (a+b) b) := by
    have := sub_nonneg.mpr hp
    unfold Band.Z
    positivity
  have hs := grouped hr hh a b hn
  have ht : 1000 * ((∑ i ∈ box a b, r.reciprocal a b i)/2) ≤ energy u (a+b) b := by
    rw [energy,le_div_iff₀ (by positivity)]
    linarith only [hs]
  rw [projection hr hc a b hn]
  unfold Goal at he
  linarith only [he,mul_le_mul_of_nonneg_left ht hz]

end Strichartz.Free.Stability.Hermite.Outer
