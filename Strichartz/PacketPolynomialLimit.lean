module

public import Strichartz.PacketGainLimit
import all Strichartz.PacketGainLimit

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Removing the cutoff with no loss in the sharp constant -/
noncomputable section
open Real Finset Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.PolynomialTest
open Tensor PacketCancel Lens

theorem Valid.scale {m Q B : ℝ} (h : Valid m Q B) (hm : 0 ≤ m) :
    9/8*√m*(constant*Q) + 172/1000*|constant*B| ≤
    √m*(4459/10000*m+86/1000*(3/5))*constant := by
  rw [abs_mul,abs_of_pos constant_pos]
  linarith only [mul_le_mul_of_nonneg_right (h.le hm) constant_pos.le]

theorem Tests.joint (h : Tests) : JointTests := by
  intro a ha b p q γ hγ S d g v m ht hc hm
  have hp := Frame.packet_column ha b p q hγ S d ht hc
  obtain ⟨hr,hi⟩ := packet_cancel_real ha b p q hγ S d ht
  let z := weight d
  have h₁ : Cancel S (fun x => (z x).re) := (re_weight d).symm ▸
    (show Cancel S (realArray d) from hr)
  have h₂ : Cancel S (fun x => (z x).im) := (im_weight d).symm ▸
    (show Cancel S (imagArray d) from hi)
  have hm' : Tendsto (mass S z) atTop (𝓝 m) := mass_limit S d
  have hL := ((hm'.sqrt.const_mul (9/8)).mul (second_limit S d)).add
    ((cubic_limit S d).abs.const_mul (172/1000))
  have hR := (hm'.sqrt.mul ((hm'.const_mul (4459/10000)).add_const
    (86/1000*(3/5)))).mul_const constant
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [eventually_ge_atTop 4,hm'.eventually (lt_mem_nhds hm.1),
    hm'.eventually (gt_mem_nhds hm.2)] with n hn hlo hhi
  have hv : Valid (mass S z n) (second S z n) (cubic S z n) :=
    ⟨(remainder_positive S z n hn h₁ h₂ hp).le,h S z n hn h₁ h₂ hp ⟨hlo,hhi⟩⟩
  exact hv.scale (le_trans (by norm_num) hlo.le)

end Strichartz.Free.Gauss.PolynomialTest
