module

public import Strichartz.ZonalFinish
import all Strichartz.ZonalFinish
public import Strichartz.PacketPolynomialLimit
import all Strichartz.PacketPolynomialLimit

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The mixed Gaussian estimate for every residual mass

The spectral estimate applies to every positive cutoff mass. A nonzero
packet has eventually positive cutoff mass, so the three moment limits
give the estimate without restricting the size of the packet. -/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace Strichartz.Free.Gauss
open Lens

namespace PolynomialTest
open Tensor PacketCancel

private theorem positive_kernel (h : LowTests) {a : ℝ} (ha : 0 < a)
    (b : ℝ) (p q : R3) {γ : ℂ} (hγ : ‖γ‖ = 1) (S : Finset R3) (d : R3 → ℂ)
    (ht : TangentZero (wave ha b p q γ) (packetSum ha b p q γ S d))
    (hc : Curvature (wave ha b p q γ) (packetSum ha b p q γ S d))
    (hm : 0 < kernelGram S d) : KernelBound S d := by
  refine ⟨kernel_quadratic ha b p q γ hγ S d ht,?_⟩
  let z := weight d
  have hp : column S z ≤ 3/5 := Frame.packet_column ha b p q hγ S d ht hc
  obtain ⟨hr,hi⟩ := packet_cancel_real ha b p q hγ S d ht
  have h₁ : Cancel S (fun x => (z x).re) := (re_weight d).symm ▸
    (show Cancel S (realArray d) from hr)
  have h₂ : Cancel S (fun x => (z x).im) := (im_weight d).symm ▸
    (show Cancel S (imagArray d) from hi)
  have hm' : Tendsto (mass S z) atTop (𝓝 (kernelGram S d)) := mass_limit S d
  have hL := ((hm'.sqrt.const_mul (9/8)).mul (second_limit S d)).add
    ((cubic_limit S d).abs.const_mul (172/1000))
  have hR := (hm'.sqrt.mul ((hm'.const_mul (4459/10000)).add_const
    (86/1000*(3/5)))).mul_const constant
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [eventually_ge_atTop 5,hm'.eventually (lt_mem_nhds hm)] with n hn hn'
  have hb := all_cutoffs h S z n hn h₁ h₂ hn'
  have hs := spectral_blocks S z n (by omega) h₁ h₂ hn' hb
  exact (hs.valid hn'.le hp).scale hn'.le

theorem packetTests_of_low (h : LowTests) : PacketTests := by
  intro g v hm ht hc
  by_cases hv : v = 0
  · subst v
    have hzero : tri g 0 = 0 := by
      unfold tri third
      apply integral_eq_zero_of_ae
      filter_upwards [hm.gaussian.nonzero_ae] with z hz
      simp [rel,div_self hz]
    refine ⟨quadratic hm.gaussian ht,?_⟩
    simp [hzero]
  obtain ⟨a,b,p,q,γ,ha,hγ,rfl,hv'⟩ := hm
  obtain ⟨S,d,rfl⟩ := exists_packetSum ha b p q hv'
  apply (kernel_equiv ha b p q hγ S d).mpr
  refine positive_kernel h ha b p q hγ S d ht hc ?_
  rw [← packetSum_norm ha b p q hγ S d]
  exact sq_pos_of_pos (norm_pos_iff.mpr hv)

end PolynomialTest

/-- There is no upper or lower restriction on the residual norm here. -/
theorem all_mass_of_low (h : PolynomialTest.LowTests) {g v : H} (hg : Gaussian g)
    (ht : TangentZero g v) (hc : Curvature g v) : Bounds g v :=
  (PolynomialTest.packetTests_of_low h).extend hg ht hc

end Strichartz.Free.Gauss
