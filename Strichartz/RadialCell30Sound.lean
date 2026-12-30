module

public import Strichartz.RadialCell30Certificate
import all Strichartz.RadialCell30Certificate
public import Strichartz.RadialAssembly30TimeSound
import all Strichartz.RadialAssembly30TimeSound

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A checked finite leaf produces the actual scalar witness required
by the physical radial proof. -/
noncomputable section
open Real
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CellCertificate
open RadialWitness ArcBounds

theorem sound (c : CellCertificate) (hc : c.Valid) {t x : ℝ}
    (ht : (c.time.lower:ℝ)≤t) (htu : t≤c.time.upper)
    (hx : (c.arc.x:ℝ)≤x) (hxu : x≤c.geometry.upper) :
    Nonempty (ScalarBoxWitness t x) := by
  obtain ⟨y,hy,hey⟩ := cube_root_exists (by positivity : (0:ℝ)<1+t^2)
  have hs := c.time.sound hc.time (c.support hc) ht htu hy.le hey
  have hnum := (c.time.checks hc.time).1
  obtain ⟨_,_,hupper,_,_,_,_,hq₀,hq,rest⟩ := hnum
  obtain ⟨h₀,_,_,hz,hz1,hηL,hηP,rest⟩ := hc.range
  obtain ⟨_,_,_,_,_,_,hLC,hLN,hPC,hPN,hk,hEL,hEP⟩ := hc.weights
  have hw := c.geometry.real_weights c.norm c.time hc.weights
  have hpl := c.geometry.plane_mem c.norm c.arc hc.range hx hxu
  have hli := c.geometry.line_mem c.norm c.arc hc.range hx hxu
  have hLC' := c.norm.line_C_lower c.arc hc.arc hc.norm hli
  have hPC' := c.norm.plane_C_lower c.arc hc.arc hc.norm hpl
  have hLN' := c.norm.line_upper c.arc hc.arc hc.norm hli
  have hPN' := c.norm.plane_upper c.arc hc.arc hc.norm hpl
  have hEL' := c.norm.line_E_lower c.arc hc.arc hc.norm
  have hEP' := c.norm.plane_E_lower c.arc hc.arc hc.norm
  rw [hw.1] at hPC' hPN'
  rw [hw.2.1,hw.2.2.1,hw.2.2.2.1] at hLC' hLN'
  rw [hw.2.2.2.2.1] at hEP'
  rw [hw.2.2.2.2.2] at hEL'
  rw [hk,hEL,hEP] at hs
  have hcv := c.time.row.real_valid
  have hn : (0:ℝ)≤c.norm.k := by exact_mod_cast hc.norm.2.2.2.2.1
  refine ⟨{
    c := c.time.row.real.data t
    L := c.time.lineProfile hc.time
    P := c.time.planeProfile hc.time
    x₀ := c.arc.x
    z := c.geometry.z
    ηL := c.geometry.ηL
    ηP := c.geometry.ηP
    k := c.norm.k
    t₁ := c.time.upper
    y := y
    EL := c.norm.lineE
    EP := c.norm.planeE
    admissible := hs.1
    row := c.time.row.data_match t
    c₁_nonneg := hcv.c₁_pos.le
    c₃_nonneg := hcv.c₃_pos.le
    c₄_nonneg := mul_nonneg hcv.c₄_nonneg (by norm_num)
    q₀_pos := by
      change (0:ℝ)<(c.time.row.q₀:ℝ)
      exact_mod_cast hq₀
    q_order := by
      change (c.time.row.q₀:ℝ)≤(c.time.row.q₁:ℝ)
      exact_mod_cast hq
    x₀_nonneg := by exact_mod_cast h₀
    x₀_le := hx
    z_nonneg := by exact_mod_cast hz
    z_le := by exact_mod_cast hz1.le
    ηL_nonneg := by exact_mod_cast hηL
    ηP_nonneg := by exact_mod_cast hηP
    k_nonneg := hn
    t_le := htu
    t₁_lt := by
      have hh : (c.time.upper:ℝ)≤(281/500:ℝ) := by
        have hh := (Rat.cast_le (K := ℝ)).mpr hupper
        norm_num at hh
        exact hh
      linarith
    y_pos := hy
    y_cube := hey
    line_C := ?_
    line_N := ?_
    plane_C := ?_
    plane_N := ?_
    line_E := ?_
    plane_E := ?_
    zero_checks := hs.2.1
    edge_checks := hs.2.2
  }⟩
  · change (c.time.line.C:ℝ)≤_
    rw [hLC]
    convert hLC' using 1 <;>
      dsimp [TwoArcs.TimeRow.data,TwoArcs.fromParameters,RationalTimeRow.real,tableAngle,RadialScalar30.angle] <;> ring
  · change _≤(c.time.line.N:ℝ)^2
    rw [hLN]
    exact hLN'
  · change (c.time.plane.C:ℝ)≤_
    rw [hPC]
    convert hPC' using 1 <;>
      dsimp [TwoArcs.TimeRow.data,TwoArcs.fromParameters,RationalTimeRow.real,tableAngle,RadialScalar30.angle] <;>
      simp only [neg_mul,neg_sq] <;> ring
  · change _≤(c.time.plane.N:ℝ)^2
    rw [hPN]
    simpa only [neg_mul] using! hPN'
  · convert hEL' using 1 <;>
      dsimp [TwoArcs.TimeRow.data,TwoArcs.fromParameters,RationalTimeRow.real,tableAngle,RadialScalar30.angle] <;> ring
  · convert hEP' using 1 <;>
      dsimp [TwoArcs.TimeRow.data,TwoArcs.fromParameters,RationalTimeRow.real,tableAngle,RadialScalar30.angle] <;> ring

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CellCertificate
