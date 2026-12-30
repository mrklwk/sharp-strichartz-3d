module

public import Strichartz.RadialAssembly30TimeAtoms
import all Strichartz.RadialAssembly30TimeAtoms

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section
open Real
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.TimeCertificate
open TwoArcs ArcBounds
variable (c : TimeCertificate)

theorem sound (hc : c.check=true)
    (hsupport : Strichartz.SupportingLine c.row.real.a c.row.real.β
      ((1-c.row.real.a)^2+c.row.real.β) ((4-14*c.row.real.a+10*(c.row.real.a^2+c.row.real.β))/3))
    {t y : ℝ} (hl : (c.lower:ℝ)≤t) (hu : t≤c.upper) (hy : 0≤y) (hey : y^3=1+t^2) :
    (c.row.real.data t).Admissible t ∧
    Checks t (ArcBounds.intercept (c.lineProfile hc) (c.planeProfile hc) c.upper
      ((c.row.real.data t).base t y) ((c.row.real.data t).amp t)
      ((c.k:ℝ)*sumLimit c.upper-c.EL-c.EP))
      (planarCoeff (c.planeProfile hc) c.upper ((c.row.real.data t).plane t) ((c.row.real.data t).amp t))
      ((c.row.real.data t).mixed t) ∧
    Checks t (ArcBounds.intercept (c.lineProfile hc) (c.planeProfile hc) c.upper
      ((c.row.real.data t).base t y) ((c.row.real.data t).amp t)
      ((c.k:ℝ)*sumLimit c.upper-c.EL-c.EP)-
      lineCoeff (c.lineProfile hc) ((c.row.real.data t).sixth t) ((c.row.real.data t).tenth t)
        ((c.row.real.data t).amp t)*(104/1000))
      (planarCoeff (c.planeProfile hc) c.upper ((c.row.real.data t).plane t) ((c.row.real.data t).amp t))
      ((c.row.real.data t).mixed t) := by
  obtain ⟨hn,hline,hplane,hsum,hradius,hH,hzero,hedge⟩ := c.checks hc
  rcases hn with ⟨ht0,ht01,ht1,ha,hβ,hj,hp,hq₀,hq,_,_,_,_,_,hk,_⟩
  have ht0' : (0:ℝ)≤c.lower := by exact_mod_cast ht0
  have ht01' : (c.lower:ℝ)<c.upper := by exact_mod_cast ht01
  have ht1' : (c.upper:ℝ)≤281/500 := by
    have hh : (c.upper:ℝ)≤((281/500:ℚ):ℝ) := Rat.cast_le.mpr ht1
    norm_num at hh ⊢
    exact hh
  have hd : (0:ℝ)<c.halfWidth := by unfold halfWidth; push_cast; linarith
  have hmid : (c.midpoint:ℝ)=((c.lower:ℝ)+(c.upper:ℝ))/2 := by simp [midpoint]
  have hwidth : (c.halfWidth:ℝ)=((c.upper:ℝ)-(c.lower:ℝ))/2 := by simp [halfWidth]
  let u := (t-(c.midpoint:ℝ))/(c.halfWidth:ℝ)
  have hu' : |u|≤1 := by
    apply RadialPolynomial30.recentered_abs_le hd
    · rw [hmid,hwidth]; linarith
    · rw [hmid,hwidth]; linarith
  have he : (c.midpoint:ℝ)+(c.halfWidth:ℝ)*u=t := by dsimp [u]; field_simp; ring
  have ht : 0≤t := ht0'.trans hl
  have htu : t≤281/500 := hu.trans ht1'
  have hmid0 : (0:ℝ)≤c.midpoint := by rw [hmid]; linarith
  have hmid1 : (c.midpoint:ℝ)≤1 := by rw [hmid]; linarith
  have hC : 0≤(1-c.row.real.a)^2+c.row.real.β :=
    add_nonneg (sq_nonneg _) (by dsimp only [RationalTimeRow.real]; exact_mod_cast hβ)
  have hvalid := TimeExpr.admissible_sound c.row.real c.midpoint c.halfWidth c.root c.k
    (sumLimit c.upper) ((c.lineProfile hc).I 0 lineMax)
    ((c.planeProfile hc).I (planeMin c.upper) planeMax)
    ((c.lineProfile hc).J 0 lineMax) ((c.planeProfile hc).J (planeMin c.upper) planeMax) c.EL c.EP
    (c.atoms_sound hc) c.row.real_valid hsupport
    (by dsimp only [RationalTimeRow.real]; exact_mod_cast ha) (by dsimp only [RationalTimeRow.real]; exact_mod_cast hβ) (by dsimp only [RationalTimeRow.real]; exact_mod_cast hj)
    (by dsimp only [RationalTimeRow.real]; exact_mod_cast hp) (by dsimp only [RationalTimeRow.real]; exact_mod_cast hq₀) (by dsimp only [RationalTimeRow.real]; exact_mod_cast hq)
    hradius hH hu' (by rw [he];exact ht)
  rw [he] at hvalid
  have hchecks := TimeExpr.endpoints_sound c.row.real c.midpoint c.halfWidth c.root c.k
    (sumLimit c.upper) ((c.lineProfile hc).I 0 lineMax)
    ((c.planeProfile hc).I (planeMin c.upper) planeMax)
    ((c.lineProfile hc).J 0 lineMax) ((c.planeProfile hc).J (planeMin c.upper) planeMax) c.EL c.EP
    (c.atoms_sound hc) hzero hedge hu'
  rw [he] at hchecks
  have hA : 0≤c.row.real.amp t := by rw [←TwoArcs.TimeRow.data_amp];exact hvalid.amp
  exact ⟨hvalid,c.row.real.endpoint_checks_from_bounds (c.lineProfile hc) (c.planeProfile hc)
    hC hA ht htu hmid0 hmid1 (positiveCubeRoot_pos _) (positiveCubeRoot_cube _) hy hey
    (by exact_mod_cast hk) le_rfl le_rfl le_rfl le_rfl le_rfl hchecks.1 hchecks.2⟩

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.TimeCertificate
