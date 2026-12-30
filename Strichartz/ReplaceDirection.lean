module

public import Strichartz.ReplaceNearest
import all Strichartz.ReplaceNearest
public import Strichartz.ReplaceTests
import all Strichartz.ReplaceTests

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact direction in the signed inequality after replacing the line factor. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Strichartz.Free.Decomposition
open Gauss Lens Variational SmoothMax
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} {p : LineH}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

def replaced (p : LineH) := separatedInput (d.g o₁) p
def mag (p : LineH) := (d.first*d.lineHit p)⁻¹
def ratio (p : LineH) := d.miss p/d.lineHit p^2

theorem replace_pair (hp : d.BestLine a p) :
    ⟪F,d.replaced p⟫_ℝ = d.first*d.lineHit p := by
  classical
  have hc : ⟪F,d.replaced p⟫_ℂ = ↑(d.first*d.lineHit p) := by
    have h := d.series
    unfold HasSum at h
    have ht := Tendsto.inner (𝕜 := ℂ) h (tendsto_const_nhds (x := d.replaced p))
    have he (j : Unit ⊕ ι) :
        ⟪(d.a j:ℂ) • separatedInput (d.g j) (d.v j),d.replaced p⟫_ℂ =
          if j = o₁ then ↑(d.first*d.lineHit p) else 0 := by
      rw [replaced,inner_smul_left,factor_inner,orthonormal_iff_ite.mp d.plane]
      by_cases hj : j = o₁
      · subst j
        simp [hp.2.1,first]
      simp [hj]
    simp only [sum_inner,he] at ht
    exact tendsto_nhds_unique ht (hasSum_ite_eq o₁ _)
  have h := norm_sub_sq (𝕜 := ℂ) F (d.replaced p)
  rw [hc] at h
  change ‖F - d.replaced p‖ ^ 2 = ‖F‖ ^ 2 - 2 * (d.first*d.lineHit p) + ‖d.replaced p‖ ^ 2 at h
  linarith only [h,norm_sub_sq_real F (d.replaced p)]

theorem replace_product (hp : Width a p) (hd : 29/200 ≤ 1-d.headPlane) :
    J (d.replaced p) ≤ 947/1000*value J := by
  have hu : ‖separatedInput (lineSquare p) p‖ = 1 := by
    rw [factor_norm,lineSquare_norm,hp.1,one_mul,one_mul]
  have h := Extract.product_interpolation (v := p) (d.plane.norm_eq_one o₁)
  rw [Stability.deficit_head] at h
  unfold replaced
  linarith only [hd,h,law.le_value hu,Extract.sharper_K]

theorem lineHit_pos (hu : d.miss p < 1) : 0 < d.lineHit p := by
  unfold miss at hu
  exact lt_of_le_of_ne (norm_nonneg _) (fun he => by rw [← he] at hu; norm_num at hu)

theorem ratio_le {u : ℝ} (hm : d.miss p ≤ u) (hu : u < 1) :
    d.ratio p ≤ u/(1-u) := by
  have hh := d.lineHit_pos (hm.trans_lt hu)
  rw [ratio,div_le_div_iff₀ (by positivity) (by linarith)]
  unfold miss at *
  linarith only [hm]

open Schmidt.Replace in
theorem mag_sq (hu : d.miss p < 1) : d.mag p ^2 = W d.t (d.ratio p) := by
  have hh := d.lineHit_pos hu
  have he : 1 + d.ratio p = (d.lineHit p)⁻¹^2 := by
    unfold ratio miss
    field_simp
    ring
  rw [mag,mul_inv,mul_pow,d.first_scale,W,he]

def replaceCost (p : LineH) :=
  square volume (U F) (U (d.replaced p)) (d.mag p) Schmidt.Replace.a / value J

variable [Countable ι] [Nonempty ι] {n : ℕ}

open Schmidt.Replace in
theorem replace_lower (h : LateMaximum n F) (hp : d.BestLine a p)
    (hd : 29/200 ≤ 1-d.headPlane) (hu : d.miss p ≤ 41/1000) :
    ∃ y : ℝ, 0 < y ∧ y^3 = W d.t (d.ratio p) ∧
    999999/1000000*y*C < d.replaceCost p+947/1000*β*(W d.t (d.ratio p))^2 := by
  have hu₁ : d.miss p < 1 := by linarith only [hu]
  have hf := d.first_pos
  have hh := d.lineHit_pos hu₁
  have hc : 0 < d.mag p := by unfold mag; positivity
  have he := d.mag_sq hu₁
  have ht := (d.leader h).2.le
  have ht₀ : 0 < d.t := div_pos d.tail_pos d.first_pos
  have hc' : d.mag p ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [he,W]
    have hr := d.ratio_le hu (by norm_num)
    have hr' := mul_le_mul_of_nonneg_left hr (show 0 ≤ Schmidt.w d.t by unfold Schmidt.w; positivity)
    unfold Schmidt.w at *
    linarith only [hr',pow_le_pow_left₀ ht₀.le ht 2]
  let y := (d.mag p^2)^((3:ℝ)⁻¹)
  have hy : 0 < y := Real.rpow_pos_of_pos (by positivity) _
  have hy' : y^3 = d.mag p^2 := by
    simpa [y] using Real.rpow_inv_natCast_pow (n:=3) (sq_nonneg (d.mag p)) (by decide)
  refine ⟨y,hy,hy'.trans he,?_⟩
  have h₁ : ‖d.replaced p‖ = 1 := by rw [replaced,factor_norm,d.plane.norm_eq_one,hp.1.1,one_mul]
  have hm := signed_margin d.unit h.2.2.2.2 h₁ Schmidt.Replace.support (by norm_num [C])
    (by norm_num [C,σ,Schmidt.Replace.a,β]) hc.le hc' hy hy'
    (by rw [d.replace_pair hp,mag,inv_mul_cancel₀ (by positivity)])
  have hb := mul_le_mul_of_nonneg_left (d.replace_product hp.1 hd)
    (show 0 ≤ β*(d.mag p^2)^2 by unfold β; positivity)
  apply lt_of_mul_lt_mul_right _ law.value_pos.le
  rw [add_mul,replaceCost,div_mul_cancel₀ _ law.value_pos.ne',← he]
  linarith only [hm,hb]

end Strichartz.Free.Decomposition
