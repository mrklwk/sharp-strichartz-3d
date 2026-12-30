module

public import Strichartz.SharpXVIII
import all Strichartz.SharpXVIII

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact dependence of each term on the two losses of the line input.
The coefficient k in the quadratic estimate is arbitrary. -/
noncomputable section
open MeasureTheory Real
open scoped Classical
namespace Strichartz.Free
open Lens Variational SmoothMax Extract Collision ProductL2

namespace Extract
private theorem period_shift {θ : ℝ} (ht : θ ∈ window) : θ+π ∉ window := by
  intro h
  linarith [ht.1,h.2]


theorem plane_moment (p : PlaneH) (hp : ‖p‖ = 1) :
    Integrable (fun z => 4*‖planeRep p z‖^2 * ‖planeRep p z‖^2) ∧
    (∫ z, 4*‖planeRep p z‖^2 * ‖planeRep p z‖^2) = 1-Stability.D p := by
  let q := p
  letI : Measure.IsAddHaarMeasure (volume : Measure Plane) := by
    unfold Plane
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  have hm : Measurable (fourthField p q) := by
    rw [← pairOsc_sq]
    exact (measurable_pairOsc p q).norm.pow_const (2:ℕ)
  have hi := (plane_projection p q).1
  let u := fun z => 4*‖planeRep p z‖^2 * ‖planeRep q z‖^2
  have hu : Measurable u :=
    (measurable_const.mul ((planeRep_measurable p).norm.pow_const (2:ℕ))).mul
      ((planeRep_measurable q).norm.pow_const (2:ℕ))
  have how (θ : ℝ) (ht : θ ∈ window) (x : Plane) :
      fourthField p q (θ,x) = ((cos θ)⁻¹)^(Module.finrank ℝ Plane+2) *
        (π/2 * u (time θ,(cos θ)⁻¹ • x)) := by
    have hd : Module.finrank ℝ Plane + 2 = 4 := by simp [Plane,Module.finrank_prod]
    simp only [u,fourthField,Strichartz.Space.plane,planeOsc,if_pos ht,planeFirst,norm_mul,
      Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
      sq_abs,hd]
    ring
  have hor (θ : ℝ) (ht : θ ∈ window) (x : Plane) :
      fourthField p q (θ+π,x) = fourthField p q (θ,-x) := by
    simp only [fourthField,Strichartz.Space.plane,planeOsc,if_neg (period_shift ht),
      if_pos ht,add_sub_cancel_right]
  obtain ⟨hiu,he⟩ := Polar.angular_inverse (show 0 < π/2 by positivity) hu hm hi how hor
  rw [show π/(2*(π/2)) = 1 by field_simp,one_mul] at he
  rw [Stability.deficit hp, sub_sub_cancel]
  exact ⟨hiu,he.trans (plane_projection p q).2⟩

theorem product_interpolation {g : PlaneH} {v : LineH} (hg : ‖g‖ = 1) :
    3*J (separatedInput g v) ≤ (1/2)*(1-Stability.D g) + J (separatedInput (lineSquare v) v) := by
  let V := separatedInput (lineSquare v) v
  obtain ⟨iF,eF⟩ := slice_full (separatedInput g v)
  obtain ⟨iV,eV⟩ := slice_full V
  obtain ⟨iP,eP⟩ := plane_moment g hg
  have hP := iP.integral_prod_left
  have hl := iF.const_mul 3
  have hr := hP.const_mul (1/2)
  have hb := integral_mono_ae hl (hr.add iV) (by
    filter_upwards [iP.prod_right_ae] with t ht
    obtain ⟨ig,eg⟩ := plane_unit hg t
    have hc : 0 ≤ Strichartz.mass volume (fun y => lineRep v (t,y)) :=
      integral_nonneg fun _ => by positivity
    change 3 * slice (separatedInput g v) t ≤ _ + slice (separatedInput (lineSquare v) v) t
    rw [slice_product,slice_cube]
    exact young_slice hc ig eg ht)
  rw [integral_add' hr iV,integral_const_mul,integral_const_mul,eF,eV,
    ← integral_prod _ iP] at hb
  erw [eP] at hb
  exact hb

theorem sharper_K : 232379/1000000 ≤ value J := by
  apply le_trans _ gaussian_le_value
  apply (sq_le_sq₀ (by norm_num) constant_pos.le).mp
  rw [constant,mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3/5),
    show (3/2:ℝ)*↑(2:ℕ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  norm_num

end Extract

namespace Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem cube_gap : J d.lineCube = (1-d.gap₁₀)*value J := by
  unfold gap₁₀ P₁₀
  rw [sub_sub_cancel,integral_div,(slice_full _).2,div_mul_cancel₀ _ law.value_pos.ne']

theorem product_gaps :
    J d.G ≤ (1/3+71722/100000*d.headPlane-d.gap₁₀/3)*value J := by
  have h := product_interpolation (v := d.v o₁) (d.plane.norm_eq_one o₁)
  rw [Stability.deficit_head, sub_sub_cancel] at h
  change 3*J d.G ≤ (1/2)*d.headPlane + J d.lineCube at h
  rw [d.cube_gap] at h
  have hn : 0 ≤ d.headPlane := d.X_nonneg _ _
  linarith only [h, hn, mul_le_mul_of_nonneg_right sharper_K hn]

theorem square_gap :
    Stability.D (lineSquare (d.v o₁)) ≤ 1-4*value J*(1-d.gap₁₀) := by
  have hg : ‖lineSquare (d.v o₁)‖ = 1 := by rw [lineSquare_norm,d.line.norm_eq_one,one_mul]
  have h := product_interpolation (v := d.v o₁) hg
  change 3*J d.lineCube ≤ (1/2)*(1-Stability.D (lineSquare (d.v o₁))) + J d.lineCube at h
  linarith only [h,d.cube_gap]

variable [Nonempty ι]
private theorem arc_weighted_tail :
    HasSum (fun i => (d.a (.inr i) / d.first)^2 * d.X o₁ (.inr i))
      (d.t^2 * d.mixedPlane) := by
  have hs : HasSum (fun i => d.a (.inr i)^2 * d.X o₁ (.inr i))
      (d.planeAvg o₁ - d.first^2 * d.headPlane) :=
    Svd.split_sum (Equiv.refl (Unit ⊕ ι)) (d.planeAvg_sum o₁)
  have ht : 0 < d.t^2 := pow_pos (div_pos d.tail_pos d.first_pos) _
  have hf := d.first_pos
  have he : d.t^2*d.mixedPlane = (d.planeAvg o₁-d.first^2*d.headPlane)/d.first^2 := by
    rw [mixedPlane,mul_div_cancel₀ _ ht.ne',headRatio]
    field_simp
  rw [he]
  refine (hs.div_const (d.first^2)).congr_fun fun i => ?_
  rw [div_pow,div_mul_eq_mul_div]

private theorem arc_vector_tail :
    HasSum (fun i => ((d.a (.inr i) / d.first:ℝ):ℂ) •
      separatedInput (d.g (.inr i)) (d.v (.inr i))) (d.t • d.R) := by
  have he : d.t * d.tail⁻¹ = d.first⁻¹ := by
    have ht := d.tail_pos
    have hf := d.first_pos
    unfold t
    field_simp
  rw [R,smul_smul,he]
  refine (d.tail_series.const_smul d.first⁻¹).congr_fun fun i => ?_
  rw [Complex.coe_smul,Complex.coe_smul,div_eq_mul_inv,mul_comm]
  exact mul_smul (d.first⁻¹:ℝ) (d.a (.inr i)) (separatedInput (d.g (.inr i)) (d.v (.inr i)))

theorem gap_series (k : ℝ) :
    ∃ c : Unit ⊕ ι → ℝ, Summable (fun i => c i^2) ∧
      HasSum (fun i => (c i:ℂ) • separatedInput (d.g i) (d.v i)) (k • d.G + d.t • d.R) ∧
      HasSum (fun i => c i^2 * d.X o₁ i) (k^2*d.headPlane+d.t^2*d.mixedPlane) ∧
      HasSum (fun i => c i^2 * (if i = o₁ then 1-d.gap₆ else (1/3:ℝ))) (k^2*(1-d.gap₆)+d.t^2/3) := by
  let c : Unit ⊕ ι → ℝ := Sum.elim (fun _ => k) (fun i => d.a (.inr i) / d.first)
  have hm : HasSum (fun i => c (.inr i)^2) (d.t^2) := by
    rw [d.tail_ratio_sq]
    exact (d.tail_mass.div_const (d.first^2)).congr_fun fun _ => div_pow _ _ _
  refine ⟨c,Summable.sum _ (hasSum_unique _).summable hm.summable,?_,?_,?_⟩
  · apply HasSum.sum
    · simp only [Function.comp_def,c,Sum.elim_inl,Complex.coe_smul]
      exact hasSum_unique _
    · exact d.arc_vector_tail
  · exact HasSum.sum (hasSum_unique _) d.arc_weighted_tail
  · apply HasSum.sum
    · refine (hasSum_unique (fun _ : Unit => k^2*(1-d.gap₆))).congr_fun ?_
      rintro ⟨⟩
      simp only [Function.comp_apply,c,Sum.elim_inl,if_true]
    · refine (hm.div_const 3).congr_fun fun i => ?_
      simp only [Function.comp_apply,Sum.inr_ne_inl,if_false,div_eq_mul_inv,one_mul]


variable [Countable ι] {c : Unit ⊕ ι → ℝ} {W : H} {s : ℝ}
  (hc : Summable fun i => c i^2)
  (hs : HasSum (fun i => (c i:ℂ) • separatedInput (d.g i) (d.v i)) W)
omit [Nonempty ι] in
include hc hs in
theorem corrected_line (h : HasSum (fun i => c i^2*(if i = o₁ then 1-d.gap₆ else (1/3:ℝ))) s) :
    Integrable (fun z => d.lineDensity (z.1,z.2.2) * ‖U W z‖^2) ∧
    (∫ z, d.lineDensity (z.1,z.2.2) * ‖U W z‖^2) ≤ s := by
  let P := fun z : ℝ × ℝ × Plane => U W (z.1,z.2.2,z.2.1)
  have hP : Measurable P := (measurable_U W).comp
    (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))
  have hψ : Measurable d.lineDensity :=
    measurable_const.mul ((lineRep_measurable _).norm.pow_const (4:ℕ))
  have hf : ∀ᵐ θ ∂volume, Integrable (fun p => ‖P (θ,p)‖^2)
      ((volume : Measure ℝ).prod (volume : Measure Plane)) := by
    filter_upwards [free_spatial_finite W] with θ hθ
    exact Measure.measurePreserving_swap.integrable_comp_of_integrable hθ
  have hm := Space.integrate_section_le (modes := fun i t y => lineRep (d.v i) (t,y))
    (w := fun i => c i^2) (b := fun i => if i = o₁ then 1-d.gap₆ else (1/3:ℝ))
    hψ (fun z => by unfold lineDensity; positivity) hP hf (fun _ => sq_nonneg _)
    (d.free_line_marginal hc hs) (fun i => (d.free_sixth i).1) (fun i => by
      by_cases hi : i = o₁
      · subst i
        simp only [if_true,gap₆,sub_sub_cancel]
        erw [integral_prod _ (d.free_sixth o₁).1]
        exact le_rfl
      · simpa only [if_neg hi,lineDensity,Measure.volume_eq_prod,Prod.mk.eta] using (d.free_sixth i).2) h
  let e := MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.prodComm (α := Plane) (β := ℝ))
  have hp : MeasurePreserving e volume (volume.prod (volume.prod volume)) :=
    (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  exact ⟨hp.integrable_comp_of_integrable hm.1,(hp.integral_comp' _).trans_le hm.2⟩


theorem quadratic_gaps (k : ℝ) :
    (∫ z, ‖U d.G z‖^(4/3 : ℝ) * ‖k • U d.G z + d.t • U d.R z‖^2) ≤
    value J * (112867/300000) *
      (2*(k^2*d.headPlane+d.t^2*d.mixedPlane)+(k^2*(1-d.gap₆)+d.t^2/3)) := by
  let W := k • d.G + d.t • d.R
  obtain ⟨r,hr,hw,hp,hl⟩ := d.gap_series k
  obtain ⟨ix,hx⟩ := d.plane_weighted hr hw hp
  obtain ⟨iy,hy⟩ := d.corrected_line hr hw hl
  have h := quadratic_from_moments (G := d.G) (W := W)
    (X := fun z => d.planeDensity (z.1,z.2.1)) (Y := fun z => d.lineDensity (z.1,z.2.2))
    d.product_young ix iy hx hy
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [linear_U k d.t d.G d.R] with z hz
  dsimp only [W]
  rw [hz]

end Decomposition
end Strichartz.Free
