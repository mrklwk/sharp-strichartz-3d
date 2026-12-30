module

public import Strichartz.SmoothSectionFinite
import all Strichartz.SmoothSectionFinite
public import Strichartz.SectionSlab
import all Strichartz.SectionSlab
public import Strichartz.SectionSets
import all Strichartz.SectionSets

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Weighted marginal bounds after a contraction of the Schmidt factors

A contraction can mix the first factors, so the marginal identity in that
coordinate becomes an upper bound. Restricting to arbitrary measurable
slabs before taking limits proves the bound for countably many terms.
-/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace Strichartz.ProductL2
variable {α β ι : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν] [Countable ι]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {g : ι → E} {A : E →L[ℂ] Lp ℂ 2 μ}
    {R : Lp ℂ 2 (μ.prod ν)} {v : ι → Lp ℂ 2 ν} {a : ι → ℝ}

theorem section_contraction (hg : Orthonormal ℂ g) (hA : ∀ x, ‖A x‖ ≤ ‖x‖)
    (ha : Summable fun i => a i^2 * ‖v i‖^2)
    (h : HasSum (fun i => (a i:ℂ) • tensor (A (g i)) (v i)) R) :
    ∀ᵐ y ∂ν, (∫ x, ‖R (x,y)‖^2 ∂μ) ≤ ∑' i, a i^2 * ‖v i y‖^2 := by
  let F := fun i y => a i^2 * ‖v i y‖^2
  have hi (i : ι) : Integrable (F i) ν :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp (v i)).aestronglyMeasurable).mp (Lp.memLp (v i))).const_mul _
  have hp (i : ι) (y : β) : 0 ≤ F i y := by unfold F; positivity
  have htot (i : ι) : (∫ y, F i y ∂ν) = a i^2 * ‖v i‖^2 := by
    dsimp only [F]
    rw [integral_const_mul,← real_inner_self_eq_norm_sq,L2.inner_def]
    simp
  have hs : Summable fun i => ∫ y, F i y ∂ν := by
    simpa only [htot] using ha
  have ht := (Space.section_series_integrable hi hp hs).1
  have hR := (memLp_two_iff_integrable_sq_norm (Lp.memLp R).aestronglyMeasurable).mp (Lp.memLp R)
  apply ae_le_of_forall_setIntegral_le hR.integral_prod_right ht
  intro S hS _
  have ii (i : ι) : Integrable (F i) (ν.restrict S) := (hi i).restrict
  have hb : Summable (fun i => ∫ y in S, F i y ∂ν) := by
    apply Summable.of_nonneg_of_le (fun i => integral_nonneg (hp i)) _ hs
    exact fun i => integral_mono_measure Measure.restrict_le_self (Eventually.of_forall (hp i)) (hi i)
  have hsum := (Space.section_series_integrable ii hp hb).2
  have hh := (localize (μ.prod ν) (measurable_snd hS)).hasSum h
  have hsa : HasSum (fun i => (a i:ℂ) • tensor (A (g i)) (localize ν hS (v i)))
      (localize (μ.prod ν) (measurable_snd hS) R) := by
    simpa only [map_smul,localize_tensor hS] using hh
  have he : ‖localize (μ.prod ν) (measurable_snd hS) R‖^2 =
      ∫ y in S, ∫ x, ‖R (x,y)‖^2 ∂μ ∂ν := by
    have eq : (Prod.snd : α × β → β) ⁻¹' S = (Set.univ : Set α) ×ˢ S := by ext; simp
    have hr := hR.restrict (s := (Set.univ : Set α) ×ˢ S)
    rw [← Measure.prod_restrict,Measure.restrict_univ] at hr
    rw [localize_sq,eq,← Measure.prod_restrict,Measure.restrict_univ]
    exact integral_prod_symm _ hr
  rw [← he]
  unfold HasSum at hsa hsum
  refine le_of_tendsto_of_tendsto (hsa.norm.pow 2) hsum (Eventually.of_forall fun s => ?_)
  simpa only [F,integral_const_mul,localize_sq] using
    norm_sq_tensor_sum_le hg hA (fun i => localize ν hS (v i)) a s

theorem section_contraction_rep {r : α × β → ℂ} {w : ι → β → ℂ}
    (hg : Orthonormal ℂ g) (hA : ∀ x, ‖A x‖ ≤ ‖x‖)
    (ha : Summable fun i => a i^2 * ‖v i‖^2)
    (h : HasSum (fun i => (a i:ℂ) • tensor (A (g i)) (v i)) R)
    (hr : ⇑R =ᵐ[μ.prod ν] r) (hw : ∀ i, ⇑(v i) =ᵐ[ν] w i) :
    ∀ᵐ y ∂ν, (∫ x, ‖r (x,y)‖^2 ∂μ) ≤ ∑' i, a i^2 * ‖w i y‖^2 := by
  have p : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  have h' : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, R (x,y) = r (x,y) :=
    Measure.ae_ae_of_ae_prod (p.quasiMeasurePreserving.ae hr)
  have h'' : ∀ᵐ y ∂ν, ∀ i, v i y = w i y := ae_all_iff.mpr hw
  filter_upwards [section_contraction hg hA ha h,h',h''] with y hy hr' hv
  have hE : (∫ x, ‖R (x,y)‖^2 ∂μ) = (∫ x, ‖r (x,y)‖^2 ∂μ) :=
    integral_congr_ae (hr'.mono fun x hx => congrArg (fun a : ℂ => ‖a‖^2) hx)
  simpa only [hv,hE] using hy

set_option maxHeartbeats 650000 in
theorem section_contraction_rep_other {r : α × β → ℂ} {e : ι → α → ℂ}
    {u : ι → Lp ℂ 2 μ} {v : ι → E} {B : E →L[ℂ] Lp ℂ 2 ν}
    (hv : Orthonormal ℂ v) (hB : ∀ x, ‖B x‖ ≤ ‖x‖)
    (ha : Summable fun i => a i^2 * ‖u i‖^2)
    (h : HasSum (fun i => (a i:ℂ) • tensor (u i) (B (v i))) R)
    (hr : ⇑R =ᵐ[μ.prod ν] r) (he : ∀ i, ⇑(u i) =ᵐ[μ] e i) :
    ∀ᵐ x ∂μ, (∫ y, ‖r (x,y)‖^2 ∂ν) ≤ ∑' i, a i^2 * ‖e i x‖^2 := by
  have p : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  let S := Lp.compMeasurePreservingₗᵢ ℂ _ p (p := 2) (E := ℂ)
  have hs : ⇑(S R) =ᵐ[ν.prod μ] r ∘ Prod.swap :=
    (Lp.coeFn_compMeasurePreserving R p).trans (p.quasiMeasurePreserving.ae hr)
  have ht (i : ι) : tensor (B (v i)) (u i) = S (tensor (u i) (B (v i))) := by
    apply Lp.ext
    filter_upwards [tensor_ae (B (v i)) (u i),Lp.coeFn_compMeasurePreserving (tensor (u i) (B (v i))) p,
      p.quasiMeasurePreserving.ae (tensor_ae (u i) (B (v i)))] with z h₁ h₂ h₃
    exact h₁.trans ((mul_comm _ _).trans (h₃.symm.trans h₂.symm))
  have hx : HasSum (fun i => (a i:ℂ) • tensor (B (v i)) (u i)) (S R) := by
    refine (h.map S S.continuous).congr_fun ?_
    intro i
    rw [Function.comp_apply,map_smul,ht]
  exact section_contraction_rep (a := a) (R := S R) (r := r ∘ Prod.swap)
    (w := e) (g := v) (v := u) hv hB ha hx hs he
end Strichartz.ProductL2

namespace Strichartz.Space
variable {ι T α β : Type} [Countable ι]
    [MeasurableSpace T] [MeasurableSpace α] [MeasurableSpace β]
    {τ : Measure T} {μ : Measure α} {ν : Measure β} [SFinite τ] [SFinite μ] [SFinite ν]
    {R : T × α × β → ℂ} {w b : ι → ℝ} {modes : ι → T → α → ℂ}

theorem integrate_section_le {ψ : T × α → ℝ} {M : ℝ}
    (hψ : Measurable ψ) (hn : ∀ z, 0 ≤ ψ z)
    (hr : Measurable R)
    (hi : ∀ᵐ t ∂τ, Integrable (fun p => ‖R (t,p)‖^2) (μ.prod ν))
    (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ᵐ t ∂τ, ∀ᵐ x ∂μ, (∫ y, ‖R (t,x,y)‖^2 ∂ν) ≤ ∑' i, w i * ‖modes i t x‖^2)
    (hb : ∀ i, Integrable (fun z => ψ z * ‖modes i z.1 z.2‖^2) (τ.prod μ))
    (hle : ∀ i, (∫ z, ψ z * ‖modes i z.1 z.2‖^2 ∂τ.prod μ) ≤ b i)
    (hm : HasSum (fun i => w i*b i) M) :
    Integrable (fun z => ψ (z.1,z.2.1) * ‖R z‖^2) (τ.prod (μ.prod ν)) ∧
      (∫ z, ψ (z.1,z.2.1) * ‖R z‖^2 ∂τ.prod (μ.prod ν)) ≤ M := by
  let f := fun z : T × α × β => ψ (z.1,z.2.1) * ‖R z‖^2
  let g := fun z : T × α => ∫ y, f (z.1,z.2,y) ∂ν
  let L := fun z : T × α => ∑' i, w i * (ψ z * ‖modes i z.1 z.2‖^2)
  have hp (z) : 0 ≤ f z := mul_nonneg (hn _) (sq_nonneg _)
  have hF : Measurable f :=
    (hψ.comp (measurable_fst.prodMk measurable_snd.fst)).mul (hr.norm.pow_const (2:ℕ))
  have hL : Integrable L (τ.prod μ) ∧ (∫ z, L z ∂τ.prod μ) ≤ M :=
    section_series_majorant hw hb (fun _ z => mul_nonneg (hn z) (sq_nonneg _)) hle hm
  have hg : Measurable g := by
    have ha : Measurable (fun z : (T × α) × β => f (z.1.1,z.1.2,z.2)) :=
      hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact (ha.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hle' : g ≤ᵐ[τ.prod μ] L := by
    let L' := hL.1.1.mk L
    have he : L =ᵐ[τ.prod μ] L' := hL.1.1.ae_eq_mk
    have hle'' : g ≤ᵐ[τ.prod μ] L' := by
      refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hg hL.1.1.measurable_mk)).mpr ?_
      filter_upwards [hs,Measure.ae_ae_of_ae_prod he] with t ht he'
      filter_upwards [ht,he'] with x hx he''
      change g (t,x) ≤ L' (t,x)
      rw [← he'']
      dsimp only [g,f,L]
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hx (hn (t,x))).trans (le_of_eq ?_)
      rw [← tsum_mul_left]
      apply tsum_congr
      intro i
      exact mul_left_comm _ _ _
    exact hle''.trans_eq he.symm
  have hG : Integrable g (τ.prod μ) := by
    refine hL.1.mono' hg.aestronglyMeasurable ?_
    filter_upwards [hle'] with z hz
    rwa [Real.norm_of_nonneg (show 0 ≤ g z from integral_nonneg fun _ => hp _)]
  have h₁ : ∀ᵐ t ∂τ, Integrable (fun p : α × β => f (t,p)) (μ.prod ν) := by
    filter_upwards [hi,hG.prod_right_ae] with t ht hit
    refine (integrable_prod_iff (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr ?_
    constructor
    · filter_upwards [ht.prod_right_ae] with x hx
      exact hx.const_mul (ψ (t,x))
    · simp only [Function.comp_apply,id_eq,Real.norm_of_nonneg (hp _)]
      exact hit
  have h₂ : (fun t => ∫ z, f (t,z) ∂μ.prod ν) =ᵐ[τ] fun t => ∫ x, g (t,x) ∂μ :=
    h₁.mono fun _ ht => integral_prod _ ht
  have h₃ : Integrable f (τ.prod (μ.prod ν)) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨h₁,?_⟩
    simp only [Real.norm_of_nonneg (hp _)]
    exact hG.integral_prod_left.congr h₂.symm
  have he := (integral_prod _ h₃).trans ((integral_congr_ae h₂).trans (integral_prod _ hG).symm)
  exact ⟨h₃,he.le.trans ((integral_mono_ae hG hL.1 hle').trans hL.2)⟩
end Strichartz.Space
