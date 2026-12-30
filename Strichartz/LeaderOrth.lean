module

public import Strichartz.LeaderMoment
import all Strichartz.LeaderMoment

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Orthogonality to tensors sharing a leading Schmidt factor at fixed free time -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Center
open Lens ProductL2

def freePlaneIso (t : ℝ) : PlaneH →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Plane) :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ plane_coord_preserving).comp
    (DimFlow.evolve t).toLinearIsometry

def freeLineIso (t : ℝ) : LineH →ₗᵢ[ℂ] LineH :=
  (DimFlow.evolve t).toLinearIsometry

def freeIso (t : ℝ) : H →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Lens.Space) :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ coord_volume).comp (DimFlow.evolve t).toLinearIsometry

theorem freePlaneIso_ae (t : ℝ) (g : PlaneH) :
    ⇑(freePlaneIso t g) =ᵐ[volume] fun x => planeRep g (t,x) :=
  (Lp.coeFn_compMeasurePreserving (planeFlow t g) plane_coord_preserving).trans
    (Filter.EventuallyEq.symm (planeRep_slice g t))

theorem freeLineIso_ae (t : ℝ) (v : LineH) :
    ⇑(freeLineIso t v) =ᵐ[volume] fun y => lineRep v (t,y) :=
  Filter.EventuallyEq.symm (lineRep_slice v t)

theorem freeIso_ae (t : ℝ) (W : H) :
    ⇑(freeIso t W) =ᵐ[volume] fun p => U W (t,p) :=
  (Lp.coeFn_compMeasurePreserving (flow t W) coord_volume).trans (U_slice t W).symm

theorem evolve_tensor (t : ℝ) (g : PlaneH) (v : LineH) :
    freeIso t (separatedInput g v) = tensor (freePlaneIso t g) (freeLineIso t v) := by
  apply Lp.ext
  change ∀ᵐ x ∂((volume : Measure Plane).prod (volume : Measure ℝ)), _ = _
  filter_upwards [tensor_ae (freePlaneIso t g) (freeLineIso t v),
    Measure.quasiMeasurePreserving_fst.ae (freePlaneIso_ae t g),
    Measure.quasiMeasurePreserving_snd.ae (freeLineIso_ae t v),
    freeIso_ae t (separatedInput g v), flow_factor_rep t g v]
    with x h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₃,h₄,h₅]

def pr (g : Plane → ℂ) (v : ℝ → ℂ) (r : Lens.Space → ℂ) (z : Lens.Space) : ℝ :=
  ⟪g z.1*v z.2,r z⟫_ℝ

theorem pair_rep {g : Plane → ℂ} {v : ℝ → ℂ} {r : Lens.Space → ℂ}
    {G : Lp ℂ 2 (volume : Measure Plane)} {V : LineH} {R : Lp ℂ 2 (volume : Measure Lens.Space)}
    (hg : ⇑G =ᵐ[volume] g) (hv : ⇑V =ᵐ[volume] v) (hr : ⇑R =ᵐ[volume] r) :
    Integrable (pr g v r) ((volume : Measure Plane).prod (volume : Measure ℝ)) ∧
    (∫ z, pr g v r z) = ⟪tensor G V, R⟫_ℝ := by
  have h : (fun z => ⟪tensor G V z,R z⟫_ℝ) =ᵐ[(volume : Measure Plane).prod (volume : Measure ℝ)]
      pr g v r := by
    filter_upwards [tensor_ae G V, Measure.quasiMeasurePreserving_fst.ae hg,
      Measure.quasiMeasurePreserving_snd.ae hv,hr] with z hz hp hq hk
    rw [hz,hp,hq,hk]
    rfl
  exact ⟨(L2.integrable_inner (𝕜:=ℝ) _ _).congr h,(integral_congr_ae h.symm).trans
    (L2.inner_def _ _).symm⟩

variable {F : H} {ι : Type} (d : Decomposition F ι) (t : ℝ)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)
local notation "g₁" => (fun x => planeRep (d.g o₁) (t,x))
local notation "v₁" => (fun y => lineRep (d.v o₁) (t,y))
local notation "r₁" => (fun z => U d.R (t,z))

theorem orth (G : Lp ℂ 2 (volume : Measure Plane)) (V : LineH)
    (he : G = freePlaneIso t (d.g o₁) ∨ V = freeLineIso t (d.v o₁)) :
    ⟪tensor G V,freeIso t d.R⟫_ℝ = 0 := by
  have h := (d.tail_series.map (freeIso t) (freeIso t).continuous).map
    (innerSL ℂ (tensor G V)) (innerSL ℂ (tensor G V)).continuous
  have hz : ⟪tensor G V,freeIso t (F - d.first • d.G)⟫_ℂ = 0 := by
    apply h.unique
    apply hasSum_zero.congr_fun
    intro i
    simp only [Function.comp_apply,map_smul,evolve_tensor]
    change (d.a (Sum.inr i) : ℂ) •
      ⟪tensor G V,tensor (freePlaneIso t (d.g (Sum.inr i)))
        (freeLineIso t (d.v (Sum.inr i)))⟫_ℂ = 0
    rcases he with rfl | rfl
    · erw [ProductL2.inner_tensor,LinearIsometry.inner_map_map,d.plane.inner_eq_zero (by simp)]
      simp
    · erw [ProductL2.inner_tensor,LinearIsometry.inner_map_map,d.line.inner_eq_zero (by simp)]
      simp
  have hh : ⟪tensor G V,freeIso t d.R⟫_ℂ = 0 := by
    erw [Decomposition.R,← Complex.coe_smul,map_smul,inner_smul_right,hz,mul_zero]
  have hi := L2.integrable_inner (𝕜:=ℂ) (tensor G V) (freeIso t d.R)
  rw [L2.inner_def] at hh ⊢
  refine Eq.trans ?_ ((integral_re hi).trans (by rw [hh]; rfl))
  apply integral_congr_ae
  filter_upwards with x
  exact real_inner_eq_re_inner ℂ _ _

theorem row_zero :
    Integrable (pr g₁ v₁ r₁) ((volume : Measure Plane).prod (volume : Measure ℝ)) ∧
    ∀ᵐ x ∂volume, (∫ y, pr g₁ v₁ r₁ (x,y)) = 0 := by
  have hg := freePlaneIso_ae t (d.g o₁)
  have hv := freeLineIso_ae t (d.v o₁)
  have hr := freeIso_ae t d.R
  have hi := (pair_rep hg hv hr).1
  refine ⟨hi,?_⟩
  change (fun x => ∫ y, pr g₁ v₁ r₁ (x,y)) =ᵐ[volume] (fun _ => 0)
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => hi.integral_prod_left.integrableOn) (fun _ _ _ => integrable_zero _ _ _)
  intro s hs _
  have hg' := MemLp.indicator hs.nullMeasurableSet ((Lp.memLp _).ae_eq hg)
  obtain ⟨hk,he⟩ := pair_rep hg'.coeFn_toLp hv hr
  erw [orth d t _ _ (.inr rfl),integral_prod _ hk] at he
  simp only [Pi.zero_apply,integral_zero]
  rw [← he,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ s <;> simp [h,pr]

theorem R_norm [Nonempty ι] : ‖d.R‖ = 1 := by
  have ht := d.tail_pos
  have hh : ⟪F,d.G⟫_ℝ = d.first := d.direction_pair o₁
  have hw : 0 < 1 - d.first^2 := Real.sqrt_pos.mp ht
  have hn : ‖F - d.first • d.G‖ = d.tail := by
    apply (sq_eq_sq₀ (norm_nonneg _) ht.le).mp
    rw [norm_sub_sq_real,real_inner_smul_right,hh,norm_smul,Real.norm_eq_abs,
      abs_of_pos d.first_pos,d.unit,d.G_unit,Decomposition.tail,Real.sq_sqrt hw.le]
    ring
  rw [Decomposition.R,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),hn,
     inv_mul_cancel₀ ht.ne']

theorem iso_unit {α : Type} [MeasurableSpace α] {μ : Measure α}
    {W : Lp ℂ 2 μ} {w : α → ℂ} (hw : ⇑W =ᵐ[μ] w) (h : ‖W‖ = 1) :
    Integrable (fun z => ‖w z‖^2) μ ∧ (∫ z, ‖w z‖^2 ∂μ) = 1 := by
  have he : (fun z => ‖W z‖^2) =ᵐ[μ] (fun z => ‖w z‖^2) :=
    hw.mono fun _ e => congrArg (fun z : ℂ => ‖z‖^2) e
  refine ⟨((memLp_two_iff_integrable_sq_norm (Lp.memLp W).aestronglyMeasurable).mp (Lp.memLp W)).congr he,?_⟩
  rw [← integral_congr_ae he]
  have hi := real_inner_self_eq_norm_sq W
  rw [L2.inner_def,h,one_pow] at hi
  simpa only [real_inner_self_eq_norm_sq] using hi

end Strichartz.Free.Center
