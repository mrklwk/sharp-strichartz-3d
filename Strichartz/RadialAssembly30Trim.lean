module

public import Strichartz.RadialAssembly30Pure
import all Strichartz.RadialAssembly30Pure

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Monotonicity of the actual nonnegative arc densities and the exact
pre-Cauchy witnesses. Smaller test arcs therefore supply uniform box data. -/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.ArcBounds

theorem Radial.enlarge {a b : Profile} {y E G G' Y k : ℝ}
    (h : Radial a y E G Y k) (hC : b.C≤a.C) (hN : a.N≤b.N) (hG : G≤G') :
    Radial b y E G' Y k := by
  obtain ⟨f,g,U,W,Z,B,hf,hg,hz,hu,hw,hb,he⟩ := h
  exact ⟨f,g,U,W,Z,B,hf,hg,hz,hu.trans (pow_le_pow_left₀ a.N_nonneg hN 2),hw,
    hC.trans hb,he.trans (add_le_add hG le_rfl)⟩

end Strichartz.ArcBounds
namespace Strichartz.Free.Decomposition
open Gauss Stability.SixProbe.RadialWitness ArcBounds
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem arcPlane_mono {c : TwoArcs.Data} {I J : Set ℝ}
    (hc : 0≤c.c₁) (hq : c.q₀≤c.q₁) (hIJ : I⊆J) :
    d.arcPlane c I≤d.arcPlane c J := by
  apply mul_le_mul_of_nonneg_left _
    (by have hq' : 0≤c.q₁-c.q₀ := sub_nonneg.mpr hq; unfold TwoArcs.α; positivity)
  apply setIntegral_mono_set ((d.free_fourth o₁).1.integral_prod_left.restrict)
    (.of_forall fun t => ?_) (.of_forall hIJ)
  change 0≤d.P₄ t
  rw [d.P₄_flow]
  exact mul_nonneg (by norm_num) (integral_nonneg fun x => pow_nonneg (norm_nonneg _) _)

theorem arcLine_antitone {c : TwoArcs.Data} {I J : Set ℝ}
    (hc₃ : 0≤c.c₃) (hc₄ : 0≤c.c₄) (hq₀ : 0<c.q₀) (hq : c.q₀≤c.q₁) (hIJ : I⊆J) :
    d.arcLine c J≤d.arcLine c I := by
  have hi : c.q₁⁻¹≤c.q₀⁻¹ := inv_anti₀ hq₀ hq
  have hA : 0≤TwoArcs.α*(c.q₀⁻¹^2-c.q₁⁻¹^2) := by
    have hh : c.q₁⁻¹^2≤c.q₀⁻¹^2 := pow_le_pow_left₀ (inv_nonneg.mpr (hq₀.trans_le hq).le) hi 2
    exact mul_nonneg (by norm_num [TwoArcs.α]) (sub_nonneg.mpr hh)
  apply mul_le_mul_of_nonneg_left _ hA
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hc₃
    apply setIntegral_mono_set ((d.free_sixth o₁).1.integral_prod_left.restrict)
      (.of_forall fun t => ?_) (.of_forall (compl_subset_compl.mpr hIJ))
    change 0≤d.P₆ t
    rw [d.P₆_flow]
    exact mul_nonneg (by positivity) (integral_nonneg fun x => pow_nonneg (norm_nonneg _) _)
  · apply mul_le_mul_of_nonneg_left _ hc₄
    apply setIntegral_mono_set (((Extract.slice_full d.lineCube).1.div_const _).restrict)
      (.of_forall fun t => ?_) (.of_forall (compl_subset_compl.mpr hIJ))
    change 0≤Extract.slice d.lineCube t/Lens.constant
    rw [d.lineCube_slice_flow]
    exact div_nonneg (pow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _)
      Lens.constant_pos.le

/-- A physical arc with smaller nonnegative angular aperture is contained
in a larger one. Both use the same real-width frame. -/
theorem physicalArc_mono {r φ ψ : ℝ} (hφψ : φ≤ψ) :
    physicalArc r φ⊆physicalArc r ψ := by
  apply image_mono
  intro θ hθ
  exact ⟨by linarith [hθ.1],by linarith [hθ.2]⟩

theorem radial_plane_trim {c : TwoArcs.Data} {r φ : ℝ} {I : Set ℝ}
    {P : ArcBounds.Profile} {y E Y k : ℝ} (hc : 0≤c.c₁) (hq : c.q₀≤c.q₁)
    (hI : physicalArc r φ⊆I)
    (h : Radial P y E (d.arcPlane c (physicalArc r φ)) Y k) :
    Radial P y E (d.arcPlane c I) Y k :=
  h.enlarge le_rfl le_rfl (d.arcPlane_mono hc hq hI)

theorem radial_line_trim {c : TwoArcs.Data} {r φ : ℝ} {I : Set ℝ}
    {P : ArcBounds.Profile} {y E Y k : ℝ} (hc₃ : 0≤c.c₃) (hc₄ : 0≤c.c₄)
    (hq₀ : 0<c.q₀) (hq : c.q₀≤c.q₁) (hI : I⊆physicalArc r φ)
    (h : Radial P y E (d.arcLine c (physicalArc r φ)) Y k) :
    Radial P y E (d.arcLine c I) Y k :=
  h.enlarge le_rfl le_rfl (d.arcLine_antitone hc₃ hc₄ hq₀ hq hI)

end Strichartz.Free.Decomposition
