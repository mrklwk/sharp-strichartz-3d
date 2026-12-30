module

public import Strichartz.Split
import all Strichartz.Split
public import Mathlib.Analysis.InnerProductSpace.Basic
import all Mathlib.Analysis.InnerProductSpace.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Variation from an attained operator bound

We use the underlying real Hilbert space. Representatives of the spacetime
functions need only respect linear combinations almost everywhere.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz
open Schmidt

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {μ : Measure Ω} {E : H → Ω → ℂ} {K c t : ℝ}
  {F G R : H} {v r : Ω → ℂ}

structure Evolution (μ : Measure Ω) (E : H → Ω → ℂ) : Prop where
  linear : ∀ (a b : ℝ) (g h : H), E (a • g + b • h) =ᵐ[μ] fun i => a • E g i + b • E h i
  finite : ∀ g : H, Integrable (fun i => ‖E g i‖ ^ (10/3 : ℝ)) μ

structure Maximum (μ : Measure Ω) (E : H → Ω → ℂ) (K : ℝ) (F : H) : Prop where
  unit : ‖F‖ = 1
  value : mass μ (E F) = K
  bound : ∀ g : H, mass μ (E g) ≤ K * (‖g‖^2)^(5/3:ℝ)

omit [InnerProductSpace ℝ H] in
theorem Maximum.unit_bound (M : Maximum μ E K F) (h : ‖G‖ = 1) : mass μ (E G) ≤ K := by
  simpa [h] using M.bound G

omit [InnerProductSpace ℝ H] in
theorem Maximum.ge_one (M : Maximum μ E K F) (h : ‖G‖ = 1)
    (hv : mass μ (E G) = 1) : 1 ≤ K := hv ▸ M.unit_bound h

theorem Evolution.image (L : Evolution μ E) (a b : ℝ)
    (g : E G =ᵐ[μ] v) (h : E R =ᵐ[μ] r) :
    E (a • G + b • R) =ᵐ[μ] fun i => a • v i + b • r i := by
  filter_upwards [L.linear a b G R,g,h] with i hi hg hh
  rw [hi,hg,hh]

theorem Evolution.variation (L : Evolution μ E) (M : Maximum μ E K F)
    (hg : ‖G‖ = 1) (h : c * ⟪F,G⟫_ℝ = 1) (g : E G =ᵐ[μ] v) :
    Variation μ (E F) v K c := by
  have hr (a : ℝ) : E (F + (a*c) • G) =ᵐ[μ] fun i => E F i + a • c • v i := by
    have hi := L.linear 1 (a*c) F G
    rw [one_smul] at hi
    filter_upwards [hi,g] with i he hgi
    simpa [hgi,mul_smul,mul_assoc] using he
  refine ⟨fun a => (L.finite (F + (a*c) • G)).congr ?_,(L.finite G).congr ?_,M.value,?_⟩
  · filter_upwards [hr a] with i hi
    rw [hi]
  · filter_upwards [g] with i hi
    rw [hi]
  intro a
  have he : ‖F+(a*c) • G‖^2 = 1+2*a+a^2*c^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,M.unit,hg,Real.norm_eq_abs,
      mul_one,sq_abs]
    linarith only [congrArg (fun s : ℝ => 2*a*s) h]
  have hb := M.bound (F+(a*c) • G)
  rw [he] at hb
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hb
  filter_upwards [hr a] with i hi
  rw [hi]

theorem Evolution.product (L : Evolution μ E) (M : Maximum μ E K F) (hK : 1 ≤ K)
    (hg : ‖G‖ = 1) (hr : ‖R‖ = 1) (orth : ⟪R,G⟫_ℝ = 0)
    (hc : 0 ≤ c) (dec : c • F = G + t • R)
    (g : E G =ᵐ[μ] v) (h : E R =ᵐ[μ] r) :
    ProductVariation μ (E F) v r K c t := by
  have hv : c * ⟪F,G⟫_ℝ = 1 := by
    rw [← real_inner_smul_left,dec,inner_add_left,real_inner_smul_left,orth,
      real_inner_self_eq_norm_sq,hg]
    norm_num
  have hs : c^2 = w t := by
    have he := congrArg (fun z : H => ‖z‖^2) dec
    simp only [norm_add_sq_real,real_inner_smul_right,real_inner_comm R G,orth,
      norm_smul,Real.norm_eq_abs,hg,hr,M.unit,mul_one,sq_abs] at he
    unfold w
    linarith only [he]
  refine ⟨L.variation M hg hv g,hs,hc,?_,?_,hK,?_⟩
  · have h₁ := L.linear c 0 F G
    have h₂ := L.image 1 t g h
    simp only [zero_smul,add_zero,dec] at h₁
    simp only [one_smul] at h₂
    filter_upwards [h₁.symm.trans h₂] with i hi
    simpa using hi
  · intro a b
    apply (L.finite (a • G + b • R)).congr
    filter_upwards [L.image a b g h] with i hi
    rw [hi]
  · refine le_trans (le_of_eq (integral_congr_ae ?_)) (M.unit_bound hg)
    filter_upwards [g] with i hi
    rw [hi]

end Strichartz
