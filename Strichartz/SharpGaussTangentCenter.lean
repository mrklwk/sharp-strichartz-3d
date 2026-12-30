module

public import Strichartz.SharpGaussTangent
import all Strichartz.SharpGaussTangent

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The first moment of a closest Gaussian

The modulus of a translated packet is invariant under reflection through
its spatial center. This identifies the mean in the linear tangent identity
with the same center, in all three coordinates at once.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss

variable {f g : H}

local instance negVolume : Measure.IsNegInvariant (volume : Measure R3) where
  neg_eq_self := by
    rw [Measure.neg_def]
    simpa [dim_R3] using (Measure.map_addHaar_smul (volume : Measure R3)
      (show (-1:ℝ) ≠ 0 by norm_num))

private theorem finite_mean (hg : Gaussian g) (L : R3 →L[ℝ] ℝ) :
    Integrable (fun x => ‖g x‖^2 * L x) := by
  have hgg (v : H) (hv : Gaussian v) : ‖⟪g,v⟫_ℂ‖ ≤ ‖⟪g,g⟫_ℂ‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    simp [inner_self_eq_norm_sq_to_K,hg.unit,hv.unit]
  refine (tangent_linear hg hgg L).1.re.congr ?_
  filter_upwards with x
  change (⟪g x,g x⟫_ℂ * ↑(L x)).re = _
  rw [Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_re]
  congr 1
  exact (@InnerProductSpace.norm_sq_eq_re_inner ℂ ℂ _ _ _ (g x)).symm

theorem mean_of_symmetry (hg : Gaussian g) {m : R3}
    (hs : ∀ᵐ x ∂volume, ‖g (m+m-x)‖ = ‖g x‖) (L : R3 →L[ℝ] ℝ) :
    (∫ x, ‖g x‖^2 * L x) = L m := by
  have hi : Integrable (fun x => ‖g x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
  have hm : (∫ x, ‖g x‖^2) = 1 := by
    have he : ‖g‖^2 = ∫ x, ‖g x‖^2 := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      simp_rw [real_inner_self_eq_norm_sq]
    rw [← he,hg.unit,one_pow]
  have h : (∫ x, ‖g x‖^2 * L x) =
      ∫ x, (2*L m)*‖g x‖^2 - ‖g x‖^2 * L x := by
    rw [← integral_sub_left_eq_self (fun x : R3 => ‖g x‖^2 * L x) (volume : Measure R3) (m+m)]
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    rw [hx,map_sub,map_add]
    ring
  rw [integral_sub (hi.const_mul _) (finite_mean hg L),integral_const_mul,hm] at h
  linarith only [h]

theorem wave_symmetric {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) {c : ℂ}
    (hc : ‖c‖ = 1) :
    let m := (-a⁻¹) • q
    ∀ᵐ x ∂volume, ‖wave ha b p q c (m+m-x)‖ = ‖wave ha b p q c x‖ := by
  let m := (-a⁻¹) • q
  have hm : a • m = -q := by
    unfold m
    rw [neg_smul,smul_neg,smul_inv_smul₀ ha.ne']
  have h (x : R3) : a • (m+m-x)+q = -(a • x+q) := by
    rw [smul_sub,smul_add,hm]
    abel
  let F := fun x : R3 => ‖wave ha b p q c x‖
  have he := (measurePreserving_add_right volume q).quasiMeasurePreserving.ae (gaussian_flow_norm b)
  have ht : ∀ᵐ x ∂volume, F x = a^(3/2:ℝ) *
      (Real.pi ^ (-3/4:ℝ) * (1+4*b^2)^(-3/4:ℝ) *
      Real.exp (-‖a • x+q‖^2/(2*(1+4*b^2)))) := by
    filter_upwards [wave_ae ha b p q c,(Measure.quasiMeasurePreserving_smul volume ha.ne').ae he]
      with x hx hx'
    unfold F
    rw [hx,move_norm ha p q hc,hx']
  change ∀ᵐ x ∂volume, F (m+m-x) = F x
  filter_upwards [ht,(Measure.measurePreserving_sub_left (volume : Measure R3) (m+m)).quasiMeasurePreserving.ae ht]
    with x hx hx'
  rw [hx',hx,h,norm_neg]

theorem wave_tangent {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) {c : ℂ} (hc : ‖c‖ = 1)
    (hf : ∀ h : H, Gaussian h → ‖⟪f,h⟫_ℂ‖ ≤ ‖⟪f,wave ha b p q c⟫_ℂ‖)
    (L : R3 →L[ℝ] ℝ) :
    (∫ x, (↑(L x) : ℂ) * conj (f x) * wave ha b p q c x) =
      ↑(L ((-a⁻¹) • q)) * ⟪f,wave ha b p q c⟫_ℂ := by
  have hg := wave_gaussian ha b p q hc
  rw [mul_comm (↑(L _) : ℂ),← mean_of_symmetry hg (wave_symmetric ha b p q hc) L,
    ← (tangent_linear hg hf L).2]
  apply integral_congr_ae
  filter_upwards with x
  rw [RCLike.inner_apply']
  ring

theorem tangent_center (hg : Gaussian g)
    (hf : ∀ h : H, Gaussian h → ‖⟪f,h⟫_ℂ‖ ≤ ‖⟪f,g⟫_ℂ‖) :
    ∃ m : R3, ∀ L : R3 →L[ℝ] ℝ,
      (∫ x, (↑(L x) : ℂ) * conj (f x) * g x) = ↑(L m) * ⟪f,g⟫_ℂ := by
  obtain ⟨a,b,p,q,c,ha,hc,he⟩ := hg
  have h : g = wave ha b p q c := Lp.ext (he.trans (wave_ae ha b p q c).symm)
  subst g
  exact ⟨(-a⁻¹) • q,wave_tangent ha b p q hc hf⟩

end Strichartz.Free.Gauss
