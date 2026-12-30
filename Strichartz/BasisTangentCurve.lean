module

public import Strichartz.BasisTangentDeriv
import all Strichartz.BasisTangentDeriv

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Construct normalized L² curves through any width Gaussian. Its linear phase
may be complex, so no recentering or reduction to a real width is needed. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Strichartz.Free.Gauss.Signed

private theorem plane_mem {a : ℂ} (ha : 0 < a.re) (C : ℂ) (b : Plane₂ →L[ℝ] ℂ) :
    MemLp (fun x => C * Complex.exp (-a*(↑‖x‖:ℂ)^2/2 + b x)) 2 volume := by
  have hm : Continuous (fun x => C * Complex.exp (-a*(↑‖x‖:ℂ)^2/2 + b x)) := by fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  let v := (InnerProductSpace.toDual ℝ Plane₂).symm (Complex.reCLM.comp b)
  have hv (x) : inner ℝ v x = (b x).re := InnerProductSpace.toDual_symm_apply
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (↑a.re : ℂ)) (by simpa using ha) 2 v
  refine (hi.norm.const_mul (‖C‖^2)).congr ?_
  filter_upwards with x
  rw [norm_mul,mul_pow,Complex.norm_exp,Complex.norm_exp,sq (Real.exp _),← Real.exp_add]
  congr 2
  rw [hv,← Complex.ofReal_pow]
  simp [Complex.mul_re,sq]
  ring

private def raw (a C : ℂ) (b : Plane₂ →L[ℝ] ℂ) : PlaneH :=
  if ha : 0 < a.re then (plane_mem ha C b).toLp _ else 0

private theorem raw_ae {a : ℂ} (ha : 0 < a.re) (C : ℂ) (b : Plane₂ →L[ℝ] ℂ) :
    ∀ᵐ x ∂volume, raw a C b x = C * Complex.exp (-a*(↑‖x‖:ℂ)^2/2 + b x) := by
  rw [raw,dif_pos ha]
  exact (plane_mem ha C b).coeFn_toLp

variable {a : ℂ} {p e : PlaneH}

private theorem poly_bound (α β : ℂ) (L : Plane₂ →L[ℝ] ℂ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : Plane₂, ‖α + L x + β * (↑‖x‖ : ℂ)^2‖ ≤ B * (1 + ‖x‖^2) := by
  refine ⟨‖α‖ + ‖L‖ + ‖β‖ + 1,by positivity,?_⟩
  intro x
  have hx : ‖x‖ ≤ 1 + ‖x‖^2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg x)]
  calc
    _ ≤ ‖α‖ + ‖L‖ * (1 + ‖x‖^2) + ‖β‖ * ‖x‖^2 := by
      exact add_le_add ((norm_add_le _ _).trans
        (add_le_add le_rfl ((L.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx
          (norm_nonneg L))))) le_rfl
    _ ≤ _ := by
      nlinarith only [norm_nonneg β,sq_nonneg ‖x‖,mul_nonneg (norm_nonneg α) (sq_nonneg ‖x‖)]

private theorem majorant (hp : Width a p) (α β : ℂ) (L : Plane₂ →L[ℝ] ℂ) :
    ∃ (δ : ℝ) (g : PlaneH), 0 < δ ∧
      ∀ᵐ x ∂volume, ‖p x‖ * Real.exp (3 * δ * ‖α + L x + β * (↑‖x‖ : ℂ)^2‖) ≤ ‖g x‖ := by
  obtain ⟨_,ha,C,b,_,h⟩ := hp
  obtain ⟨B,hB,hQ⟩ := poly_bound α β L
  let k := a.re / 4
  have hk : 0 < k := by unfold k; positivity
  let δ := k / (3 * B)
  have hδ : 0 < δ := by unfold δ; positivity
  have hA : 0 < (a - 2 * (↑k:ℂ)).re := by
    simp [k,Complex.mul_re]
    linarith
  refine ⟨δ,raw (a - 2 * ↑k) (C * Complex.exp ↑k) b,hδ,?_⟩
  filter_upwards [h,raw_ae hA (C * Complex.exp ↑k) b] with x hx hg
  have h₁ : raw (a - 2 * ↑k) (C * Complex.exp ↑k) b x =
      p x * Complex.exp (Complex.ofReal (k * (1 + ‖x‖^2))) := by
    rw [hg,hx,mul_assoc,mul_assoc,← Complex.exp_add,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h₁,norm_mul,Complex.norm_exp,Complex.ofReal_re]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_left (hQ x) (by positivity : 0 ≤ 3 * δ)).trans ?_
  exact le_of_eq (by unfold δ; field_simp)

private theorem raw_curve (h : TangentForm p e) (hp : Width a p) :
    ∃ r : ℝ → PlaneH, r 0 = p ∧ HasDerivAt r e 0 ∧
      ∀ᶠ t in 𝓝 0, ∃ (A C : ℂ) (b : Plane₂ →L[ℝ] ℂ), 0 < A.re ∧ C ≠ 0 ∧
        ∀ᵐ x ∂volume, r t x = C * Complex.exp (-A*(↑‖x‖:ℂ)^2/2 + b x) := by
  obtain ⟨α,β,L,he⟩ := h
  obtain ⟨δ,g,hδ,hg⟩ := majorant hp α β L
  obtain ⟨_,ha,C,b,hC,hp'⟩ := hp
  let A := fun t : ℝ => a - 2 * ↑t * β
  let D := fun t : ℝ => C * Complex.exp (↑t * α)
  let B := fun t : ℝ => b + (↑t:ℂ) • L
  let r := fun t => raw (A t) (D t) (B t)
  have hc : Continuous (fun t : ℝ => (A t).re) := by unfold A; fun_prop
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), 0 < (A t).re :=
    (hc.tendsto 0).eventually (lt_mem_nhds (show 0 < (A 0).re by simpa [A] using ha))
  have hr : ∀ᶠ t in 𝓝 (0:ℝ), ∀ᵐ x ∂volume,
      r t x = p x * Complex.exp (↑t * (α + L x + β * (↑‖x‖ : ℂ)^2)) := by
    filter_upwards [ht] with t hA
    filter_upwards [raw_ae hA (D t) (B t),hp'] with x hx h
    unfold r
    rw [hx,h]
    change C * Complex.exp (↑t * α) *
      Complex.exp (-(a - 2 * ↑t * β) * (↑‖x‖:ℂ)^2 / 2 + (b x + ↑t * L x)) = _
    rw [mul_assoc C,mul_assoc C,← Complex.exp_add,← Complex.exp_add]
    congr 2
    ring
  obtain ⟨h0,hd⟩ := tilt_deriv (Q := fun x => α + L x + β * (↑‖x‖ : ℂ)^2) hδ hg he hr
  refine ⟨r,h0,hd,?_⟩
  filter_upwards [ht] with t hA
  exact ⟨A t,D t,B t,hA,mul_ne_zero hC (Complex.exp_ne_zero _),raw_ae hA _ _⟩

/-- The normalized curve maintains the desired derivative, since the real
part of the pairing with the base point vanishes. -/
theorem TangentForm.curve (h : TangentForm p e) (hp : Width a p) (he : ⟪p,e⟫_ℂ = 0) :
    ∃ r : ℝ → PlaneH, r 0 = p ∧ (∀ᶠ t in 𝓝 0, ∃ A : ℂ, Width A (r t)) ∧
      HasDerivAt r e 0 := by
  obtain ⟨r,h0,hd,hr⟩ := raw_curve h hp
  let u := fun t => ‖r t‖⁻¹ • r t
  have hn : ‖r 0‖ = 1 := by rw [h0,hp.1]
  have hdn : HasDerivAt (fun t => ‖r t‖) 0 0 := by
    have he' : ⟪e,p⟫_ℂ = 0 := inner_eq_zero_symm.mp he
    have hcx := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hd.inner ℂ hd)
    have hd2 : HasDerivAt (fun t => ‖r t‖^2) 0 0 := by
      simpa [Function.comp_def,inner_self_eq_norm_sq_to_K,h0,he,he',← Complex.ofReal_pow,← RCLike.ofReal_pow] using hcx
    simpa [Real.sqrt_sq (norm_nonneg _)] using hd2.sqrt (show ‖r 0‖^2 ≠ 0 by simp [hn])
  refine ⟨u,by simp [u,h0,hp.1],?_,?_⟩
  · have hpos := hdn.continuousAt.eventually (lt_mem_nhds (show 0 < ‖r 0‖ by simp [hn]))
    filter_upwards [hr,hpos] with t ht ht'
    obtain ⟨A,C,b,hA,hC,hx⟩ := ht
    have hn' : 0 < ‖r t‖ := ht'
    have hc : (↑‖r t‖⁻¹:ℂ) ≠ 0 := by exact_mod_cast (inv_ne_zero hn'.ne')
    refine ⟨A,?_,hA,(↑‖r t‖⁻¹:ℂ)*C,b,mul_ne_zero hc hC,?_⟩
    · unfold u
      rw [norm_smul,norm_inv,Real.norm_of_nonneg hn'.le,inv_mul_cancel₀ hn'.ne']
    · filter_upwards [Lp.coeFn_smul (‖r t‖⁻¹) (r t),hx] with x h₁ h₂
      unfold u
      erw [h₁,Pi.smul_apply,h₂,← Complex.coe_smul _ (_:ℂ),smul_eq_mul,mul_assoc]
  · have hi := hdn.inv (show ‖r 0‖ ≠ 0 by simp [hn])
    have hh := hi.smul hd
    change HasDerivAt (fun t : ℝ => ‖r t‖⁻¹ • r t) _ 0 at hh
    simpa [u,Pi.inv_def,hn] using hh

end Strichartz.Free.Gauss.Signed
