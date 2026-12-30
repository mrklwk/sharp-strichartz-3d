module

public import Strichartz.SmoothAngleDefs
import all Strichartz.SmoothAngleDefs
public import Strichartz.LensTransfer
import all Strichartz.LensTransfer
public import Strichartz.SmoothSequence
import all Strichartz.SmoothSequence
public import Strichartz.SmoothEuler
import all Strichartz.SmoothEuler
public import Strichartz.SmoothPairing
import all Strichartz.SmoothPairing

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Exact angular identities at the regularized maximum

All three factors in a compact Euler test are evaluated at the regularized
state, while the input inner product is taken before regularization.
The statements hold for every bounded complex-linear map on the input.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Variational
open Lens SmoothMax
variable {S : H →L[ℂ] H} {f : H}

/-- The usual angular evolution is bounded and linear on the entire input space. -/
theorem angular_evolution : Evolution oscMeasure (compactify U) := by
  have he := evolution_inverse (U := U) ⟨linear_U,finite⟩ measurable_U
  have hn : ENNReal.ofReal Space.gaussDen⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr Free.den_pos)).ne'
  exact ⟨fun a b x y => osc_ae (he.linear a b x y),fun g =>
    (integrable_smul_measure hn ENNReal.ofReal_ne_top).mp (he.finite g)⟩

theorem angular_mass (g : H) :
    mass oscMeasure (compactify U g) = oscValue g := by
  have h := relates_compactify (U := U) (fun f => (finite f).aestronglyMeasurable)
  have he := evolution_inverse (U := U) ⟨linear_U,finite⟩ measurable_U
  rw [osc_mass,oscValue,(h.mass he g).2,mul_div_cancel_left₀ _ constant_pos.ne']

theorem angular_maximum (h : Maximizer J S f) :
    Evolution oscMeasure (fun g => compactify U (S g)) ∧
    Maximum oscMeasure (fun g => compactify U (S g)) (oscValue (S f)) f := by
  refine ⟨⟨?_,fun g => angular_evolution.finite (S g)⟩,h.1,angular_mass _,?_⟩
  · intro a b g k
    have hs (r : ℝ) (v : H) : S (r • v) = r • S v := by
      simpa only [Complex.coe_smul] using S.map_smul (r:ℂ) v
    simp only [map_add,hs]
    exact angular_evolution.linear a b (S g) (S k)
  · intro g
    have hm := law.maximizer_bound h g
    rw [angular_mass,oscValue,oscValue,mul_assoc,div_mul_eq_mul_div,
      ← Real.rpow_natCast_mul (norm_nonneg g),
      show (↑(2:ℕ):ℝ)*(5/3:ℝ) = 10/3 by norm_num]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm constant_pos.le)
      Free.den_pos.le

theorem angular_level (h : constant ≤ J f) :
    0 < oscValue f ∧ (3/5)^3 ≤ (π*oscValue f)^2 := by
  have hk := (one_le_div constant_pos).mpr h
  have hb : Space.gaussDen ≤ oscValue f := le_mul_of_one_le_right Free.den_pos.le hk
  refine ⟨Free.den_pos.trans_le hb,?_⟩
  refine LE.le.trans ?_ (pow_le_pow_left₀ (mul_nonneg pi_pos.le Free.den_pos.le)
    (mul_le_mul_of_nonneg_left hb pi_pos.le) 2)
  unfold Space.gaussDen
  rw [← mul_assoc,mul_inv_cancel₀ pi_pos.ne',one_mul,
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3/5),
    show (3/2:ℝ) * ↑(2:ℕ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]

private theorem norm_test_angular {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V} (hf : ‖f‖ = 1) (g : V) (r : ℝ) :
    ‖f + r • g‖^2 = 1 + 2*r*⟪f,g⟫_ℝ + r^2*‖g‖^2 := by
  rw [norm_add_sq_real,hf,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,one_pow,mul_assoc (2:ℝ) r]

/-- This identity needs no positive-pairing condition. -/
theorem angular_euler (hm : Maximizer J S f) (g : H)
    {v : ℝ × Lens.Space → ℂ} (hv : compactify U (S g) =ᵐ[oscMeasure] v) :
    Integrable (fun z => ‖compactify U (S f) z‖^(4/3:ℝ) *
      (star (compactify U (S f) z) * v z).re) oscMeasure ∧
    (∫ z, ‖compactify U (S f) z‖^(4/3:ℝ) *
      (star (compactify U (S f) z) * v z).re ∂oscMeasure) = oscValue (S f) * ⟪f,g⟫_ℝ := by
  obtain ⟨L,M⟩ := angular_maximum hm
  have he (r : ℝ) : compactify U (S (f+r • g)) =ᵐ[oscMeasure]
      fun z => compactify U (S f) z + r • v z := by
    have hh := L.linear 1 r f g
    rw [one_smul] at hh
    filter_upwards [hh,hv] with z hz hz'
    exact hz.trans (congrArg₂ (· + ·) (one_smul ℝ (compactify U (S f) z))
      (congrArg (fun x : ℂ => r • x) hz'))
  refine euler_direction (W := ‖g‖^2) (u := compactify U (S f)) (v := v) ?_ M.value ?_
  · intro r
    apply (L.finite (f+r • g)).congr
    filter_upwards [he r] with z hz
    exact congrArg density hz
  · intro r
    have hb := M.bound (f+r • g)
    rw [← norm_test_angular hm.1 g r]
    unfold mass at hb
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hb
    filter_upwards [he r] with z hz
    exact congrArg density hz.symm

end Strichartz.Free.Variational

/-! # A product direction at the smoothed maximum

The input overlap and the upper bound on the plane integral may differ.
The two Cauchy–Schwarz inequalities use the actual angular mass.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Variational
open Lens SmoothMax
variable {S : H →L[ℂ] H} {f g : H} {a b L : ℝ}

theorem angular_test (hm : Maximizer J S f) (hc : 0 < oscValue (S f))
    (ha : 0 < a) (hb : 0 ≤ b)
    {G W : ℝ × Lens.Space → ℝ} (hpair : ⟪f,g⟫_ℝ = a)
    (hG : Measurable G) (hW : Measurable W)
    (hG₀ : ∀ z, 0 ≤ G z) (hW₀ : ∀ z, 0 ≤ W z)
    (hpoint : ∀ᵐ z ∂oscMeasure, ‖compactify U (S g) z‖ ≤ √(G z)*√(W z))
    (iP : Integrable (fun z => ‖compactify U (S f) z‖^2 * G z) oscMeasure)
    (eP : (∫ z, ‖compactify U (S f) z‖^2 * G z ∂oscMeasure) ≤ b/(2*π))
    (iV : Integrable (fun z => ‖compactify U (S f) z‖^2 * W z^2) oscMeasure)
    (eV : (∫ z, ‖compactify U (S f) z‖^2 * W z^2 ∂oscMeasure) ≤ L/(π*√3)) :
    4*√3*(π*oscValue (S f))^3*a^4 ≤ L*b^2 := by
  obtain ⟨iE,eE⟩ := angular_euler hm g Filter.EventuallyEq.rfl
  rw [hpair] at eE
  have hu : Measurable (compactify U (S f)) := inverse_measurable (measurable_U _)
  exact smooth_pairing_le hc ha hb hu hG hW hG₀ hW₀ hpoint
    (angular_evolution.finite _) (angular_mass _) iP eP iV eV iE eE

theorem angular_single (hm : Maximizer J S f) (hc : 0 < oscValue (S f))
    (ha : 0 < a) (hb : 0 ≤ b)
    {P V : ℝ × Lens.Space → ℂ}
    (hv : compactify U (S g) =ᵐ[oscMeasure] fun z => P z * V z)
    (hpair : ⟪f,g⟫_ℝ = a)
    (hP : Measurable P) (hV : Measurable V)
    (iP : Integrable (fun z => ‖compactify U (S f) z‖^2 * ‖P z‖^2) oscMeasure)
    (eP : (∫ z, ‖compactify U (S f) z‖^2 * ‖P z‖^2 ∂oscMeasure) ≤ b/(2*π))
    (iV : Integrable (fun z => ‖compactify U (S f) z‖^2 * (‖V z‖^2)^2) oscMeasure)
    (eV : (∫ z, ‖compactify U (S f) z‖^2 * (‖V z‖^2)^2 ∂oscMeasure) ≤ L/(π*√3)) :
    4*√3*(π*oscValue (S f))^3*a^4 ≤ L*b^2 := by
  refine angular_test hm hc ha hb hpair (hP.norm.pow_const (2:ℕ)) (hV.norm.pow_const (2:ℕ))
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) ?_ iP eP iV eV
  filter_upwards [hv] with z hz
  change ‖compactify U (S g) z‖ ≤ √(‖P z‖^2)*√(‖V z‖^2)
  rw [hz,norm_mul,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]

end Strichartz.Free.Variational

/-! # Two product directions at the smoothed maximum

The scaling by the ratio of input overlap to plane bound is performed
inside the theorem. Only the line integral of the combined density is needed.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Variational
open Lens SmoothMax
variable {S : H →L[ℂ] H} {f g g' : H} {a b a' b' L : ℝ}

private theorem product_sum_bound (r s : ℝ) (P V Q W : ℂ) :
    ‖r • (P*V) + s • (Q*W)‖ ≤
    √(r^2*‖P‖^2 + s^2*‖Q‖^2) * √(‖V‖^2 + ‖W‖^2) := by
  refine (norm_add_le _ _).trans ?_
  simp only [Complex.real_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have h := sq_nonneg (|r| *‖P‖*‖W‖ - |s| *‖Q‖*‖V‖)
  rw [sub_sq,mul_pow,mul_pow,mul_pow,mul_pow,sq_abs,sq_abs] at h
  rw [add_sq,mul_pow,mul_pow,mul_pow,mul_pow,sq_abs,sq_abs]
  linarith only [h]

private theorem scaled_plane {P : ℝ × Lens.Space → ℂ}
    (a : ℝ) (hb : 0 < b)
    (iP : Integrable (fun z => ‖compactify U (S f) z‖^2 * ‖P z‖^2) oscMeasure)
    (eP : (∫ z, ‖compactify U (S f) z‖^2 * ‖P z‖^2 ∂oscMeasure) ≤ b/(2*π)) :
    Integrable (fun z => ‖compactify U (S f) z‖^2 * ((a/b)^2*‖P z‖^2)) oscMeasure ∧
    (∫ z, ‖compactify U (S f) z‖^2 * ((a/b)^2*‖P z‖^2) ∂oscMeasure) ≤ (a^2/b)/(2*π) := by
  have eq : (fun z => ‖compactify U (S f) z‖^2 * ((a/b)^2*‖P z‖^2)) =
      fun z => (a/b)^2 * (‖compactify U (S f) z‖^2 * ‖P z‖^2) := by
    funext z
    ring
  rw [eq]
  refine ⟨iP.const_mul _,?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left eP (sq_nonneg _)).trans (le_of_eq ?_)
  field_simp

theorem angular_pair (hm : Maximizer J S f) (hc : 0 < oscValue (S f))
    (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    {P V Q W : ℝ × Lens.Space → ℂ}
    (hv : compactify U (S g) =ᵐ[oscMeasure] fun z => P z * V z)
    (hw : compactify U (S g') =ᵐ[oscMeasure] fun z => Q z * W z)
    (hpair : ⟪f,g⟫_ℝ = a) (hpair' : ⟪f,g'⟫_ℝ = a')
    (hP : Measurable P) (hV : Measurable V) (hQ : Measurable Q) (hW : Measurable W)
    (iP : Integrable (fun z => ‖compactify U (S f) z‖^2 * ‖P z‖^2) oscMeasure)
    (eP : (∫ z, ‖compactify U (S f) z‖^2 * ‖P z‖^2 ∂oscMeasure) ≤ b/(2*π))
    (iQ : Integrable (fun z => ‖compactify U (S f) z‖^2 * ‖Q z‖^2) oscMeasure)
    (eQ : (∫ z, ‖compactify U (S f) z‖^2 * ‖Q z‖^2 ∂oscMeasure) ≤ b'/(2*π))
    (iVW : Integrable (fun z => ‖compactify U (S f) z‖^2 * (‖V z‖^2 + ‖W z‖^2)^2) oscMeasure)
    (eVW : (∫ z, ‖compactify U (S f) z‖^2 * (‖V z‖^2 + ‖W z‖^2)^2 ∂oscMeasure) ≤ L/(π*√3)) :
    4*√3*(π*oscValue (S f))^3*(a^2/b + a'^2/b')^2 ≤ L := by
  let G := fun z => (a/b)^2*‖P z‖^2 + (a'/b')^2*‖Q z‖^2
  let D := fun z => ‖V z‖^2 + ‖W z‖^2
  have hp : 0 < a^2/b + a'^2/b' := by positivity
  have ht : ⟪f,(a/b) • g + (a'/b') • g'⟫_ℝ = a^2/b + a'^2/b' := by
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hpair,hpair']
    ring
  have hsum : ∀ᵐ z ∂oscMeasure, ‖compactify U (S ((a/b) • g + (a'/b') • g')) z‖ ≤
      √(G z) * √(D z) := by
    have hh := (angular_maximum hm).1.linear (a/b) (a'/b') g g'
    filter_upwards [hh,hv,hw] with z hz h1 h2
    rw [hz,h1,h2]
    exact product_sum_bound _ _ _ _ _ _
  obtain ⟨i₁,e₁⟩ := scaled_plane a hb iP eP
  obtain ⟨i₂,e₂⟩ := scaled_plane a' hb' iQ eQ
  have mG : Measurable G := by unfold G; fun_prop
  have mD : Measurable D := by unfold D; fun_prop
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  rw [mul_assoc,← pow_add]
  refine angular_test hm hc hp hp.le ht mG mD (fun z => by unfold G; positivity)
    (fun z => by unfold D; positivity) hsum ?_ ?_ iVW eVW
  · simp only [G,mul_add]
    exact i₁.add i₂
  · simp only [G,mul_add]
    rw [integral_add i₁ i₂,add_div]
    exact add_le_add e₁ e₂

end Strichartz.Free.Variational
