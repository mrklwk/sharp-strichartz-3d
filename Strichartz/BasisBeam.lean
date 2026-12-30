module

public import Strichartz.BasisLineLow
import all Strichartz.BasisLineLow

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The sum-and-difference map preserves total Hermite degree. The packet
parameters undergo the same orthogonal transformation as the two spatial
coordinates. Comparing coefficients in the two parameters separately
turns simultaneous homogeneity into a selection rule. -/
noncomputable section
open MeasureTheory Filter Real
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock.Basis
open ProductL2

def mix (z w : ℂ) := (↑√2 : ℂ)/2 * (z+w)

theorem mix_sq (z w : ℂ) : mix z w ^ 2 + mix z (-w) ^ 2 = z^2 + w^2 := by
  have hs : (↑√2 : ℂ)^2 = 2 := by exact_mod_cast sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp only [mix,mul_pow,div_pow,hs]
  ring

theorem kernel_mix (a z w : ℂ) (p : ℝ × ℝ) :
    kernel a z (frame p).1 * kernel a w (frame p).2 =
      kernel a (mix z w) p.1 * kernel a (mix z (-w)) p.2 := by
  have hn := frame_norm p
  simp only [Real.norm_eq_abs,sq_abs] at hn
  have hq : ((frame p).1 : ℂ)^2 + ((frame p).2 : ℂ)^2 = (p.1:ℂ)^2 + (p.2:ℂ)^2 := by
    exact_mod_cast hn
  have hl : z * ((frame p).1:ℂ) + w * ((frame p).2:ℂ) =
      mix z w * p.1 + mix z (-w) * p.2 := by
    simp only [mix,frame,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_add,
      Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat]
    ring
  simp only [kernel,← Complex.exp_add,Complex.ofReal_mul]
  congr 1
  linear_combination -a/2 * hq + (scale a:ℂ) * hl

variable {a : ℂ} (ha : 0 < a.re)

theorem packet_mix (z w : ℂ) :
    beam (tensor (packet ha z) (packet ha w)) =
      tensor (packet ha (mix z w)) (packet ha (mix z (-w))) := by
  apply Lp.ext
  filter_upwards [beam_ae (tensor (packet ha z) (packet ha w)),
    preserves.quasiMeasurePreserving.ae (packet_tensor ha z w),
    packet_tensor ha (mix z w) (mix z (-w))] with p hp h₁ h₂
  exact hp.trans (h₁.trans ((kernel_mix a z w p).trans h₂.symm))

theorem gen_mix (z w : ℂ) :
    beam (tensor (gen ha z) (gen ha w)) =
      tensor (gen ha (mix z w)) (gen ha (mix z (-w))) := by
  simp only [gen,tensor_smul,map_smul,packet_mix,div_mul_div_comm,← Complex.exp_add]
  have he : -z^2/2 + -w^2/2 = -mix z w^2/2 + -mix z (-w)^2/2 := by
    linear_combination (mix_sq z w)/2
  rw [he]

theorem gen_scalar_series (L : LineH →L[ℂ] ℂ) (r : ℂ) :
    HasFPowerSeriesAt (fun z => L (gen ha (r*z)))
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n => r^n * L (h ha n) / (↑√(n.factorial:ℝ):ℂ))) 0 := by
  rw [hasFPowerSeriesAt_iff]
  refine Eventually.of_forall fun z => ?_
  rw [zero_add]
  refine (L.hasSum (expansion (gen ha) (gram ha) (total ha) (r*z))).congr_fun fun n => ?_
  rw [FormalMultilinearSeries.coeff_ofScalars,series_coeff,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_pow]
  change z^n * (r^n * L (h ha n) / (↑√(n.factorial:ℝ):ℂ)) =
    r^n * z^n * ((↑√(n.factorial:ℝ):ℂ)⁻¹ * L (h ha n))
  ring

theorem gen_dilate (L K : LineH →L[ℂ] ℂ) (r : ℂ)
    (hh : ∀ z, L (gen ha (r*z)) = K (gen ha z)) (n : ℕ) :
    r^n * L (h ha n) = K (h ha n) := by
  have hh' := (gen_scalar_series ha L r).eq_formalMultilinearSeries_of_eventually
    (gen_scalar_series ha K 1) (Eventually.of_forall fun z => by simpa using hh z)
  have he := congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ hh') n
  have hn : (↑√(n.factorial:ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (show (0:ℝ) < n.factorial by
      exact_mod_cast Nat.factorial_pos n)).ne'
  simpa only [one_pow,one_mul,div_left_inj' hn] using he

/-- A functional homogeneous of degree d on two coherent parameters
has coefficients supported on the antidiagonal of total degree d. -/
theorem homogeneous_support (L : Row.K →L[ℂ] ℂ) (d : ℕ)
    (hom : ∀ z w, L (tensor (gen ha (2*z)) (gen ha (2*w))) =
      (2:ℂ)^d * L (tensor (gen ha z) (gen ha w))) (i j : ℕ) (hne : i+j ≠ d) :
    L (tensor (h ha i) (h ha j)) = 0 := by
  have hi (w : ℂ) : (2:ℂ)^i * L (tensor (h ha i) (gen ha (2*w))) =
      (2:ℂ)^d * L (tensor (h ha i) (gen ha w)) :=
    gen_dilate ha (L.comp (Row.col (gen ha (2*w))))
      ((2:ℂ)^d • L.comp (Row.col (gen ha w))) 2 (fun z => hom z w) i
  have hj : (2:ℂ)^j * ((2:ℂ)^i * L (tensor (h ha i) (h ha j))) =
      (2:ℂ)^d * L (tensor (h ha i) (h ha j)) :=
    gen_dilate ha ((2:ℂ)^i • L.comp (Row.row (h ha i)))
      ((2:ℂ)^d • L.comp (Row.row (h ha i))) 2 hi j
  rw [mul_left_comm,← mul_assoc,← pow_add] at hj
  by_contra hc
  have he : (2:ℂ)^(i+j) = 2^d := mul_right_cancel₀ hc hj
  apply hne
  apply Nat.pow_right_injective (a := 2) le_rfl
  exact_mod_cast he

theorem beam_support (i j s t : ℕ) (hne : i+j ≠ s+t) :
    ⟪beam (tensor (h ha i) (h ha j)),tensor (h ha s) (h ha t)⟫_ℂ = 0 := by
  rw [inner_eq_zero_symm]
  let L := (innerSL ℂ (tensor (h ha s) (h ha t))).comp beam.toContinuousLinearMap
  refine homogeneous_support ha L (s+t) ?_ i j hne
  intro z w
  change ⟪tensor (h ha s) (h ha t),beam (tensor (gen ha (2*z)) (gen ha (2*w)))⟫_ℂ =
    (2:ℂ)^(s+t) * ⟪tensor (h ha s) (h ha t),beam (tensor (gen ha z) (gen ha w))⟫_ℂ
  have h₁ : mix (2*z) (2*w) = 2 * mix z w := by unfold mix; ring
  have h₂ : mix (2*z) (-(2*w)) = 2 * mix z (-w) := by unfold mix; ring
  rw [gen_mix,gen_mix,h₁,h₂,inner_tensor,inner_tensor,h_gen,h_gen,h_gen,h_gen,
    mul_pow,mul_pow,pow_add]
  ring

/-- A line cutoff at N in both slots gives an exact output cutoff of 2N. -/
theorem beam_cutoff {u v : LineH} {N : ℕ}
    (hu : u ∈ Submodule.span ℂ ((h ha) '' Set.Iic N))
    (hv : v ∈ Submodule.span ℂ ((h ha) '' Set.Iic N))
    (s t : ℕ) (hlt : 2*N < s+t) :
    ⟪beam (tensor u v),tensor (h ha s) (h ha t)⟫_ℂ = 0 := by
  refine Submodule.span_induction₂
    (p := fun x y _ _ => ⟪beam (tensor x y),tensor (h ha s) (h ha t)⟫_ℂ = 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu hv
  · rintro _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
    rw [Set.mem_Iic] at hi hj
    exact beam_support ha i j s t (by omega)
  · intro y _
    rw [← Row.col_apply,map_zero,map_zero,inner_zero_left]
  · intro x _
    rw [← Row.row_apply,map_zero,map_zero,inner_zero_left]
  · intro x y z _ _ _ hx hy
    rw [← Row.col_apply,map_add,Row.col_apply,Row.col_apply,map_add,inner_add_left,hx,hy,zero_add]
  · intro x y z _ _ _ hy hz
    rw [← Row.row_apply,map_add,Row.row_apply,Row.row_apply,map_add,inner_add_left,hy,hz,zero_add]
  · intro c x y _ _ hx
    rw [← Row.col_apply,map_smul,Row.col_apply,map_smul,inner_smul_left,hx,mul_zero]
  · intro c x y _ _ hy
    rw [← Row.row_apply,map_smul,Row.row_apply,map_smul,inner_smul_left,hy,mul_zero]

end Strichartz.Free.Gauss.Line.Fock.Basis
