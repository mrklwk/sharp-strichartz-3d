module

public import Strichartz.StabilityRows
import all Strichartz.StabilityRows
public import Strichartz.CubeFourier
import all Strichartz.CubeFourier
public import Strichartz.ProductTotal
import all Strichartz.ProductTotal
public import Strichartz.SharpGaussNearest
import all Strichartz.SharpGaussNearest

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Splitting an actual normalized isotropic Gaussian along a coordinate.
The two factors are normalized separately with reciprocal constants.
This works for both the 3 = 2 + 1 and 2 = 1 + 1 splittings. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.Stability
open Gauss ProductL2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

private theorem slice_mem {A : E → ℂ} {B : ℝ → ℂ} (ha : Continuous A) (hb : Continuous B)
    (ha' : ∀ x, A x ≠ 0) (hb' : ∀ y, B y ≠ 0)
    (hm : MemLp (fun z : E × ℝ => A z.1 * B z.2) 2 (volume.prod volume)) :
    MemLp A 2 volume ∧ MemLp B 2 volume := by
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  obtain ⟨y,hy⟩ := hi.prod_left_ae.exists
  obtain ⟨x,hx⟩ := hi.prod_right_ae.exists
  have h₁ : MemLp (fun z => A z * B y) 2 volume :=
    (memLp_two_iff_integrable_sq_norm (ha.mul continuous_const).aestronglyMeasurable).mpr hy
  have h₂ : MemLp (fun z => A x * B z) 2 volume :=
    (memLp_two_iff_integrable_sq_norm (continuous_const.mul hb).aestronglyMeasurable).mpr hx
  constructor
  · refine (h₁.const_mul (B y)⁻¹).ae_eq ?_
    filter_upwards with z
    rw [mul_comm (A z),inv_mul_cancel_left₀ (hb' y)]
  · refine (h₂.const_mul (A x)⁻¹).ae_eq ?_
    filter_upwards with z
    rw [inv_mul_cancel_left₀ (ha' x)]

private theorem normalize_factor {a C : ℂ} {b : E →L[ℝ] ℂ}
    (ha : 0 < a.re) (hC : C ≠ 0)
    {u : Lp ℂ 2 (volume : Measure E)} (hu : ‖u‖ ≠ 0)
    (he : ∀ᵐ x ∂volume, u x = C * Complex.exp (-a*(↑‖x‖:ℂ)^2/2 + b x)) :
    Width a ((‖u‖:ℂ)⁻¹ • u) := by
  have hu' : (‖u‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  refine ⟨?_,ha,(‖u‖:ℂ)⁻¹*C,b,mul_ne_zero (inv_ne_zero hu') hC,?_⟩
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hu]
  · filter_upwards [he,Lp.coeFn_smul (‖u‖:ℂ)⁻¹ u] with z hz he'
    rw [he',Pi.smul_apply,smul_eq_mul,hz,mul_assoc]

set_option maxHeartbeats 1800000 in
theorem split_width {a : ℂ} {p : Lp ℂ 2 (volume : Measure (WithLp 2 (E × ℝ)))}
    (hp : Width a p) :
    ∃ (u : Lp ℂ 2 (volume : Measure E)) (v : LineH),
      Width a u ∧ Width a v ∧ ∀ᵐ x ∂volume, p x = u x.ofLp.1 * v x.ofLp.2 := by
  obtain ⟨hp,ha,C,b,hC,he⟩ := hp
  let J := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap
  let b₁ := b.comp (J.comp (ContinuousLinearMap.inl ℝ E ℝ))
  let b₂ := b.comp (J.comp (ContinuousLinearMap.inr ℝ E ℝ))
  let A := fun x : E => C * Complex.exp (-a*(↑‖x‖:ℂ)^2/2 + b₁ x)
  let B := fun y : ℝ => (1:ℂ) * Complex.exp (-a*(↑‖y‖:ℂ)^2/2 + b₂ y)
  have hsplit : ∀ᵐ x ∂volume, p x = A x.ofLp.1 * B x.ofLp.2 := by
    filter_upwards [he] with x hx
    have hB : b x = b₁ x.ofLp.1 + b₂ x.ofLp.2 := by
      have h : x = WithLp.toLp 2 (x.ofLp.1,(0:ℝ)) + WithLp.toLp 2 ((0:E),x.ofLp.2) := by
        rw [← WithLp.toLp_add]
        simp
        rfl
      exact (congrArg b h).trans (map_add _ _ _)
    have hnorm : (↑‖x‖:ℂ)^2 = (↑‖x.ofLp.1‖:ℂ)^2 + (↑‖x.ofLp.2‖:ℂ)^2 := by
      exact_mod_cast WithLp.prod_norm_sq_eq_of_L2 x
    unfold A B
    rw [hx,hB,hnorm,one_mul,mul_assoc,← Complex.exp_add]
    congr 2
    ring
  have hj : MeasurePreserving (WithLp.toLp 2 : E × ℝ → WithLp 2 (E × ℝ))
      ((volume : Measure E).prod (volume : Measure ℝ)) volume := by
    rw [← Measure.volume_eq_prod]
    exact WithLp.volume_preserving_toLp E ℝ
  have hmem : MemLp (fun z : E × ℝ => A z.1 * B z.2) 2 (volume.prod volume) :=
    ((Lp.memLp p).comp_measurePreserving hj).ae_eq (hj.quasiMeasurePreserving.ae hsplit)
  obtain ⟨hA,hB⟩ := slice_mem (A := A) (B := B) (by unfold A; fun_prop) (by unfold B; fun_prop)
    (fun z => mul_ne_zero hC (Complex.exp_ne_zero _))
    (fun z => mul_ne_zero one_ne_zero (Complex.exp_ne_zero _)) hmem
  let u := hA.toLp A
  let v := hB.toLp B
  have huv : ∀ᵐ z ∂((volume : Measure E).prod (volume : Measure ℝ)),
      p (WithLp.toLp 2 z) = u z.1 * v z.2 := by
    filter_upwards [hj.quasiMeasurePreserving.ae hsplit,
      Measure.quasiMeasurePreserving_fst.ae hA.coeFn_toLp,
      Measure.quasiMeasurePreserving_snd.ae hB.coeFn_toLp] with z hz h₁ h₂
    exact hz.trans (congrArg₂ (· * ·) h₁ h₂).symm
  have ht : Lp.compMeasurePreserving _ hj p = tensor u v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving p hj,huv,tensor_ae u v] with z h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃.symm)
  have hn : ‖u‖ * ‖v‖ = 1 := by
    rw [← norm_tensor,← ht,Lp.norm_compMeasurePreserving,hp]
  have hu : ‖u‖ ≠ 0 := left_ne_zero_of_mul_eq_one hn
  have hv : ‖v‖ ≠ 0 := right_ne_zero_of_mul_eq_one hn
  refine ⟨_,_,normalize_factor (b := b₁) ha hC hu hA.coeFn_toLp,
    normalize_factor (b := b₂) ha one_ne_zero hv hB.coeFn_toLp,?_⟩
  have ho : MeasurePreserving (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ)
      volume ((volume : Measure E).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact WithLp.volume_preserving_ofLp E ℝ
  have hs : ∀ᵐ z ∂((volume : Measure E).prod (volume : Measure ℝ)),
      p (WithLp.toLp 2 z) = ((‖u‖:ℂ)⁻¹ • u : Lp ℂ 2 (volume : Measure E)) z.1 *
        ((‖v‖:ℂ)⁻¹ • v : LineH) z.2 := by
    filter_upwards [huv,Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul (‖u‖:ℂ)⁻¹ u),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul (‖v‖:ℂ)⁻¹ v)] with z hz h₁ h₂
    rw [hz,h₁,h₂,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_mul_mul_comm,← mul_inv,← Complex.ofReal_mul,hn,Complex.ofReal_one,inv_one,one_mul]
  exact ho.quasiMeasurePreserving.ae hs

end Strichartz.Free.Stability
