module

public import Strichartz.SmoothFreeProduct
import all Strichartz.SmoothFreeProduct

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Reweighting the leading Schmidt coefficient

The quadratic test replaces the leading coefficient by a new real number.
Every other coefficient is divided by the original leading coefficient.
This gives exact sums for both the planar and the line weights.
-/
noncomputable section
open scoped Classical
namespace Strichartz.Free.Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι) [Nonempty ι]
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

private theorem weighted_tail :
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

private theorem weighted_vector_tail :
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

theorem weighted_series (k : ℝ) :
    ∃ c : Unit ⊕ ι → ℝ, Summable (fun i => c i^2) ∧
      HasSum (fun i => (c i:ℂ) • separatedInput (d.g i) (d.v i)) (k • d.G + d.t • d.R) ∧
      HasSum (fun i => c i^2 * d.X o₁ i) (k^2*d.headPlane+d.t^2*d.mixedPlane) ∧
      HasSum (fun i => c i^2 * (if i = o₁ then 1 else (1/3:ℝ))) (k^2+d.t^2/3) := by
  let c : Unit ⊕ ι → ℝ := Sum.elim (fun _ => k) (fun i => d.a (.inr i) / d.first)
  have hm : HasSum (fun i => c (.inr i)^2) (d.t^2) := by
    rw [d.tail_ratio_sq]
    exact (d.tail_mass.div_const (d.first^2)).congr_fun fun _ => div_pow _ _ _
  refine ⟨c,Summable.sum _ (hasSum_unique _).summable hm.summable,?_,?_,?_⟩
  · apply HasSum.sum
    · simp only [Function.comp_def,c,Sum.elim_inl,Complex.coe_smul]
      exact hasSum_unique _
    · exact d.weighted_vector_tail
  · exact HasSum.sum (hasSum_unique _) d.weighted_tail
  · apply HasSum.sum
    · refine (hasSum_unique (fun _ : Unit => k^2)).congr_fun ?_
      rintro ⟨⟩
      simp only [Function.comp_apply,c,Sum.elim_inl,if_true,mul_one]
    · refine (hm.div_const 3).congr_fun fun i => ?_
      simp only [Function.comp_apply,Sum.inr_ne_inl,if_false,div_eq_mul_inv,one_mul]

end Strichartz.Free.Decomposition
