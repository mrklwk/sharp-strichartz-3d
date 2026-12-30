module

public import Strichartz.ArcInputs
import all Strichartz.ArcInputs
public import Strichartz.TripleTensorDefs
import all Strichartz.TripleTensorDefs

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Passage to the actual shifted line coefficients. -/
noncomputable section
open scoped InnerProductSpace Topology
open Finset Filter
namespace Strichartz
namespace TripleBlock

def lineCoeff (e : HilbertBasis ℕ ℂ Free.LineH) (v : Free.LineH) (j : ℕ) : ℂ :=
  ⟪e j,v⟫_ℂ / (Real.sqrt j.factorial : ℂ)

theorem coeff_mass (e : HilbertBasis ℕ ℂ Free.LineH) (v : Free.LineH) (j : ℕ) :
    (j.factorial : ℝ) * ‖lineCoeff e v j‖^2 = ‖⟪v,e j⟫_ℂ‖^2 := by
  have h : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [lineCoeff,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow,Real.sq_sqrt h.le,norm_inner_symm (e j) v]
  field_simp

theorem tail_limit (f : ℕ → ℂ) {u : ℝ}
    (hu : HasSum (fun j : ℕ => ((j+1).factorial : ℝ)*‖f (j+1)‖^2) u) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ (2/5-2/9)*u ∧
    Tendsto (fun N => tailZ N f) atTop (𝓝 z) := by
  let g := fun j : ℕ => (2/5-(x (j+1):ℝ))*(((j+1).factorial:ℝ)*‖f (j+1)‖^2)
  have h₀ (j : ℕ) : 0 ≤ g j :=
    mul_nonneg (sub_nonneg.mpr (x_bounds _).2) (by positivity)
  have hs : Summable g := Summable.of_nonneg_of_le h₀
    (fun j => mul_le_mul_of_nonneg_right
      (sub_le_sub_left (x_bounds (j+1)).1 (2/5)) (by positivity))
    (hu.mul_left (2/5-2/9)).summable
  have hz : Tendsto (fun N => tailZ N f) atTop (𝓝 (∑' i, g i)) := hs.hasSum.tendsto_sum_nat
  exact ⟨_,tsum_nonneg h₀,le_of_tendsto_of_tendsto' hz
    (hu.tendsto_sum_nat.const_mul (2/5-2/9)) (fun N => tailZ_le N f),hz⟩

end TripleBlock
namespace Free.Decomposition
open Gauss Gauss.Line.Fock TripleBlock
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} {p : LineH}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem line_coeff (hp : d.BestLine a p) :
    ∃ c : ℂ, let f := lineCoeff (Basis.shifted hp.1.2.1 c) (d.v o₁)
    f 1 = 0 ∧ f 2 = 0 ∧ ‖f 0‖^2 = 1-d.miss p ∧
    HasSum (fun j : ℕ => ((j+1).factorial:ℝ)*‖f (j+1)‖^2) (d.miss p) := by
  obtain ⟨c,z,hz,he,h₁,h₂⟩ := d.line_tangent hp
  let e := Basis.shifted hp.1.2.1 c
  have hh : ‖⟪d.v o₁,e 0⟫_ℂ‖^2 = 1-d.miss p := by
    rw [miss,sub_sub_cancel,lineHit,show p = z • e 0 from he,inner_smul_right,norm_mul,hz,one_mul]
  refine ⟨c,?_,?_,?_,?_⟩
  · simp only [lineCoeff,inner_eq_zero_symm.mp h₁,zero_div]
  · simp only [lineCoeff,inner_eq_zero_symm.mp h₂,zero_div]
  · simpa using (coeff_mass e (d.v o₁) 0).trans hh
  simp_rw [coeff_mass]
  rw [hasSum_nat_add_iff (f:=fun i => ‖⟪d.v o₁,e i⟫_ℂ‖^2) 1,sum_range_one,hh,
    add_sub_cancel,← one_pow 2,← d.line.norm_eq_one o₁]
  exact ProductL2.basis_tight e (d.v o₁)

end Free.Decomposition
end Strichartz
