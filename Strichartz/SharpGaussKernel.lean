module

public import Strichartz.SharpGaussPureSpan
import all Strichartz.SharpGaussPureSpan
public import Strichartz.SharpGaussPureMean
import all Strichartz.SharpGaussPureMean

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Mixed moments of a finite sum of real translates

The offsets in the finite sum are relative to the reference packet. All
parameters of the shared Gaussian disappear from the final three formulas
for the norm, the quadratic moment, and the cubic moment.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss
open Lens Variational

def kernelSum (s : Finset R3) (c : R3 → ℂ) (x : Lens.Space) (z : ℂ) :=
  ∑ r ∈ s, c r * packetRatio r x z

def kernelGram (s : Finset R3) (c : R3 → ℂ) :=
  (∑ r ∈ s, ∑ t ∈ s,
    conj (c r)*c t*Complex.exp (-(↑‖t-r‖:ℂ)^2/4)).re

def kernelDensity (x : Lens.Space) := π ^ (-5/2:ℝ) * exp (-5/3*radiusSq x)

def kernelField (s : Finset R3) (c : R3 → ℂ) (φ : ℂ → ℝ) (z : ℝ × Lens.Space) :=
  kernelDensity z.2 * φ (kernelSum s c z.2 (diskPoint z.1))

def kernelMean (s : Finset R3) (c : R3 → ℂ) (φ : ℂ → ℝ) :=
  1/2 * ∫ z, kernelField s c φ z ∂(volume.restrict window).prod volume

def kernelSecond (s : Finset R3) (c : R3 → ℂ) :=
  kernelMean s c (fun z => ‖z‖^2)

def kernelThird (s : Finset R3) (c : R3 → ℂ) :=
  kernelMean s c (fun z => ‖z‖^2 * z.re)

theorem kernel_density (x : Lens.Space) : density (ground x) = kernelDensity x := by
  rw [density,ground_norm,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul pi_pos.le,← Real.exp_mul,kernelDensity]
  congr 2 <;> ring

theorem kernel_measurable (s : Finset R3) (c : R3 → ℂ) :
    Measurable (fun z : ℝ × Lens.Space => kernelSum s c z.2 (diskPoint z.1)) := by
  have hd : Measurable diskPoint :=
    (continuous_circleMap 0 1).measurable.comp measurable_id.neg
  have hx := coord_volume.measurable
  unfold kernelSum packetRatio
  fun_prop

theorem kernel_entire (s : Finset R3) (c : R3 → ℂ) (x : Lens.Space) :
    Differentiable ℂ (kernelSum s c x) := by
  unfold kernelSum packetRatio
  fun_prop

variable {a : ℝ} (ha : 0 < a) (b : ℝ) (p q : R3) {γ : ℂ}

def packetSum (γ : ℂ) (s : Finset R3) (c : R3 → ℂ) :=
  ∑ r ∈ s, c r • wave ha b p (q+r) γ

theorem exists_packetSum {v : H}
    (hv : v ∈ Submodule.span ℂ (Set.range (fun r : R3 => wave ha b p r γ))) :
    ∃ (s : Finset R3) (c : R3 → ℂ), v = packetSum ha b p q γ s c := by
  have hv' : v ∈ Submodule.span ℂ (Set.range (fun r : R3 => wave ha b p (q+r) γ)) := by
    refine Submodule.span_mono ?_ hv
    rintro _ ⟨r,rfl⟩
    exact ⟨r-q,by simp⟩
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv'
  exact ⟨c.support,c,hc.symm⟩

theorem packetSum_norm (hγ : ‖γ‖ = 1) (s : Finset R3) (c : R3 → ℂ) :
    ‖packetSum ha b p q γ s c‖^2 = kernelGram s c := by
  have he (u : H) : ‖u‖^2 = (⟪u,u⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow]
    exact (Complex.ofReal_re _).symm
  rw [he,packetSum,sum_inner,kernelGram]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [inner_smul_left,inner_smul_right,wave_inner ha b p _ _ hγ,add_sub_add_left_eq_sub,
    mul_assoc]

theorem packetSum_center (hγ : ‖γ‖ = 1) (s : Finset R3) (c : R3 → ℂ) (x : Lens.Space) :
    kernelSum s c x 0 = ⟪wave ha b p q γ,packetSum ha b p q γ s c⟫_ℂ := by
  rw [packetSum,inner_sum,kernelSum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [inner_smul_right,wave_inner ha b p _ _ hγ]
  simp [packetRatio]

private theorem U_add_slice (t : ℝ) (u v : H) (l : ℂ) :
    ∀ᵐ x ∂(volume : Measure Lens.Space),
      U (l • u + v) (t,x) = l*U u (t,x) + U v (t,x) := by
  have he : ∀ᵐ x ∂volume, flow t (l • u + v) x = l * flow t u x + flow t v x := by
    have hl := flow_linear t l 1 u v
    rw [one_smul,one_smul] at hl
    rw [hl]
    filter_upwards [Lp.coeFn_add (l • flow t u) (flow t v),
      Lp.coeFn_smul l (flow t u)] with x h₁ h₂
    rw [h₁,Pi.add_apply,h₂]
    rfl
  filter_upwards [U_slice t (l • u + v),U_slice t u,U_slice t v,
    coord_volume.quasiMeasurePreserving.ae he] with x h₁ h₂ h₃ h₄
  exact h₁.trans (h₄.trans (by rw [h₂,h₃]))

theorem packetSum_factor (γ : ℂ) (s : Finset R3) (c : R3 → ℂ) {θ : ℝ} (hθ : θ ∈ window) :
    ∀ᵐ x ∂(volume : Measure Lens.Space),
      U (packetSum ha b p q γ s c + wave ha b p q γ) (back a b θ,x) =
        U (wave ha b p q γ) (back a b θ,x) *
          (kernelSum s c (loc a b p q θ x) (diskPoint θ) + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [packetSum,kernelSum]
  | @insert r s hr ih =>
    have hs := U_add_slice (back a b θ) (wave ha b p (q+r) γ)
      (packetSum ha b p q γ s c + wave ha b p q γ) (c r)
    filter_upwards [hs,ih,packet_factor ha b p q γ (q+r) hθ] with x hx hy hz
    rw [add_sub_cancel_left] at hz
    rw [packetSum,Finset.sum_insert hr,add_assoc,← packetSum,hx,hy,hz,
      kernelSum,kernelSum,Finset.sum_insert hr]
    ring

theorem packetSum_relative (hγ : ‖γ‖ = 1) (s : Finset R3) (c : R3 → ℂ)
    {θ : ℝ} (hθ : θ ∈ window) :
    ∀ᵐ x ∂(volume : Measure Lens.Space),
      rel (packetSum ha b p q γ s c + wave ha b p q γ) (wave ha b p q γ) 1 (back a b θ,x) =
        kernelSum s c (loc a b p q θ x) (diskPoint θ) := by
  filter_upwards [packetSum_factor ha b p q γ s c hθ,packet_norm ha b p q hγ hθ]
    with x hx hu
  have hc := cos_pos_of_mem_Ioo hθ
  have hn : U (wave ha b p q γ) (back a b θ,x) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hu,ground_norm]
    positivity
  rw [rel,hx,Complex.ofReal_one,one_mul,mul_div_cancel_left₀ _ hn,add_sub_cancel_right]

theorem packetSum_integral (hγ : ‖γ‖ = 1) (s : Finset R3) (c : R3 → ℂ)
    {φ : ℂ → ℝ} (hφ : Measurable φ)
    (hi : Integrable (fun y => density (U (wave ha b p q γ) y) *
      φ (rel (packetSum ha b p q γ s c + wave ha b p q γ) (wave ha b p q γ) 1 y))) :
    Integrable (kernelField s c φ) ((volume.restrict window).prod volume) ∧
    (∫ y, density (U (wave ha b p q γ) y) *
      φ (rel (packetSum ha b p q γ s c + wave ha b p q γ) (wave ha b p q γ) 1 y)) =
      kernelMean s c φ := by
  have hm : Measurable (kernelField s c φ) := by
    have hd : Measurable kernelDensity := by unfold kernelDensity radiusSq; fun_prop
    exact (hd.comp measurable_snd).mul (hφ.comp (kernel_measurable s c))
  apply lens_integral ha b hi hm (center a b p q)
  intro θ hθ
  filter_upwards [packetSum_relative ha b p q hγ s c hθ,packet_norm ha b p q hγ hθ]
    with x hx hu
  rw [hx,pow_scale (mul_pos ha (cos_pos_of_mem_Ioo hθ)) hu,kernel_density,mul_assoc]
  rfl

theorem packetSum_second (hγ : ‖γ‖ = 1) (s : Finset R3) (c : R3 → ℂ) :
    second (packetSum ha b p q γ s c + wave ha b p q γ) (wave ha b p q γ) 1 =
      kernelSecond s c :=
  (packetSum_integral ha b p q hγ s c (φ := fun z => ‖z‖^2)
    (by fun_prop) (abs_square _ _ _)).2

theorem packetSum_third (hγ : ‖γ‖ = 1) (s : Finset R3) (c : R3 → ℂ) :
    third (packetSum ha b p q γ s c + wave ha b p q γ) (wave ha b p q γ) 1 =
      kernelThird s c :=
  (packetSum_integral ha b p q hγ s c (φ := fun z => ‖z‖^2 * z.re)
    (by fun_prop) (cubic _ _ _)).2

theorem kernel_moments (hγ : ‖γ‖ = 1) {v : H}
    (hv : v ∈ Submodule.span ℂ (Set.range (fun r : R3 => wave ha b p r γ))) :
    ∃ (s : Finset R3) (c : R3 → ℂ), v = packetSum ha b p q γ s c ∧
      ‖v‖^2 = kernelGram s c ∧
      (∀ x, kernelSum s c x 0 = ⟪wave ha b p q γ,v⟫_ℂ) ∧
      second (v + wave ha b p q γ) (wave ha b p q γ) 1 = kernelSecond s c ∧
      third (v + wave ha b p q γ) (wave ha b p q γ) 1 = kernelThird s c := by
  obtain ⟨s,c,rfl⟩ := exists_packetSum ha b p q hv
  exact ⟨s,c,rfl,packetSum_norm ha b p q hγ s c,packetSum_center ha b p q hγ s c,
    packetSum_second ha b p q hγ s c,packetSum_third ha b p q hγ s c⟩

end Strichartz.Free.Gauss
