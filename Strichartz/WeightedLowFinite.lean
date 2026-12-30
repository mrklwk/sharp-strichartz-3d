module

public import Strichartz.WeightedLowConvexity
import all Strichartz.WeightedLowConvexity
public import Strichartz.WeightedLowAngularBasics
import all Strichartz.WeightedLowAngularBasics
public import Strichartz.WeightedHighAngular
import all Strichartz.WeightedHighAngular

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Complete finite angular-input second-moment bound. All low and high
tensor blocks are actual Gaussian integrals and the time and angular
reductions are exact. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
open Line.Fock.Basis
abbrev Sector := ℕ × Fin 2
variable {p : PlaneH} {hp : Width (1:ℂ) p} (w : Coordinates hp)

def sectorMass (S : Sector → Finset ℕ) (c : Sector → ℕ → ℂ) (d : Sector) : ℝ :=
  ∑ i ∈ S d,‖c d i‖^2

def planarInput (D : Finset Sector) (S : Sector → Finset ℕ) (c : Sector → ℕ → ℂ) : PlaneH :=
  ∑ d ∈ D,angularFinite w (S d) d.1 d.2 (c d)

def planarFiniteWave (D : Finset Sector) (S : Sector → Finset ℕ)
    (c : Sector → ℕ → ℂ) (a : ℂ) (t : ℝ) : PlaneH :=
  ∑ d ∈ D,modePhase a t^d.1 • angularWave w (S d) d.1 d.2 (c d) a t

theorem inner_sum_diagonal {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (D : Finset ι) (v : ι → E) (L : E →L[ℂ] E)
    (horth : ∀ i ∈ D,∀ j ∈ D,i≠j → ⟪v i,L (v j)⟫_ℂ=0) :
    ⟪∑ i ∈ D,v i,L (∑ i ∈ D,v i)⟫_ℂ=∑ i ∈ D,⟪v i,L (v i)⟫_ℂ := by
  simp only [map_sum,sum_inner,inner_sum]
  apply sum_congr rfl
  intro i hi
  exact sum_eq_single_of_mem i hi (fun j hj hji => horth j hj i hi hji)

theorem planar_input_mass (D : Finset Sector) (S : Sector → Finset ℕ) (c : Sector → ℕ → ℂ)
    (hD : ∀ d ∈ D,¬(d.1=0 ∧ d.2=1)) :
    ‖planarInput w D S c‖^2=∑ d ∈ D,sectorMass S c d := by
  have he := inner_sum_diagonal D
    (fun d => angularFinite w (S d) d.1 d.2 (c d)) (ContinuousLinearMap.id ℂ PlaneH)
    (fun i hi j hj hij => angular_finite_orthogonal w (S i) (S j) i.1 j.1 i.2 j.2 hij (c i) (c j))
  simp only [ContinuousLinearMap.id_apply] at he
  have hr := congrArg (fun z : ℂ => RCLike.re z) he
  rw [← norm_sq_eq_re_inner] at hr
  simp only [RCLike.re_eq_complex_re,Complex.re_sum] at hr
  refine hr.trans (sum_congr rfl fun d hd => ?_)
  calc
    (⟪angularFinite w (S d) d.1 d.2 (c d),
      angularFinite w (S d) d.1 d.2 (c d)⟫_ℂ).re =
        ‖angularFinite w (S d) d.1 d.2 (c d)‖^2 :=
      (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
    _ = sectorMass S c d := angular_finite_norm w (S d) d.1 d.2 (hD d hd) (c d)

theorem planar_weighted_diagonal (hc₀ : w.c=0) (hd₀ : w.d=0)
    (D : Finset Sector) (S : Sector → Finset ℕ) (c : Sector → ℕ → ℂ)
    (hD : ∀ d ∈ D,¬(d.1=0 ∧ d.2=1)) {a : ℂ} (ha : 0<a.re) (t : ℝ) :
    (⟪planarFiniteWave w D S c a t,gaussianAct (planarFiniteWave w D S c a t)⟫_ℂ).re=
      ∑ d ∈ D,(⟪angularWave w (S d) d.1 d.2 (c d) a t,
        gaussianAct (angularWave w (S d) d.1 d.2 (c d) a t)⟫_ℂ).re := by
  have horth : ∀ i ∈ D,∀ j ∈ D,i≠j →
      ⟪modePhase a t^i.1 • angularWave w (S i) i.1 i.2 (c i) a t,
        gaussianAct (modePhase a t^j.1 • angularWave w (S j) j.1 j.2 (c j) a t)⟫_ℂ=0 := by
    intro i hi j hj hij
    rw [map_smul,inner_smul_left,inner_smul_right,
      angularWave,angularWave,angular_finite_cross w hc₀ hd₀ (S i) (S j) i.1 j.1 i.2 j.2
        (hD i hi) (hD j hj) hij,mul_zero,mul_zero]
  rw [planarFiniteWave,inner_sum_diagonal _ _ _ horth,Complex.re_sum]
  apply sum_congr rfl
  intro d hd
  rw [map_smul,inner_smul_left,inner_smul_right,←mul_assoc,Complex.conj_mul',
    norm_pow,modePhase_norm ha,one_pow]
  simp

theorem angular_second_complete (hc₀ : w.c=0) (hd₀ : w.d=0)
    (S : Finset ℕ) (l : ℕ) (s : Fin 2) (hs : ¬(l=0 ∧ s=1))
    (c : ℕ → ℂ) (hc : ∀ n,2*n+l≤2 → c n=0) {a : ℂ} (ha : 0<a.re) :
    (∫ t : ℝ,OscTime.μ a t*(⟪angularWave w S l s c a t,
      gaussianAct (angularWave w S l s c a t)⟫_ℂ).re^2)≤
        (3/10:ℝ)*(∑ i ∈ S,‖c i‖^2)^2 := by
  exact angular_second_bound w hc₀ hd₀ S l s hs c hc
    (fun H _ => WeightedHigh.actual_tensor_all w hc₀ hd₀ H l s hs _) ha

theorem finite_second_moment (hc₀ : w.c=0) (hd₀ : w.d=0)
    (D : Finset Sector) (S : Sector → Finset ℕ) (c : Sector → ℕ → ℂ)
    (hD : ∀ d ∈ D,¬(d.1=0 ∧ d.2=1))
    (hc : ∀ d ∈ D,∀ n,2*n+d.1≤2 → c d n=0)
    {a : ℂ} (ha : 0<a.re) :
    Integrable (fun t : ℝ => OscTime.μ a t*
      (⟪planarFiniteWave w D S c a t,gaussianAct (planarFiniteWave w D S c a t)⟫_ℂ).re^2) ∧
      (∫ t : ℝ,OscTime.μ a t*
        (⟪planarFiniteWave w D S c a t,gaussianAct (planarFiniteWave w D S c a t)⟫_ℂ).re^2)≤
          (3/10:ℝ)*‖planarInput w D S c‖^4 := by
  simp_rw [planar_weighted_diagonal w hc₀ hd₀ D S c hD ha]
  have h := sector_square_bound D (sectorMass S c)
    (fun d t => (⟪angularWave w (S d) d.1 d.2 (c d) a t,
      gaussianAct (angularWave w (S d) d.1 d.2 (c d) a t)⟫_ℂ).re)
    (OscTime.μ a) (3/10)
    (fun d hd => sum_nonneg (fun i hi => sq_nonneg _))
    (fun t => (OscTime.μ_pos ha t).le) (OscTime.μ_cont ha).aestronglyMeasurable
    (fun d hd => (angular_weighted_continuous w (S d) d.1 d.2 (c d) ha).aestronglyMeasurable)
    (fun d hd hz t => by rw [angular_wave_zero w (S d) d.1 d.2 (hD d hd) (c d) ha hz t]; simp)
    (fun d hd => angular_second_integrable w (S d) d.1 d.2 (c d) ha)
    (fun d hd => angular_second_complete w hc₀ hd₀ (S d) d.1 d.2 (hD d hd) (c d) (hc d hd) ha)
  rw [←planar_input_mass w D S c hD] at h
  simpa only [←pow_mul] using h

end Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
