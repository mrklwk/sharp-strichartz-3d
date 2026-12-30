module

public import Strichartz.GroundBilinearFinite29
import all Strichartz.GroundBilinearFinite29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Spatial parity turns the physical bilinear finite sums into positive
integer oscillator phases; both their first and square means vanish. -/
noncomputable section
open MeasureTheory Real Polynomial Finset
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.LineVariation.GaussianRatio
open Free Free.Gauss Free.Gauss.Line.Fock.Basis Lens SpectralNextPlaneLimit
open SpectralNextIdentificationTwo
set_option maxHeartbeats 1600000

variable {a : ℂ} (ha : 0<a.re) (c d : ℂ)

def bilinearCoefficient (b : (ℕ × ℕ) → ℂ) (mn : (ℕ × ℕ) × (ℕ × ℕ)) : ℂ :=
  b mn.1*b mn.2*((5/3:ℂ)*entry X mn.1 mn.2)

def bilinearDegree (mn : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  max 1 ((pairDegree mn.1+pairDegree mn.2)/2)

theorem bilinear_degree_pos (mn : (ℕ × ℕ) × (ℕ × ℕ)) : 0<bilinearDegree mn := by
  unfold bilinearDegree
  omega

include ha in
theorem bilinear_phase_term (b : (ℕ × ℕ) → ℂ)
    (h0 : ∀ n,pairDegree n<3 → b n=0) (t : ℝ) (m n : ℕ × ℕ) :
    b m*b n*(modePhase a t^(pairDegree m+pairDegree n)*((5/3:ℂ)*entry X m n))=
      bilinearCoefficient b (m,n)*OscTime.ρ a t^bilinearDegree (m,n) := by
  by_cases hm : pairDegree m<3
  · simp only [h0 m hm,zero_mul,bilinearCoefficient]
  by_cases hp : pairDegree m%2=pairDegree n%2
  · have he : pairDegree m+pairDegree n=2*((pairDegree m+pairDegree n)/2) := by omega
    have hn : 1≤(pairDegree m+pairDegree n)/2 := by omega
    have hph : modePhase a t^(pairDegree m+pairDegree n)=
        OscTime.ρ a t^((pairDegree m+pairDegree n)/2) := by
      calc
        _ = modePhase a t^(2*((pairDegree m+pairDegree n)/2)) := congrArg (fun k => modePhase a t^k) he
        _ = _ := by rw [pow_mul,modePhase_sq ha]
    rw [hph,bilinearDegree,max_eq_right hn,bilinearCoefficient]
    ring
  · simp only [entry_parity X m n hp,mul_zero,bilinearCoefficient,zero_mul]

theorem source_square_finite_phase (S : Finset (ℕ × ℕ)) (b : (ℕ × ℕ) → ℂ)
    (h0 : ∀ n,pairDegree n<3 → b n=0) :
    ∀ᵐ t : ℝ ∂volume,sourceSquare ha c d (finiteInput ha c d S b) t=
      ∑ mn ∈ S×ˢS,bilinearCoefficient b mn*OscTime.ρ a t^bilinearDegree mn := by
  filter_upwards [source_square_finite ha c d S b] with t ht
  rw [ht,sum_product]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  exact bilinear_phase_term ha b h0 t m n

theorem source_square_finite_mean_zero (S : Finset (ℕ × ℕ)) (b : (ℕ × ℕ) → ℂ)
    (h0 : ∀ n,pairDegree n<3 → b n=0) :
    (∫ t : ℝ,(OscTime.μ a t:ℂ)*sourceSquare ha c d (finiteInput ha c d S b) t)=0 := by
  calc
    _ = ∫ t : ℝ,(OscTime.μ a t:ℂ)*
        (∑ mn ∈ S×ˢS,bilinearCoefficient b mn*OscTime.ρ a t^bilinearDegree mn) := by
      apply integral_congr_ae
      filter_upwards [source_square_finite_phase ha c d S b h0] with t ht
      rw [ht]
    _ = 0 := OscTime.finite_positive_phase_mean ha (S×ˢS) (bilinearCoefficient b)
      bilinearDegree (fun mn _ => bilinear_degree_pos mn)

theorem source_square_finite_square_mean_zero (S : Finset (ℕ × ℕ)) (b : (ℕ × ℕ) → ℂ)
    (h0 : ∀ n,pairDegree n<3 → b n=0) :
    (∫ t : ℝ,(OscTime.μ a t:ℂ)*(sourceSquare ha c d (finiteInput ha c d S b) t)^2)=0 := by
  calc
    _ = ∫ t : ℝ,(OscTime.μ a t:ℂ)*
        (∑ mn ∈ S×ˢS,bilinearCoefficient b mn*OscTime.ρ a t^bilinearDegree mn)^2 := by
      apply integral_congr_ae
      filter_upwards [source_square_finite_phase ha c d S b h0] with t ht
      rw [ht]
    _ = 0 := OscTime.finite_positive_phase_square_mean ha (S×ˢS) (bilinearCoefficient b)
      bilinearDegree (fun mn _ => bilinear_degree_pos mn)

end Strichartz.LineVariation.GaussianRatio
