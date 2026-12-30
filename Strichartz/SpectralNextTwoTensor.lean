module

public import Strichartz.SpectralNextIdentificationTwoActual
import all Strichartz.SpectralNextIdentificationTwoActual

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Actual planar Hermite modes and exact oscillator time averaging. -/
noncomputable section
open MeasureTheory Real Polynomial Finset
open scoped ComplexConjugate
open Strichartz.Free.Gauss
open Strichartz.Free.Gauss.Line.Fock.Basis
open Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext
namespace Strichartz.SpectralNextIdentificationTwo
abbrev Space := ℝ × ℝ
abbrev weight := Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext.weight₂
abbrev mode := Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext.mode₂
abbrev entry := Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext.entry₂

theorem entry_parity (P : ℝ[X]) (m n : Index) (h : pairDegree m%2≠pairDegree n%2) :
    entry P m n=0 := by
  by_cases h₁ : m.1%2=n.1%2
  · have h₂ : m.2%2≠n.2%2 := by unfold pairDegree at h; omega
    simp [entry,entry₂,polynomial_matrix_parity P _ _ h₂]
  · simp [entry,entry₂,polynomial_matrix_parity P _ _ h₁]

def evolvedMode (a : ℂ) (t : ℝ) (n : Index) (x : Space) : ℂ :=
  modePhase a t^pairDegree n*mode n x

theorem evolved_factor (P : ℝ[X]) (a : ℂ) (t : ℝ) (m n : Index) (x : Space) :
    (weight P x:ℂ)*conj (evolvedMode a t m x)*evolvedMode a t n x =
      (conj (modePhase a t)^pairDegree m*modePhase a t^pairDegree n)*
        ((weight P x:ℂ)*conj (mode m x)*mode n x) := by
  simp only [evolvedMode,map_mul,map_pow]
  ring

theorem evolved_integrable (P : ℝ[X]) (a : ℂ) (t : ℝ) (m n : Index) :
    Integrable (fun x : Space =>
      (weight P x:ℂ)*conj (evolvedMode a t m x)*evolvedMode a t n x) := by
  simp_rw [evolved_factor]
  exact (pair_integrable P m n).const_mul _

theorem evolved_integral (P : ℝ[X]) (a : ℂ) (t : ℝ) (m n : Index) :
    (∫ x : Space, (weight P x:ℂ)*conj (evolvedMode a t m x)*evolvedMode a t n x) =
      (conj (modePhase a t)^pairDegree m*modePhase a t^pairDegree n)*entry P m n := by
  simp_rw [evolved_factor]
  erw [integral_const_mul,pair_integral]

theorem time_integrable (P : ℝ[X]) {a : ℂ} (ha : 0<a.re) (m n : Index) :
    Integrable (fun t : ℝ => (OscTime.μ a t:ℂ)*
      (∫ x : Space, (weight P x:ℂ)*conj (evolvedMode a t m x)*evolvedMode a t n x)) := by
  simp_rw [evolved_integral,← mul_assoc _ _ (entry P m n)]
  exact (mode_phase_integrable ha (pairDegree m) (pairDegree n)).mul_const _

theorem time_entry (P : ℝ[X]) {a : ℂ} (ha : 0<a.re) (m n : Index) :
    (∫ t : ℝ, (OscTime.μ a t:ℂ)*
      (∫ x : Space, (weight P x:ℂ)*conj (evolvedMode a t m x)*evolvedMode a t n x)) =
      if pairDegree m=pairDegree n then entry P m n else 0 := by
  simp_rw [evolved_integral,← mul_assoc _ _ (entry P m n)]
  by_cases h : pairDegree m%2=pairDegree n%2
  · erw [integral_mul_const,mode_phase_moment ha _ _ h]
    split_ifs <;> simp
  · have hn : pairDegree m≠pairDegree n := by omega
    simp [entry_parity P m n h,hn]

theorem gaussian_weight (x : Space) : weight X x=exp (-(2/3:ℝ)*(x.1^2+x.2^2)) := by
  simp only [weight,weight₂,Polynomial.eval_X,Strichartz.GaussianMoments.coordinate]
  rw [←exp_add]
  congr 1
  ring

theorem equal_degree_entry (n m : Index) (h : pairDegree n=pairDegree m) :
    entry X n m=(((3/5:ℝ)*positivePair n m:ℝ):ℂ) :=
  pair_equal_degree n m h

end Strichartz.SpectralNextIdentificationTwo
