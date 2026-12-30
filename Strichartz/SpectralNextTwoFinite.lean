module

public import Strichartz.SpectralNextTwoTensor
import all Strichartz.SpectralNextTwoTensor

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact finite Hermite block reduction of the actual weighted integral. -/
noncomputable section
open MeasureTheory Real Polynomial Finset
open scoped ComplexConjugate
open Strichartz.Free.Gauss
open Strichartz.Free.Gauss.Line.Fock.Basis
namespace Strichartz.SpectralNextIdentificationTwo

def finiteWave (S : Finset Index) (c : Index → ℂ) (a : ℂ) (t : ℝ) (x : Space) : ℂ :=
  ∑ n ∈ S,c n*evolvedMode a t n x

theorem finite_expansion (P : ℝ[X]) (S T : Finset Index) (c d : Index → ℂ)
    (a : ℂ) (t : ℝ) (x : Space) :
    (weight P x:ℂ)*conj (finiteWave S c a t x)*finiteWave T d a t x =
      ∑ m ∈ S,∑ n ∈ T,(conj (c m)*d n)*
        ((weight P x:ℂ)*conj (evolvedMode a t m x)*evolvedMode a t n x) := by
  simp only [finiteWave,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  ring

theorem finite_integrable (P : ℝ[X]) (S T : Finset Index) (c d : Index → ℂ)
    (a : ℂ) (t : ℝ) :
    Integrable (fun x : Space =>
      (weight P x:ℂ)*conj (finiteWave S c a t x)*finiteWave T d a t x) := by
  simp_rw [finite_expansion]
  exact integrable_finsetSum S fun m _ => integrable_finsetSum T fun n _ =>
    (evolved_integrable P a t m n).const_mul _

theorem finite_integral (P : ℝ[X]) (S T : Finset Index) (c d : Index → ℂ)
    (a : ℂ) (t : ℝ) :
    (∫ x : Space, (weight P x:ℂ)*conj (finiteWave S c a t x)*finiteWave T d a t x) =
      ∑ m ∈ S,∑ n ∈ T,(conj (c m)*d n)*
        ((conj (modePhase a t)^pairDegree m*modePhase a t^pairDegree n)*entry P m n) := by
  simp_rw [finite_expansion]
  rw [integral_finsetSum _ (fun m _ => integrable_finsetSum T fun n _ =>
    (evolved_integrable P a t m n).const_mul _)]
  apply sum_congr rfl
  intro m hm
  rw [integral_finsetSum _ (fun n _ => (evolved_integrable P a t m n).const_mul _)]
  apply sum_congr rfl
  intro n hn
  erw [integral_const_mul,evolved_integral]

theorem finite_time_expansion (P : ℝ[X]) (S T : Finset Index) (c d : Index → ℂ)
    (a : ℂ) (t : ℝ) :
    (OscTime.μ a t:ℂ)*
      (∫ x : Space, (weight P x:ℂ)*conj (finiteWave S c a t x)*finiteWave T d a t x) =
      ∑ m ∈ S,∑ n ∈ T,(conj (c m)*d n)*((OscTime.μ a t:ℂ)*
        (∫ x : Space, (weight P x:ℂ)*conj (evolvedMode a t m x)*evolvedMode a t n x)) := by
  rw [finite_integral]
  simp only [Finset.mul_sum,evolved_integral]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  ring

theorem finite_time_integrable (P : ℝ[X]) (S T : Finset Index) (c d : Index → ℂ)
    {a : ℂ} (ha : 0<a.re) :
    Integrable (fun t : ℝ => (OscTime.μ a t:ℂ)*
      (∫ x : Space, (weight P x:ℂ)*conj (finiteWave S c a t x)*finiteWave T d a t x)) := by
  simp_rw [finite_time_expansion]
  exact integrable_finsetSum S fun m _ => integrable_finsetSum T fun n _ =>
    (time_integrable P ha m n).const_mul _

theorem finite_time_blocks (P : ℝ[X]) (S T : Finset Index) (c d : Index → ℂ)
    {a : ℂ} (ha : 0<a.re) :
    (∫ t : ℝ, (OscTime.μ a t:ℂ)*
      (∫ x : Space, (weight P x:ℂ)*conj (finiteWave S c a t x)*finiteWave T d a t x)) =
      ∑ m ∈ S,∑ n ∈ T,(conj (c m)*d n)*
        (if pairDegree m=pairDegree n then entry P m n else 0) := by
  simp_rw [finite_time_expansion]
  rw [integral_finsetSum _ (fun m _ => integrable_finsetSum T fun n _ =>
    (time_integrable P ha m n).const_mul _)]
  apply sum_congr rfl
  intro m hm
  rw [integral_finsetSum _ (fun n _ => (time_integrable P ha m n).const_mul _)]
  apply sum_congr rfl
  intro n hn
  erw [integral_const_mul,time_entry P ha]

end Strichartz.SpectralNextIdentificationTwo
