module

public import Strichartz.HermiteTimeDiagonal
import all Strichartz.HermiteTimeDiagonal

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
The actual four-dimensional Cartesian Hermite matrix of the Gaussian
weight. Its time average splits by total degree, with no abstract
spectral-frame hypothesis. The identification of these finite matrices
with a radial Laguerre spectrum is a separate remaining step.
-/
noncomputable section
open MeasureTheory Real Polynomial Finset
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext

abbrev Index := (ℕ × ℕ) × (ℕ × ℕ)
abbrev Space := (ℝ × ℝ) × (ℝ × ℝ)

def degree (n : Index) : ℕ := n.1.1+n.1.2+n.2.1+n.2.2
def mode₂ (n : ℕ × ℕ) (x : ℝ × ℝ) : ℂ := standard n.1 x.1*standard n.2 x.2
def mode (n : Index) (x : Space) : ℂ := mode₂ n.1 x.1*mode₂ n.2 x.2
def weight₂ (P : ℝ[X]) (x : ℝ × ℝ) : ℝ :=
  P.eval (Strichartz.GaussianMoments.coordinate x.1)*
    P.eval (Strichartz.GaussianMoments.coordinate x.2)
def weight (P : ℝ[X]) (x : Space) : ℝ := weight₂ P x.1*weight₂ P x.2
def entry₂ (P : ℝ[X]) (m n : ℕ × ℕ) : ℂ :=
  polynomialMatrix P m.1 n.1*polynomialMatrix P m.2 n.2
def entry (P : ℝ[X]) (m n : Index) : ℂ := entry₂ P m.1 n.1*entry₂ P m.2 n.2

theorem pair_factor (P : ℝ[X]) (m n : ℕ × ℕ) (x : ℝ × ℝ) :
    (weight₂ P x:ℂ)*conj (mode₂ m x)*mode₂ n x =
      ((↑(P.eval (Strichartz.GaussianMoments.coordinate x.1)):ℂ)*
        conj (standard m.1 x.1)*standard n.1 x.1)*
      ((↑(P.eval (Strichartz.GaussianMoments.coordinate x.2)):ℂ)*
        conj (standard m.2 x.2)*standard n.2 x.2) := by
  simp only [weight₂,mode₂,Complex.ofReal_mul,map_mul]
  ring

theorem pair_integrable (P : ℝ[X]) (m n : ℕ × ℕ) :
    Integrable (fun x : ℝ × ℝ => (weight₂ P x:ℂ)*conj (mode₂ m x)*mode₂ n x) := by
  simp_rw [pair_factor]
  rw [Measure.volume_eq_prod]
  simpa only [Function.comp_def,Pi.mul_def] using
    (polynomial_matrix_integrable P m.1 n.1).mul_prod
      (polynomial_matrix_integrable P m.2 n.2)

theorem pair_integral (P : ℝ[X]) (m n : ℕ × ℕ) :
    (∫ x : ℝ × ℝ, (weight₂ P x:ℂ)*conj (mode₂ m x)*mode₂ n x) = entry₂ P m n := by
  simp_rw [pair_factor]
  rw [Measure.volume_eq_prod]
  simpa only [entry₂,polynomialMatrix] using integral_prod_mul (L:=ℂ) (μ:=volume) (ν:=volume)
    (fun x : ℝ => (↑(P.eval (Strichartz.GaussianMoments.coordinate x)):ℂ)*
      conj (standard m.1 x)*standard n.1 x)
    (fun x : ℝ => (↑(P.eval (Strichartz.GaussianMoments.coordinate x)):ℂ)*
      conj (standard m.2 x)*standard n.2 x)

theorem four_factor (P : ℝ[X]) (m n : Index) (x : Space) :
    (weight P x:ℂ)*conj (mode m x)*mode n x =
      ((weight₂ P x.1:ℂ)*conj (mode₂ m.1 x.1)*mode₂ n.1 x.1)*
      ((weight₂ P x.2:ℂ)*conj (mode₂ m.2 x.2)*mode₂ n.2 x.2) := by
  simp only [weight,mode,Complex.ofReal_mul,map_mul]
  ring

theorem four_integrable (P : ℝ[X]) (m n : Index) :
    Integrable (fun x : Space => (weight P x:ℂ)*conj (mode m x)*mode n x) := by
  simp_rw [four_factor]
  rw [Measure.volume_eq_prod]
  simpa only [Function.comp_def,Pi.mul_def] using
    (pair_integrable P m.1 n.1).mul_prod (pair_integrable P m.2 n.2)

theorem four_integral (P : ℝ[X]) (m n : Index) :
    (∫ x : Space, (weight P x:ℂ)*conj (mode m x)*mode n x) = entry P m n := by
  simp_rw [four_factor]
  rw [Measure.volume_eq_prod]
  have he := integral_prod_mul (L:=ℂ) (μ:=(volume : Measure (ℝ × ℝ)))
    (ν:=(volume : Measure (ℝ × ℝ)))
    (fun x : ℝ × ℝ => (weight₂ P x:ℂ)*conj (mode₂ m.1 x)*mode₂ n.1 x)
    (fun x : ℝ × ℝ => (weight₂ P x:ℂ)*conj (mode₂ m.2 x)*mode₂ n.2 x)
  simpa only [entry] using he.trans
    (congrArg₂ (fun z z' : ℂ => z*z') (pair_integral P m.1 n.1) (pair_integral P m.2 n.2))

theorem entry_parity (P : ℝ[X]) (m n : Index) (h : degree m%2 ≠ degree n%2) :
    entry P m n = 0 := by
  by_cases h₁ : m.1.1%2=n.1.1%2
  · by_cases h₂ : m.1.2%2=n.1.2%2
    · by_cases h₃ : m.2.1%2=n.2.1%2
      · have h₄ : m.2.2%2≠n.2.2%2 := by unfold degree at h; omega
        simp [entry,entry₂,polynomial_matrix_parity P _ _ h₄]
      · simp [entry,entry₂,polynomial_matrix_parity P _ _ h₃]
    · simp [entry,entry₂,polynomial_matrix_parity P _ _ h₂]
  · simp [entry,entry₂,polynomial_matrix_parity P _ _ h₁]

def evolvedMode (a : ℂ) (t : ℝ) (n : Index) (x : Space) : ℂ :=
  modePhase a t^degree n*mode n x

theorem evolved_factor (P : ℝ[X]) (a : ℂ) (t : ℝ) (m n : Index) (x : Space) :
    (weight P x:ℂ)*conj (evolvedMode a t m x)*evolvedMode a t n x =
      (conj (modePhase a t)^degree m*modePhase a t^degree n)*
        ((weight P x:ℂ)*conj (mode m x)*mode n x) := by
  simp only [evolvedMode,map_mul,map_pow]
  ring

theorem evolved_integrable (P : ℝ[X]) (a : ℂ) (t : ℝ) (m n : Index) :
    Integrable (fun x : Space =>
      (weight P x:ℂ)*conj (evolvedMode a t m x)*evolvedMode a t n x) := by
  simp_rw [evolved_factor]
  exact (four_integrable P m n).const_mul _

theorem evolved_integral (P : ℝ[X]) (a : ℂ) (t : ℝ) (m n : Index) :
    (∫ x : Space, (weight P x:ℂ)*conj (evolvedMode a t m x)*evolvedMode a t n x) =
      (conj (modePhase a t)^degree m*modePhase a t^degree n)*entry P m n := by
  simp_rw [evolved_factor]
  erw [integral_const_mul,four_integral]

theorem time_integrable (P : ℝ[X]) {a : ℂ} (ha : 0<a.re) (m n : Index) :
    Integrable (fun t : ℝ => (OscTime.μ a t:ℂ)*
      (∫ x : Space, (weight P x:ℂ)*conj (evolvedMode a t m x)*evolvedMode a t n x)) := by
  simp_rw [evolved_integral,← mul_assoc _ _ (entry P m n)]
  exact (mode_phase_integrable ha (degree m) (degree n)).mul_const _

theorem time_entry (P : ℝ[X]) {a : ℂ} (ha : 0<a.re) (m n : Index) :
    (∫ t : ℝ, (OscTime.μ a t:ℂ)*
      (∫ x : Space, (weight P x:ℂ)*conj (evolvedMode a t m x)*evolvedMode a t n x)) =
      if degree m=degree n then entry P m n else 0 := by
  simp_rw [evolved_integral,← mul_assoc _ _ (entry P m n)]
  by_cases h : degree m%2=degree n%2
  · erw [integral_mul_const,mode_phase_moment ha _ _ h]
    split_ifs <;> simp
  · have hn : degree m≠degree n := by omega
    simp [entry_parity P m n h,hn]

theorem gaussian_weight (x : Space) :
    weight X x = exp (-(2/3:ℝ)*(x.1.1^2+x.1.2^2+x.2.1^2+x.2.2^2)) := by
  simp only [weight,weight₂,Polynomial.eval_X,Strichartz.GaussianMoments.coordinate]
  rw [← exp_add,← exp_add,← exp_add]
  congr 1
  ring

theorem gaussian_entry (m n : Index) :
    entry X m n =
      (matrixEntry (2/3) m.1.1 n.1.1*matrixEntry (2/3) m.1.2 n.1.2)*
      (matrixEntry (2/3) m.2.1 n.2.1*matrixEntry (2/3) m.2.2 n.2.2) := by
  have he (i j : ℕ) : polynomialMatrix X i j=matrixEntry (2/3) i j := by
    unfold polynomialMatrix matrixEntry
    apply integral_congr_ae
    filter_upwards with x
    congr 2
    simp only [Polynomial.eval_X,Strichartz.GaussianMoments.coordinate]
  simp only [entry,entry₂,he]

end Strichartz.Free.Gauss.Line.Fock.Basis.SpectralNext
