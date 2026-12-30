module

public import Strichartz.GroundBilinearModes29
import all Strichartz.GroundBilinearModes29
public import Strichartz.GroundFinitePhase29
import all Strichartz.GroundFinitePhase29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Finite physical Hermite inputs give positive integer oscillator phases. -/
noncomputable section
open MeasureTheory Real Polynomial Finset
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.LineVariation.GaussianRatio
open Free Free.Gauss Free.Gauss.Line.Fock.Basis Lens SpectralNextPlaneLimit
open SpectralNextIdentificationTwo
set_option maxHeartbeats 1600000

variable {a : ℂ} (ha : 0<a.re) (c d : ℂ)

theorem source_ratio_finite (S : Finset (ℕ × ℕ)) (b : (ℕ × ℕ) → ℂ) (t : ℝ) :
    ∀ᵐ x ∂spatialLaw,sourceRatio ha c d (finiteInput ha c d S b) (t,x)=
      ∑ n ∈ S,b n*sourceRatio ha c d (shiftedBasis ha c d n) (t,x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [finiteInput,Finset.sum_empty] using source_ratio_zero ha c d t
  | @insert n S hn ih =>
    have hl := source_ratio_linear ha c d (b n) 1 (shiftedBasis ha c d n)
      (finiteInput ha c d S b) t
    filter_upwards [hl,ih] with x hx hh
    simp only [one_smul,one_mul] at hx
    rw [hh] at hx
    simpa only [finiteInput,Finset.sum_insert hn] using hx

theorem source_square_finite_at (S : Finset (ℕ × ℕ)) (b : (ℕ × ℕ) → ℂ) (t : ℝ)
    (hm : ∀ n ∈ S,MemLp (fun x => sourceRatio ha c d (shiftedBasis ha c d n) (t,x)) 2 spatialLaw) :
    sourceSquare ha c d (finiteInput ha c d S b) t=
      ∑ m ∈ S,∑ n ∈ S,b m*b n*
        (modePhase a t^(pairDegree m+pairDegree n)*((5/3:ℂ)*entry X m n)) := by
  have hi (m : ℕ × ℕ) (hmS : m∈S) (n : ℕ × ℕ) (hnS : n∈S) :
      Integrable (fun x => (b m*b n)*(sourceRatio ha c d (shiftedBasis ha c d m) (t,x)*
        sourceRatio ha c d (shiftedBasis ha c d n) (t,x))) spatialLaw :=
    ((hm m hmS).integrable_mul (hm n hnS)).const_mul _
  unfold sourceSquare
  calc
    _ = ∫ x,∑ m ∈ S,∑ n ∈ S,(b m*b n)*
        (sourceRatio ha c d (shiftedBasis ha c d m) (t,x)*
          sourceRatio ha c d (shiftedBasis ha c d n) (t,x)) ∂spatialLaw := by
      apply integral_congr_ae
      filter_upwards [source_ratio_finite ha c d S b t] with x hx
      rw [hx,sq,sum_mul]
      apply sum_congr rfl
      intro m hmS
      rw [mul_sum]
      apply sum_congr rfl
      intro n hnS
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun m hmS => integrable_finsetSum S (fun n hnS => hi m hmS n hnS))]
      apply sum_congr rfl
      intro m hmS
      rw [integral_finsetSum _ (fun n hnS => hi m hmS n hnS)]
      apply sum_congr rfl
      intro n hnS
      erw [integral_const_mul (L:=ℂ)]
      change (b m*b n)*sourceBilinear ha c d (shiftedBasis ha c d m) (shiftedBasis ha c d n) t=_
      rw [source_bilinear_basis]

theorem source_square_finite (S : Finset (ℕ × ℕ)) (b : (ℕ × ℕ) → ℂ) :
    ∀ᵐ t : ℝ ∂volume,sourceSquare ha c d (finiteInput ha c d S b) t=
      ∑ m ∈ S,∑ n ∈ S,b m*b n*
        (modePhase a t^(pairDegree m+pairDegree n)*((5/3:ℂ)*entry X m n)) := by
  have hm : ∀ᵐ t : ℝ ∂volume,∀ n : ℕ × ℕ,
      MemLp (fun x => sourceRatio ha c d (shiftedBasis ha c d n) (t,x)) 2 spatialLaw :=
    (ae_all_iff).mpr (fun n => source_ratio_memLp_two ha c d (shiftedBasis ha c d n))
  filter_upwards [hm] with t ht
  exact source_square_finite_at ha c d S b t (fun n _ => ht n)

end Strichartz.LineVariation.GaussianRatio
