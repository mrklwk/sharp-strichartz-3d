module

public import Strichartz.GroundRatioBounds29
import all Strichartz.GroundRatioBounds29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.LineVariation.GaussianRatio
open Free Free.Gauss Lens SpectralNextPlaneLimit SpectralNextIdentificationTwo

theorem source_supported_moments {a : ℂ} (ha : 0<a.re) (c d : ℂ) (g : PlaneH)
    (hg : ‖g‖=1)
    (hzero : ∀ i j : ℕ,i+j<3 → ⟪g,shiftedBasis ha c d (i,j)⟫_ℂ=0)
    (haxis : ∀ i j : ℕ,0 < i → 0 < j → i+j≤4 → ⟪g,shiftedBasis ha c d (i,j)⟫_ℂ=0) :
    let ω := evenAmplitude (shiftedBasis ha c d) g
    0≤ω ∧ ω≤1 ∧
    (∫ t,secondMoment spatialLaw (sourceRatio ha c d g) t ∂timeLaw ha)≤9/25-19/500*ω^2 ∧
    (∫ t,(secondMoment spatialLaw (sourceRatio ha c d g) t)^2 ∂timeLaw ha)≤3/10 := by
  have hhigh : ∀ n : ℕ × ℕ,(shiftedBasis ha c d).repr g n≠0 → 3≤pairDegree n := by
    intro n hn
    by_contra h
    apply hn
    rw [HilbertBasis.repr_apply_apply]
    exact inner_eq_zero_symm.mp (hzero n.1 n.2 (by unfold pairDegree at h; omega))
  have haxes : ∀ n : ℕ × ℕ,(shiftedBasis ha c d).repr g n≠0 → pairDegree n≤4 → n.1=0 ∨ n.2=0 := by
    intro n hn hdeg
    by_contra h
    apply hn
    rw [HilbertBasis.repr_apply_apply]
    exact inner_eq_zero_symm.mp (haxis n.1 n.2 (by omega) (by omega)
      (by unfold pairDegree at hdeg; exact hdeg))
  refine ⟨evenAmplitude_nonneg _ _,?_,?_,?_⟩
  · simpa only [hg] using evenAmplitude_le_norm (shiftedBasis ha c d) g
  · rw [source_mean]
    simpa only [hg,one_pow,mul_one,evenAmplitude_sq] using moving_mean_supported ha c d g hhigh haxes
  · rw [source_second]
    simpa only [hg,one_pow,mul_one] using moving_second_low ha c d g hzero
end Strichartz.LineVariation.GaussianRatio
namespace Strichartz.Free.Decomposition
open Gauss SpectralNextPlaneLimit LineVariation.GaussianRatio

theorem rephased_direction_support {F : H} {ι : Type} (D : Decomposition F ι)
    {a : ℂ} {p : LineH} (hp : D.BestLine a p) (hu : 0<D.miss p) :
    ∃ c C : ℂ,‖C‖=1 ∧ p=C • Gauss.Line.Fock.Basis.shifted hp.1.2.1 c 0 ∧
      let g := conj (C^2) • D.planeDirection p
      ‖g‖=1 ∧
      (∀ i j : ℕ,i+j<3 → ⟪g,shiftedBasis hp.1.2.1 c c (i,j)⟫_ℂ=0) ∧
      (∀ i j : ℕ,0 < i → 0 < j → i+j≤4 → ⟪g,shiftedBasis hp.1.2.1 c c (i,j)⟫_ℂ=0) := by
  obtain ⟨c,C,hC,hP,hzero,haxis⟩ := D.direction_complete_support hp
  refine ⟨c,C,hC,hP,rephased_unit (C^2) (by rw [norm_pow,hC,one_pow]) _ (D.direction_unit hp hu),?_,?_⟩
  · intro i j hij
    rw [inner_smul_left]
    have hz : ⟪D.planeDirection p,shiftedBasis hp.1.2.1 c c (i,j)⟫_ℂ=0 := by
      simpa only [shiftedBasis,pairBasis_apply] using hzero i j hij
    rw [hz,mul_zero]
  · intro i j hi hj hij
    rw [inner_smul_left]
    have hz : ⟪D.planeDirection p,shiftedBasis hp.1.2.1 c c (i,j)⟫_ℂ=0 := by
      simpa only [shiftedBasis,pairBasis_apply] using haxis i j hi hj (by omega)
    rw [hz,mul_zero]
end Strichartz.Free.Decomposition
