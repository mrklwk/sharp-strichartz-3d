module

public import Strichartz.HermiteTimeSeries
import all Strichartz.HermiteTimeSeries

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Isometric transport from the evolving shifted basis to the
standard Hermite basis, retaining the exact evolution phases. -/
noncomputable section
open MeasureTheory Real Polynomial Finset Filter
open scoped ComplexConjugate InnerProductSpace Topology
namespace Strichartz.Free.Gauss.Line.Fock.Basis

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ) (t : ℝ)

theorem transport_coeff_mem (f : LineH) :
    Memℓp (fun n => modePhase a t^n*(shifted ha c).repr f n) 2 := by
  apply memℓp_gen
  simpa [norm_mul,norm_pow,modePhase_norm ha] using
    hermite_coeff_summable ha c f

def transportVector (f : LineH) : LineH :=
  standard.repr.symm ⟨fun n => modePhase a t^n*(shifted ha c).repr f n,
    transport_coeff_mem ha c t f⟩

theorem transport_repr (f : LineH) (n : ℕ) :
    standard.repr (transportVector ha c t f) n =
      modePhase a t^n*(shifted ha c).repr f n := by
  unfold transportVector
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem transport_inner (f g : LineH) :
    ⟪transportVector ha c t f,transportVector ha c t g⟫_ℂ = ⟪f,g⟫_ℂ := by
  rw [← standard.repr.inner_map_map,← (shifted ha c).repr.inner_map_map f g,
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  have hw : conj (modePhase a t^n)*modePhase a t^n=1 := by
    rw [Complex.conj_mul',← Complex.ofReal_pow,norm_pow,modePhase_norm ha]
    norm_num
  simp only [transport_repr,RCLike.inner_apply',map_mul]
  linear_combination (conj ((shifted ha c).repr f n)*(shifted ha c).repr g n)*hw

def hermiteTransport : LineH →ₗᵢ[ℂ] LineH where
  toFun := transportVector ha c t
  map_add' f g := by
    apply standard.repr.injective
    ext n
    simp only [transport_repr,map_add,lp.coeFn_add,Pi.add_apply,mul_add]
  map_smul' z f := by
    apply standard.repr.injective
    ext n
    simp only [transport_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring
  norm_map' f := by
    change ‖transportVector ha c t f‖ = ‖f‖
    have he : ‖transportVector ha c t f‖^2 = ‖f‖^2 := by
      calc
        _ = (⟪transportVector ha c t f,transportVector ha c t f⟫_ℂ).re :=
          @norm_sq_eq_re_inner ℂ _ _ _ _ _
        _ = (⟪f,f⟫_ℂ).re := congrArg Complex.re (transport_inner ha c t f f)
        _ = _ := (@norm_sq_eq_re_inner ℂ _ _ _ _ f).symm
    nlinarith [norm_nonneg (transportVector ha c t f),norm_nonneg f]

theorem hermite_transport_repr (f : LineH) (n : ℕ) :
    standard.repr (hermiteTransport ha c t f) n =
      modePhase a t^n*(shifted ha c).repr f n := transport_repr ha c t f n

theorem hermite_transport_basis (n : ℕ) :
    hermiteTransport ha c t (shifted ha c n) = modePhase a t^n • standard n := by
  classical
  apply standard.repr.injective
  ext m
  simp only [hermite_transport_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    HilbertBasis.repr_self,lp.single_apply]
  by_cases h : n=m <;> simp [h]

theorem hermite_transport_ground :
    hermiteTransport ha c t (unitPacket ha c) = standard 0 := by
  simpa only [shifted_zero,pow_zero,one_smul] using hermite_transport_basis ha c t 0

end Strichartz.Free.Gauss.Line.Fock.Basis
