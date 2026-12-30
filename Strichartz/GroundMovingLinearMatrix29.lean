module

public import Strichartz.SpectralNextTwoSecondActual
import all Strichartz.SpectralNextTwoSecondActual
public import Strichartz.WeightedLowMovingActual
import all Strichartz.WeightedLowMovingActual

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact coefficients of the actual moving Gaussian linear functional.
Only the radial angular modes survive, with coefficient (2ρ/5)^n. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.SpectralNextPlaneLimit
open Free Free.Gauss Free.Gauss.Line.Fock.Basis Signed Signed.Coordinates.WeightedLow
set_option maxHeartbeats 1200000

def movingLinear {a : ℂ} (ha : 0<a.re) (c d : ℂ) (t : ℝ) (g : PlaneH) : ℂ :=
  (5/3:ℂ)*movingForm a c d t (shiftedBasis ha c d (0,0)) g

def movingLinearMap {a : ℂ} (ha : 0<a.re) (c d : ℂ) (t : ℝ) : PlaneH →L[ℂ] ℂ :=
  (5/3:ℂ) • (innerSL ℂ (Center.freePlaneIso t (shiftedBasis ha c d (0,0)))).comp
    (((movingMask a c d t).act volume).comp (Center.freePlaneIso t).toContinuousLinearMap)

@[simp] theorem moving_linear_map_apply {a : ℂ} (ha : 0<a.re) (c d : ℂ) (t : ℝ) (g : PlaneH) :
    movingLinearMap ha c d t g=movingLinear ha c d t g := rfl

theorem V_ground (p : ℝ) (n : ℕ) : Projection.Schur.V p 0 0 n=p^n := by
  simp [Projection.Schur.V,Projection.Schur.C,Projection.Schur.entry,Projection.Schur.atom]

theorem moving_linear_mode {a : ℂ} (ha : 0<a.re) (c d : ℂ) (t : ℝ)
    (n l : ℕ) (s : Fin 2) :
    movingLinear ha c d t (Angular.mode (shiftedBasis ha c d) (n,l,s))=
      if l=0 ∧ s=0 then (OscTime.ρ a t)^n*(2/5:ℂ)^n else 0 := by
  let w := Signed.Coordinates.origin
  by_cases hs : l=0 ∧ s=1
  · simp only [Angular.mode,if_pos hs,movingLinear,movingForm,map_zero,inner_zero_right,mul_zero]
    rw [if_neg (by rcases hs with ⟨rfl,rfl⟩; norm_num)]
  · have h := moving_mode_transport w rfl rfl ha c d t (0,0,0) (n,l,s)
    rw [Angular.head] at h
    rw [gaussian_modes_entry w rfl rfl 0 0 n l 0 s (by norm_num) hs] at h
    change movingLinear ha c d t _=_ at h
    simp only [mul_zero,zero_add,pow_zero,one_mul] at h
    rw [h]
    by_cases hl : l=0 ∧ s=0
    · rcases hl with ⟨rfl,rfl⟩
      rw [if_pos (by simp),if_pos (by simp),V_ground]
      simp only [add_zero,pow_mul,modePhase_sq ha,Complex.ofReal_pow,Complex.ofReal_div,
        Complex.ofReal_ofNat]
    · rw [if_neg (by simpa only [eq_comm] using hl),if_neg hl,mul_zero]

theorem angular_place_diagonal (n : ℕ) : angularPlace (n,n)=(n,0,0) := by
  simp [angularPlace,Angular.place,Angular.cart,show 2*n≤n+n by omega,
    show n+n-2*n=0 by omega]

theorem angular_place_radial (k : ℕ × ℕ) :
    (angularPlace k).2.1=0 ∧ (angularPlace k).2.2=0 ↔ k.1=k.2 := by
  constructor
  · rintro ⟨hl,hs⟩
    have he : angularPlace k=((angularPlace k).1,0,0) :=
      Prod.ext rfl (Prod.ext hl hs)
    have hi := congrArg angularIndex he
    rw [angular_index_place] at hi
    have hz (n : ℕ) : angularIndex (n,0,0)=(n,n) := by
      simp [angularIndex,Angular.index,Angular.cart]
      omega
    rw [hz] at hi
    exact (congrArg Prod.fst hi).trans (congrArg Prod.snd hi).symm
  · intro hk
    have he : k=(k.1,k.1) := Prod.ext rfl hk.symm
    rw [he,angular_place_diagonal]
    exact ⟨rfl,rfl⟩

theorem moving_linear_basis {a : ℂ} (ha : 0<a.re) (c d : ℂ) (t : ℝ) (k : ℕ × ℕ) :
    movingLinear ha c d t (angularBasis ha c d k)=
      if k.1=k.2 then (OscTime.ρ a t)^k.1*(2/5:ℂ)^k.1 else 0 := by
  rw [angular_basis_apply]
  by_cases hk : k.1=k.2
  · have he : k=(k.1,k.1) := Prod.ext rfl hk.symm
    rw [he,angular_place_diagonal,moving_linear_mode,if_pos (by simp),if_pos (by simp)]
  · rw [moving_linear_mode,if_neg (fun h => hk ((angular_place_radial k).mp h)),if_neg hk]

theorem moving_linear_hasSum {a : ℂ} (ha : 0<a.re) (c d : ℂ) (t : ℝ) (g : PlaneH) :
    HasSum (fun n : ℕ => (OscTime.ρ a t)^n*(2/5:ℂ)^n*
      (angularBasis ha c d).repr g (n,n)) (movingLinear ha c d t g) := by
  have hs := (movingLinearMap ha c d t).hasSum ((angularBasis ha c d).hasSum_repr g)
  simp only [map_smul,moving_linear_map_apply,smul_eq_mul,moving_linear_basis] at hs
  have hi : Function.Injective (fun n : ℕ => (n,n)) := fun i j h => congrArg Prod.fst h
  have hz : ∀ k : ℕ × ℕ,k∉Set.range (fun n : ℕ => (n,n)) →
      (angularBasis ha c d).repr g k*
        (if k.1=k.2 then (OscTime.ρ a t)^k.1*(2/5:ℂ)^k.1 else 0)=0 := by
    intro k hk
    rw [if_neg (fun h => hk ⟨k.1,Prod.ext rfl h⟩),mul_zero]
  have he := (hi.hasSum_iff hz).mpr hs
  refine he.congr_fun fun n => ?_
  simp [Function.comp_apply,mul_comm,mul_left_comm,mul_assoc]

end Strichartz.SpectralNextPlaneLimit
