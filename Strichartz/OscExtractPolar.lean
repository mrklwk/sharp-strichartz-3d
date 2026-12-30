module

public import Strichartz.OscExtractSeries
import all Strichartz.OscExtractSeries

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Coherent expansion in the circular basis

The two circular coordinates can be prescribed independently. Using the
conjugated arguments in the first slot makes both expansions holomorphic.
-/
noncomputable section
open Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Coordinates
open Stability.Hermite (mon)
namespace Extraction

def den (i j : ℕ) : ℂ := (↑√(i.factorial:ℝ):ℂ) * ↑√(j.factorial:ℝ)

theorem den_ne (i j : ℕ) : den i j ≠ 0 := by
  have h (n : ℕ) : (↑√(n.factorial:ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (sqrt_pos.mpr (show (0:ℝ) < n.factorial by
      exact_mod_cast Nat.factorial_pos n)).ne'
  exact mul_ne_zero (h i) (h j)

theorem den_product (i j k l : ℕ) : den i j * den k l =
    (↑√((i.factorial:ℝ)*j.factorial*k.factorial*l.factorial):ℂ) := by
  rw [sqrt_mul (by positivity),sqrt_mul (by positivity),sqrt_mul (by positivity)]
  simp only [den,Complex.ofReal_mul,mul_assoc]

def xArg (u v : ℂ) := ((↑√2:ℂ)/2) * (u+v)
def yArg (u v : ℂ) := Complex.I * (((↑√2:ℂ)/2) * (u-v))

theorem inverse_args (u v : ℂ) :
    minus (xArg u v) (yArg u v) = u ∧ plus (xArg u v) (yArg u v) = v := by
  have h : ((↑√2:ℂ)/2)^2 = 1/2 := by
    have hh : (↑√2:ℂ)^2 = 2 := by exact_mod_cast sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    rw [div_pow,hh]
    norm_num
  unfold minus plus Line.Fock.Basis.mix xArg yArg
  rw [neg_mul,← mul_assoc Complex.I Complex.I,← sq,Complex.I_sq]
  constructor
  · linear_combination 2*u * h
  · linear_combination 2*v * h

end Extraction
open Extraction

variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)

def circular (u v : ℂ) := w.pulse (xArg u v) (yArg u v)

theorem polar_circular (i : ℕ × ℕ) (u v : ℂ) :
    ⟪w.polar i,w.circular u v⟫_ℂ = mon u i.1 * mon v i.2 := by
  rw [circular,w.polar_pulse,(inverse_args u v).1,(inverse_args u v).2]

theorem polar_cross (x y : PlaneH) :
    HasSum (fun t : ℕ × ℕ => ⟪x,w.polar t⟫_ℂ * ⟪w.polar t,y⟫_ℂ) ⟪x,y⟫_ℂ := by
  have hz : (Submodule.span ℂ (Set.range w.polar))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    apply w.polar_tight.ext_zero
    intro i
    rw [inner_eq_zero_symm]
    exact (Submodule.mem_orthogonal _ _).mp hv _ (Submodule.subset_span ⟨i,rfl⟩)
  simpa only [HilbertBasis.coe_mkOfOrthogonalEqBot] using
    (HilbertBasis.mkOfOrthogonalEqBot w.polar_orth hz).hasSum_inner_mul_inner x y

theorem circular_left (v : PlaneH) :
    Represents (fun i j => ⟪w.polar (i,j),v⟫_ℂ / den i j)
      (fun x y => ⟪w.circular (conj x) (conj y),v⟫_ℂ) := by
  intro x y
  refine (w.polar_cross (w.circular (conj x) (conj y)) v).congr_fun ?_
  rintro ⟨i,j⟩
  rw [← inner_conj_symm (w.circular _ _) (w.polar _),w.polar_circular]
  simp only [mon,den,map_mul,map_div₀,map_pow,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

theorem circular_right (L : PlaneH →L[ℂ] PlaneH) (i j : ℕ) :
    Represents (fun k l => ⟪w.polar (i,j),L (w.polar (k,l))⟫_ℂ / den i j / den k l)
      (fun u v => ⟪w.polar (i,j),L (w.circular u v)⟫_ℂ / den i j) := by
  intro u v
  dsimp only
  rw [← L.adjoint_inner_left,div_eq_mul_inv]
  refine ((w.polar_cross (L.adjoint (w.polar (i,j))) (w.circular u v)).mul_right
    (den i j)⁻¹).congr_fun ?_
  rintro ⟨k,l⟩
  rw [L.adjoint_inner_left,w.polar_circular]
  simp only [mon,den]
  ring

end Strichartz.Free.Gauss.Signed.Coordinates
