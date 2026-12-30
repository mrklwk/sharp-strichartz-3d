module

public import Strichartz.OrbitMon
import all Strichartz.OrbitMon
public import Strichartz.OrbitTotal
import all Strichartz.OrbitTotal
public import Strichartz.OrbitPulse
import all Strichartz.OrbitPulse
public import Strichartz.BasisPolar
import all Strichartz.BasisPolar

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Coherent plane packets separate vectors, also after taking products.
The Cartesian coefficients are factorial-normalized monomials. -/
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Coordinates
open ProductL2 Line.Fock Stability.Hermite
variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)

theorem pulse_total (f : PlaneH) (hf : ∀ x y, ⟪f,w.pulse x y⟫_ℂ = 0) : f = 0 := by
  obtain ⟨u,rfl⟩ := Cube.joinL2.surjective f
  have hn : w.phase ≠ 0 := norm_ne_zero_iff.mp (by rw [w.norm]; norm_num)
  suffices u = 0 by rw [this,map_zero]
  refine total_products (Basis.shift hp.2.1 w.c) (Basis.shift hp.2.1 w.d)
    (Basis.shift_total hp.2.1 w.c) (Basis.shift_total hp.2.1 w.d) u ?_
  intro x y
  have h := hf x y
  rw [pulse,inner_smul_right,Cube.separatedInput,Cube.joinL2.inner_map_map] at h
  exact (mul_eq_zero.mp h).resolve_left hn

theorem pulses_ext {f g : PairH} (h : ∀ x y u v,
    ⟪f,tensor (w.pulse x y) (w.pulse u v)⟫_ℂ = ⟪g,tensor (w.pulse x y) (w.pulse u v)⟫_ℂ) :
    f = g := by
  let F (z : ℂ × ℂ) := w.pulse z.1 z.2
  have ht (G : PlaneH) (hg : ∀ z, ⟪G,F z⟫_ℂ = 0) : G = 0 :=
    w.pulse_total G fun x y => hg (x,y)
  apply sub_eq_zero.mp
  refine total_products F F ht ht (f-g) ?_
  rintro ⟨x,y⟩ ⟨u,v⟩
  rw [inner_sub_left,sub_eq_zero]
  exact h x y u v

theorem basis_pulse (i j : ℕ) (x y : ℂ) :
    ⟪w.basis (i,j),w.pulse x y⟫_ℂ = mon x i * mon y j := by
  rw [basis,cartesian,pulse,inner_smul_left,inner_smul_right,plane_inner,
    ← mul_assoc,Complex.conj_mul',w.norm]
  simp only [Complex.ofReal_one,one_pow,one_mul,Basis.shifted,Basis.basis_apply,mon]

end Strichartz.Free.Gauss.Signed.Coordinates
