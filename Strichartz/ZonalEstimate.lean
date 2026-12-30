module

public import Strichartz.ZonalMass
import all Strichartz.ZonalMass

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact normalized spectral weights, common to the second moment,
the Hessian column and the proposed cubic bound. -/
noncomputable section
open Finset Real
namespace Strichartz.Free.Gauss.PolynomialTest
open Zonal Tensor Spectrum

theorem small_group {p q : Cost.Index} (hq : 2*q.1 + q.2 < 16) :
    Cost.group p = q ↔ p = q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  simp only [Cost.group,Prod.mk.injEq] at *
  split
  · simp
  · split <;> simp only [Prod.mk.injEq] <;> omega

theorem small_vector (N i : ℕ) (w : Cost.Index → ℝ) (q : Cost.Index)
    (hk : Cost.Data.atKey i = q) (hs : 2*q.1+q.2 < 16) (ha : q ∈ support N) :
    Cost.Data.vector (support N) w i = w q := by
  unfold Cost.Data.vector Cost.Data.amount
  rw [hk]
  simp only [small_group hs,Finset.sum_filter]
  simp [ha]

variable (S : Finset R3) (z : R3 → ℂ) (N : ℕ)

def fractions (p : Cost.Index) := raw S z p / mass S z N
def shares := Cost.Data.vector (support N) (fractions S z N)

theorem normalize_column (hn : 4 ≤ N) (hm : 0 < mass S z N) :
    column S z = mass S z N * (shares S z N 1 + 2*shares S z N 3) := by
  rw [raw_column,shares,
    small_vector N 1 _ (1,1) (by decide +kernel) (by decide)
      (mem_support.mpr ⟨by omega,by unfold Allowed; decide⟩),
    small_vector N 3 _ (2,0) (by decide +kernel) (by decide)
      (mem_support.mpr ⟨by omega,by unfold Allowed; decide⟩)]
  unfold fractions
  field_simp

theorem spectral_weights (hn : 4 ≤ N)
    (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im))
    (hm : 0 < mass S z N) :
    (∀ p ∈ support N, Allowed p.1 p.2) ∧
    (∀ p ∈ support N, 0 ≤ fractions S z N p) ∧
    (∑ p ∈ support N, fractions S z N p) = 1 ∧
    column S z = mass S z N * (shares S z N 1 + 2*shares S z N 3) ∧
    second S z N = mass S z N * (∑ p ∈ support N,
      (∫ x, radialMode p.1 p.2 (3/5*x)^2 ∂gammaLaw)*fractions S z N p) := by
  refine ⟨fun p hp => (mem_filter.mp hp).2,fun p _ => div_nonneg (raw_nonneg _ _ _) hm.le,
    ?_,normalize_column S z N hn hm,?_⟩
  · unfold fractions
    rw [← Finset.sum_div,← raw_sum hr hi N,div_self hm.ne']
  · rw [raw_second hr hi N,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [scaled_integral,fractions]
    field_simp

/-- The only estimate still required in the spectral packet argument. -/
def CubicBound :=
  |cubic S z N| ≤ √(mass S z N) * mass S z N * Cost.Data.third (shares S z N)

theorem spectral_blocks (hn : 4 ≤ N)
    (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im))
    (hm : 0 < mass S z N) (hc : CubicBound S z N) :
    Blocks (mass S z N) (second S z N) (cubic S z N) (column S z) := by
  obtain ⟨ha,hp,hu,he,hq⟩ := spectral_weights S z N hn hr hi hm
  refine ⟨shares S z N,Cost.Data.vector_nonneg _ _ hp,
    Cost.Data.vector_unit _ _ ha hu,he.ge,?_,hc⟩
  rw [hq,← Cost.Data.radial_integral,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Cost.Data.exact_quad _ _ ha hp) hm.le

theorem expansion_of_cubic_rows (hn : 4 ≤ N)
    (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im))
    (hm : 0 < mass S z N)
    (hc : Cost.Data.Contributions (shares S z N) (mass S z N) (cubic S z N)) :
    Expansion S z N := by
  obtain ⟨ha,hp,hu,he,hq⟩ := spectral_weights S z N hn hr hi hm
  exact ⟨support N,fractions S z N,ha,hp,hu,he.ge,hq,hc⟩

theorem cubic_tests (h : Higher CubicBound) : Tests := by
  intro S z N hn hr hi hc hm
  rcases hn.eq_or_lt with rfl|hN
  · exact (four_valid S z hr hi hc).2
  have hp : 0 < mass S z N := lt_trans (by norm_num) hm.1
  exact ((spectral_blocks S z N hn hr hi hp (h S z N hN hr hi hc hm)).valid hp.le hc).2

end Strichartz.Free.Gauss.PolynomialTest
