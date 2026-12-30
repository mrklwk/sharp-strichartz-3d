module

public import Strichartz.PacketVariance
import all Strichartz.PacketVariance

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The tangent column for finite combinations of packets -/
noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Frame
open PacketCancel

def vec (S : Finset R3) (d : R3 → ℂ) (u : R3) :=
  ∑ r ∈ S, conj (weight d r) * X u r * sq r
def scalar (S : Finset R3) (d : R3 → ℂ) :=
  ∑ r ∈ S, conj (weight d r) * (sq r)^2
def columnMass (S : Finset R3) (d : R3 → ℂ) : ℝ :=
  (∑ i, ‖vec S d (e i)‖^2)/80 + ‖scalar S d‖^2/960

theorem sum_pair (S : Finset R3) (d : R3 → ℂ) (v : R3 → H) (g : H) :
    ∀ᵐ x ∂volume, pair (∑ r ∈ S, d r • v r) g x =
      ∑ r ∈ S, conj (d r) * pair (v r) g x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    simp [pair]
  | @insert t S ht ih =>
    rw [sum_insert ht]
    filter_upwards [ih,Lp.coeFn_add (d t • v t) (∑ r ∈ S, d r • v r),
      Lp.coeFn_smul (d t) (v t)] with x h h₁ h₂
    unfold pair at *
    rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,inner_add_left,inner_smul_left,h,sum_insert ht]

theorem integral_sum_pair (S : Finset R3) (d : R3 → ℂ) (v : R3 → H) (g : H)
    (T : R3 → ℂ) (hi : ∀ r, Integrable (fun x => pair (v r) g x * T x)) :
    (∫ x, pair (∑ r ∈ S, d r • v r) g x * T x) =
      ∑ r ∈ S, conj (d r) * ∫ x, pair (v r) g x * T x := by
  trans ∫ x, ∑ r ∈ S, conj (d r) * (pair (v r) g x * T x)
  · apply integral_congr_ae
    filter_upwards [sum_pair S d v g] with x hx
    rw [hx,sum_mul]
    simp only [mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (conj (d i)))]
  exact sum_congr rfl fun i _ => integral_const_mul _ _

theorem sum_cross (S : Finset R3) (d : R3 → ℂ) (L : ℂ) (u : R3)
    (hz : ∑ r ∈ S, conj (weight d r) * ↑⟪r,u⟫_ℝ = 0) :
    (∑ r ∈ S, conj (d r) * (↑(Real.exp (-‖r‖^2/4)) * (L*X u r) * (L^2*sq r+2))) =
    L^3 * vec S d u := by
  have he : ∑ r ∈ S, conj (weight d r) * X u r = 0 := by
    simp only [X,real_inner_comm _ u]
    exact hz
  conv_rhs => rw [← add_zero (L^3 * _),← mul_zero (2*L), ← he, vec, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  simp only [weight,map_mul,Complex.conj_ofReal]
  ring

theorem sum_radial (S : Finset R3) (d : R3 → ℂ) (L : ℂ)
    (hz : ∑ r ∈ S, conj (weight d r) = 0)
    (ht : ∑ r ∈ S, conj (weight d r) * sq r = 0) :
    (∑ r ∈ S, conj (d r) * (↑(Real.exp (-‖r‖^2/4)) * (L^4*(sq r)^2+4*L^2*sq r+6))) =
    L^4 * scalar S d := by
  have he : L^4 * scalar S d = L^4 * scalar S d +
      (4*L^2) * (∑ r ∈ S, conj (weight d r) * sq r) +
      6 * (∑ r ∈ S, conj (weight d r)) := by rw [hz,ht]; ring
  rw [he,scalar,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  simp only [weight,map_mul,Complex.conj_ofReal]
  ring

end Strichartz.Free.Gauss.Frame
