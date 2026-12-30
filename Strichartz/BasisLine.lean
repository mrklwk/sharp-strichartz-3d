module

public import Strichartz.BasisLineMap
import all Strichartz.BasisLineMap
public import Strichartz.BasisPair
import all Strichartz.BasisPair

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The line Hermites are the inverse images of the coordinate vectors
under the exponential-kernel isometry. Reflection sends the generating
parameter z to -z, so the nth Hermite has parity (-1)^n. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Line.Fock.Basis
open ProductL2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (g : ℂ → E) (hg : ∀ z w, ⟪g z,g w⟫_ℂ = Complex.exp (conj z * w))
  (ht : ∀ v, (∀ z, ⟪v,g z⟫_ℂ = 0) → v = 0)

theorem basis_head : basis g hg ht 0 = g 0 := by
  apply sub_eq_zero.mp
  apply ht
  intro z
  simp [inner_sub_left,basis_apply,hg]

theorem basis_parity (R : E →ₗᵢ[ℂ] E) (hR : ∀ z, R (g z) = g (-z)) (n : ℕ) :
    R (basis g hg ht n) = (-1:ℂ)^n • basis g hg ht n := by
  apply sub_eq_zero.mp
  apply ht
  intro z
  have h : ⟪R (basis g hg ht n),g z⟫_ℂ = ⟪basis g hg ht n,g (-z)⟫_ℂ := by
    simpa only [hR,neg_neg] using R.inner_map_map (basis g hg ht n) (g (-z))
  rw [inner_sub_left,h,basis_apply,inner_smul_left,basis_apply,map_pow,map_neg,map_one,
    neg_pow]
  ring

variable {a : ℂ} (ha : 0 < a.re)

def h (ha : 0 < a.re) : HilbertBasis ℕ ℂ LineH :=
  basis (gen ha) (gram ha) (total ha)

theorem head : h ha 0 = unitPacket ha 0 :=
  (basis_head (gen ha) (gram ha) (total ha)).trans (gen_zero ha)

theorem tight (v : LineH) : HasSum (fun i => ‖⟪v,h ha i⟫_ℂ‖^2) (‖v‖^2) :=
  basis_tight (h ha) v

theorem h_gen (z : ℂ) (n : ℕ) :
    ⟪h ha n,gen ha z⟫_ℂ = z^n / (↑√(n.factorial:ℝ) : ℂ) :=
  basis_apply _ _ _ z n

theorem h_packet (z : ℂ) (n : ℕ) :
    ⟪h ha n,packet ha z⟫_ℂ = (↑‖packet ha 0‖ : ℂ) * Complex.exp (z^2/2) *
      (z^n / (↑√(n.factorial:ℝ) : ℂ)) := by
  rw [← h_gen ha z n,gen,inner_smul_right,neg_div,Complex.exp_neg]
  have hn : (↑‖packet ha 0‖ : ℂ) ≠ 0 := by exact_mod_cast packet_ne ha 0
  have he := Complex.exp_ne_zero (z^2/2)
  field_simp

def reflect : LineH →ₗᵢ[ℂ] LineH :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (Measure.measurePreserving_neg volume)

theorem reflect_ae (v : LineH) : ∀ᵐ t : ℝ, reflect v t = v (-t) :=
  Lp.coeFn_compMeasurePreserving v (Measure.measurePreserving_neg volume)

theorem reflect_packet (z : ℂ) : reflect (packet ha z) = packet ha (-z) := by
  apply Lp.ext
  filter_upwards [reflect_ae (packet ha z),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (packet_ae ha z),
    packet_ae ha (-z)] with t h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  simp [kernel]

theorem reflect_gen (z : ℂ) : reflect (gen ha z) = gen ha (-z) := by
  rw [gen,gen,map_smul,reflect_packet,neg_sq]

theorem parity (i : ℕ) : ∀ᵐ x : ℝ, h ha i (-x) = (-1:ℂ)^i * h ha i x := by
  have hp : reflect (h ha i) = (-1:ℂ)^i • h ha i :=
    basis_parity (gen ha) (gram ha) (total ha) reflect (reflect_gen ha) i
  filter_upwards [reflect_ae (h ha i),Lp.coeFn_smul ((-1:ℂ)^i) (h ha i)] with x hx hy
  rw [← hx,hp,hy,Pi.smul_apply,smul_eq_mul]

def hermites (ha : 0 < a.re) : Signed.Hermites ha :=
  Signed.hermites ha (h ha) (head ha) (tight ha) (parity ha)

end Strichartz.Free.Gauss.Line.Fock.Basis
