module

public import Strichartz.StabilityCurve
import all Strichartz.StabilityCurve
public import Strichartz.StabilitySpectrum
import all Strichartz.StabilitySpectrum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Assembly of the planar argument from the diagonalization, Gaussian
integrals, and two-copy rows. The structures below specify the remaining
analytic identifications, as distinct from the spectral bound proved in
StabilitySpectrum. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.Stability

/-- Nonconstant bidegrees, with the two exponents put in decreasing order. -/
abbrev Degree := {p : ℕ × ℕ // 0 < p.1 ∧ 2*p.2 ≤ p.1}

/-- The correlation identities for the Kac slots. In the manuscript, u is the
projection of the (k-1)-fold tensor, v is the contraction of the k-fold
projection in one slot, and w contains the squared norms of the components
of the centered slot function in the disk polynomial basis. -/
structure Correlation (k : ℕ) (C : ℕ → ℝ) where
  E : Type
  [group : NormedAddCommGroup E]
  [inner : InnerProductSpace ℂ E]
  u : E
  v : E
  w : Degree → ℝ
  test : ‖u‖^2 = C (k-1)
  pair : ‖⟪u,v⟫_ℂ‖ = C k
  pos : ∀ i, 0 ≤ w i
  mass : HasSum w (C k - C (k+1))
  diag : HasSum (fun i => (slotEntry k i.val.1 i.val.2:ℝ)*w i) (‖v‖^2 - C (k+1))

attribute [local instance] Correlation.group Correlation.inner

theorem Correlation.estimate {k : ℕ} {C : ℕ → ℝ} (h : Correlation k C)
    (hk : 2 ≤ k) (hk' : k ≤ 5) :
    C k ^ 2 ≤ C (k - 1) * (C (k+1) + ((2*(k:ℝ)+1)/(k:ℝ)^3) * (C k - C (k+1))) := by
  have hb := hasSum_le (fun i : Degree => mul_le_mul_of_nonneg_right
    (show (slotEntry k i.val.1 i.val.2:ℝ) ≤ (slotLimit k:ℝ) by
      exact_mod_cast slot_spectrum hk hk' i.property.1 i.property.2) (h.pos i))
    h.diag (h.mass.mul_left (slotLimit k:ℝ))
  unfold slotLimit at hb
  push_cast at hb
  rw [← h.test]
  conv_lhs => rw [← h.pair]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [hb]

structure SixData (g : PlaneH) where
  C : ℕ → ℝ
  one : C 1 = 1
  two : C 2 = 1-D g
  correlation : ∀ k, 2 ≤ k → k ≤ 5 → Correlation k C
  α : Type
  [measurable : MeasurableSpace α]
  ν : Measure α
  U : α → ℝ
  B : α → ℝ
  probes : ∀ᵐ x ∂ν, Nonempty (Curve g (U x) (B x))
  e5 : (∫ x, U x^5 ∂ν) = C 5/75
  e6 : (∫ x, U x^6 ∂ν) = C 6/144
  eb : 6*(∫ x, U x^5*B x ∂ν) = 3*(∫ x, U x^6 ∂ν)

attribute [local instance] SixData.measurable

def Data := ∀ g : PlaneH, ‖g‖ = 1 → D g < 29/200 → Nonempty (SixData g)

theorem Data.six (h : Data) : SixCopy := by
  intro g m hg hd hm
  obtain ⟨s⟩ := h g hg hd
  have hc : Compression (D g) s.C := ⟨s.one,s.two,
    fun k hlo hhi => (s.correlation k hlo hhi).estimate hlo hhi⟩
  exact ⟨s.C,hc,s.α,s.measurable,s.ν,s.U,s.B,
    Frame.of_curves hd hm hc s.probes s.e5 s.e6 s.eb⟩

theorem from_data (h : Data) (h₂ : TwoCopy)
    {F : H} {ι : Type} (d : Decomposition F ι)
    (hd : 1-d.headPlane < 29/200) : d.StablePlane :=
  proposition_three h.six h₂ d hd

end Strichartz.Free.Stability
