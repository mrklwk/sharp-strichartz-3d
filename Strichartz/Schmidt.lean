module

public import Strichartz.Split
import all Strichartz.Split
public import Strichartz.Remainder
import all Strichartz.Remainder
public import Strichartz.TripleTest
import all Strichartz.TripleTest

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# The leading Schmidt weight

This file assembles the conditional form of the leading coefficient
proposition. The two remaining estimates on the split square are stated
separately. There is no polynomial sign assumption.
-/

noncomputable section
open MeasureTheory
namespace Strichartz
namespace Schmidt

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {f v r : Ω → ℂ} {K c t x D : ℝ}

def middle (u x : ℝ) := 112867/300000 *
  (2*(16985/10000*u + 258/10000*x) + 7047/10000 + 9987/10000*(805/1000))

def last (t u x : ℝ) := 112867/300000 * (2*(U t*u + t^2*x) + U t + t^2/3)

/-- The estimates on the two integrals in the equal-weight case. -/
structure ProductEstimates (μ : Measure Ω) (v r : Ω → ℂ) (t x D : ℝ) : Prop where
  center : 17/10 * mass μ v + cross μ v r ≤ middle (1-D) x
  quadratic : quad μ v r t ≤ last t (1-D) x

theorem exclude_interval (p : ProductVariation μ f v r K c t)
    (e : ProductEstimates μ v r t x D)
    (ht : 14/25 ≤ t) (ht' : t ≤ 23/25) (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (hD : 0 ≤ 1-D) (hd : 1-D ≤ d t x) : False := by
  let y := (w t) ^ ((3:ℝ)⁻¹)
  have hw : 0 ≤ w t := by unfold w; positivity
  have hy : 0 ≤ y := Real.rpow_nonneg hw _
  have he : y^3 = w t := by
    simpa [y] using Real.rpow_inv_natCast_pow (n := 3) hw (by decide)
  obtain ⟨hq, hlt⟩ := comparison ht ht' hx hx' he
  have low := support.signed_test p.toVariation p.c_nonneg hy (he.trans p.scale.symm)
  rw [p.scale, p.split] at low
  have ht₀ : 0 ≤ t := by linarith only [ht]
  have hr : 0 ≤ R t := by
    unfold R w
    nlinarith only [ht', ht₀]
  have ha : 0 ≤ A t := by
    have hj : 0 ≤ 1-j t := by unfold j; linarith only [ht']
    unfold A
    positivity
  have hu : 0 ≤ U t := by unfold U; positivity
  have hmk : middle (1-D) x ≤ middle (d t x) x := by
    unfold middle
    linarith only [hd]
  have hlk : last t (1-D) x ≤ last t (d t x) x := by
    unfold last
    linarith only [mul_le_mul_of_nonneg_left hd hu]
  have hm := mul_le_mul_of_nonneg_left (e.center.trans hmk) ha
  have hupp := mul_le_mul_of_nonneg_left p.product_le hq.le
  have hbud : 0 ≤ A t * middle (d t x) x + last t (d t x) x := by
    have hd₀ := hD.trans hd
    unfold middle last
    positivity
  have hscale := mul_le_mul_of_nonneg_right p.ge_one hbud
  have hk := zero_lt_one.trans_le p.ge_one
  have hbad := mul_lt_mul_of_pos_left hlt hk
  unfold L at hbad
  unfold middle last at hscale
  unfold middle at hm
  unfold last at hlk
  have eq := e.quadratic
  unfold last at eq
  linarith only [low, hm, hupp, eq, hlk, hscale, hbad]

end Schmidt

open Schmidt
variable {ι Ω : Type*} [Nonempty ι] [MeasurableSpace Ω] {μ : Measure Ω}
  {f v r : Ω → ℂ} {K c ℓ t x D y b P : ℝ} {m a : ι → ℝ}

/-- The interval comparison improves 0.543 to 0.76. -/
theorem SchmidtTests.weight (h : SchmidtTests ℓ t x D y b P m a)
    (p : ProductVariation μ f v r K c t)
    (e : ProductEstimates μ v r t x D) (ht : 0 ≤ t) (hD : 0 ≤ 1-D)
    (hx : x ≤ 1/2) : 19/25 < ℓ ∧ t < 281/500 := by
  have hw : 0 < 1+t^2 := by positivity
  have hl : 19/25 < ℓ := by
    by_contra! hl
    have ht₁ : 14/25 ≤ t := by
      by_contra! hc
      have he := (sq_lt_sq₀ ht (by norm_num : (0:ℝ) ≤ 14/25)).mpr hc
      linarith only [he, h.scale, mul_le_mul_of_nonneg_right hl hw.le]
    have ht₂ : t ≤ 23/25 := by
      by_contra! hc
      have he := (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 23/25) ht).mpr hc
      linarith only [he, h.scale, mul_lt_mul_of_pos_right h.ell_gt hw]
    exact exclude_interval p e ht₁ ht₂ h.x_nonneg hx hD (h.toPair.deficit hl)
  refine ⟨hl, ?_⟩
  apply (sq_lt_sq₀ ht (by norm_num : (0:ℝ) ≤ 281/500)).mp
  linarith only [mul_lt_mul_of_pos_right hl hw, h.scale]

/-- Relative tail weights mᵢ and planar averages aᵢ. The number P is
the normalized mixed sum over tail indices and T₀ the double tail sum.
The form is the planar square with coefficients u and v₀. -/
structure PlanarData (ℓ t x D y b P T₀ : ℝ) (m a u : ι → ℝ) (X : ι → ι → ℝ) : Prop where
  scale : ℓ*(1+t^2) = 1
  t_nonneg : 0 ≤ t
  m_pos : ∀ i, 0 < m i
  m_le : ∀ i, m i ≤ 1
  a_pos : ∀ i, 0 < a i
  b_pos : 0 < b
  y_nonneg : 0 ≤ y
  b_eq : b = 1-D+t^2*x
  mass : HasSum m (t^2)
  squares : HasSum (fun i => m i ^ 2) (y^2)
  mixed : HasSum (fun i => m i * a i) P
  purity : b + P ≤ 1 + y^2
  mean : HasSum (fun i => m i * u i) (t^2*x)
  full : HasSum (fun ij : ι × ι => m ij.1 * m ij.2 * X ij.1 ij.2) T₀
  entries : ∀ i j, 0 ≤ X i j
  overlap : ∀ i, 0 ≤ u i ∧ u i ≤ 1/2
  diagonal : ∀ i, 2*u i ≤ X i i + 1/2
  tail : t^2*x + T₀ = P
  D_nonneg : 0 ≤ D
  form : ∀ z s : ℝ, 0 ≤ z^2*T₀ + 2*z*s*(t^2*x) + s^2*(1-D)

variable {T₀ : ℝ} {u : ι → ℝ} {X : ι → ι → ℝ}
  {Λ : Type*} [MeasurableSpace Λ] {ν : Measure Λ}

theorem PlanarData.tests (q : PlanarData ℓ t x D y b P T₀ m a u X)
    (h : LineTests ν ℓ b m a) : SchmidtTests ℓ t x D y b P m a := by
  have hy : 0 < y := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (q.m_pos i).trans_le (le_of_sq_le_sq
      (le_hasSum q.squares i (fun j _ => sq_nonneg (m j))) q.y_nonneg)
  have hx := (planar_weight_bounds (fun i => (q.m_pos i).le)
    q.mass q.squares q.mean q.overlap hy).2.1
  have hp : t^2*x + (t^2*x)^2 ≤ P := by
    nlinarith only [q.form 1 (-(t^2*x)), q.tail, mul_nonneg q.D_nonneg (sq_nonneg (t^2*x))]
  exact h.toSchmidtTests q.scale q.m_pos q.m_le q.a_pos q.b_pos q.y_nonneg hx
    q.b_eq q.mass q.squares q.mixed q.purity hp

/-- Conditional leading-product proposition in dimension three, for any
nonempty positive Schmidt tail, including countably infinite tails. -/
theorem leading_product (q : PlanarData ℓ t x D y b P T₀ m a u X)
    (h : LineTests ν ℓ b m a) (p : ProductVariation μ f v r K c t)
    (e : ProductEstimates μ v r t x D) :
    19/25 < ℓ ∧ t < 281/500 ∧
    x ≤ min (1/2) (min ((D + 3/2*t^4)/(2*t^2*(1+t^2))) (7*D/(9*t^2))) := by
  have s := q.tests h
  have hT : t^2*x + T₀ ≤ (1+y^2-b)/y^2*y^2 := by
    rw [q.tail, div_mul_cancel₀ _ (pow_pos s.y_pos 2).ne']
    linarith only [q.purity]
  have hx := s.toPair.bounds_of_tail hT (fun i => (q.m_pos i).le) q.mass q.squares
    q.mean q.full q.entries q.overlap q.diagonal
  have hd : 0 ≤ 1-D := by simpa using q.form 0 1
  obtain ⟨hl, ht⟩ := s.weight p e q.t_nonneg hd (hx.trans (min_le_left _ _))
  exact ⟨hl, ht, hx⟩

end Strichartz
