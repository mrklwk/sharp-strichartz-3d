module

public import Strichartz.PairTest
import all Strichartz.PairTest
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import all Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Positivity
import all Mathlib.Tactic.Positivity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Integrated tests and line triple estimates

The analytic inputs here are the Euler pairing and norm bounds for four
real functions in each test, together with line moments controlled by the
squared norms of symmetrized triples. The integral inequalities, arithmetic
constant, summation over all indices, and reduction to two tests are proved
below. No dimension cutoff on the Schmidt expansion is imposed.
-/

open MeasureTheory
namespace Strichartz
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The pairing dominates c and the two squared norms are at most a and b. -/
def PairingBounds (μ : Measure Ω) (a b c : ℝ) : Prop :=
  ∃ f g : Ω → ℝ,
    Integrable (fun x => f x ^ 2) μ ∧ Integrable (fun x => g x ^ 2) μ ∧
    Integrable (fun x => f x * g x) μ ∧
    (∫ x, f x ^ 2 ∂μ) ≤ a ∧ (∫ x, g x ^ 2 ∂μ) ≤ b ∧ c ≤ ∫ x, f x * g x ∂μ

/-- Cauchy--Schwarz in the precise one-sided form needed for the two tests. -/
theorem PairingBounds.sq_le {a b c : ℝ} (h : PairingBounds μ a b c)
    (ha : 0 < a) (hc : 0 ≤ c) : c^2 ≤ a*b := by
  obtain ⟨f, g, hf, hg, hfg, hf', hg', hfg'⟩ := h
  have hi : (∫ x, 2*a*c*(f x*g x) ∂μ) ≤
      ∫ x, c^2*f x^2 + a^2*g x^2 ∂μ := by
    apply integral_mono (hfg.const_mul _) ((hf.const_mul _).add (hg.const_mul _))
    intro x
    change 2*a*c*(f x*g x) ≤ c^2*f x^2 + a^2*g x^2
    linarith only [sq_nonneg (c*f x-a*g x)]
  rw [integral_add (hf.const_mul _) (hg.const_mul _)] at hi
  simp only [integral_const_mul] at hi
  apply le_of_mul_le_mul_left _ ha
  linarith only [hi, mul_le_mul_of_nonneg_left hf' (sq_nonneg c),
    mul_le_mul_of_nonneg_left hg' (sq_nonneg a),
    mul_le_mul_of_nonneg_left hfg' (show 0 ≤ 2*a*c by positivity)]

/-- p represents π, r represents √3, C represents JK, and B is the
intermediate integral of |f|^(8/3) W. The first pair is |f|√G and
|f|^(4/3)√W. The second is |f|^(5/3) and |f| W. The letter L denotes the
normalized line moment. The lower bound on (p C)² expresses K ≥ 1. -/
def EulerMoment (μ : Measure Ω) (S L : ℝ) : Prop :=
  ∃ p r C B : ℝ, 0 < p ∧ 0 < r ∧ r^2 = 3 ∧ 0 < C ∧ (3/5)^3 ≤ (p*C)^2 ∧
    0 ≤ B ∧ PairingBounds μ (S/(2*p)) B (C*S) ∧ PairingBounds μ C (L/(p*r)) B

private theorem constant_gt {p r C : ℝ} (hp : 0 < p) (hr : 0 < r) (hr' : r^2 = 3)
    (hc : 0 < C) (hc' : (3/5)^3 ≤ (p*C)^2) : 1391/2000 < 4*r*(p*C)^3 := by
  apply (sq_lt_sq₀ (by norm_num) (by positivity)).mp
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (3/5)^3) hc' 3
  rw [mul_pow, mul_pow, hr']
  linarith only [hh]

/-- Deduce the normalized Schmidt test by applying the two integral bounds. -/
theorem EulerMoment.bound {S L : ℝ} (h : EulerMoment μ S L) (hs : 0 < S) :
    (1391/2000)*S^2 < L := by
  obtain ⟨p, r, C, B, hp, hr, hr', hc, hc', hb, h₁, h₂⟩ := h
  have hfirst := h₁.sq_le (by positivity) (mul_pos hc hs).le
  rw [div_mul_eq_mul_div] at hfirst
  have hfirst' := (le_div_iff₀ (by positivity : 0 < 2*p)).mp hfirst
  have hB : 2*p*C^2*S ≤ B :=
    le_of_mul_le_mul_left (by linarith only [hfirst']) hs
  have hsecond := h₂.sq_le hc hb
  rw [← mul_div_assoc] at hsecond
  have hsecond' := (le_div_iff₀ (mul_pos hp hr)).mp hsecond
  have hsq := (sq_le_sq₀ (by positivity) hb).mpr hB
  have hL : 4*r*(p*C)^3*S^2 ≤ L := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [hsecond', mul_le_mul_of_nonneg_right hsq (mul_pos hp hr).le]
  exact (mul_lt_mul_of_pos_right (constant_gt hp hr hr' hc hc') (pow_pos hs 2)).trans_le hL

variable {κ ι : Type*}

/-- The projection bound is 1 for three equal indices, 1/3 for two equal
indices, and 1/6 for distinct indices. Here the third index k is averaged
with weights w and the result is L i j. -/
def TripleMoments (w : κ → ℝ) (L : κ → κ → ℝ) : Prop :=
  ∃ X : κ → κ → κ → ℝ,
    (∀ i j, HasSum (fun k => w k * X i j k) (L i j)) ∧
    (∀ i, X i i i ≤ 1) ∧ (∀ i k, k ≠ i → X i i k ≤ 1/3) ∧
    (∀ i j, i ≠ j → X i j i ≤ 1/3 ∧ X i j j ≤ 1/3) ∧
    (∀ i j k, i ≠ j → k ≠ i → k ≠ j → X i j k ≤ 1/6)

namespace TripleMoments
variable {w : κ → ℝ} {L : κ → κ → ℝ}

theorem diagonal (h : TripleMoments w L) (hw : ∀ k, 0 ≤ w k)
    (hs : HasSum w 1) (i : κ) : L i i ≤ (1+2*w i)/3 := by
  classical
  obtain ⟨X, hX, h₁, h₂, _, _⟩ := h
  have hsum := (hs.mul_right (1/3:ℝ)).add (hasSum_ite_eq i (2*w i/3))
  have hle : L i i ≤ 1*(1/3)+2*w i/3 := by
    refine hasSum_le ?_ (hX i i) hsum
    intro k
    by_cases hk : k = i
    · subst k
      simp only [if_true]
      linarith only [mul_le_mul_of_nonneg_left (h₁ i) (hw i)]
    · simp only [if_neg hk, add_zero]
      exact mul_le_mul_of_nonneg_left (h₂ i k hk) (hw k)
  linarith only [hle]

theorem off_diagonal (h : TripleMoments w L) (hw : ∀ k, 0 ≤ w k)
    (hs : HasSum w 1) {i j : κ} (hij : i ≠ j) : L i j ≤ (1+w i+w j)/6 := by
  classical
  obtain ⟨X, hX, _, _, h₂, h₃⟩ := h
  have hsum := ((hs.mul_right (1/6:ℝ)).add (hasSum_ite_eq i (w i/6))).add
    (hasSum_ite_eq j (w j/6))
  have hle : L i j ≤ 1*(1/6)+w i/6+w j/6 := by
    refine hasSum_le ?_ (hX i j) hsum
    intro k
    by_cases hi : k = i
    · subst k
      simp only [if_true, if_neg hij]
      linarith only [mul_le_mul_of_nonneg_left (h₂ i j hij).1 (hw i)]
    by_cases hj : k = j
    · subst k
      simp only [if_true, if_neg hi]
      linarith only [mul_le_mul_of_nonneg_left (h₂ i j hij).2 (hw j)]
    · simp only [if_neg hi, if_neg hj, add_zero]
      exact mul_le_mul_of_nonneg_left (h₃ i j k hij hi hj) (hw k)
  linarith only [hle]

theorem two (h : TripleMoments w L) (hw : ∀ k, 0 ≤ w k)
    (hs : HasSum w 1) {i j : κ} (hij : i ≠ j) :
    L i i + 2*L i j + L j j ≤ 1 + w i + w j := by
  linarith only [h.diagonal hw hs i, h.diagonal hw hs j, h.off_diagonal hw hs hij]

end TripleMoments

/-- Reconstruct the actual squared Schmidt coefficients on the disjoint
union of the leading index and the normalized tail. -/
noncomputable def lineWeight (ℓ : ℝ) (m : ι → ℝ) : Unit ⊕ ι → ℝ :=
  Sum.elim (fun _ => ℓ) (fun i => ℓ*m i)

/-- The Euler equation is used only on singleton supports and on pairs
consisting of the head and one other index. -/
def LineTests (μ : Measure Ω) (ℓ b : ℝ) (m a : ι → ℝ) : Prop :=
  let j : Unit ⊕ ι := Sum.inl ()
  ∃ L : Unit ⊕ ι → Unit ⊕ ι → ℝ, TripleMoments (lineWeight ℓ m) L ∧
    EulerMoment μ (1/b) (L j j) ∧
    (∀ i, EulerMoment μ (m i / a i) (L (.inr i) (.inr i))) ∧
    (∀ i, EulerMoment μ (1/b + m i / a i)
      (L j j + 2*L j (.inr i) + L (.inr i) (.inr i)))

private theorem one_test {u v L w : ℝ} (hu : 0 < u) (hv : 0 < v)
    (he : EulerMoment μ (u/v) L) (hl : L ≤ (1+2*w)/3) :
    3 * (1391/2000) * u^2 < (1+2*w)*v^2 := by
  have h := (he.bound (div_pos hu hv)).trans_le hl
  rw [div_pow, ← mul_div_assoc] at h
  have h' := (div_lt_iff₀ (pow_pos hv 2)).mp h
  linarith only [h']

/-- The integrated tests imply all three scalar inequalities used by
SchmidtTests. The remaining inputs are the identities and estimates in
the planar variables. -/
theorem LineTests.toSchmidtTests {ℓ t x D y b A : ℝ} {m a : ι → ℝ}
    (h : LineTests μ ℓ b m a)
    (scale : ℓ*(1+t^2) = 1)
    (m_pos : ∀ i, 0 < m i) (m_le : ∀ i, m i ≤ 1)
    (a_pos : ∀ i, 0 < a i) (b_pos : 0 < b)
    (y_nonneg : 0 ≤ y) (x_nonneg : 0 ≤ x)
    (b_eq : b = 1-D+t^2*x)
    (mass : HasSum m (t^2))
    (squares : HasSum (fun i => m i ^ 2) (y^2))
    (mixed : HasSum (fun i => m i * a i) A)
    (purity : b + A ≤ 1 + y^2)
    (planar : t^2*x + (t^2*x)^2 ≤ A) :
    SchmidtTests ℓ t x D y b A m a := by
  have hell : 0 < ℓ := by
    by_contra! hn
    linarith only [scale, hn, mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg t)]
  have hw : ∀ k, 0 ≤ lineWeight ℓ m k := by
    rintro (u | i)
    · exact hell.le
    · exact (mul_pos hell (m_pos i)).le
  have hs : HasSum (lineWeight ℓ m) 1 := by
    have hs' : ℓ + ℓ*t^2 = 1 := by linarith only [scale]
    rw [← hs']
    refine HasSum.sum (f := lineWeight ℓ m) (a := ℓ) (b := ℓ*t^2) ?_ (mass.mul_left ℓ)
    change HasSum (fun _ : Unit => ℓ) ℓ
    simp
  obtain ⟨L, hL, hhead, htail, htwo⟩ := h
  refine ⟨scale, m_pos, m_le, a_pos, b_pos, y_nonneg, x_nonneg, b_eq,
    mass, squares, mixed, purity, planar, ?_, ?_, ?_⟩
  · have hp := one_test one_pos b_pos hhead (hL.diagonal hw hs (.inl ()))
    simpa [lineWeight] using hp
  · intro i
    have hp := one_test (m_pos i) (a_pos i) (htail i) (hL.diagonal hw hs (.inr i))
    simpa [lineWeight, mul_assoc] using hp
  · intro i
    have hp := (htwo i).bound (add_pos (one_div_pos.mpr b_pos) (div_pos (m_pos i) (a_pos i)))
    exact hp.trans_le (hL.two hw hs (by simp : (Sum.inl () : Unit ⊕ ι) ≠ .inr i))

end Strichartz
