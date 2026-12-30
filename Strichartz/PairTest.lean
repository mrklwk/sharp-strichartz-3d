module

public import Strichartz.Pair
import all Strichartz.Pair

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Two Schmidt terms suffice

Normalize each tail coefficient and each planar average by dividing by ℓ.
If the sum of the products of these quantities is at most z times the
sum of the squared coefficients, some tail index has aᵢ ≤ z mᵢ. Testing
that index together with the leading term suffices. This bypasses the
weighted test with potentially infinite support.
-/

namespace Strichartz

/-- The comparison of the two sums gives one index with controlled ratio. -/
theorem schmidt_choose_tail {ι : Type*} [Nonempty ι] {m a : ι → ℝ} {A B z : ℝ}
    (hm : ∀ i, 0 < m i) (hs : HasSum (fun i => m i ^ 2) B)
    (ha : HasSum (fun i => m i * a i) A) (h : A ≤ z * B) :
    ∃ i, a i ≤ z * m i := by
  by_contra! hn
  have hlt : ∀ i, z * m i ^ 2 < m i * a i := by
    intro i
    linarith only [mul_lt_mul_of_pos_left (hn i) (hm i)]
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact (not_lt_of_ge h) (hasSum_lt (fun i => (hlt i).le) (hlt j) (hs.mul_left z) ha)

/-- ℓ is the leading squared Schmidt coefficient, b the normalized planar
average of the leading term. The remaining normalized coefficients and planar
averages are m and a. A is their product sum. All indices here are positive
tail indices. The three test fields are scalar inputs from the Euler equation. -/
structure SchmidtTests {ι : Type*} (ℓ t x D y b A : ℝ) (m a : ι → ℝ) : Prop where
  scale : ℓ*(1+t^2) = 1
  m_pos : ∀ i, 0 < m i
  m_le : ∀ i, m i ≤ 1
  a_pos : ∀ i, 0 < a i
  b_pos : 0 < b
  y_nonneg : 0 ≤ y
  x_nonneg : 0 ≤ x
  b_eq : b = 1-D+t^2*x
  mass : HasSum m (t^2)
  squares : HasSum (fun i => m i ^ 2) (y^2)
  mixed : HasSum (fun i => m i * a i) A
  purity : b + A ≤ 1 + y^2
  planar : t^2*x + (t^2*x)^2 ≤ A
  head_test : 3 * (1391/2000) < (1+2*ℓ) * b^2
  tail_test : ∀ i, 3 * (1391/2000) * (m i)^2 < (1+2*ℓ*m i) * (a i)^2
  two_test : ∀ i, (1391/2000) * (1/b + m i / a i)^2 < 1 + ℓ + ℓ*m i

namespace SchmidtTests
variable {ι : Type*} {ℓ t x D y b A : ℝ} {m a : ι → ℝ}

theorem ell_pos (h : SchmidtTests ℓ t x D y b A m a) : 0 < ℓ := by
  by_contra! hn
  have hp := mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg t)
  linarith only [hp, hn, h.scale]

theorem ell_gt (h : SchmidtTests ℓ t x D y b A m a) : 543/1000 < ℓ := by
  let w : Unit ⊕ ι → ℝ := Sum.elim (fun _ => 1) m
  let q : Unit ⊕ ι → ℝ := Sum.elim (fun _ => b) a
  have hp : HasSum (fun i => w i ^ 2) (1 + y^2) := by
    refine HasSum.sum (f := fun i => w i ^ 2) (a := 1) (b := y^2) ?_ h.squares
    change HasSum (fun _ : Unit => (1:ℝ)^2) 1
    simp
  have hm : HasSum (fun i => w i * q i) (b + A) := by
    refine HasSum.sum (f := fun i => w i * q i) (a := b) (b := A) ?_ h.mixed
    change HasSum (fun _ : Unit => (1:ℝ)*b) b
    simp
  refine schmidt_single (w := w) (a := q) ?_ ?_ ?_ hp hm h.purity
  · rintro (u | i)
    · exact one_pos
    · exact h.m_pos i
  · rintro (u | i)
    · exact h.b_pos
    · exact h.a_pos i
  · rintro (u | i)
    · simpa [w, q] using h.head_test
    · have hi : 1+2*ℓ*m i ≤ 1+2*ℓ := by
        linarith only [mul_le_mul_of_nonneg_left (h.m_le i) h.ell_pos.le]
      exact (h.tail_test i).trans_le (mul_le_mul_of_nonneg_right hi (sq_nonneg (a i)))

theorem t_sq_lt (h : SchmidtTests ℓ t x D y b A m a) : t^2 < 1 := by
  by_contra! hn
  linarith only [h.scale, h.ell_gt, mul_le_mul_of_nonneg_left hn h.ell_pos.le]

theorem m_le_t_sq (h : SchmidtTests ℓ t x D y b A m a) (i : ι) : m i ≤ t^2 :=
  le_hasSum h.mass i (fun j _ => (h.m_pos j).le)

theorem m_le_y (h : SchmidtTests ℓ t x D y b A m a) (i : ι) : m i ≤ y :=
  le_of_sq_le_sq (le_hasSum h.squares i (fun j _ => sq_nonneg (m j))) h.y_nonneg

theorem y_le (h : SchmidtTests ℓ t x D y b A m a) : y ≤ t^2 := by
  have hle : y^2 ≤ t^2 * t^2 := by
    refine hasSum_le ?_ h.squares (h.mass.mul_left (t^2))
    intro i
    simpa only [sq] using mul_le_mul_of_nonneg_right (h.m_le_t_sq i) (h.m_pos i).le
  exact le_of_sq_le_sq (by simpa only [sq] using hle) (sq_nonneg t)

variable [Nonempty ι]

theorem y_pos (h : SchmidtTests ℓ t x D y b A m a) : 0 < y := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (h.m_pos i).trans_le (h.m_le_y i)

/-- Any bound z y² ≥ A gives the paired test. The chosen index suffices
simultaneously for both upper bounds on the right. -/
theorem pair_bound (h : SchmidtTests ℓ t x D y b A m a) {z : ℝ} (hA : A ≤ z*y^2) :
    0 < z ∧ (1391/2000)*(1/b + 1/z)^2 < min 2 (1 + ℓ*(1+y)) := by
  obtain ⟨i, hi⟩ := schmidt_choose_tail h.m_pos h.squares h.mixed hA
  have hz : 0 < z := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (h.m_pos i).le))
      ((h.a_pos i).trans_le hi)
  have hsum : 1/b + 1/z ≤ 1/b + m i / a i := by
    apply add_le_add_right
    exact (div_le_div_iff₀ hz (h.a_pos i)).mpr (by linarith only [hi])
  have hpos := (add_pos (one_div_pos.mpr h.b_pos) (one_div_pos.mpr hz)).le
  have hs := (sq_le_sq₀ hpos (hpos.trans hsum)).mpr hsum
  have hu := (mul_le_mul_of_nonneg_left hs
    (show (0:ℝ) ≤ 1391/2000 by norm_num)).trans_lt (h.two_test i)
  refine ⟨hz, hu.trans_le (le_min ?_ ?_)⟩
  · linarith only [h.scale, mul_le_mul_of_nonneg_left (h.m_le_t_sq i) h.ell_pos.le]
  · linarith only [mul_le_mul_of_nonneg_left (h.m_le_y i) h.ell_pos.le]

/-- Assemble every hypothesis of the scalar pair estimate. -/
theorem toPair (h : SchmidtTests ℓ t x D y b A m a) :
    SchmidtPair ℓ t x D y b ((1+y^2-b)/y^2) := by
  have he := div_mul_cancel₀ (1+y^2-b) (pow_pos h.y_pos 2).ne'
  have hm : A ≤ (1+y^2-b)/y^2*y^2 := by
    rw [he]
    linarith only [h.purity]
  obtain ⟨hz, hp⟩ := h.pair_bound hm
  exact ⟨h.y_pos, h.y_le, h.t_sq_lt, h.b_pos, hz, h.x_nonneg, h.b_eq,
    by linarith only [he], hp, h.planar.trans hm⟩

end SchmidtTests
end Strichartz
