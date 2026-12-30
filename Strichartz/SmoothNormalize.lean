module

public import Strichartz.PairTest
import all Strichartz.PairTest
public import Strichartz.Remainder
import all Strichartz.Remainder
public import Mathlib.Tactic.Positivity
import all Mathlib.Tactic.Positivity

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Normalization of the unsmoothed Schmidt weights -/
namespace Strichartz.Free.Smooth

private theorem planar_remainder {B L X M : ℝ} (hl : 0 < L) (hx : 0 < X) (hu : X ≤ 1)
    (h : B^2 ≤ X*M) : B/L-X+(B/L-X)^2 ≤ (M-L*B)/L^2 := by
  have hv : 0 ≤ M-2*L*B+L^2*X := by
    apply nonneg_of_mul_nonneg_right _ hx
    linarith only [h,sq_nonneg (B-L*X)]
  have hw := mul_le_of_le_one_left hv hu
  field_simp
  linarith only [hw,h]

theorem normalize_schmidt {ι : Type} {w a : ι → ℝ} {L B X c Q M t : ℝ}
    (hl : 0 < L) (hp : 0 < B) (hc : 1391/2000 < c)
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hle : ∀ i, w i ≤ L)
    (ht : 0 < t^2) (he : t^2 = (1-L)/L)
    (hs : HasSum w (1-L)) (hq : 0 ≤ Q) (hQ : HasSum (fun i => w i^2) (Q^2))
    (hm : HasSum (fun i => w i*a i) (M-L*B)) (hM : M ≤ L^2+Q^2)
    (hx : 0 < X) (hu : X ≤ 1) (hr : L*X ≤ B) (hcs : B^2 ≤ X*M)
    (h1 : c*L^2 ≤ ((1+2*L)/3)*B^2)
    (hi : ∀ i, c*w i^2 ≤ ((1+2*w i)/3)*a i^2)
    (h2 : ∀ i, c*(L/B+w i/a i)^2 ≤ 1+L+w i) :
    SchmidtTests L t ((B/L-X)/t^2) (1-X) (Q/L) (B/L) ((M-L*B)/L^2)
      (fun i => w i/L) (fun i => a i/L) := by
  have hb : 0 ≤ B/L-X := sub_nonneg.mpr ((le_div_iff₀ hl).mpr (by rwa [mul_comm]))
  have ht' := mul_div_cancel₀ (B/L-X) ht.ne'
  refine ⟨?_,fun i => div_pos (hw i) hl,fun i => (div_le_one hl).mpr (hle i),
    fun i => div_pos (ha i) hl,div_pos hp hl,div_nonneg hq hl.le,div_nonneg hb ht.le,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [he]; field_simp; ring
  · linarith only [ht']
  · rw [he]; exact hs.div_const _
  · rw [div_pow]
    exact (hQ.div_const _).congr_fun fun i => by rw [div_pow]
  · exact (hm.div_const _).congr_fun fun i => by rw [div_mul_div_comm,sq L]
  · rw [div_pow]
    field_simp
    linarith only [hM]
  · rw [ht']
    exact planar_remainder hl hx hu hcs
  · rw [div_pow]
    field_simp
    linarith only [h1,mul_lt_mul_of_pos_right hc (pow_pos hl 2)]
  · intro i
    have hw' := hw i
    rw [mul_assoc 2 L,mul_div_cancel₀ _ hl.ne',div_pow,div_pow]
    field_simp
    linarith only [hi i,mul_lt_mul_of_pos_right hc (pow_pos hw' 2)]
  · intro i
    have ha' := ha i
    have hw' := hw i
    rw [mul_div_cancel₀ _ hl.ne',show 1/(B/L) = L/B by field_simp,
      show w i/L/(a i/L) = w i/a i by field_simp]
    exact (mul_lt_mul_of_pos_right hc (by positivity)).trans_le (h2 i)
end Strichartz.Free.Smooth
