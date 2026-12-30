module

public import Strichartz.SphBands
import all Strichartz.SphBands
public import Strichartz.SphSchedule
import all Strichartz.SphSchedule
public import Strichartz.SphScheduleBoxes
import all Strichartz.SphScheduleBoxes
public import Strichartz.SphOrient
import all Strichartz.SphOrient
public import Strichartz.SphSound
import all Strichartz.SphSound
public import Strichartz.ZonalFinite
import all Strichartz.ZonalFinite

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The cubic compared term by term with the table -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Zonal
open Cost Tensor

def legal (s : List ℕ) := s.all (fun i => decide (i < 81))
def valid (t : Bid) := legal t.a && legal t.b && legal t.c

set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem valid_columns : Cost.Data.bids.all valid = true := by decide +kernel

variable (μ : SphereMean) (S : Finset R3) (z : R3 → ℂ)

def contribution (t : Bid) := (mult t:ℝ) * sum3 (origValue μ S z) (job t)

theorem copies_sum (t : Bid) :
    lsum (copies t) (sum3 (origValue μ S z)) = contribution μ S z t := by
  unfold copies contribution mult origValue
  by_cases h : twice t = true
  · simp only [if_pos h,lsum_cons,lsum_nil,add_zero,swap_sum3]
    push_cast
    ring
  · simp [h]

theorem contributions_sum (hr : Cancel S (fun x => (z x).re))
    (hi : Cancel S (fun x => (z x).im)) :
    PolynomialTest.cubic S z 27 = lsum Cost.Data.bids (contribution μ S z) := by
  rw [cubic_ordered μ S z hr hi]
  have hp := (schedule_perm.map (sum3 (origValue μ S z))).sum_eq
  refine Eq.trans hp ?_
  change lsum (Cost.Data.bids.flatMap copies) _ = _
  rw [lsum_flat]
  exact lsum_congr fun t _ => copies_sum μ S z t

theorem one_contribution (t : Bid) (ht : t ∈ Cost.Data.bids) (he : checkPrice t = true) :
    t.estimate (Cost.Data.vector (support 27) (raw S z)) (contribution μ S z t) := by
  have hl := List.all_eq_true.mp valid_columns t ht
  simp only [valid,legal,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hl
  have hd : ((orient (job t)).2.2.map Prod.snd).Nodup := by
    simp only [checkPrice,Bool.and_eq_true,decide_eq_true_eq] at he
    exact he.1.2
  have hb := orient_bound (spherical μ) S z z (fun r => conj (z r)) (job t) hd
    (mult t:ℝ) ((t.n:ℝ)/t.d) (checkPrice_sound t he)
  rw [show sphMass S (fun r => conj (z r)) = sphMass S z from funext (sphMass_conj S z)] at hb
  have hn (s : List ℕ) : 0 ≤ lsum (boxes s) (sphMass S z) :=
    lsum_nn fun a _ => sphMass_nn _ _ _
  have ha := boxes_bound S z _ hl.1.1
  have hj := boxes_bound S z _ hl.1.2
  have hc := boxes_bound S z _ hl.2
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact mul_le_mul (mul_le_mul ha hj (hn t.b) ((hn t.a).trans ha)) hc (hn t.c)
    (mul_nonneg ((hn t.a).trans ha) ((hn t.b).trans hj))

include μ in
theorem low27 (h : Cost.Data.bids.all checkPrice = true)
    (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im)) :
    PolynomialTest.LowBound S z 27 := by
  unfold PolynomialTest.LowBound
  rw [contributions_sum μ S z hr hi]
  exact collect _ _ _ fun t ht => (one_contribution μ S z t ht (List.all_eq_true.mp h t ht)).le

end Strichartz.Free.Gauss.Zonal
