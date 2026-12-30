module

public import Strichartz.MedMargin
import all Strichartz.MedMargin

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Matrix-free bounds on all blocks outside the central strips,
including every admissible tensor and both coordinate orders. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Row
open Finset Medium
open scoped Classical

variable (r : Row) (a b : ℕ)

def Rect := ∀ (f : Index → ℂ), supported f →
    projected a b (square f a b) ≤
      ∑ i ∈ box a b, r.diagWeight a b i * ‖square f a b i‖^2

theorem off_strip {c q : ℝ} {g : ℕ} (hc : 0 ≤ c) (hq : 0 ≤ q)
    (hb : c*p (a+b) b ≤ q)
    (hz : 1+q ≤ (1+c) * (1-r.z (a,b))) (hw : Wide (2*g) a b)
    (hi : ∀ i j : Index, 2 ≤ max j.1 j.2 → j.1+j.2 ≤ a+b → Wide g j.1 j.2 →
      q ≤ r.interior i j) : r.Rect a b := by
  intro f hf
  apply weighted_complex a b hc hq hb
  intro i hi'
  by_cases he : endRow a b i
  · right
    rw [diagWeight,if_pos he]
    have hn : 0 ≤ 1-r.z (a,b) :=
      nonneg_of_mul_nonneg_right ((show 0 ≤ 1+q by positivity).trans hz) (by positivity)
    exact hz.trans (mul_le_mul_of_nonneg_right (cost_edge a b hc he) hn)
  by_cases hj : interiorRow a b i
  · right
    rw [diagWeight,if_neg he]
    simp only [box,mem_product,mem_range] at hi'
    have h : Wide (2*g) (i.1+(a-i.1)) (i.2+(b-i.2)) := by
      rwa [Nat.add_sub_of_le (show i.1 ≤ a by omega),Nat.add_sub_of_le (show i.2 ≤ b by omega)]
    have hv : q ≤ r.interior i (other a b i) := by
      rcases split_wide h with h|h
      · rw [interior_swap]
        exact hi _ _ hj.2.1 (by omega) h
      exact hi _ _ hj.2.2 (by simp only [other]; omega) h
    exact (add_le_add_right hv 1).trans (le_mul_of_one_le_left
      (by linarith only [hv,hq]) (cost_pos a b hc i))
  exact .inl (retained a b f hf i hi' he hj)

def width := if a+b < r.cutoff then 14 else 8

theorem outside (hr : r.check = true) (hp : r.profile = true) (hl : 15 ≤ a+b)
    (hu : a+b < 2*r.cutoff) (hw : Wide (r.width a b) a b) : r.Rect a b := by
  have hc := (r.ok hr).2.2.2.2.2.1
  have ht := bins
  simp only [binChecks,List.all_eq_true,List.mem_range,Bool.and_eq_true] at ht
  have ht' := ht (a+b) (by omega)
  unfold width at hw
  split at hw
  · next hh =>
    have hv : 15 ≤ a+b ∧ a+b < 104 := ⟨hl,by omega⟩
    have hb := bin_bound (c:=84) (by decide) (by simpa only [if_pos hv] using ht'.1) hw
    refine r.off_strip a b (g:=7) (c:=25) (q:=3/10) (by norm_num) (by norm_num)
      (by linarith only [hb]) ?_ hw ?_
    · linarith only [r.edge_early hr hp hl hh]
    exact fun i j hj hn h => r.strong hr hp i j hj (hn.trans_lt hh) h
  · next hh =>
    have hc' := (r.bounds hp).1
    have hv : 48 ≤ a+b := by omega
    have hb := bin_bound (c:=27) (by decide) (by simpa only [if_pos hv] using ht'.2) hw
    have hm := r.bound_nn hr
    exact r.off_strip a b (g:=4) hm (q:=(r.bound:ℝ)/27) (by positivity)
      ((mul_le_mul_of_nonneg_left hb hm).trans_eq (by ring))
      (r.edge_margin hr (a,b) (by dsimp; omega)) hw
      (fun i j hj _ h => r.medium hr hp i j hj h)

end Strichartz.Free.Stability.Hermite.Row
