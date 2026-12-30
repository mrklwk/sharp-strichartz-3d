module

public import Strichartz.SphZero
import all Strichartz.SphZero

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Summing over the allowed modes -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Zonal
open Cost Spectrum Tensor

theorem lsum_flat {ι κ : Type} (l : List ι) (g : ι → List κ) (f : κ → ℝ) :
    lsum (l.flatMap g) f = lsum l (fun a => lsum (g a) f) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,lsum_cons,← ih]
    simp [lsum]

theorem lsum_map {ι κ : Type} (l : List ι) (g : ι → κ) (f : κ → ℝ) :
    lsum (l.map g) f = lsum l (fun a => f (g a)) := by simp [lsum,Function.comp_def]

theorem lsum_filter {ι : Type} (l : List ι) (g : ι → Bool) (f : ι → ℝ)
    (h : ∀ a, g a ≠ true → f a = 0) :
    lsum (l.filter g) f = lsum l f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons,lsum_cons]
    split
    · rw [lsum_cons,ih]
    · next ha => rw [h a ha,zero_add,ih]

theorem lsum_range (n : ℕ) (f : ℕ → ℝ) :
    lsum (List.range n) f = ∑ i ∈ range n, f i := by
  rw [lsum_of List.nodup_range,List.toFinset_range]

theorem lsum_band (d : ℕ) (f : Index → ℝ) (h : ∀ a : Index, ¬Allowed a.1 a.2 → f a = 0) :
    lsum (band d) f = ∑ a ∈ level d, f a := by
  have hf : Function.Injective (fun n : ℕ => (n,d-2*n)) :=
    fun _ _ he => congrArg Prod.fst he
  rw [band,lsum_filter,lsum_of (List.Nodup.map hf (List.nodup_reverse.mpr List.nodup_range))]
  · congr 1; ext p; simp [level]
  exact fun a ha => h a (fun hh => ha (decide_eq_true hh))

theorem lsum_bins (d i : ℕ) (f : Band → ℝ) (g : Index → ℝ)
    (h : ∀ b, f b = lsum b g) :
    lsum (orderBands d i) f = lsum (band i) g := by
  unfold orderBands
  split
  · rw [lsum_map]
    exact lsum_congr fun a _ => by simp [h]
  · split
    · next hi =>
      have he : band i = [] := by interval_cases i <;> decide +kernel
      rw [he,lsum_nil,lsum_nil]
    · simp [h]

variable (μ : SphereMean) (S : Finset R3) (z : R3 → ℂ)

theorem omitted_zero (p : Triple) (h : keep p ≠ true) :
    sum3 (origValue μ S z) p = 0 := by
  unfold keep at h
  split at h
  · next a b c =>
    simp only [sum3,lsum_cons,lsum_nil,add_zero]
    exact value3_slot μ S z z (fun x => conj (z x)) a b c h
  · exact False.elim (h rfl)

theorem lsum_three (d i : ℕ) (f : Index → Index → Index → ℝ) :
    lsum (orderBands d i) (fun A => lsum (orderBands d (d-i)) (fun B =>
      lsum (orderBands d d) (fun C => sum3 f (A,B,C)))) =
    lsum (band i) (fun a => lsum (band (d-i)) (fun b => lsum (band d) (f a b))) := by
  apply lsum_bins
  intro A
  unfold sum3
  dsimp only
  simp_rw [lsum_comm (orderBands d d) A]
  rw [lsum_comm (orderBands d (d-i)) A]
  refine lsum_congr fun a _ => ?_
  apply lsum_bins
  intro B
  rw [lsum_comm (orderBands d d) B]
  exact lsum_congr fun b _ => lsum_bins d d _ (f a b) (fun _ => rfl)

theorem ordered_sum (d : ℕ)
    (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im)) :
    lsum (ordered d) (sum3 (origValue μ S z)) =
      ∑ i ∈ range (d+1), ∑ a ∈ level i, ∑ b ∈ level (d-i), ∑ c ∈ level d,
        origValue μ S z a b c := by
  rw [ordered,lsum_filter _ _ _ (omitted_zero μ S z),lsum_flat,lsum_range]
  refine sum_congr rfl fun i _ => ?_
  simp only [lsum_flat,lsum_map,lsum_three]
  have hz := orig_allowed μ S z hr hi
  rw [lsum_band]
  · refine sum_congr rfl fun a _ => ?_
    rw [lsum_band]
    · exact sum_congr rfl fun b _ =>
        lsum_band _ _ fun c hn => hz a b c (fun hc => hn hc.2.2)
    · intro b hb
      rw [show origValue μ S z a b = fun _ => 0 from funext fun c => hz a b c (fun h => hb h.2.1)]
      simp [lsum]
  · intro a ha
    rw [show origValue μ S z a = fun _ _ => 0 from funext fun b => funext fun c => hz a b c (fun h => ha h.1)]
    simp [lsum]

theorem cubic_ordered
    (hr : Cancel S (fun x => (z x).re)) (hi : Cancel S (fun x => (z x).im)) :
    PolynomialTest.cubic S z 27 =
      lsum ((List.range 28).flatMap ordered) (sum3 (origValue μ S z)) := by
  rw [cubic_levels μ,lsum_flat,lsum_range]
  exact sum_congr rfl fun d _ => (ordered_sum μ S z d hr hi).symm

end Strichartz.Free.Gauss.Zonal
