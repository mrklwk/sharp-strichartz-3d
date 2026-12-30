module

public import Strichartz.ZonalLow
import all Strichartz.ZonalLow
public import Strichartz.ZonalPoly
import all Strichartz.ZonalPoly
public import Strichartz.ZonalGlobal
import all Strichartz.ZonalGlobal
public import Strichartz.ZonalTruncate
import all Strichartz.ZonalTruncate

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Moment matching in each variable separately transfers the low-degree
test to a set of at most 28³ points. -/
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.PolynomialTest
open Tensor Zonal

private def MatchR (D : ℕ) (S : Finset R3) (a : R3 → ℝ) (T : Finset R3) (c : R3 → ℝ) :=
  ∀ f : R3 → ℝ, Poly f D → (∑ x ∈ S, a x * f x) = ∑ x ∈ T, c x * f x

private def MatchC (D : ℕ) (S : Finset R3) (z : R3 → ℂ) (T : Finset R3) (b : R3 → ℂ) :=
  ∀ f : R3 → ℝ, Poly f D → (∑ x ∈ S, z x * (f x:ℂ)) = ∑ x ∈ T, b x * (f x:ℂ)

variable {D : ℕ} {S T : Finset R3} {a c : R3 → ℝ} {z b : R3 → ℂ}

private theorem MatchC.real (h : MatchC D S z T b) :
    MatchR D S (fun x => (z x).re) T (fun x => (b x).re) := by
  intro f hf
  simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    using congrArg Complex.re (h f hf)

private theorem MatchC.imag (h : MatchC D S z T b) :
    MatchR D S (fun x => (z x).im) T (fun x => (b x).im) := by
  intro f hf
  simpa only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
    using congrArg Complex.im (h f hf)

private theorem MatchR.cancel (h : MatchR D S a T c) (ha : Cancel S a)
    (hc : ∀ y : R3, Poly (fun _ => 1) D ∧ Poly (fun x => ⟪x,y⟫_ℝ) D ∧ Poly (fun x => ‖x‖^2) D) :
    Cancel T c := by
  refine ⟨?_,fun y => ?_,?_⟩
  · simpa only [mul_one] using (h _ (hc 0).1).symm.trans
      (by simpa only [mul_one] using ha.zero : (∑ x ∈ S, a x*1) = 0)
  · exact (h _ (hc y).2.1).symm.trans (ha.first y)
  · exact (h _ (hc 0).2.2).symm.trans ha.radial

private theorem MatchR.weight_eq (h : MatchR D S a T c) (n l : ℕ)
    (hp : ∀ y : R3, Poly (fun x => Z n l x y) D) :
    weight S a n l = weight T c n l := by
  have hs (x y : R3) : Z n l x y = Z n l y x := by
    rw [Z_apply,Z_apply,harmonic_comm l x y]
    ring
  have hu (x : R3) : Poly (fun y => Z n l x y) D := by
    rw [show (fun y => Z n l x y) = (fun y => Z n l y x) from funext (hs x)]
    exact hp x
  unfold weight
  calc
    _ = ∑ x ∈ S, ∑ y ∈ T, a x*c y*Z n l x y := by
      refine sum_congr rfl fun x _ => ?_
      simpa only [mul_sum,mul_assoc] using congrArg (a x * ·) (h _ (hu x))
    _ = _ := by
      conv_lhs => rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      simpa only [mul_sum,mul_left_comm,mul_assoc,mul_comm] using congrArg (c y * ·) (h _ (hp y))

private def rowSum (K : R3 → R3 → R3 → ℝ) (S : Finset R3) (z : R3 → ℂ) (r : R3) :=
  ∑ x ∈ S, ∑ y ∈ S, z x * z y * (K r x y:ℂ)

private theorem MatchC.cube (h : MatchC D S z T b) (K : R3 → R3 → R3 → ℝ)
    (hp : ∀ x y, Poly (fun t => K t x y) D ∧
      Poly (fun t => K x t y) D ∧ Poly (fun t => K x y t) D) :
    (∑ r ∈ S, (conj (z r)*rowSum K S z r).re) =
      ∑ r ∈ T, (conj (b r)*rowSum K T b r).re := by
  have he (r : R3) : rowSum K S z r = rowSum K T b r := by
    unfold rowSum
    calc
      _ = ∑ x ∈ S, ∑ y ∈ T, z x * b y * (K r x y:ℂ) := by
        refine sum_congr rfl fun x _ => ?_
        simpa only [mul_sum,mul_assoc] using congrArg (z x * ·) (h _ (hp r x).2.2)
      _ = _ := by
        conv_lhs => rw [sum_comm]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        simpa only [mul_sum,mul_left_comm,mul_assoc,mul_comm] using
          congrArg (b y * ·) (h _ (hp r y).2.1)
  simp_rw [he]
  rw [← Complex.re_sum,← Complex.re_sum]
  apply congrArg Complex.re
  simp only [rowSum,mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have hc := congrArg (starRingEnd ℂ) (h _ (hp x y).1)
  simp only [map_sum,map_mul,Complex.conj_ofReal] at hc
  simpa only [mul_sum,mul_left_comm,mul_assoc,mul_comm] using congrArg ((b x * b y) * ·) hc

private theorem MatchC.cubic_eq (h : MatchC D S z T b) (N : ℕ) (hn : N ≤ D) :
    cubic S z N = cubic T b N := by
  refine sum_congr rfl fun d hd => ?_
  rw [mem_range] at hd
  exact h.cube (fun r x y => Cubic.block r x y d) (block_poly d (by omega))

private theorem MatchC.raw_eq (h : MatchC D S z T b) (N : ℕ) (hn : N ≤ D) :
    Cost.Data.vector (support N) (raw S z) = Cost.Data.vector (support N) (raw T b) := by
  funext i
  unfold Cost.Data.vector Cost.Data.amount
  refine sum_congr rfl fun p hp => ?_
  have hf := Z_poly p.1 p.2 ((mem_support.mp (mem_filter.mp hp).1).1.trans hn)
  exact congrArg₂ (· + ·) (h.real.weight_eq _ _ hf) (h.imag.weight_eq _ _ hf)

/-- The family of packet estimates restricted to the fixed integer grid. -/
def GridTests :=
  ∀ (z : R3 → ℂ) (N : ℕ), 5 ≤ N → N ≤ 27 →
    Cancel grid (fun x => (z x).re) → Cancel grid (fun x => (z x).im) → LowBound grid z N

theorem grid_tests (h : GridTests) : LowTests := by
  intro S z N hn hd hr hi
  obtain ⟨b,hb⟩ := compress_grid S z
  have he : MatchC 27 S z grid b := hb
  rw [LowBound,he.cubic_eq N hd,he.raw_eq N hd]
  exact h b N hn hd (he.real.cancel hr cancel_poly) (he.imag.cancel hi cancel_poly)


/-- A single fixed grid and a single cutoff suffice. -/
def Grid27 :=
  ∀ z : R3 → ℂ, Cancel grid (fun x => (z x).re) → Cancel grid (fun x => (z x).im) →
    LowBound grid z 27

private theorem mass_raw (S : Finset R3) (z : R3 → ℂ) (n l : ℕ) :
    raw S z (n,l) ≤ degreeMass S z (2*n+l) := by
  have h : degreeMass S z (2*n+l) =
      ∑ i ∈ range ((2*n+l)/2+1), raw S z (i,2*n+l-2*i) := by
    simp only [degreeMass,G_eq,← sum_add_distrib,raw]
  rw [h]
  have he := single_le_sum (f := fun i => raw S z (i,2*n+l-2*i))
    (fun i _ => raw_nonneg S z _) (show n ∈ range ((2*n+l)/2+1) by rw [mem_range]; omega)
  simpa only [Nat.add_sub_cancel_left] using he

private theorem trim_vector (S : Finset R3) (z : R3 → ℂ) (N : ℕ) (hn : N ≤ 27)
    (h : ∀ d, N < d → d ≤ 27 → degreeMass S z d = 0) :
    Cost.Data.vector (support N) (raw S z) = Cost.Data.vector (support 27) (raw S z) := by
  funext i
  unfold Cost.Data.vector Cost.Data.amount
  apply sum_subset
  · rintro ⟨n,l⟩ hp
    obtain ⟨hh,hg⟩ := mem_filter.mp hp
    obtain ⟨he,hm⟩ := mem_support.mp hh
    exact mem_filter.mpr ⟨mem_support.mpr ⟨he.trans hn,hm⟩,hg⟩
  · rintro ⟨n,l⟩ hp hq
    obtain ⟨hh,hg⟩ := mem_filter.mp hp
    obtain ⟨he,hm⟩ := mem_support.mp hh
    have hd : N < 2*n+l := lt_of_not_ge fun h' =>
      hq (mem_filter.mpr ⟨mem_support.mpr ⟨h',hm⟩,hg⟩)
    exact le_antisymm ((mass_raw S z n l).trans_eq (h _ hd he)) (raw_nonneg S z _)

private theorem trim_cubic (S : Finset R3) (z : R3 → ℂ) (N : ℕ) (hn : N ≤ 27)
    (h : ∀ d, N < d → d ≤ 27 → degreeMass S z d = 0) :
    cubic S z N = cubic S z 27 := by
  unfold cubic
  apply sum_subset (range_mono (Nat.succ_le_succ hn))
  intro d hd he
  simp only [mem_range] at hd he
  have hq := all_rows S z d
  rw [h d (by omega) (by omega),zero_mul] at hq
  exact sq_eq_zero_iff.mp (le_antisymm hq (sq_nonneg _))

theorem single_grid_tests (h : Grid27) : LowTests := by
  intro S z N hn hd hr hi
  obtain ⟨b,hb,hh⟩ := truncate_moments S z N hd
  have he : MatchC N S z grid b := hb
  have hc := cancel_poly_le N (by omega)
  rw [LowBound,he.cubic_eq N le_rfl,he.raw_eq N le_rfl,trim_cubic grid b N hd hh,
    trim_vector grid b N hd hh]
  exact h b (he.real.cancel hr hc) (he.imag.cancel hi hc)

theorem lowTests_iff : LowTests ↔ Grid27 :=
  ⟨fun h z => h grid z 27 (by decide) le_rfl, single_grid_tests⟩


/-- The five real scalar conditions on one real part of the packet. -/
def Moments (S : Finset R3) (a : R3 → ℝ) : Prop :=
  (∑ x ∈ S, a x) = 0 ∧ (∑ x ∈ S, a x • x) = 0 ∧ (∑ x ∈ S, a x * ‖x‖^2) = 0

theorem moments_iff : Moments S a ↔ Cancel S a := by
  constructor
  · rintro ⟨hz,hf,hr⟩
    refine ⟨hz,fun y => ?_,hr⟩
    simpa only [sum_inner,real_inner_smul_left,inner_zero_left]
      using congrArg (fun v : R3 => ⟪v,y⟫_ℝ) hf
  · intro h
    refine ⟨h.zero,(inner_self_eq_zero (𝕜 := ℝ)).mp ?_,h.radial⟩
    simpa only [sum_inner,real_inner_smul_left] using h.first (∑ x ∈ S, a x • x)

/-- Extend the coefficient vector by zero away from the grid. -/
def extendGrid (z : grid → ℂ) : R3 → ℂ := by
  classical
  exact fun x => if h : x ∈ grid then z ⟨x,h⟩ else 0

/-- A single inequality in at most 28³ complex variables with ten real
linear constraints. All sums and indices in the inequality are fixed. -/
def Fixed27 := ∀ z : grid → ℂ,
    Moments grid (fun x => (extendGrid z x).re) →
    Moments grid (fun x => (extendGrid z x).im) →
    LowBound grid (extendGrid z) 27

theorem fixed_grid_iff : Grid27 ↔ Fixed27 := by
  constructor
  · exact fun h z hr hi => h (extendGrid z) (moments_iff.mp hr) (moments_iff.mp hi)
  · intro h z hr hi
    let b : grid → ℂ := fun x => z x.val
    have he : MatchC 27 grid z grid (extendGrid b) := by
      intro f _
      exact sum_congr rfl fun x hx => by simp only [extendGrid,dif_pos hx,b]
    rw [LowBound,he.cubic_eq 27 le_rfl,he.raw_eq 27 le_rfl]
    exact h b (moments_iff.mpr (he.real.cancel hr cancel_poly))
      (moments_iff.mpr (he.imag.cancel hi cancel_poly))

theorem fixed_iff : LowTests ↔ Fixed27 := lowTests_iff.trans fixed_grid_iff

end Strichartz.Free.Gauss.PolynomialTest
