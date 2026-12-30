module

public import Strichartz.SphPair
import all Strichartz.SphPair

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Finite sums of mode estimates -/
noncomputable section
open Finset
namespace Strichartz.Free.Gauss.Zonal
open Cost

variable {ι κ : Type}

def lsum (I : List ι) (f : ι → ℝ) := (I.map f).sum

@[simp] theorem lsum_nil (f : ι → ℝ) : lsum [] f = 0 := rfl
@[simp] theorem lsum_cons (a : ι) (I : List ι) (f : ι → ℝ) :
    lsum (a::I) f = f a + lsum I f := rfl

theorem lsum_congr {I : List ι} {f g : ι → ℝ} (h : ∀ i ∈ I, f i = g i) :
    lsum I f = lsum I g := congrArg List.sum (List.map_congr_left h)

theorem lsum_le {I : List ι} {f g : ι → ℝ} (h : ∀ i ∈ I, f i ≤ g i) :
    lsum I f ≤ lsum I g := by
  induction I with
  | nil => exact le_rfl
  | cons a I ih =>
    simp only [lsum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem lsum_nn {I : List ι} {f : ι → ℝ} (h : ∀ i ∈ I, 0 ≤ f i) : 0 ≤ lsum I f :=
  List.sum_nonneg fun x hx => by obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx; exact h i hi

theorem lsum_of {I : List ι} [DecidableEq ι] (h : I.Nodup) (f : ι → ℝ) :
    lsum I f = ∑ i ∈ I.toFinset, f i := (List.sum_toFinset f h).symm

theorem lsum_add (I : List ι) (f g : ι → ℝ) :
    lsum I (fun i => f i + g i) = lsum I f + lsum I g := by
  induction I with
  | nil => simp
  | cons a I ih => rw [lsum_cons,lsum_cons,lsum_cons,ih]; ring

theorem lsum_right (I : List ι) (f : ι → ℝ) (c : ℝ) :
    lsum I (fun i => f i * c) = lsum I f * c := by
  induction I <;> simp_all only [lsum_cons,lsum_nil,zero_mul,add_mul]

theorem lsum_left (I : List ι) (f : ι → ℝ) (c : ℝ) :
    lsum I (fun i => c * f i) = c * lsum I f := by
  induction I <;> simp_all only [lsum_cons,lsum_nil,mul_zero,mul_add]

theorem lsum_comm (I : List ι) (J : List κ) (f : ι → κ → ℝ) :
    lsum I (fun i => lsum J (f i)) = lsum J (fun j => lsum I (fun i => f i j)) := by
  induction I with
  | nil => simp [lsum]
  | cons a I ih => simp only [lsum_cons,lsum_add,ih]

theorem lsum_cs (I : List ι) (x y z : ι → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hz : ∀ i, 0 ≤ z i) (h : ∀ i, (x i)^2 ≤ y i * z i) :
    lsum I x ^ 2 ≤ lsum I y * lsum I z := by
  induction I with
  | nil => simp
  | cons i I ih =>
    have hi := mul_le_mul (h i) ih (sq_nonneg _) (mul_nonneg (hy i) (hz i))
    have h₁ := hy i
    have h₂ := hz i
    have h₃ := lsum_nn (I := I) fun i _ => hy i
    have h₄ := lsum_nn (I := I) fun i _ => hz i
    have hc : 2*x i*lsum I x ≤ y i * lsum I z + lsum I y * z i := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith only [hi,sq_nonneg (y i * lsum I z - lsum I y * z i)]
    simp only [lsum_cons]
    nlinarith only [hc,h i,ih]

abbrev Band := List Index
abbrev Triple := Band × Band × Band

def sum3 (f : Index → Index → Index → ℝ) (p : Triple) :=
  lsum p.1 (fun a => lsum p.2.1 (fun b => lsum p.2.2 (f a b)))

def boundRate (L : ℕ → ℕ → ℕ → ℚ) (a b c : Index) :=
  max 0 (sphRate L a b c (sphFactor a b c))

def totalRate (L : ℕ → ℕ → ℕ → ℚ) (p : Triple) (c : Index) :=
  lsum p.1 fun a => lsum p.2.1 fun b => boundRate L a b c

end Strichartz.Free.Gauss.Zonal
