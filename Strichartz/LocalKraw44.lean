module

public import Strichartz.LocalDifference44
import all Strichartz.LocalDifference44

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The four-neighbor operator annihilates every Krawtchouk column.
This is an identity for all degrees, with no finite computation. -/
noncomputable section
namespace Strichartz.Local44
open Finset Free.Stability.Hermite

def neighbor (n : ℕ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  (i:ℝ) * v (i-1) + ((n-i:ℕ):ℝ) * v (i+1)

theorem neighbor_K (n r i : ℕ) (hi : i ≤ n) :
    neighbor n (fun k => K n k r) i = ((n:ℝ)-2*r) * K n i r := by
  by_cases h : i < n
  · have hr := Outer.K_rec n r i h
    dsimp [neighbor]
    linarith only [hr]
  · have hin : i=n := by omega
    subst i
    by_cases hn : n=0
    · subst n
      simp [neighbor,K_first,Nat.choose_zero_succ]
      cases r <;> simp [Nat.choose_zero_succ]
    · have hn1 : 1 ≤ n := by omega
      have hr := Outer.K_one n r hn1
      simp only [neighbor,Nat.sub_self,Nat.cast_zero,zero_mul,add_zero]
      rw [K_rev hn1,K_last]
      calc
        _ = (-1:ℝ)^r * ((n:ℝ) * K n 1 r) := by ring
        _ = _ := by rw [hr]; ring

def localOp (a b : ℕ) (v : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  neighbor a (fun k => v k j) i - neighbor b (v i) j - ((a:ℝ)-b)*v i j

theorem local_column (a b r i j : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    localOp a b (fun k l => K a k r * K b l r) i j = 0 := by
  have ha := neighbor_K a r i hi
  have hb := neighbor_K b r j hj
  have he : localOp a b (fun k l => K a k r * K b l r) i j =
      neighbor a (fun k => K a k r) i * K b j r -
        K a i r * neighbor b (fun l => K b l r) j -
        ((a:ℝ)-b)*(K a i r*K b j r) := by dsimp [localOp,neighbor]; ring
  rw [he,ha,hb]
  ring

theorem neighbor_adjoint (n : ℕ) (u v : ℕ → ℝ) :
    (∑ i ∈ range (n+1), (n.choose i:ℝ)*u i*neighbor n v i) =
      ∑ i ∈ range (n+1), (n.choose i:ℝ)*v i*neighbor n u i := by
  have hback (u v : ℕ → ℝ) :
      (∑ i ∈ range (n+1), (n.choose i:ℝ)*u i*((i:ℝ)*v (i-1))) =
        ∑ i ∈ range n, (n.choose i:ℝ)*((n-i:ℕ):ℝ)*u (i+1)*v i := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,Nat.add_sub_cancel]
    apply sum_congr rfl
    intro i _
    have hb : (n.choose (i+1):ℝ)*(i+1) = (n.choose i:ℝ)*((n-i:ℕ):ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n i
    calc
      _ = ((n.choose (i+1):ℝ)*(i+1))*u (i+1)*v i := by push_cast; ring
      _ = _ := by rw [hb]
  have hforward (u v : ℕ → ℝ) :
      (∑ i ∈ range (n+1), (n.choose i:ℝ)*u i*(((n-i:ℕ):ℝ)*v (i+1))) =
        ∑ i ∈ range n, (n.choose i:ℝ)*((n-i:ℕ):ℝ)*u i*v (i+1) := by
    rw [sum_range_succ]
    simp only [Nat.sub_self,Nat.cast_zero,zero_mul,mul_zero,add_zero]
    apply sum_congr rfl
    intros; ring
  simp only [neighbor,mul_add,sum_add_distrib]
  rw [hback,hforward,hback,hforward]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intros; ring

#print axioms neighbor_K
#print axioms local_column
#print axioms neighbor_adjoint

def pairing (a b : ℕ) (u v : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (a+1), ∑ j ∈ range (b+1),
    (a.choose i:ℝ) * (b.choose j:ℝ) * u i j * v i j

theorem local_adjoint (a b : ℕ) (u v : ℕ → ℕ → ℝ) :
    pairing a b u (localOp a b v) = pairing a b v (localOp a b u) := by
  have hx : (∑ i ∈ range (a+1), ∑ j ∈ range (b+1),
      (a.choose i:ℝ)*(b.choose j:ℝ)*u i j*neighbor a (fun k => v k j) i) =
      ∑ i ∈ range (a+1), ∑ j ∈ range (b+1),
      (a.choose i:ℝ)*(b.choose j:ℝ)*v i j*neighbor a (fun k => u k j) i := by
    rw [sum_comm, sum_comm (s:=range (a+1))]
    apply sum_congr rfl
    intro j _
    have he (u v : ℕ → ℕ → ℝ) :
        (∑ i ∈ range (a+1), (a.choose i:ℝ)*(b.choose j:ℝ)*u i j*
          neighbor a (fun k => v k j) i) =
        (b.choose j:ℝ)*∑ i ∈ range (a+1),
          (a.choose i:ℝ)*u i j*neighbor a (fun k => v k j) i := by
      rw [mul_sum]
      apply sum_congr rfl
      intros; ring
    rw [he,he,neighbor_adjoint]
  have hy : (∑ i ∈ range (a+1), ∑ j ∈ range (b+1),
      (a.choose i:ℝ)*(b.choose j:ℝ)*u i j*neighbor b (v i) j) =
      ∑ i ∈ range (a+1), ∑ j ∈ range (b+1),
      (a.choose i:ℝ)*(b.choose j:ℝ)*v i j*neighbor b (u i) j := by
    apply sum_congr rfl
    intro i _
    have he (u v : ℕ → ℕ → ℝ) :
        (∑ j ∈ range (b+1), (a.choose i:ℝ)*(b.choose j:ℝ)*u i j*
          neighbor b (v i) j) =
        (a.choose i:ℝ)*∑ j ∈ range (b+1),
          (b.choose j:ℝ)*u i j*neighbor b (v i) j := by
      rw [mul_sum]
      apply sum_congr rfl
      intros; ring
    rw [he,he,neighbor_adjoint]
  have hz : (∑ i ∈ range (a+1), ∑ j ∈ range (b+1),
      (a.choose i:ℝ)*(b.choose j:ℝ)*u i j*(((a:ℝ)-b)*v i j)) =
      ∑ i ∈ range (a+1), ∑ j ∈ range (b+1),
      (a.choose i:ℝ)*(b.choose j:ℝ)*v i j*(((a:ℝ)-b)*u i j) := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intros; ring
  simpa only [pairing,localOp,mul_sub,sum_sub_distrib] using
    congrArg₂ (fun x y => x-y) (congrArg₂ (fun x y => x-y) hx hy) hz

theorem local_sum {T : Type*} [Fintype T] (a b : ℕ)
    (r : T → ℕ) (x : T → ℝ) (i j : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    localOp a b (fun k l => ∑ t, x t * (K a k (r t)*K b l (r t))) i j = 0 := by
  have he : localOp a b (fun k l => ∑ t, x t * (K a k (r t)*K b l (r t))) i j =
      ∑ t, x t * localOp a b (fun k l => K a k (r t)*K b l (r t)) i j := by
    simp only [localOp,neighbor,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intros; ring
  rw [he]
  simp only [local_column a b _ i j hi hj,mul_zero,sum_const_zero]

theorem local_orthogonal {T : Type*} [Fintype T] (a b : ℕ)
    (r : T → ℕ) (x : T → ℝ) (v : ℕ → ℕ → ℝ) :
    pairing a b (fun k l => ∑ t, x t * (K a k (r t)*K b l (r t)))
      (localOp a b v) = 0 := by
  rw [local_adjoint]
  unfold pairing
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  rw [local_sum a b r x i j (by simpa using hi) (by simpa using hj),mul_zero]

#print axioms local_adjoint
#print axioms local_sum
#print axioms local_orthogonal
end Strichartz.Local44
