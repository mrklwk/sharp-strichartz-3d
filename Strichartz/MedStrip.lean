module

public import Strichartz.MedCheck
import all Strichartz.MedCheck

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Outside two narrow strips of the integer lattice, a uniform
bound on the endpoint cost suffices. The test used here depends
only on the total degree and the smaller circular coordinate. -/
namespace Strichartz.Free.Stability.Hermite.Medium

def Wide (g a b : ℕ) := g*(a+b)+4*(a*b) ≤ 2*(a*a+b*b)

instance (g a b : ℕ) : Decidable (Wide g a b) := by
  unfold Wide; infer_instance

theorem wide_iff (g a b : ℕ) :
    Wide g a b ↔ (g:ℝ)*(a+b) ≤ 2*((a:ℝ)-b)^2 := by
  unfold Wide
  have he : g*(a+b)+4*(a*b) ≤ 2*(a*a+b*b) ↔
      (g:ℝ)*(a+b)+4*(a*b:ℝ) ≤ 2*((a:ℝ)*a+b*b) := by norm_cast
  rw [he]
  constructor <;> intro h <;> linarith only [h]

theorem wide_swap {g a b : ℕ} (h : Wide g a b) : Wide g b a := by
  unfold Wide at h ⊢
  rw [add_comm b a,mul_comm b a,add_comm (b*b)]
  exact h

theorem wide_mono {g h a b : ℕ} (hu : g ≤ h) (hw : Wide h a b) : Wide g a b :=
  (Nat.add_le_add_right (Nat.mul_le_mul_right _ hu) _).trans hw

theorem split_wide {g a b k l : ℕ} (h : Wide (2*g) (a+k) (b+l)) :
    Wide g a b ∨ Wide g k l := by
  simp only [wide_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h ⊢
  by_contra! hh
  linarith only [h,hh.1,hh.2,sq_nonneg ((a:ℝ)-b-(k-l:ℝ))]

def binCheck (g n c : ℕ) :=
  (List.range (n/2+1)).all fun b =>
    decide (Wide g (n-b) b → c * (2*Nat.fast_choose n b) ≤ 2^n)

def binChecks :=
  (List.range 208).all fun n =>
    (if 15 ≤ n ∧ n < 104 then binCheck 14 n 84 else true) &&
    (if 48 ≤ n then binCheck 8 n 27 else true)

set_option maxHeartbeats 5000000 in
theorem bins : binChecks = true := by decide +kernel

theorem p_swap (a b : ℕ) : p (a+b) b = p (b+a) a := by
  have he := Nat.choose_symm (show a ≤ a+b by omega)
  rw [Nat.add_sub_cancel_left] at he
  rw [add_comm b a,p,p,he]

theorem bin_bound {a b c g : ℕ} (hc : 0 < c) (hb : binCheck g (a+b) c = true)
    (hw : Wide g a b) : p (a+b) b ≤ 1 / (c:ℝ) := by
  have haux {a b : ℕ} (hs : b ≤ a) (hh : binCheck g (a+b) c = true)
      (hu : Wide g a b) : p (a+b) b ≤ 1 / (c:ℝ) := by
    simp only [binCheck,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hh
    have he := hh b (by omega) (by simpa using hu)
    rw [← Nat.choose_eq_fast_choose] at he
    unfold p
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul,mul_comm]
    exact_mod_cast he
  rcases le_total b a with h|h
  · exact haux h hb hw
  rw [p_swap]
  exact haux h (by rw [add_comm]; exact hb) (wide_swap hw)

end Strichartz.Free.Stability.Hermite.Medium
