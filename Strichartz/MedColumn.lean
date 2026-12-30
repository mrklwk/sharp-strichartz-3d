module

public import Strichartz.MedBin
import all Strichartz.MedBin

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact scalar column check for a finite block. The lower integer
weights give upper bounds on each interior reciprocal. -/
noncomputable section
namespace Strichartz.Med
open Free.Stability.Hermite Finset

set_option maxHeartbeats 1200000

private theorem pos_mass : 0 < (mass:ℝ) := by norm_num [mass]

private theorem col_ratio (x : ℤ) (v : ℝ) (hx : 0 < x)
    (he : (x:ℝ) ≤ v*(mass:ℝ))
    (hd : (mass:ℝ)^2 ≤ delta x * (x:ℝ)) :
    0 < v ∧ (mass:ℝ) ≤ delta x * v := by
  have hm := pos_mass
  have hp : 0 < (x:ℝ) := by exact_mod_cast hx
  refine ⟨pos_of_mul_pos_left (hp.trans_le he) hm.le,?_⟩
  apply le_of_mul_le_mul_right _ hm
  linarith only [hd,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) (delta x))]

private theorem col_part (r : Row) (u : Bin) (a b : ℕ) (w : Mat)
    (hc : u.C = Nat.choose) (hk : ∀ d i t : ℕ, (u.K d i t:ℝ) = K d i t)
    (hd : ∀ x : ℤ, 0 < x → (mass:ℝ)^2 ≤ delta x * (x:ℝ))
    (hv : validColumn a b w = true)
    (hw : ∀ i ∈ box a b, interiorRow a b i →
      (w i.1 i.2:ℝ) ≤ (1+r.interior i (other a b i)) * mass)
    (i : Index) (hi : i ∈ box a b) :
    (interiorRow a b i → 0 < r.interior i (other a b i)) ∧
      r.reciprocal a b i / 2 * (((2:ℝ)^(a+b))^2 * mass) ≤ (colPart u a b w i.1 i.2:ℝ) := by
  by_cases h : valid i.1 i.2 ∧ valid (a-i.1) (b-i.2)
  · have he : interiorRow a b i := by
      refine ⟨?_,h.1,h.2⟩
      rintro (rfl|rfl) <;> simp [valid] at h
    simp only [validColumn,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hv
    have hi' := mem_product.mp hi
    have hx := sub_pos.mpr (hv _ (mem_range.mp hi'.1) _ (mem_range.mp hi'.2) h)
    have ha : ((w i.1 i.2 - mass : ℤ):ℝ) ≤ r.interior i (other a b i)*mass := by
      push_cast
      linarith only [hw i hi he]
    obtain ⟨hp,hn⟩ := col_ratio _ _ hx ha (hd _ hx)
    refine ⟨fun _ => hp,?_⟩
    have hs : ((2:ℝ)^(a+b))^2 = 4^(a+b) := by
      rw [←pow_mul,Nat.mul_comm (a+b) 2,pow_mul]
      norm_num
    rw [Row.reciprocal,if_pos he,entrySq,hs,colPart,if_pos h]
    simp only [Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Int.cast_pow,hk,hc]
    have hr := mul_le_mul_of_nonneg_left hn
      (show 0 ≤ 2*(a.choose i.1:ℝ)*b.choose i.2*K (a+b) (i.1+i.2) b ^ 2 by positivity)
    have hf (q : ℝ) : 4 * q / 4^(a+b) / r.interior i (other a b i) / 2 *
        ((4:ℝ)^(a+b) * mass) = (2*q*mass) / r.interior i (other a b i) := by
      field_simp
      ring
    rw [mul_assoc (4:ℝ),mul_assoc (4:ℝ),hf,div_le_iff₀ hp]
    linarith only [hr]
  · have he : ¬interiorRow a b i := fun e => h e.2
    simp [he,Row.reciprocal,colPart,h]

private theorem col_compare (d m e z p s t : ℝ) (hd : 0 < d) (hm : 0 < m)
    (he : e ≤ (1-z)*m) (hz : 0 ≤ z) (hp : p < 1)
    (hs : 0 ≤ s) (ht : s*(d^2*m) ≤ t)
    (h : (m-e)*(((1-p)*d)*d*m+t) ≤ ((1-p)*d)*((1-p)*d)*m*m) :
    z*(1-p+s) ≤ (1-p)^2 := by
  have h₁ : z*m ≤ m-e := by linarith only [he]
  have h₂ : (1-p+s)*(d^2*m) ≤ (1-p)*d*d*m+t := by linarith only [ht]
  have h₃ := mul_le_mul h₁ h₂ (mul_nonneg (add_nonneg (sub_nonneg.mpr hp.le) hs)
    (by positivity)) ((by positivity : 0 ≤ z*m).trans h₁)
  apply le_of_mul_le_mul_right _ (show 0 < m^2*d^2 by positivity)
  linarith only [h,h₃]


theorem col_bound (r : Row) (N a b : ℕ) (e : ℤ) (w : Mat) (hl : 15 ≤ a+b)
    (h : col (bin N) a b e w = true) (he : (e:ℝ) ≤ (1-r.z (a,b)) * mass)
    (hw : ∀ i ∈ box a b, interiorRow a b i →
      (w i.1 i.2:ℝ) ≤ (1+r.interior i (other a b i)) * mass) : r.ScalarTest a b := by
  simp only [col,Bool.and_eq_true,decide_eq_true_eq] at h
  have hpart := col_part r (bin N) a b w (binC N) (binK N) delta_le h.1 hw
  have hp := p_lt (show 3 ≤ a+b by omega) b
  have hz : 0 ≤ r.z (a,b) := by
    exact div_nonneg (add_nonneg (r.x_pos _) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hp.le)))
      (sq_nonneg _)
  refine ⟨fun i hi => (hpart i hi).1,hz,hp,?_⟩
  have hs : 0 ≤ (∑ i ∈ box a b, r.reciprocal a b i)/2 := by
    apply div_nonneg _ (by norm_num)
    refine sum_nonneg fun i hi => ?_
    rw [Row.reciprocal]
    split
    · next hh =>
      exact div_nonneg (by unfold entrySq; positivity) ((hpart i hi).1 hh).le
    · exact le_rfl
  let t := sumI (a+1) fun i => sumI (b+1) fun j => colPart (bin N) a b w i j
  have ht : ((∑ i ∈ box a b, r.reciprocal a b i)/2) * (((2:ℝ)^(a+b))^2*mass) ≤ (t:ℝ) := by
    have hr := sum_le_sum (s:=box a b) (fun i hi => (hpart i hi).2)
    rw [←sum_mul,←sum_div] at hr
    simpa only [t,sumI_eq,Int.cast_sum,box,sum_product] using hr
  apply col_compare (2^(a+b)) mass e _ _ _ t (by positivity) pos_mass he hz hp hs ht
  have hh := (Int.cast_le (R:=ℝ)).mpr h.2.1
  simp only [binC,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_ofNat,
    Int.cast_natCast] at hh
  have h₀ : (1-p (a+b) b)*(2:ℝ)^(a+b) = 2^(a+b) - 2*(↑((a+b).choose b):ℝ) := by
    rw [p,sub_mul,one_mul,div_mul_cancel₀ _ (by positivity)]
  rw [h₀]
  exact hh

end Strichartz.Med
