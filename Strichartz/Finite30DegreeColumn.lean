module

public import Strichartz.Finite30DegreeSum
import all Strichartz.Finite30DegreeSum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite30
open Finset
set_option maxHeartbeats 2000000

theorem delta_antitone {x y:ℤ} (hx:0<x) (hxy:x ≤ y) : delta y ≤ delta x := by
  have hy:0<y := hx.trans_le hxy
  simp only [delta,if_pos hx,if_pos hy]
  apply Nat.add_le_add_right
  apply Nat.div_le_div_left
  · exact Int.toNat_le_toNat hxy
  · omega

def degreeTerm (u:Bin) (a b:ℕ) (W:ℕ→ℤ) (s:ℕ) : ℤ :=
  if 2 ≤ s ∧ s ≤ a+b-2 then 2*(u.K (a+b) s b)^2*delta (W s-mass) else 0

def degreeTotal (u:Bin) (a b:ℕ) (W:ℕ→ℤ) : ℤ :=
  sumI (a+b+1) (fun s => (u.C (a+b) s:ℤ)*degreeTerm u a b W s) -
    (a:ℤ)*b*degreeTerm u a b W 2 - (a:ℤ)*b*degreeTerm u a b W (a+b-2)

def degreeColumnCheck (u:Bin) (a b:ℕ) (e:ℤ) (W:ℕ→ℤ) : Bool :=
  (List.range (a+b+1)).all (fun s => decide ((2 ≤ s ∧ s ≤ a+b-2) → (mass:ℤ)<W s)) &&
  let d:ℤ := 2^(a+b)
  let g:ℤ := d-2*(u.C (a+b) b:ℤ)
  decide (((mass:ℤ)-e)*(g*d*mass+degreeTotal u a b W) ≤ g*g*mass*mass ∧ e ≤ mass)

private theorem degree_term_support (u:Bin) (a b:ℕ) (W:ℕ→ℤ) :
    ∀s,s<2 ∨ a+b-2< s → degreeTerm u a b W s=0 := by
  intro s hs
  have hh : ¬(2 ≤ s ∧ s ≤ a+b-2) := by omega
  simp [degreeTerm,hh]

private theorem interior_degree (a b i j:ℕ) (hi:i ≤ a) (hj:j ≤ b)
    (hv:valid i j ∧ valid (a-i) (b-j)) : 2 ≤ i+j ∧ i+j ≤ a+b-2 := by
  simp only [valid,le_max_iff] at hv
  omega

private theorem colPart_le_degree (u:Bin) (a b i j:ℕ) (W:ℕ→ℤ) (w:Mat)
    (hi:i ≤ a) (hj:j ≤ b)
    (hpos:∀s,2 ≤ s → s ≤ a+b-2 → (mass:ℤ)<W s)
    (hw:valid i j ∧ valid (a-i) (b-j) → W (i+j) ≤ w i j) :
    colPart u a b w i j  ≤ 
      if valid i j ∧ valid (a-i) (b-j) then
        (u.C a i:ℤ)*u.C b j*degreeTerm u a b W (i+j) else 0 := by
  by_cases hv:valid i j ∧ valid (a-i) (b-j)
  · have hs := interior_degree a b i j hi hj hv
    have hp := hpos (i+j) hs.1 hs.2
    have hd := delta_antitone (sub_pos.mpr hp) (sub_le_sub_right (hw hv) (mass:ℤ))
    have he := mul_le_mul_of_nonneg_left (show (delta (w i j-mass):ℤ) ≤ delta (W (i+j)-mass) by exact_mod_cast hd)
      (show 0 ≤ 2*(u.C a i:ℤ)*u.C b j*(u.K (a+b) (i+j) b)^2 by positivity)
    simp only [colPart,if_pos hv,degreeTerm,if_pos hs]
    convert he using 1 <;> ring
  · simp [colPart,hv]

theorem col_of_degree (u:Bin) (hc:u.C=Nat.choose) (a b:ℕ)
    (ha:2 ≤ a) (hb:2 ≤ b) (hn:5 ≤ a+b) (e:ℤ) (W:ℕ→ℤ) (w:Mat)
    (hw:∀i ≤ a,∀j ≤ b,valid i j ∧ valid (a-i) (b-j) → W (i+j) ≤ w i j)
    (hcheck:degreeColumnCheck u a b e W=true) : col u a b e w=true := by
  have hh := Bool.and_eq_true_iff.mp hcheck
  have hp : ∀s,2 ≤ s → s ≤ a+b-2 → (mass:ℤ)<W s := by
    intro s hs hs'
    have hm : s∈List.range (a+b+1) := List.mem_range.mpr (by omega)
    exact (of_decide_eq_true ((List.all_eq_true.mp hh.1) s hm)) ⟨hs,hs'⟩
  have hv:validColumn a b w=true := by
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    apply decide_eq_true
    intro hv
    have hi' : i ≤ a := by have h := List.mem_range.mp hi; omega
    have hj' : j ≤ b := by have h := List.mem_range.mp hj; omega
    have hs := interior_degree a b i j hi' hj' hv
    exact (hp _ hs.1 hs.2).trans_le (hw i hi' j hj' hv)
  have ht : (sumI (a+1) fun i => sumI (b+1) fun j => colPart u a b w i j) ≤ degreeTotal u a b W := by
    simp only [sumI_eq]
    calc
      _  ≤  ∑ i∈range (a+1), ∑ j∈range (b+1),
          if valid i j ∧ valid (a-i) (b-j) then
            (u.C a i:ℤ)*u.C b j*degreeTerm u a b W (i+j) else 0 := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        have hi' : i ≤ a := by have h := mem_range.mp hi; omega
        have hj' : j ≤ b := by have h := mem_range.mp hj; omega
        exact colPart_le_degree u a b i j W w hi' hj' hp (hw i hi' j hj')
      _ = _ := by
        simp only [hc]
        rw [trimmed_weighted_sum a b ha hb hn _ (degree_term_support u a b W)]
        simp only [degreeTotal,sumI_eq,hc]
  have hnum := of_decide_eq_true hh.2
  simp only [col,hv,Bool.true_and]
  apply decide_eq_true
  constructor
  · have hm : (0:ℤ) ≤ mass-e := sub_nonneg.mpr hnum.2
    have hm' := mul_le_mul_of_nonneg_left ht hm
    linarith only [hm',hnum.1]
  · exact hnum.2

end Strichartz.Med.Finite30
