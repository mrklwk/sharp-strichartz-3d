module

public import Strichartz.MedStrip
import all Strichartz.MedStrip

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The degree-dependent bounds on individual weights needed outside
the central strips. Each check reads just one row entry. -/
namespace Strichartz.Free.Stability.Hermite.Row
open Medium

variable (r : Row)

def ceilingX : ℕ := if r.l = 11/5 then 2970000 else if r.l = 2 then 2770000 else 930000
def rich : ℕ := if r.l = 11/5 then 2600000 else if r.l = 2 then 2500000 else 850000

def mask (c big low : ℕ) (diag : ℤ) (d b : ℕ) (x : Entry) : Bool :=
  decide ((15 ≤ d → x.1 ≤ big) ∧
    (Wide 4 (d-b) b → c ≤ x.1 ∧ x.2 ≤ diag) ∧
    (Wide 7 (d-b) b → low ≤ x.1))

def profile :=
  decide (48 ≤ r.cutoff ∧ r.lo ≤ r.hi ∧ r.c ≤ r.rich ∧
    r.bound/27 + r.lo*((r.rich:ℚ)/10^6-(r.c:ℚ)/10^6) ≥ 3/10 ∧
    (r.ceilingX:ℚ)/10^6 + (r.l/2)^2 ≤ 19/20 * (1+r.l/2)^2) &&
    (List.range r.cutoff).all fun d =>
    (List.range (d/2+1)).all fun b =>
      if 2 ≤ d-b then mask r.c r.ceilingX r.rich r.diag d b (r.read (d-b,b)) else true

theorem read_swap (a b : ℕ) : r.read (a,b) = r.read (b,a) := by
  simp only [read,add_comm a b,min_comm a b]

theorem bounds (h : r.profile = true) :
    48 ≤ r.cutoff ∧ (r.lo:ℝ) ≤ r.hi ∧ r.c ≤ r.rich ∧
    3/10 ≤ (r.bound:ℝ)/27 + r.lo*((r.rich:ℝ)/10^6-(r.c:ℝ)/10^6) ∧
    (r.ceilingX:ℝ)/10^6 + ((r.l:ℝ)/2)^2 ≤ 19/20 * (1+(r.l:ℝ)/2)^2 := by
  simp only [profile,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hl,hm,hc,hi,he⟩ := h.1
  exact ⟨hl,by exact_mod_cast hm,hc,
    by simpa only [Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,
      Rat.cast_natCast,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hi,
    by simpa only [Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,
      Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr he⟩

def Spec (a b : ℕ) :=
  (15 ≤ a+b → (r.read (a,b)).1 ≤ r.ceilingX) ∧
  (Wide 4 a b → r.c ≤ (r.read (a,b)).1 ∧ (r.read (a,b)).2 ≤ r.diag) ∧
  (Wide 7 a b → r.rich ≤ (r.read (a,b)).1)

theorem spec (h : r.profile = true) {a b : ℕ} (hl : 2 ≤ max a b)
    (hu : a+b < r.cutoff) : r.Spec a b := by
  have he {a b : ℕ} (hs : b ≤ a) (hl : 2 ≤ max a b)
      (hu : a+b < r.cutoff) : r.Spec a b := by
    simp only [profile,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
    have ht := h.2 (a+b) hu b (by omega)
    rw [if_pos (by omega)] at ht
    simpa only [Spec,mask,decide_eq_true_eq,Nat.add_sub_cancel] using ht
  rcases le_total b a with ht|ht
  · exact he ht hl hu
  have hh := he ht (by rw [max_comm]; exact hl) (by omega)
  unfold Spec at hh ⊢
  rw [read_swap,add_comm a b]
  exact ⟨hh.1,fun e => hh.2.1 (wide_swap e),fun e => hh.2.2 (wide_swap e)⟩

end Strichartz.Free.Stability.Hermite.Row
