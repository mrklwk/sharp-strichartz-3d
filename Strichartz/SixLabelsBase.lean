module

public import Strichartz.SixDegrees
import all Strichartz.SixDegrees
public import Strichartz.SixRatio
import all Strichartz.SixRatio
public import Strichartz.SixPoly
import all Strichartz.SixPoly

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Labels for Gaussian slot tests

Use the label (a+b)² + min(a,b). Its integer square root recovers
the total degree. Both orderings of the exponents have the same
eigenvalue, so they may occupy the same label.
-/
noncomputable section
open MeasureTheory Submodule
open scoped InnerProductSpace
namespace Strichartz.Free.Stability.Six
open ProductL2

def SlotAction (n : ℕ) : Prop :=
  ∀ (a b : ℕ) (c : Phase) (x : (stack n).more.more.Space),
    x ∈ hull (stack n).more.slots →
    (∀ i j : ℕ, i+j < a+b → ∀ d : Phase,
      ⟪x,tensor (mon d i j) ((stack n).more.pure (probe d))⟫_ℂ = 0) →
    ⟪x,(stack n).exchange (tensor (mon c a b) ((stack n).more.pure (probe c)))⟫_ℂ =
      (↑(slotEntry (n+2) (a+b) (min a b)):ℂ) *
      ⟪x,tensor (mon c a b) ((stack n).more.pure (probe c))⟫_ℂ

namespace Labels

def index (a b : ℕ) := (a+b)^2 + min a b

theorem sqrt_index (a b : ℕ) : Nat.sqrt (index a b) = a+b :=
  Nat.sqrt_add_eq' _ (by omega)

theorem index_lt {a b i j : ℕ} (h : i+j < a+b) : index i j < index a b := by
  by_contra! h'
  have he := Nat.sqrt_le_sqrt h'
  rw [sqrt_index,sqrt_index] at he
  exact h.not_ge he

def value (n m : ℕ) : ℝ :=
  (slotEntry (n+2) (Nat.sqrt m) (min (m-(Nat.sqrt m)^2) (Nat.sqrt m/2)) : ℝ)

theorem value_index (n a b : ℕ) :
    (value n (index a b):ℂ) = (slotEntry (n+2) (a+b) (min a b):ℂ) := by
  rw [value,sqrt_index,index,Nat.add_sub_cancel_left,min_eq_left (by omega : min a b ≤ (a+b)/2)]
  push_cast
  rfl

theorem value_bound {n : ℕ} (hn : n ≤ 3) (m : ℕ) (hm : 0 < m) :
    value n m ≤ (slotLimit (n+2):ℝ) := by
  unfold value
  exact_mod_cast slot_spectrum (k := n+2) (b := min (m-(Nat.sqrt m)^2) (Nat.sqrt m/2))
    (by omega) (by omega) (Nat.sqrt_pos.mpr hm) (by omega)

def tests (n m : ℕ) : Set (stack n).more.more.Space :=
  {x | ∃ a b : ℕ, m = index a b ∧ ∃ c : Phase,
    x = tensor (mon c a b) ((stack n).more.pure (probe c))}

theorem tests_zero (n : ℕ) : tests n 0 = (stack n).more.more.atoms := by
  ext x
  constructor
  · rintro ⟨a,b,h,c,rfl⟩
    have he := sqrt_index a b
    rw [← h,Nat.sqrt_zero] at he
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    rw [ha,hb,mon_zero]
    exact ⟨c,rfl⟩
  · rintro ⟨c,rfl⟩
    refine ⟨0,0,rfl,c,?_⟩
    rw [mon_zero]

theorem tests_hull (n : ℕ) :
    hull (allTests (tests n)) = hull (stack n).more.slots := by
  apply le_antisymm
  · apply hull_mono
    rintro x ⟨m,a,b,_,c,rfl⟩
    exact ⟨mon c a b,c,rfl⟩
  · apply hull_le (closed _)
    rintro x ⟨g,c,rfl⟩
    let p := (stack n).more
    let v := p.pure (probe c)
    let L := ((tensorMap V p.μ).flip v).mkContinuous ‖v‖
      (fun y => (norm_tensor y v).trans_le (mul_comm _ _).le)
    let M := (hull (allTests (tests n))).comap L.toLinearMap
    suffices hull (Set.range (fun i : ℕ × ℕ => mon c i.1 i.2)) ≤ M from this (mon_total c g)
    apply hull_le ((closed _).preimage L.continuous)
    rintro _ ⟨⟨a,b⟩,rfl⟩
    exact generator (S := allTests (tests n)) ⟨index a b,a,b,rfl,c,rfl⟩

end Labels
end Strichartz.Free.Stability.Six
