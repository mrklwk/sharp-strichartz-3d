module

public import Strichartz.RadialPolynomial30Interval
import all Strichartz.RadialPolynomial30Interval

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact coverage of the full parameter rectangle by finitely many
half-open rational rectangles. No grid-point sampling is used. -/
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30

structure Span (α : Type) where
  lo : ℚ
  hi : ℚ
  value : α
  deriving Repr

def coverCheck {α : Type} (lo hi : ℚ) : List (Span α) → Bool
  | [] => decide (lo=hi)
  | a::p => decide (a.lo=lo ∧ lo<a.hi) && coverCheck a.hi hi p

theorem coverCheck_sound {α : Type} {p : List (Span α)} {lo hi : ℚ}
    (hp : coverCheck lo hi p=true) {x : ℝ} (hl : (lo:ℝ)≤x) (hu : x<(hi:ℝ)) :
    ∃a∈p,(a.lo:ℝ)≤x ∧ x<(a.hi:ℝ) := by
  induction p generalizing lo with
  | nil =>
    have he : lo=hi := of_decide_eq_true hp
    subst hi
    exact (not_lt_of_ge hl hu).elim
  | cons a p ih =>
    have hh := Bool.and_eq_true_iff.mp hp
    have he : a.lo=lo ∧ lo<a.hi := of_decide_eq_true hh.1
    by_cases hx : x<(a.hi:ℝ)
    · exact ⟨a,List.mem_cons_self,he.1.symm ▸ hl,hx⟩
    · obtain ⟨b,hb,hb'⟩ := ih hh.2 (le_of_not_gt hx)
      exact ⟨b,List.mem_cons_of_mem a hb,hb'⟩

abbrev Band := Span (List (Span ℕ))

def rectangleCoverCheck (lo hi : ℚ) (p : List Band) : Bool :=
  coverCheck lo hi p && p.all (fun band => coverCheck 0 1 band.value)

theorem rectangleCoverCheck_sound {p : List Band} {lo hi : ℚ}
    (hp : rectangleCoverCheck lo hi p=true) {t x : ℝ}
    (ht : (lo:ℝ)≤t) (ht' : t<(hi:ℝ)) (hx : 0≤x) (hx' : x<1) :
    ∃band∈p,∃cell∈band.value,
      (band.lo:ℝ)≤t ∧ t<(band.hi:ℝ) ∧ (cell.lo:ℝ)≤x ∧ x<(cell.hi:ℝ) := by
  have hh := Bool.and_eq_true_iff.mp hp
  obtain ⟨band,hb,htl,hth⟩ := coverCheck_sound hh.1 ht ht'
  have hi := (List.all_eq_true.mp hh.2) band hb
  obtain ⟨cell,hc,hxl,hxh⟩ := coverCheck_sound hi
    (by simpa using hx) (by simpa using hx')
  exact ⟨band,hb,cell,hc,htl,hth,hxl,hxh⟩

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
