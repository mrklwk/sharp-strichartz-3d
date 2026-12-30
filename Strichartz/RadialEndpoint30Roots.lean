module

public import Strichartz.RadialEndpoint30Interval
import all Strichartz.RadialEndpoint30Interval

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30

structure RootBox where
  z : Interval
  root : Interval
  fourth : Interval
  edge : Interval
  deriving Repr

namespace RootBox
def Valid (b : RootBox) : Prop :=
  0≤b.z.lo ∧ b.z.lo≤b.z.hi ∧ b.z.hi≤1 ∧
  0≤b.root.lo ∧ b.root.lo^2≤1-b.z.hi^2 ∧
  0≤b.root.hi ∧ 1-b.z.lo^2≤b.root.hi^2 ∧
  0≤b.fourth.lo ∧ b.fourth.lo^2≤b.root.lo ∧
  0≤b.fourth.hi ∧ b.root.hi≤b.fourth.hi^2 ∧
  0≤b.edge.lo ∧ b.edge.lo^2≤1-b.z.hi^2 ∧
  0≤b.edge.hi ∧ 1-b.z.hi^2≤b.edge.hi^2

instance (b : RootBox) : Decidable b.Valid := by unfold Valid; infer_instance

theorem range (b : RootBox) (hb : b.Valid) {x : ℝ} (hx : b.z.Contains x) :
    0≤x ∧ x≤1 :=
  ⟨(show (0:ℝ)≤b.z.lo by exact_mod_cast hb.1).trans hx.1,
    hx.2.trans (show (b.z.hi:ℝ)≤1 by exact_mod_cast hb.2.2.1)⟩

theorem root_mem (b : RootBox) (hb : b.Valid) {x : ℝ} (hx : b.z.Contains x) :
    b.root.Contains (Real.sqrt (1-x^2)) := by
  rcases hb with ⟨h0,_,h1,rl,rlsq,ru,rusq,rest⟩
  have h0' : (0:ℝ)≤b.z.lo := by exact_mod_cast h0
  have hx0 := h0'.trans hx.1
  have hl : (b.root.lo:ℝ)^2≤1-(b.z.hi:ℝ)^2 := by exact_mod_cast rlsq
  have hu : 1-(b.z.lo:ℝ)^2≤(b.root.hi:ℝ)^2 := by exact_mod_cast rusq
  have hslo := pow_le_pow_left₀ h0' hx.1 2
  have hshi := pow_le_pow_left₀ hx0 hx.2 2
  have hl' : (b.root.lo:ℝ)^2≤1-x^2 := by linarith
  have hu' : 1-x^2≤(b.root.hi:ℝ)^2 := by linarith
  exact ⟨(Real.le_sqrt (by exact_mod_cast rl) ((sq_nonneg _).trans hl')).mpr hl',
    (Real.sqrt_le_iff).mpr ⟨by exact_mod_cast ru,hu'⟩⟩

theorem fourth_mem (b : RootBox) (hb : b.Valid) {x : ℝ} (hx : b.z.Contains x) :
    b.fourth.Contains (Real.sqrt (Real.sqrt (1-x^2))) := by
  have hh := b.root_mem hb hx
  rcases hb with ⟨_,_,_,_,_,_,_,fl,flsq,fu,fusq,rest⟩
  exact hh.sqrt fl flsq fu fusq

theorem edge_mem (b : RootBox) (hb : b.Valid) :
    b.edge.Contains (Real.sqrt (1-(b.z.hi:ℝ)^2)) := by
  rcases hb with ⟨_,_,_,_,_,_,_,_,_,_,_,el,elsq,eu,eusq⟩
  have hh := Interval.point_mem (1-b.z.hi^2)
  have h := hh.sqrt el elsq eu eusq
  simpa only [Rat.cast_sub,Rat.cast_one,Rat.cast_pow] using h

end RootBox
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
