module

public import Strichartz.TwoRowsMove41
import all Strichartz.TwoRowsMove41
public import Strichartz.TwoRowsHermite41
import all Strichartz.TwoRowsHermite41
public import Strichartz.SharpTail
import all Strichartz.SharpTail
public import Strichartz.SixExtraction
import all Strichartz.SixExtraction

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The two-row descent for actual unit vectors in the planar Hilbert space.
The largest Gaussian overlap is chosen anew at each step. -/
noncomputable section
open scoped InnerProductSpace
namespace Strichartz.Free.Stability
open Gauss


namespace Hermite

theorem stable_two_rows41
    (h₀q : (row 0).Quartic) (h₀m : (row 0).Middle)
    (h₁q : (row 10).Quartic) (h₁m : (row 10).Middle)
    {g : PlaneH} (hg : ‖g‖ = 1) (hd : D g < 29/200) :
    ∃ (a : ℂ) (G : PlaneH), Width a G ∧ 67/100 < overlap g G ∧
      29/66*(1-overlap g G) ≤ D g := by
  have hn : ∀ d m, Attainable41 d m → 0 ≤ d := by
    rintro d m ⟨g,a,G,hg,hG,hb,rfl,he⟩
    exact D_nonneg g
  have data : ∀ d m, Attainable41 d m → d < 29/200 →
      489/2500 ≤ m ∧ m ≤ 1 ∧ TwoRows.Last d m ∧
      (m < 33/50 → ∃ B E, E ≤ 4 ∧ TwoRows.Move Attainable41 d m B E ∧
      TwoRows.Test d B E m (11/5) (489/2011) ∧
      TwoRows.Test d B E m 0 (67/33)) := by
    rintro d m ⟨g,a,G,hg,hG,hb,rfl,rfl⟩ hd
    obtain ⟨a',G',hG',_,_,hseed⟩ := six_overlap hg hd
    change 5235/26752 < overlap g G' at hseed
    have hmin : 489/2500 ≤ overlap g G := by
      linarith only [hseed,hb hG']
    obtain ⟨e⟩ := full_frames g G a hg hG hb hmin
    have hc₀ := checked 0 (by decide)
    have hc₁ := checked 10 (by decide)
    refine ⟨hmin,overlap_le hg hG.1,
      (row 10).frame_last41 hc₁ h₁q h₁m rfl rfl rfl e,?_⟩
    intro hm
    refine ⟨moment g G,‖mix g G‖^2,?_,attainable_move41 hg hG hb hm.le,?_,?_⟩
    · exact (pow_le_pow_left₀ (norm_nonneg _) (mix_bound hg hG.1) 2).trans (by norm_num)
    · convert (row 0).frame_test41 hc₀ h₀q h₀m e
        (s := (489/2011:ℝ)) (by norm_num [row,row0]) (by norm_num [row,row0]) using 1
      norm_num [row,row0]
    · convert (row 10).frame_test41 hc₁ h₁q h₁m e
        (s := (67/33:ℝ)) (by norm_num [row,row10]) (by norm_num [row,row10]) using 1
      norm_num [row,row10]
  obtain ⟨a,G,hG,hb⟩ := attained g hg
  have hp : Attainable41 (D g) (overlap g G) := ⟨g,a,G,hg,hG,hb,rfl,rfl⟩
  exact ⟨a,G,hG,TwoRows.stability hn data hp hd⟩

theorem no_exception_two_rows41
    (h₀q : (row 0).Quartic) (h₀m : (row 0).Middle)
    (h₁q : (row 10).Quartic) (h₁m : (row 10).Middle) : ¬Exception := by
  rintro ⟨g,a,G,hg,_,hm,hd,_,_,hbad⟩
  obtain ⟨b,H,hH,_,hbest⟩ := stable_two_rows41 h₀q h₀m h₁q h₁m hg hd
  linarith only [hbest,hbad,hm hH]

theorem no_exception_from_two_rows41
    (h₀q : (row 0).Tiny) (h₀m : (row 0).Matrices)
    (h₁q : (row 10).Tiny) (h₁m : (row 10).Matrices) : ¬Exception := by
  refine no_exception_two_rows41 h₀q.quartic ?_ h₁q.quartic ?_
  · exact (row 0).middle_from_tests (checked 0 (by decide))
      (positive_bound 0 (by decide)) h₀m.short (Outer.all_rows 0 (by decide))
  · exact (row 10).middle_from_tests (checked 10 (by decide))
      (positive_bound 10 (by decide)) h₁m.short (Outer.all_rows 10 (by decide))

end Hermite
end Strichartz.Free.Stability
