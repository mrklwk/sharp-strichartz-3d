module

public import Strichartz.Pieces650
import all Strichartz.Pieces650
public import Strichartz.Pieces651
import all Strichartz.Pieces651
public import Strichartz.Pieces652
import all Strichartz.Pieces652
public import Strichartz.Pieces653
import all Strichartz.Pieces653
public import Strichartz.Pieces654
import all Strichartz.Pieces654

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite57.Row0
open Free.Stability.Hermite
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false
theorem cases_valid : AllRect ordered :=
  (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok done0 done1) (append_ok done2 (append_ok done3 done4))) (append_ok (append_ok done5 done6) (append_ok done7 (append_ok done8 done9)))) (append_ok (append_ok (append_ok done10 done11) (append_ok done12 (append_ok done13 done14))) (append_ok (append_ok done15 done16) (append_ok done17 (append_ok done18 done19))))) (append_ok (append_ok (append_ok (append_ok done20 done21) (append_ok done22 (append_ok done23 done24))) (append_ok (append_ok done25 done26) (append_ok done27 (append_ok done28 done29)))) (append_ok (append_ok (append_ok done30 done31) (append_ok done32 (append_ok done33 done34))) (append_ok (append_ok done35 done36) (append_ok done37 (append_ok done38 done39)))))) (append_ok (append_ok (append_ok (append_ok (append_ok done40 done41) (append_ok done42 (append_ok done43 done44))) (append_ok (append_ok done45 done46) (append_ok done47 (append_ok done48 done49)))) (append_ok (append_ok (append_ok done50 done51) (append_ok done52 (append_ok done53 done54))) (append_ok (append_ok done55 done56) (append_ok done57 (append_ok done58 done59))))) (append_ok (append_ok (append_ok (append_ok done60 done61) (append_ok done62 (append_ok done63 done64))) (append_ok (append_ok done65 done66) (append_ok done67 (append_ok done68 done69)))) (append_ok (append_ok (append_ok done70 done71) (append_ok done72 (append_ok done73 done74))) (append_ok (append_ok done75 done76) (append_ok done77 (append_ok done78 done79)))))))
theorem rectangles (p : ℕ × ℕ) (hp : p∈blocks (row 0).cutoff) :
    (row 0).Rect p.1 p.2 := by
  rw [cover] at hp
  exact cases_valid p hp
theorem matrices : (row 0).Matrices := by
  have half (a b : ℕ) (hl : 15≤a+b) (hu : a+b<2*(row 0).cutoff)
      (hba : b≤a) : (row 0).Rect a b := by
    by_cases hw : Medium.Wide ((row 0).width a b) a b
    · exact (row 0).outside a b (checked 0 (by decide)) (Row.profile_all 0 (by decide)) hl hu hw
    · exact rectangles (a,b) ((row 0).central_mem hl hu hba hw)
  intro a b hl hu v
  have he : (row 0).Rect a b := by
    rcases le_total b a with h|h
    · exact half a b hl hu h
    · exact (row 0).rect_swap a b (half b a (by omega) (by omega) h)
  exact he _ (lift_supported _ _ v)
#print axioms matrices
end Strichartz.Med.Finite57.Row0
