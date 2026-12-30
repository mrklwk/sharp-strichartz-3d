module

public import Strichartz.Finite38Row10A009B006
import all Strichartz.Finite38Row10A009B006
public import Strichartz.Finite38Row10A011B004
import all Strichartz.Finite38Row10A011B004
public import Strichartz.Finite38Row10Group00
import all Strichartz.Finite38Row10Group00
public import Strichartz.Finite38Row10Group01
import all Strichartz.Finite38Row10Group01
public import Strichartz.Finite38Row10Group02
import all Strichartz.Finite38Row10Group02
public import Strichartz.Finite38Row10Group03
import all Strichartz.Finite38Row10Group03
public import Strichartz.Finite38Row10Group04
import all Strichartz.Finite38Row10Group04
public import Strichartz.Finite38Row10Group05
import all Strichartz.Finite38Row10Group05
public import Strichartz.Finite38Row10Group06
import all Strichartz.Finite38Row10Group06
public import Strichartz.Finite38Row10Group07
import all Strichartz.Finite38Row10Group07
public import Strichartz.Finite38Row10Group08
import all Strichartz.Finite38Row10Group08
public import Strichartz.Finite38Row10A026B015
import all Strichartz.Finite38Row10A026B015
public import Strichartz.Finite38Row10A025B016
import all Strichartz.Finite38Row10A025B016
public import Strichartz.Finite38Row10A024B017
import all Strichartz.Finite38Row10A024B017
public import Strichartz.Finite38Row10A023B018
import all Strichartz.Finite38Row10A023B018
public import Strichartz.Finite38Row10A022B019
import all Strichartz.Finite38Row10A022B019
public import Strichartz.Finite38Row10A021B020
import all Strichartz.Finite38Row10A021B020
public import Strichartz.Finite38Row10A026B016
import all Strichartz.Finite38Row10A026B016
public import Strichartz.Finite38Row10A025B017
import all Strichartz.Finite38Row10A025B017
public import Strichartz.Finite38Row10A024B018
import all Strichartz.Finite38Row10A024B018
public import Strichartz.Finite38Row10A023B019
import all Strichartz.Finite38Row10A023B019
public import Strichartz.Finite38Row10A022B020
import all Strichartz.Finite38Row10A022B020
public import Strichartz.Finite38Row10A021B021
import all Strichartz.Finite38Row10A021B021
public import Strichartz.Finite38Row10A027B016
import all Strichartz.Finite38Row10A027B016
public import Strichartz.Finite38Row10A026B017
import all Strichartz.Finite38Row10A026B017
public import Strichartz.Finite38Row10A025B018
import all Strichartz.Finite38Row10A025B018
public import Strichartz.Finite38Row10A024B019
import all Strichartz.Finite38Row10A024B019
public import Strichartz.Finite38Row10A023B020
import all Strichartz.Finite38Row10A023B020
public import Strichartz.Finite38Row10A022B021
import all Strichartz.Finite38Row10A022B021
public import Strichartz.Finite38Row10A028B016
import all Strichartz.Finite38Row10A028B016
public import Strichartz.Finite38Row10A027B017
import all Strichartz.Finite38Row10A027B017
public import Strichartz.Finite38Row10A026B018
import all Strichartz.Finite38Row10A026B018
public import Strichartz.Finite38Row10A025B019
import all Strichartz.Finite38Row10A025B019
public import Strichartz.Finite38Row10A024B020
import all Strichartz.Finite38Row10A024B020
public import Strichartz.Finite38Row10A023B021
import all Strichartz.Finite38Row10A023B021
public import Strichartz.Finite38Row10A022B022
import all Strichartz.Finite38Row10A022B022
public import Strichartz.Finite38Row10A028B017
import all Strichartz.Finite38Row10A028B017
public import Strichartz.Finite38Row10A027B018
import all Strichartz.Finite38Row10A027B018
public import Strichartz.Finite38Row10A026B019
import all Strichartz.Finite38Row10A026B019
public import Strichartz.Finite38Row10A025B020
import all Strichartz.Finite38Row10A025B020
public import Strichartz.Finite38Row10A024B021
import all Strichartz.Finite38Row10A024B021
public import Strichartz.Finite38Row10A023B022
import all Strichartz.Finite38Row10A023B022
public import Strichartz.Finite38Row10A029B017
import all Strichartz.Finite38Row10A029B017
public import Strichartz.Finite38Row10A028B018
import all Strichartz.Finite38Row10A028B018
public import Strichartz.Finite38Row10A027B019
import all Strichartz.Finite38Row10A027B019
public import Strichartz.Finite38Row10A026B020
import all Strichartz.Finite38Row10A026B020
public import Strichartz.Finite38Row10A025B021
import all Strichartz.Finite38Row10A025B021
public import Strichartz.Finite38Row10A024B022
import all Strichartz.Finite38Row10A024B022
public import Strichartz.Finite38Row10A023B023
import all Strichartz.Finite38Row10A023B023
public import Strichartz.Finite38Row10A029B018
import all Strichartz.Finite38Row10A029B018
public import Strichartz.Finite38Row10A028B019
import all Strichartz.Finite38Row10A028B019
public import Strichartz.Finite38Row10A027B020
import all Strichartz.Finite38Row10A027B020
public import Strichartz.Finite38Row10A026B021
import all Strichartz.Finite38Row10A026B021
public import Strichartz.Finite38Row10A025B022
import all Strichartz.Finite38Row10A025B022
public import Strichartz.Finite38Row10A024B023
import all Strichartz.Finite38Row10A024B023
public import Strichartz.Finite31AnalyticRow10AllScalar
import all Strichartz.Finite31AnalyticRow10AllScalar
public import Strichartz.MedFinish
import all Strichartz.MedFinish

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite38.Row10
open Free.Stability.Hermite
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def cases : List (ℕ × ℕ) := [(11,4),(10,5),(9,6),(8,7),(12,4),(11,5),(10,6),(9,7),(8,8),(12,5),(11,6),(10,7),(9,8),(13,5),(12,6),(11,7),(10,8),(9,9),(13,6),(12,7),(11,8),(10,9),(14,6),(13,7),(12,8),(11,9),(10,10),(15,6),(14,7),(13,8),(12,9),(11,10),(15,7),(14,8),(13,9),(12,10),(11,11),(16,7),(15,8),(14,9),(13,10),(12,11),(16,8),(15,9),(14,10),(13,11),(12,12),(17,8),(16,9),(15,10),(14,11),(13,12),(17,9),(16,10),(15,11),(14,12),(13,13),(18,9),(17,10),(16,11),(15,12),(14,13),(19,9),(18,10),(17,11),(16,12),(15,13),(14,14),(19,10),(18,11),(17,12),(16,13),(15,14),(20,10),(19,11),(18,12),(17,13),(16,14),(15,15),(20,11),(19,12),(18,13),(17,14),(16,15),(21,11),(20,12),(19,13),(18,14),(17,15),(16,16),(21,12),(20,13),(19,14),(18,15),(17,16),(22,12),(21,13),(20,14),(19,15),(18,16),(17,17),(23,12),(22,13),(21,14),(20,15),(19,16),(18,17),(23,13),(22,14),(21,15),(20,16),(19,17),(18,18),(24,13),(23,14),(22,15),(21,16),(20,17),(19,18),(24,14),(23,15),(22,16),(21,17),(20,18),(19,19),(25,14),(24,15),(23,16),(22,17),(21,18),(20,19),(25,15),(24,16),(23,17),(22,18),(21,19),(20,20),(26,15),(25,16),(24,17),(23,18),(22,19),(21,20),(26,16),(25,17),(24,18),(23,19),(22,20),(21,21),(27,16),(26,17),(25,18),(24,19),(23,20),(22,21),(28,16),(27,17),(26,18),(25,19),(24,20),(23,21),(22,22),(28,17),(27,18),(26,19),(25,20),(24,21),(23,22),(29,17),(28,18),(27,19),(26,20),(25,21),(24,22),(23,23),(29,18),(28,19),(27,20),(26,21),(25,22),(24,23)]
theorem coverage : ∀ p∈blocks (row 10).cutoff,
    p∈Finite31.Row10AllScalar.cases ∨ p∈cases := by decide +kernel
theorem cases_valid : ∀ p∈cases,(row 10).Rect p.1 p.2 := by
  simp only [cases,List.forall_mem_cons]
  exact ⟨Row10A011B004.rect,
    Row10A010B005.rect,
    Row10A009B006.rect,
    Row10A008B007.rect,
    Row10A012B004.rect,
    Row10A011B005.rect,
    Row10A010B006.rect,
    Row10A009B007.rect,
    Row10A008B008.rect,
    Row10A012B005.rect,
    Row10A011B006.rect,
    Row10A010B007.rect,
    Row10A009B008.rect,
    Row10A013B005.rect,
    Row10A012B006.rect,
    Row10A011B007.rect,
    Row10A010B008.rect,
    Row10A009B009.rect,
    Row10A013B006.rect,
    Row10A012B007.rect,
    Row10A011B008.rect,
    Row10A010B009.rect,
    Row10A014B006.rect,
    Row10A013B007.rect,
    Row10A012B008.rect,
    Row10A011B009.rect,
    Row10A010B010.rect,
    Row10A015B006.rect,
    Row10A014B007.rect,
    Row10A013B008.rect,
    Row10A012B009.rect,
    Row10A011B010.rect,
    Row10A015B007.rect,
    Row10A014B008.rect,
    Row10A013B009.rect,
    Row10A012B010.rect,
    Row10A011B011.rect,
    Row10A016B007.rect,
    Row10A015B008.rect,
    Row10A014B009.rect,
    Row10A013B010.rect,
    Row10A012B011.rect,
    Row10A016B008.rect,
    Row10A015B009.rect,
    Row10A014B010.rect,
    Row10A013B011.rect,
    Row10A012B012.rect,
    Row10A017B008.rect,
    Row10A016B009.rect,
    Row10A015B010.rect,
    Row10A014B011.rect,
    Row10A013B012.rect,
    Row10A017B009.rect,
    Row10A016B010.rect,
    Row10A015B011.rect,
    Row10A014B012.rect,
    Row10A013B013.rect,
    Row10A018B009.rect,
    Row10A017B010.rect,
    Row10A016B011.rect,
    Row10A015B012.rect,
    Row10A014B013.rect,
    Row10A019B009.rect,
    Row10A018B010.rect,
    Row10A017B011.rect,
    Row10A016B012.rect,
    Row10A015B013.rect,
    Row10A014B014.rect,
    Row10A019B010.rect,
    Row10A018B011.rect,
    Row10A017B012.rect,
    Row10A016B013.rect,
    Row10A015B014.rect,
    Row10A020B010.rect,
    Row10A019B011.rect,
    Row10A018B012.rect,
    Row10A017B013.rect,
    Row10A016B014.rect,
    Row10A015B015.rect,
    Row10A020B011.rect,
    Row10A019B012.rect,
    Row10A018B013.rect,
    Row10A017B014.rect,
    Row10A016B015.rect,
    Row10A021B011.rect,
    Row10A020B012.rect,
    Row10A019B013.rect,
    Row10A018B014.rect,
    Row10A017B015.rect,
    Row10A016B016.rect,
    Row10A021B012.rect,
    Row10A020B013.rect,
    Row10A019B014.rect,
    Row10A018B015.rect,
    Row10A017B016.rect,
    Row10A022B012.rect,
    Row10A021B013.rect,
    Row10A020B014.rect,
    Row10A019B015.rect,
    Row10A018B016.rect,
    Row10A017B017.rect,
    Row10A023B012.rect,
    Row10A022B013.rect,
    Row10A021B014.rect,
    Row10A020B015.rect,
    Row10A019B016.rect,
    Row10A018B017.rect,
    Row10A023B013.rect,
    Row10A022B014.rect,
    Row10A021B015.rect,
    Row10A020B016.rect,
    Row10A019B017.rect,
    Row10A018B018.rect,
    Row10A024B013.rect,
    Row10A023B014.rect,
    Row10A022B015.rect,
    Row10A021B016.rect,
    Row10A020B017.rect,
    Row10A019B018.rect,
    Row10A024B014.rect,
    Row10A023B015.rect,
    Row10A022B016.rect,
    Row10A021B017.rect,
    Row10A020B018.rect,
    Row10A019B019.rect,
    Row10A025B014.rect,
    Row10A024B015.rect,
    Row10A023B016.rect,
    Row10A022B017.rect,
    Row10A021B018.rect,
    Row10A020B019.rect,
    Row10A025B015.rect,
    Row10A024B016.rect,
    Row10A023B017.rect,
    Row10A022B018.rect,
    Row10A021B019.rect,
    Row10A020B020.rect,
    Row10A026B015.rect,
    Row10A025B016.rect,
    Row10A024B017.rect,
    Row10A023B018.rect,
    Row10A022B019.rect,
    Row10A021B020.rect,
    Row10A026B016.rect,
    Row10A025B017.rect,
    Row10A024B018.rect,
    Row10A023B019.rect,
    Row10A022B020.rect,
    Row10A021B021.rect,
    Row10A027B016.rect,
    Row10A026B017.rect,
    Row10A025B018.rect,
    Row10A024B019.rect,
    Row10A023B020.rect,
    Row10A022B021.rect,
    Row10A028B016.rect,
    Row10A027B017.rect,
    Row10A026B018.rect,
    Row10A025B019.rect,
    Row10A024B020.rect,
    Row10A023B021.rect,
    Row10A022B022.rect,
    Row10A028B017.rect,
    Row10A027B018.rect,
    Row10A026B019.rect,
    Row10A025B020.rect,
    Row10A024B021.rect,
    Row10A023B022.rect,
    Row10A029B017.rect,
    Row10A028B018.rect,
    Row10A027B019.rect,
    Row10A026B020.rect,
    Row10A025B021.rect,
    Row10A024B022.rect,
    Row10A023B023.rect,
    Row10A029B018.rect,
    Row10A028B019.rect,
    Row10A027B020.rect,
    Row10A026B021.rect,
    Row10A025B022.rect,
    Row10A024B023.rect,by intro x hx; cases hx⟩
theorem rectangles : ∀ p∈blocks (row 10).cutoff,(row 10).Rect p.1 p.2 := by
  intro p hp
  rcases coverage p hp with h|h
  · exact Finite31.Row10AllScalar.cases_valid p h
  · exact cases_valid p h
theorem matrices : (row 10).Matrices := by
  have half (a b : ℕ) (hl : 15≤a+b) (hu : a+b<2*(row 10).cutoff)
      (hba : b≤a) : (row 10).Rect a b := by
    by_cases hw : Medium.Wide ((row 10).width a b) a b
    · exact (row 10).outside a b (checked 10 (by decide)) (Row.profile_all 10 (by decide)) hl hu hw
    · exact rectangles (a,b) ((row 10).central_mem hl hu hba hw)
  intro a b hl hu v
  have he : (row 10).Rect a b := by
    rcases le_total b a with h|h
    · exact half a b hl hu h
    · exact (row 10).rect_swap a b (half b a (by omega) (by omega) h)
  exact he _ (lift_supported _ _ v)
#print axioms matrices
end Strichartz.Med.Finite38.Row10
