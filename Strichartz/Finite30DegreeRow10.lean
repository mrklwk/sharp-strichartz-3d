module

public import Strichartz.Finite30DegreeWeights
import all Strichartz.Finite30DegreeWeights

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Med.Finite30.DegreeRow10
open Free.Stability.Hermite
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option Elab.async false
def L (d : ℕ) : ℤ := if d < 48 then ([0,0,1015489750636411554685,470558227672061710610,493899573358028621575,706289029068365140395,702627920392172913170,617883920392172926010,613832685098055279565,706684979215702324320,695678508627467031870,617940214509819984825,606190273333349398370,665588332156878801135,657322802745114096505,665132155686290565910,653931567450996449960,698842626274525854920,691130332156878797265,718324273333349381380,708876567450996441635,753284861568643493730,746321861568643494785,784170920392172900815,777176861568643490110,821845273333349365695,816949626274525837025,858622802745114066005,854792861568643478350,896941626274525824905,894717038039231707595,933979273333349348705,932820390980408172410,969957038039231696195,969772626274525813870,1003947038039231691045,1004407096862761102740,1035927920392172862670,1036851920392172862530,1065680332156878740515,1066848920392172857985,1093311038039231677505,1094582508627466971430,1118895743921584614805,1120186626274525791080,1142568390980408140630,1143839861568643434555,1164449332156878725550] : List ℤ).getD d 0 else 878067567450996416000
def H (d : ℕ) : ℤ := if d < 48 then ([0,0,1057276827285252905230,492118477226428909880,515857238242164091750,738823521046974762810,735571057647074870660,646936148556165792980,642698906131923369370,739814390980408203360,728302572798590023260,646995027344044580850,634705603101620340260,696830845525862755230,688185815222832453490,696353724313741543180,684638875828893060080,731611966737983962160,723545572798590023970,751988087950105171240,742106603101620324230,788553845525862741540,781271148556165772930,820857997041014251870,813542815222832434780,860262118253135458110,855141694010711216450,898728239465256664490,894722451586468786300,938806421283438476690,936479694010711204310,977544603101620289090,976332512192529380180,1015174239465256647110,1014981360677377859260,1050724845525862702410,1051206027344044520520,1084174087950105121660,1085140512192529363940,1115292542495559662470,1116514784919802086530,1144191875828892991490,1145521724313741476140,1170951269768286926890,1172301421283438441840,1195710815222832377740,1197040663707680862390,1218596390980408131900] : List ℤ).getD d 0 else 919065784919802116000
theorem at000 : ∀ i : Fin 1, valid i.val (0-i.val) →
      L 0 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,0-i.val)).1 - ((row 10).read (i.val,0-i.val)).2 ∧
      H 0 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,0-i.val)).1 - ((row 10).read (i.val,0-i.val)).2 := by decide +kernel
theorem at001 : ∀ i : Fin 2, valid i.val (1-i.val) →
      L 1 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,1-i.val)).1 - ((row 10).read (i.val,1-i.val)).2 ∧
      H 1 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,1-i.val)).1 - ((row 10).read (i.val,1-i.val)).2 := by decide +kernel
theorem at002 : ∀ i : Fin 3, valid i.val (2-i.val) →
      L 2 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,2-i.val)).1 - ((row 10).read (i.val,2-i.val)).2 ∧
      H 2 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,2-i.val)).1 - ((row 10).read (i.val,2-i.val)).2 := by decide +kernel
theorem at003 : ∀ i : Fin 4, valid i.val (3-i.val) →
      L 3 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,3-i.val)).1 - ((row 10).read (i.val,3-i.val)).2 ∧
      H 3 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,3-i.val)).1 - ((row 10).read (i.val,3-i.val)).2 := by decide +kernel
theorem at004 : ∀ i : Fin 5, valid i.val (4-i.val) →
      L 4 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,4-i.val)).1 - ((row 10).read (i.val,4-i.val)).2 ∧
      H 4 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,4-i.val)).1 - ((row 10).read (i.val,4-i.val)).2 := by decide +kernel
theorem at005 : ∀ i : Fin 6, valid i.val (5-i.val) →
      L 5 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,5-i.val)).1 - ((row 10).read (i.val,5-i.val)).2 ∧
      H 5 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,5-i.val)).1 - ((row 10).read (i.val,5-i.val)).2 := by decide +kernel
theorem at006 : ∀ i : Fin 7, valid i.val (6-i.val) →
      L 6 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,6-i.val)).1 - ((row 10).read (i.val,6-i.val)).2 ∧
      H 6 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,6-i.val)).1 - ((row 10).read (i.val,6-i.val)).2 := by decide +kernel
theorem at007 : ∀ i : Fin 8, valid i.val (7-i.val) →
      L 7 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,7-i.val)).1 - ((row 10).read (i.val,7-i.val)).2 ∧
      H 7 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,7-i.val)).1 - ((row 10).read (i.val,7-i.val)).2 := by decide +kernel
theorem at008 : ∀ i : Fin 9, valid i.val (8-i.val) →
      L 8 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,8-i.val)).1 - ((row 10).read (i.val,8-i.val)).2 ∧
      H 8 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,8-i.val)).1 - ((row 10).read (i.val,8-i.val)).2 := by decide +kernel
theorem at009 : ∀ i : Fin 10, valid i.val (9-i.val) →
      L 9 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,9-i.val)).1 - ((row 10).read (i.val,9-i.val)).2 ∧
      H 9 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,9-i.val)).1 - ((row 10).read (i.val,9-i.val)).2 := by decide +kernel
theorem at010 : ∀ i : Fin 11, valid i.val (10-i.val) →
      L 10 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,10-i.val)).1 - ((row 10).read (i.val,10-i.val)).2 ∧
      H 10 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,10-i.val)).1 - ((row 10).read (i.val,10-i.val)).2 := by decide +kernel
theorem at011 : ∀ i : Fin 12, valid i.val (11-i.val) →
      L 11 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,11-i.val)).1 - ((row 10).read (i.val,11-i.val)).2 ∧
      H 11 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,11-i.val)).1 - ((row 10).read (i.val,11-i.val)).2 := by decide +kernel
theorem at012 : ∀ i : Fin 13, valid i.val (12-i.val) →
      L 12 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,12-i.val)).1 - ((row 10).read (i.val,12-i.val)).2 ∧
      H 12 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,12-i.val)).1 - ((row 10).read (i.val,12-i.val)).2 := by decide +kernel
theorem at013 : ∀ i : Fin 14, valid i.val (13-i.val) →
      L 13 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,13-i.val)).1 - ((row 10).read (i.val,13-i.val)).2 ∧
      H 13 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,13-i.val)).1 - ((row 10).read (i.val,13-i.val)).2 := by decide +kernel
theorem at014 : ∀ i : Fin 15, valid i.val (14-i.val) →
      L 14 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,14-i.val)).1 - ((row 10).read (i.val,14-i.val)).2 ∧
      H 14 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,14-i.val)).1 - ((row 10).read (i.val,14-i.val)).2 := by decide +kernel
theorem at015 : ∀ i : Fin 16, valid i.val (15-i.val) →
      L 15 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,15-i.val)).1 - ((row 10).read (i.val,15-i.val)).2 ∧
      H 15 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,15-i.val)).1 - ((row 10).read (i.val,15-i.val)).2 := by decide +kernel
theorem at016 : ∀ i : Fin 17, valid i.val (16-i.val) →
      L 16 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,16-i.val)).1 - ((row 10).read (i.val,16-i.val)).2 ∧
      H 16 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,16-i.val)).1 - ((row 10).read (i.val,16-i.val)).2 := by decide +kernel
theorem at017 : ∀ i : Fin 18, valid i.val (17-i.val) →
      L 17 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,17-i.val)).1 - ((row 10).read (i.val,17-i.val)).2 ∧
      H 17 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,17-i.val)).1 - ((row 10).read (i.val,17-i.val)).2 := by decide +kernel
theorem at018 : ∀ i : Fin 19, valid i.val (18-i.val) →
      L 18 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,18-i.val)).1 - ((row 10).read (i.val,18-i.val)).2 ∧
      H 18 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,18-i.val)).1 - ((row 10).read (i.val,18-i.val)).2 := by decide +kernel
theorem at019 : ∀ i : Fin 20, valid i.val (19-i.val) →
      L 19 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,19-i.val)).1 - ((row 10).read (i.val,19-i.val)).2 ∧
      H 19 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,19-i.val)).1 - ((row 10).read (i.val,19-i.val)).2 := by decide +kernel
theorem at020 : ∀ i : Fin 21, valid i.val (20-i.val) →
      L 20 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,20-i.val)).1 - ((row 10).read (i.val,20-i.val)).2 ∧
      H 20 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,20-i.val)).1 - ((row 10).read (i.val,20-i.val)).2 := by decide +kernel
theorem at021 : ∀ i : Fin 22, valid i.val (21-i.val) →
      L 21 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,21-i.val)).1 - ((row 10).read (i.val,21-i.val)).2 ∧
      H 21 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,21-i.val)).1 - ((row 10).read (i.val,21-i.val)).2 := by decide +kernel
theorem at022 : ∀ i : Fin 23, valid i.val (22-i.val) →
      L 22 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,22-i.val)).1 - ((row 10).read (i.val,22-i.val)).2 ∧
      H 22 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,22-i.val)).1 - ((row 10).read (i.val,22-i.val)).2 := by decide +kernel
theorem at023 : ∀ i : Fin 24, valid i.val (23-i.val) →
      L 23 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,23-i.val)).1 - ((row 10).read (i.val,23-i.val)).2 ∧
      H 23 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,23-i.val)).1 - ((row 10).read (i.val,23-i.val)).2 := by decide +kernel
theorem at024 : ∀ i : Fin 25, valid i.val (24-i.val) →
      L 24 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,24-i.val)).1 - ((row 10).read (i.val,24-i.val)).2 ∧
      H 24 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,24-i.val)).1 - ((row 10).read (i.val,24-i.val)).2 := by decide +kernel
theorem at025 : ∀ i : Fin 26, valid i.val (25-i.val) →
      L 25 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,25-i.val)).1 - ((row 10).read (i.val,25-i.val)).2 ∧
      H 25 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,25-i.val)).1 - ((row 10).read (i.val,25-i.val)).2 := by decide +kernel
theorem at026 : ∀ i : Fin 27, valid i.val (26-i.val) →
      L 26 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,26-i.val)).1 - ((row 10).read (i.val,26-i.val)).2 ∧
      H 26 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,26-i.val)).1 - ((row 10).read (i.val,26-i.val)).2 := by decide +kernel
theorem at027 : ∀ i : Fin 28, valid i.val (27-i.val) →
      L 27 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,27-i.val)).1 - ((row 10).read (i.val,27-i.val)).2 ∧
      H 27 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,27-i.val)).1 - ((row 10).read (i.val,27-i.val)).2 := by decide +kernel
theorem at028 : ∀ i : Fin 29, valid i.val (28-i.val) →
      L 28 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,28-i.val)).1 - ((row 10).read (i.val,28-i.val)).2 ∧
      H 28 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,28-i.val)).1 - ((row 10).read (i.val,28-i.val)).2 := by decide +kernel
theorem at029 : ∀ i : Fin 30, valid i.val (29-i.val) →
      L 29 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,29-i.val)).1 - ((row 10).read (i.val,29-i.val)).2 ∧
      H 29 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,29-i.val)).1 - ((row 10).read (i.val,29-i.val)).2 := by decide +kernel
theorem at030 : ∀ i : Fin 31, valid i.val (30-i.val) →
      L 30 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,30-i.val)).1 - ((row 10).read (i.val,30-i.val)).2 ∧
      H 30 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,30-i.val)).1 - ((row 10).read (i.val,30-i.val)).2 := by decide +kernel
theorem at031 : ∀ i : Fin 32, valid i.val (31-i.val) →
      L 31 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,31-i.val)).1 - ((row 10).read (i.val,31-i.val)).2 ∧
      H 31 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,31-i.val)).1 - ((row 10).read (i.val,31-i.val)).2 := by decide +kernel
theorem at032 : ∀ i : Fin 33, valid i.val (32-i.val) →
      L 32 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,32-i.val)).1 - ((row 10).read (i.val,32-i.val)).2 ∧
      H 32 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,32-i.val)).1 - ((row 10).read (i.val,32-i.val)).2 := by decide +kernel
theorem at033 : ∀ i : Fin 34, valid i.val (33-i.val) →
      L 33 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,33-i.val)).1 - ((row 10).read (i.val,33-i.val)).2 ∧
      H 33 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,33-i.val)).1 - ((row 10).read (i.val,33-i.val)).2 := by decide +kernel
theorem at034 : ∀ i : Fin 35, valid i.val (34-i.val) →
      L 34 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,34-i.val)).1 - ((row 10).read (i.val,34-i.val)).2 ∧
      H 34 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,34-i.val)).1 - ((row 10).read (i.val,34-i.val)).2 := by decide +kernel
theorem at035 : ∀ i : Fin 36, valid i.val (35-i.val) →
      L 35 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,35-i.val)).1 - ((row 10).read (i.val,35-i.val)).2 ∧
      H 35 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,35-i.val)).1 - ((row 10).read (i.val,35-i.val)).2 := by decide +kernel
theorem at036 : ∀ i : Fin 37, valid i.val (36-i.val) →
      L 36 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,36-i.val)).1 - ((row 10).read (i.val,36-i.val)).2 ∧
      H 36 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,36-i.val)).1 - ((row 10).read (i.val,36-i.val)).2 := by decide +kernel
theorem at037 : ∀ i : Fin 38, valid i.val (37-i.val) →
      L 37 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,37-i.val)).1 - ((row 10).read (i.val,37-i.val)).2 ∧
      H 37 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,37-i.val)).1 - ((row 10).read (i.val,37-i.val)).2 := by decide +kernel
theorem at038 : ∀ i : Fin 39, valid i.val (38-i.val) →
      L 38 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,38-i.val)).1 - ((row 10).read (i.val,38-i.val)).2 ∧
      H 38 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,38-i.val)).1 - ((row 10).read (i.val,38-i.val)).2 := by decide +kernel
theorem at039 : ∀ i : Fin 40, valid i.val (39-i.val) →
      L 39 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,39-i.val)).1 - ((row 10).read (i.val,39-i.val)).2 ∧
      H 39 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,39-i.val)).1 - ((row 10).read (i.val,39-i.val)).2 := by decide +kernel
theorem at040 : ∀ i : Fin 41, valid i.val (40-i.val) →
      L 40 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,40-i.val)).1 - ((row 10).read (i.val,40-i.val)).2 ∧
      H 40 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,40-i.val)).1 - ((row 10).read (i.val,40-i.val)).2 := by decide +kernel
theorem at041 : ∀ i : Fin 42, valid i.val (41-i.val) →
      L 41 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,41-i.val)).1 - ((row 10).read (i.val,41-i.val)).2 ∧
      H 41 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,41-i.val)).1 - ((row 10).read (i.val,41-i.val)).2 := by decide +kernel
theorem at042 : ∀ i : Fin 43, valid i.val (42-i.val) →
      L 42 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,42-i.val)).1 - ((row 10).read (i.val,42-i.val)).2 ∧
      H 42 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,42-i.val)).1 - ((row 10).read (i.val,42-i.val)).2 := by decide +kernel
theorem at043 : ∀ i : Fin 44, valid i.val (43-i.val) →
      L 43 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,43-i.val)).1 - ((row 10).read (i.val,43-i.val)).2 ∧
      H 43 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,43-i.val)).1 - ((row 10).read (i.val,43-i.val)).2 := by decide +kernel
theorem at044 : ∀ i : Fin 45, valid i.val (44-i.val) →
      L 44 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,44-i.val)).1 - ((row 10).read (i.val,44-i.val)).2 ∧
      H 44 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,44-i.val)).1 - ((row 10).read (i.val,44-i.val)).2 := by decide +kernel
theorem at045 : ∀ i : Fin 46, valid i.val (45-i.val) →
      L 45 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,45-i.val)).1 - ((row 10).read (i.val,45-i.val)).2 ∧
      H 45 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,45-i.val)).1 - ((row 10).read (i.val,45-i.val)).2 := by decide +kernel
theorem at046 : ∀ i : Fin 47, valid i.val (46-i.val) →
      L 46 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,46-i.val)).1 - ((row 10).read (i.val,46-i.val)).2 ∧
      H 46 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,46-i.val)).1 - ((row 10).read (i.val,46-i.val)).2 := by decide +kernel
theorem at047 : ∀ i : Fin 48, valid i.val (47-i.val) →
      L 47 ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,47-i.val)).1 - ((row 10).read (i.val,47-i.val)).2 ∧
      H 47 ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,47-i.val)).1 - ((row 10).read (i.val,47-i.val)).2 := by decide +kernel
theorem lowers : DegreeLowers (row 10) L H := by
  intro i k hv
  by_cases hd : i+k < 48
  · have hh : ∀ d : Fin 48, ∀ i : Fin (d.val+1), valid i.val (d.val-i.val) →
        L d.val ≤ (line (row 10).l (row 10).lo).1 * ((row 10).read (i.val,d.val-i.val)).1 - ((row 10).read (i.val,d.val-i.val)).2 ∧
        H d.val ≤ (line (row 10).l (row 10).hi).1 * ((row 10).read (i.val,d.val-i.val)).1 - ((row 10).read (i.val,d.val-i.val)).2 := by
      intro d
      fin_cases d
      · exact at000
      · exact at001
      · exact at002
      · exact at003
      · exact at004
      · exact at005
      · exact at006
      · exact at007
      · exact at008
      · exact at009
      · exact at010
      · exact at011
      · exact at012
      · exact at013
      · exact at014
      · exact at015
      · exact at016
      · exact at017
      · exact at018
      · exact at019
      · exact at020
      · exact at021
      · exact at022
      · exact at023
      · exact at024
      · exact at025
      · exact at026
      · exact at027
      · exact at028
      · exact at029
      · exact at030
      · exact at031
      · exact at032
      · exact at033
      · exact at034
      · exact at035
      · exact at036
      · exact at037
      · exact at038
      · exact at039
      · exact at040
      · exact at041
      · exact at042
      · exact at043
      · exact at044
      · exact at045
      · exact at046
      · exact at047
    have he : i+k-i=k := by omega
    have hm := hh ⟨i+k,hd⟩ ⟨i,by change i < i+k+1; omega⟩
    simpa only [he] using hm (by simpa only [he] using hv)
  · have hc := (row 10).constant_from (checked 10 (by decide)) (i := (i,k)) (by change 48 ≤ i+k; omega)
    unfold L H
    rw [if_neg hd,if_neg hd,hc]
    decide +kernel
end Strichartz.Med.Finite30.DegreeRow10
