module

public import Strichartz.RadialScalar30TangentData
import all Strichartz.RadialScalar30TangentData

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Tables.Radial30
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem check00 : choices00.all (fun w => decide w.good)=true := by decide +kernel

theorem check01 : choices01.all (fun w => decide w.good)=true := by decide +kernel

theorem check02 : choices02.all (fun w => decide w.good)=true := by decide +kernel

theorem check03 : choices03.all (fun w => decide w.good)=true := by decide +kernel

theorem check04 : choices04.all (fun w => decide w.good)=true := by decide +kernel

theorem check05 : choices05.all (fun w => decide w.good)=true := by decide +kernel

theorem check06 : choices06.all (fun w => decide w.good)=true := by decide +kernel

theorem check07 : choices07.all (fun w => decide w.good)=true := by decide +kernel

theorem check08 : choices08.all (fun w => decide w.good)=true := by decide +kernel

theorem check09 : choices09.all (fun w => decide w.good)=true := by decide +kernel

theorem check10 : choices10.all (fun w => decide w.good)=true := by decide +kernel

theorem check11 : choices11.all (fun w => decide w.good)=true := by decide +kernel

theorem check12 : choices12.all (fun w => decide w.good)=true := by decide +kernel

theorem check13 : choices13.all (fun w => decide w.good)=true := by decide +kernel

theorem check14 : choices14.all (fun w => decide w.good)=true := by decide +kernel

theorem check15 : choices15.all (fun w => decide w.good)=true := by decide +kernel

theorem check16 : choices16.all (fun w => decide w.good)=true := by decide +kernel

theorem check17 : choices17.all (fun w => decide w.good)=true := by decide +kernel

theorem check18 : choices18.all (fun w => decide w.good)=true := by decide +kernel

theorem check19 : choices19.all (fun w => decide w.good)=true := by decide +kernel

theorem check20 : choices20.all (fun w => decide w.good)=true := by decide +kernel

theorem check21 : choices21.all (fun w => decide w.good)=true := by decide +kernel

theorem check22 : choices22.all (fun w => decide w.good)=true := by decide +kernel

theorem check23 : choices23.all (fun w => decide w.good)=true := by decide +kernel

theorem check24 : choices24.all (fun w => decide w.good)=true := by decide +kernel

theorem check25 : choices25.all (fun w => decide w.good)=true := by decide +kernel

theorem check26 : choices26.all (fun w => decide w.good)=true := by decide +kernel

theorem check27 : choices27.all (fun w => decide w.good)=true := by decide +kernel

theorem check28 : choices28.all (fun w => decide w.good)=true := by decide +kernel

theorem check29 : choices29.all (fun w => decide w.good)=true := by decide +kernel

theorem check30 : choices30.all (fun w => decide w.good)=true := by decide +kernel

theorem choices_good : choices.all (fun w => decide w.good)=true := by
  simp only [choices,List.all_append,check00,check01,check02,check03,check04,check05,check06,check07,check08,check09,check10,check11,check12,check13,check14,check15,check16,check17,check18,check19,check20,check21,check22,check23,check24,check25,check26,check27,check28,check29,check30,Bool.and_self]

theorem selected_support {w : Tangent} (hw : w∈choices) :
    Strichartz.SupportingLine w.a w.β ((1-w.a)^2+w.β) ((4-14*w.a+10*(w.a^2+w.β))/3) := by
  apply w.valid
  exact of_decide_eq_true (List.all_eq_true.mp choices_good w hw)

end Strichartz.Tables.Radial30
