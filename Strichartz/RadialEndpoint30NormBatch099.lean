module

public import Strichartz.RadialFast30Batch099
import all Strichartz.RadialFast30Batch099
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0990 : NormCertificate := Strichartz.RadialFast30.norm0990.slow
theorem norm0990_valid : norm0990.Valid arc106 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0990.Valid a) fast_arc106)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0990 Strichartz.RadialFast30.arc106 Strichartz.RadialFast30.norm0990_valid)
def norm0991 : NormCertificate := Strichartz.RadialFast30.norm0991.slow
theorem norm0991_valid : norm0991.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0991.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0991 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm0991_valid)
def norm0992 : NormCertificate := Strichartz.RadialFast30.norm0992.slow
theorem norm0992_valid : norm0992.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0992.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0992 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm0992_valid)
def norm0993 : NormCertificate := Strichartz.RadialFast30.norm0993.slow
theorem norm0993_valid : norm0993.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0993.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0993 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm0993_valid)
def norm0994 : NormCertificate := Strichartz.RadialFast30.norm0994.slow
theorem norm0994_valid : norm0994.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0994.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0994 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm0994_valid)
def norm0995 : NormCertificate := Strichartz.RadialFast30.norm0995.slow
theorem norm0995_valid : norm0995.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0995.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0995 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm0995_valid)
def norm0996 : NormCertificate := Strichartz.RadialFast30.norm0996.slow
theorem norm0996_valid : norm0996.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0996.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0996 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm0996_valid)
def norm0997 : NormCertificate := Strichartz.RadialFast30.norm0997.slow
theorem norm0997_valid : norm0997.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0997.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0997 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm0997_valid)
def norm0998 : NormCertificate := Strichartz.RadialFast30.norm0998.slow
theorem norm0998_valid : norm0998.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0998.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0998 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm0998_valid)
def norm0999 : NormCertificate := Strichartz.RadialFast30.norm0999.slow
theorem norm0999_valid : norm0999.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0999.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0999 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm0999_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
