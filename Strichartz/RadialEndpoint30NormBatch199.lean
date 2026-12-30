module

public import Strichartz.RadialFast30Batch199
import all Strichartz.RadialFast30Batch199
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1990 : NormCertificate := Strichartz.RadialFast30.norm1990.slow
theorem norm1990_valid : norm1990.Valid arc059 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1990.Valid a) fast_arc059)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1990 Strichartz.RadialFast30.arc059 Strichartz.RadialFast30.norm1990_valid)
def norm1991 : NormCertificate := Strichartz.RadialFast30.norm1991.slow
theorem norm1991_valid : norm1991.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1991.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1991 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1991_valid)
def norm1992 : NormCertificate := Strichartz.RadialFast30.norm1992.slow
theorem norm1992_valid : norm1992.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1992.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1992 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm1992_valid)
def norm1993 : NormCertificate := Strichartz.RadialFast30.norm1993.slow
theorem norm1993_valid : norm1993.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1993.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1993 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1993_valid)
def norm1994 : NormCertificate := Strichartz.RadialFast30.norm1994.slow
theorem norm1994_valid : norm1994.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1994.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1994 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1994_valid)
def norm1995 : NormCertificate := Strichartz.RadialFast30.norm1995.slow
theorem norm1995_valid : norm1995.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1995.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1995 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1995_valid)
def norm1996 : NormCertificate := Strichartz.RadialFast30.norm1996.slow
theorem norm1996_valid : norm1996.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1996.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1996 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1996_valid)
def norm1997 : NormCertificate := Strichartz.RadialFast30.norm1997.slow
theorem norm1997_valid : norm1997.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1997.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1997 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1997_valid)
def norm1998 : NormCertificate := Strichartz.RadialFast30.norm1998.slow
theorem norm1998_valid : norm1998.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1998.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1998 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1998_valid)
def norm1999 : NormCertificate := Strichartz.RadialFast30.norm1999.slow
theorem norm1999_valid : norm1999.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1999.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1999 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1999_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
