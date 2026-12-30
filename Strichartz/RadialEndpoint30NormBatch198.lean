module

public import Strichartz.RadialFast30Batch198
import all Strichartz.RadialFast30Batch198
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1980 : NormCertificate := Strichartz.RadialFast30.norm1980.slow
theorem norm1980_valid : norm1980.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1980.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1980 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1980_valid)
def norm1981 : NormCertificate := Strichartz.RadialFast30.norm1981.slow
theorem norm1981_valid : norm1981.Valid arc033 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1981.Valid a) fast_arc033)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1981 Strichartz.RadialFast30.arc033 Strichartz.RadialFast30.norm1981_valid)
def norm1982 : NormCertificate := Strichartz.RadialFast30.norm1982.slow
theorem norm1982_valid : norm1982.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1982.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1982 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1982_valid)
def norm1983 : NormCertificate := Strichartz.RadialFast30.norm1983.slow
theorem norm1983_valid : norm1983.Valid arc036 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1983.Valid a) fast_arc036)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1983 Strichartz.RadialFast30.arc036 Strichartz.RadialFast30.norm1983_valid)
def norm1984 : NormCertificate := Strichartz.RadialFast30.norm1984.slow
theorem norm1984_valid : norm1984.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1984.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1984 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1984_valid)
def norm1985 : NormCertificate := Strichartz.RadialFast30.norm1985.slow
theorem norm1985_valid : norm1985.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1985.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1985 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1985_valid)
def norm1986 : NormCertificate := Strichartz.RadialFast30.norm1986.slow
theorem norm1986_valid : norm1986.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1986.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1986 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1986_valid)
def norm1987 : NormCertificate := Strichartz.RadialFast30.norm1987.slow
theorem norm1987_valid : norm1987.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1987.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1987 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1987_valid)
def norm1988 : NormCertificate := Strichartz.RadialFast30.norm1988.slow
theorem norm1988_valid : norm1988.Valid arc049 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1988.Valid a) fast_arc049)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1988 Strichartz.RadialFast30.arc049 Strichartz.RadialFast30.norm1988_valid)
def norm1989 : NormCertificate := Strichartz.RadialFast30.norm1989.slow
theorem norm1989_valid : norm1989.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1989.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1989 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1989_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
