module

public import Strichartz.RadialFast30Batch098
import all Strichartz.RadialFast30Batch098
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0980 : NormCertificate := Strichartz.RadialFast30.norm0980.slow
theorem norm0980_valid : norm0980.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0980.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0980 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm0980_valid)
def norm0981 : NormCertificate := Strichartz.RadialFast30.norm0981.slow
theorem norm0981_valid : norm0981.Valid arc089 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0981.Valid a) fast_arc089)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0981 Strichartz.RadialFast30.arc089 Strichartz.RadialFast30.norm0981_valid)
def norm0982 : NormCertificate := Strichartz.RadialFast30.norm0982.slow
theorem norm0982_valid : norm0982.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0982.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0982 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm0982_valid)
def norm0983 : NormCertificate := Strichartz.RadialFast30.norm0983.slow
theorem norm0983_valid : norm0983.Valid arc093 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0983.Valid a) fast_arc093)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0983 Strichartz.RadialFast30.arc093 Strichartz.RadialFast30.norm0983_valid)
def norm0984 : NormCertificate := Strichartz.RadialFast30.norm0984.slow
theorem norm0984_valid : norm0984.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0984.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0984 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm0984_valid)
def norm0985 : NormCertificate := Strichartz.RadialFast30.norm0985.slow
theorem norm0985_valid : norm0985.Valid arc098 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0985.Valid a) fast_arc098)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0985 Strichartz.RadialFast30.arc098 Strichartz.RadialFast30.norm0985_valid)
def norm0986 : NormCertificate := Strichartz.RadialFast30.norm0986.slow
theorem norm0986_valid : norm0986.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0986.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0986 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm0986_valid)
def norm0987 : NormCertificate := Strichartz.RadialFast30.norm0987.slow
theorem norm0987_valid : norm0987.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0987.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0987 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm0987_valid)
def norm0988 : NormCertificate := Strichartz.RadialFast30.norm0988.slow
theorem norm0988_valid : norm0988.Valid arc104 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0988.Valid a) fast_arc104)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0988 Strichartz.RadialFast30.arc104 Strichartz.RadialFast30.norm0988_valid)
def norm0989 : NormCertificate := Strichartz.RadialFast30.norm0989.slow
theorem norm0989_valid : norm0989.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0989.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0989 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm0989_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
