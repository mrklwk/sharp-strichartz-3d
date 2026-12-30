module

public import Strichartz.RadialFast30Batch116
import all Strichartz.RadialFast30Batch116
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1160 : NormCertificate := Strichartz.RadialFast30.norm1160.slow
theorem norm1160_valid : norm1160.Valid arc086 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1160.Valid a) fast_arc086)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1160 Strichartz.RadialFast30.arc086 Strichartz.RadialFast30.norm1160_valid)
def norm1161 : NormCertificate := Strichartz.RadialFast30.norm1161.slow
theorem norm1161_valid : norm1161.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1161.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1161 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1161_valid)
def norm1162 : NormCertificate := Strichartz.RadialFast30.norm1162.slow
theorem norm1162_valid : norm1162.Valid arc088 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1162.Valid a) fast_arc088)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1162 Strichartz.RadialFast30.arc088 Strichartz.RadialFast30.norm1162_valid)
def norm1163 : NormCertificate := Strichartz.RadialFast30.norm1163.slow
theorem norm1163_valid : norm1163.Valid arc089 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1163.Valid a) fast_arc089)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1163 Strichartz.RadialFast30.arc089 Strichartz.RadialFast30.norm1163_valid)
def norm1164 : NormCertificate := Strichartz.RadialFast30.norm1164.slow
theorem norm1164_valid : norm1164.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1164.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1164 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1164_valid)
def norm1165 : NormCertificate := Strichartz.RadialFast30.norm1165.slow
theorem norm1165_valid : norm1165.Valid arc092 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1165.Valid a) fast_arc092)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1165 Strichartz.RadialFast30.arc092 Strichartz.RadialFast30.norm1165_valid)
def norm1166 : NormCertificate := Strichartz.RadialFast30.norm1166.slow
theorem norm1166_valid : norm1166.Valid arc093 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1166.Valid a) fast_arc093)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1166 Strichartz.RadialFast30.arc093 Strichartz.RadialFast30.norm1166_valid)
def norm1167 : NormCertificate := Strichartz.RadialFast30.norm1167.slow
theorem norm1167_valid : norm1167.Valid arc094 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1167.Valid a) fast_arc094)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1167 Strichartz.RadialFast30.arc094 Strichartz.RadialFast30.norm1167_valid)
def norm1168 : NormCertificate := Strichartz.RadialFast30.norm1168.slow
theorem norm1168_valid : norm1168.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1168.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1168 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1168_valid)
def norm1169 : NormCertificate := Strichartz.RadialFast30.norm1169.slow
theorem norm1169_valid : norm1169.Valid arc097 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1169.Valid a) fast_arc097)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1169 Strichartz.RadialFast30.arc097 Strichartz.RadialFast30.norm1169_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
