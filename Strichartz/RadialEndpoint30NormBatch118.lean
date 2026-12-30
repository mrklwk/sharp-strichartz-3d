module

public import Strichartz.RadialFast30Batch118
import all Strichartz.RadialFast30Batch118
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1180 : NormCertificate := Strichartz.RadialFast30.norm1180.slow
theorem norm1180_valid : norm1180.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1180.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1180 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1180_valid)
def norm1181 : NormCertificate := Strichartz.RadialFast30.norm1181.slow
theorem norm1181_valid : norm1181.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1181.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1181 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1181_valid)
def norm1182 : NormCertificate := Strichartz.RadialFast30.norm1182.slow
theorem norm1182_valid : norm1182.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1182.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1182 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1182_valid)
def norm1183 : NormCertificate := Strichartz.RadialFast30.norm1183.slow
theorem norm1183_valid : norm1183.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1183.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1183 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1183_valid)
def norm1184 : NormCertificate := Strichartz.RadialFast30.norm1184.slow
theorem norm1184_valid : norm1184.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1184.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1184 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1184_valid)
def norm1185 : NormCertificate := Strichartz.RadialFast30.norm1185.slow
theorem norm1185_valid : norm1185.Valid arc018 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1185.Valid a) fast_arc018)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1185 Strichartz.RadialFast30.arc018 Strichartz.RadialFast30.norm1185_valid)
def norm1186 : NormCertificate := Strichartz.RadialFast30.norm1186.slow
theorem norm1186_valid : norm1186.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1186.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1186 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1186_valid)
def norm1187 : NormCertificate := Strichartz.RadialFast30.norm1187.slow
theorem norm1187_valid : norm1187.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1187.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1187 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm1187_valid)
def norm1188 : NormCertificate := Strichartz.RadialFast30.norm1188.slow
theorem norm1188_valid : norm1188.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1188.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1188 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1188_valid)
def norm1189 : NormCertificate := Strichartz.RadialFast30.norm1189.slow
theorem norm1189_valid : norm1189.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1189.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1189 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm1189_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
