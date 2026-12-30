module

public import Strichartz.RadialFast30Batch201
import all Strichartz.RadialFast30Batch201
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2010 : NormCertificate := Strichartz.RadialFast30.norm2010.slow
theorem norm2010_valid : norm2010.Valid arc015 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2010.Valid a) fast_arc015)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2010 Strichartz.RadialFast30.arc015 Strichartz.RadialFast30.norm2010_valid)
def norm2011 : NormCertificate := Strichartz.RadialFast30.norm2011.slow
theorem norm2011_valid : norm2011.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2011.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2011 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm2011_valid)
def norm2012 : NormCertificate := Strichartz.RadialFast30.norm2012.slow
theorem norm2012_valid : norm2012.Valid arc018 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2012.Valid a) fast_arc018)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2012 Strichartz.RadialFast30.arc018 Strichartz.RadialFast30.norm2012_valid)
def norm2013 : NormCertificate := Strichartz.RadialFast30.norm2013.slow
theorem norm2013_valid : norm2013.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2013.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2013 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm2013_valid)
def norm2014 : NormCertificate := Strichartz.RadialFast30.norm2014.slow
theorem norm2014_valid : norm2014.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2014.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2014 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm2014_valid)
def norm2015 : NormCertificate := Strichartz.RadialFast30.norm2015.slow
theorem norm2015_valid : norm2015.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2015.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2015 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm2015_valid)
def norm2016 : NormCertificate := Strichartz.RadialFast30.norm2016.slow
theorem norm2016_valid : norm2016.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2016.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2016 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm2016_valid)
def norm2017 : NormCertificate := Strichartz.RadialFast30.norm2017.slow
theorem norm2017_valid : norm2017.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2017.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2017 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm2017_valid)
def norm2018 : NormCertificate := Strichartz.RadialFast30.norm2018.slow
theorem norm2018_valid : norm2018.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2018.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2018 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm2018_valid)
def norm2019 : NormCertificate := Strichartz.RadialFast30.norm2019.slow
theorem norm2019_valid : norm2019.Valid arc026 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2019.Valid a) fast_arc026)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2019 Strichartz.RadialFast30.arc026 Strichartz.RadialFast30.norm2019_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
