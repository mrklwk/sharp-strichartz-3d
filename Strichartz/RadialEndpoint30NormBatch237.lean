module

public import Strichartz.RadialFast30Batch237
import all Strichartz.RadialFast30Batch237
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2370 : NormCertificate := Strichartz.RadialFast30.norm2370.slow
theorem norm2370_valid : norm2370.Valid arc008 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2370.Valid a) fast_arc008)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2370 Strichartz.RadialFast30.arc008 Strichartz.RadialFast30.norm2370_valid)
def norm2371 : NormCertificate := Strichartz.RadialFast30.norm2371.slow
theorem norm2371_valid : norm2371.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2371.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2371 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm2371_valid)
def norm2372 : NormCertificate := Strichartz.RadialFast30.norm2372.slow
theorem norm2372_valid : norm2372.Valid arc010 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2372.Valid a) fast_arc010)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2372 Strichartz.RadialFast30.arc010 Strichartz.RadialFast30.norm2372_valid)
def norm2373 : NormCertificate := Strichartz.RadialFast30.norm2373.slow
theorem norm2373_valid : norm2373.Valid arc011 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2373.Valid a) fast_arc011)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2373 Strichartz.RadialFast30.arc011 Strichartz.RadialFast30.norm2373_valid)
def norm2374 : NormCertificate := Strichartz.RadialFast30.norm2374.slow
theorem norm2374_valid : norm2374.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2374.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2374 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm2374_valid)
def norm2375 : NormCertificate := Strichartz.RadialFast30.norm2375.slow
theorem norm2375_valid : norm2375.Valid arc013 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2375.Valid a) fast_arc013)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2375 Strichartz.RadialFast30.arc013 Strichartz.RadialFast30.norm2375_valid)
def norm2376 : NormCertificate := Strichartz.RadialFast30.norm2376.slow
theorem norm2376_valid : norm2376.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2376.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2376 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm2376_valid)
def norm2377 : NormCertificate := Strichartz.RadialFast30.norm2377.slow
theorem norm2377_valid : norm2377.Valid arc015 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2377.Valid a) fast_arc015)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2377 Strichartz.RadialFast30.arc015 Strichartz.RadialFast30.norm2377_valid)
def norm2378 : NormCertificate := Strichartz.RadialFast30.norm2378.slow
theorem norm2378_valid : norm2378.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2378.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2378 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm2378_valid)
def norm2379 : NormCertificate := Strichartz.RadialFast30.norm2379.slow
theorem norm2379_valid : norm2379.Valid arc018 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2379.Valid a) fast_arc018)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2379 Strichartz.RadialFast30.arc018 Strichartz.RadialFast30.norm2379_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
