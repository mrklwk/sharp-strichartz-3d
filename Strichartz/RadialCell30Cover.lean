module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialCover30
import all Strichartz.RadialCover30
public import Strichartz.RadialAssembly30Closure
import all Strichartz.RadialAssembly30Closure

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30

abbrev CellBand := Span (List (Span CellCertificate))

def CellBand.compatible (b : CellBand) (c : Span CellCertificate) : Prop :=
  c.value.time.lower=b.lo ∧ c.value.time.upper=b.hi ∧
  c.value.arc.x=c.lo ∧ c.value.geometry.upper=c.hi

instance (b : CellBand) (c : Span CellCertificate) : Decidable (b.compatible c) := by
  unfold CellBand.compatible; infer_instance

def cellCoverCheck (p : List CellBand) : Bool :=
  coverCheck (218/1000) (281/500) p &&
    p.all (fun b => coverCheck 0 1 b.value && b.value.all (fun c => decide (b.compatible c)))

theorem scalarCertificates_of_cellCover {p : List CellBand} (hp : cellCoverCheck p=true)
    (hv : ∀b∈p,∀c∈b.value,c.value.Valid) : Gauss.ScalarBoxCertificates := by
  intro t x ht htu hx hxu
  have hp' := Bool.and_eq_true_iff.mp hp
  obtain ⟨b,hb,hbt,hbt'⟩ := coverCheck_sound hp'.1
    (show ((218/1000:ℚ):ℝ)≤t by norm_num;linarith) (by simpa using htu)
  have hb' := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp hp'.2) b hb)
  obtain ⟨c,hc,hcx,hcx'⟩ := coverCheck_sound hb'.1 (by simpa using hx) (by simpa using hxu)
  have he : CellBand.compatible b c := of_decide_eq_true ((List.all_eq_true.mp hb'.2) c hc)
  obtain ⟨he₁,he₂,he₃,he₄⟩ := he
  apply c.value.sound (hv b hb c hc)
  · simpa only [he₁] using hbt
  · simpa only [he₂] using hbt'.le
  · simpa only [he₃] using hcx
  · simpa only [he₄] using hcx'.le

theorem radialTimeBounds_of_cellCover {p : List CellBand} (hp : cellCoverCheck p=true)
    (hv : ∀b∈p,∀c∈b.value,c.value.Valid) : Gauss.RadialTimeBounds :=
  Gauss.radialTimeBounds_of_scalar (scalarCertificates_of_cellCover hp hv)

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
