module

public import Strichartz.RadialDensityTransport30Weyl
import all Strichartz.RadialDensityTransport30Weyl
public import Strichartz.RadialAssembly30Transport
import all Strichartz.RadialAssembly30Transport

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The actual decomposition arc densities agree with the transported
physical moments, including the tensor-cube tenth moment. -/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Free
namespace Decomposition
open RadialCovariance
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem P₄_eq_planeFourth (t : ℝ) : d.P₄ t=4*planeFourth (d.g o₁) t := by
  rw [planeFourth,←integral_const_mul,
    ←plane_coord_preserving.integral_comp (MeasurableEquiv.toLp 2 Lens.Plane).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [planeRep_slice (d.g o₁) t] with x hx
  rw [hx]
  ring

theorem P₆_eq_lineSixth (t : ℝ) : d.P₆ t=(2*√3)*lineSixth (d.v o₁) t := by
  rw [lineSixth,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [lineRep_slice (d.v o₁) t] with x hx
  change 2*√3*‖lineRep (d.v o₁) (t,x)‖^4*‖lineRep (d.v o₁) (t,x)‖^2 = _
  rw [hx]
  ring

theorem slice_lineCube_eq_lineTenth (t : ℝ) :
    Extract.slice d.lineCube t=lineTenth (d.v o₁) t := by
  rw [lineCube,Extract.slice_cube]
  unfold Strichartz.mass lineTenth
  congr 1
  apply integral_congr_ae
  filter_upwards [lineRep_slice (d.v o₁) t] with x hx
  rw [hx]

theorem arcPlane_eq_raw (c : TwoArcs.Data) (I : Set ℝ) :
    d.arcPlane c I=TwoArcs.α*2*c.c₁*(c.q₁-c.q₀)*(4*∫t in I,planeFourth (d.g o₁) t) := by
  simp only [arcPlane,d.P₄_eq_planeFourth,integral_const_mul]

theorem arcLine_eq_raw (c : TwoArcs.Data) (I : Set ℝ) :
    d.arcLine c I=TwoArcs.α*(c.q₀⁻¹^2-c.q₁⁻¹^2)*
      (c.c₃*((2*√3)*∫t in Iᶜ,lineSixth (d.v o₁) t)+
       c.c₄*((∫t in Iᶜ,lineTenth (d.v o₁) t)/Lens.constant)) := by
  simp only [arcLine,d.P₆_eq_lineSixth,d.slice_lineCube_eq_lineTenth,
    integral_const_mul,integral_div]

end Decomposition
namespace ProductSymmetry
open RadialCovariance

def chirpArcTransport (κ : ℝ) : (chirp κ).ArcTransport where
  timeSet := transportedSet κ
  measurable := transportedSet_measurable
  plane d c I hI := by
    simp only [d.arcPlane_eq_raw,(d.mapSymmetry (chirp κ)).arcPlane_eq_raw]
    change _*(4*∫t in _,planeFourth (RadialCovariance.chirp κ _) t)=_
    rw [planeFourth_integral_chirp hI]
  line d c I hI := by
    simp only [d.arcLine_eq_raw,(d.mapSymmetry (chirp κ)).arcLine_eq_raw]
    change _*(_*((2*√3)*∫t in _,lineSixth (RadialCovariance.chirp κ _) t)+
      _*((∫t in _,lineTenth (RadialCovariance.chirp κ _) t)/_))=_
    rw [lineSixth_integral_chirp hI.compl,lineTenth_integral_chirp hI.compl,
      setIntegral_congr_set (transportedSet_compl_ae κ _),
      setIntegral_congr_set (transportedSet_compl_ae κ _)]

def weylArcTransport (y p : R3) : (weyl y p).ArcTransport where
  timeSet := id
  measurable := id
  plane d c I hI := by
    simp only [d.arcPlane_eq_raw,(d.mapSymmetry (weyl y p)).arcPlane_eq_raw]
    change _*(4*∫t in _,planeFourth (RadialCovariance.weyl y.ofLp.1 p.ofLp.1 _) t)=_
    simp only [planeFourth_weyl,id_eq]
  line d c I hI := by
    simp only [d.arcLine_eq_raw,(d.mapSymmetry (weyl y p)).arcLine_eq_raw]
    change _*(_*((2*√3)*∫t in _,lineSixth (RadialCovariance.weyl y.ofLp.2 p.ofLp.2 _) t)+
      _*((∫t in _,lineTenth (RadialCovariance.weyl y.ofLp.2 p.ofLp.2 _) t)/_))=_
    simp only [lineSixth_weyl,lineTenth_weyl,id_eq]

theorem shiftedSet_compl (τ : ℝ) (I : Set ℝ) :
    shiftedSet τ Iᶜ=(shiftedSet τ I)ᶜ := by
  simp only [shiftedSet_eq_preimage,preimage_compl]

def timeShiftArcTransport (τ : ℝ) : (timeShift τ).ArcTransport where
  timeSet := shiftedSet τ
  measurable := shiftedSet_measurable
  plane d c I hI := by
    simp only [d.arcPlane_eq_raw,(d.mapSymmetry (timeShift τ)).arcPlane_eq_raw]
    change _*(4*∫t in _,planeFourth (planeFlow τ _) t)=_
    simp only [planeFourth_time,integral_time_shift hI]
  line d c I hI := by
    simp only [d.arcLine_eq_raw,(d.mapSymmetry (timeShift τ)).arcLine_eq_raw]
    change _*(_*((2*√3)*∫t in _,lineSixth (lineFlow τ _) t)+
      _*((∫t in _,lineTenth (lineFlow τ _) t)/_))=_
    simp only [lineSixth_time,lineTenth_time,integral_time_shift hI.compl,shiftedSet_compl]

end ProductSymmetry
end Strichartz.Free
