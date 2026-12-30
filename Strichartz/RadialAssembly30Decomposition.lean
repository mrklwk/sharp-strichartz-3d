module

public import Strichartz.RadialAssembly30Box
import all Strichartz.RadialAssembly30Box
public import Strichartz.RadialCovariance30Tensor
import all Strichartz.RadialCovariance30Tensor

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Transport of the actual Schmidt series under tensor-compatible
physical isometries. Chirps, displacements, and free shifts are instances. -/
noncomputable section
set_option maxHeartbeats 1200000
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free

structure ProductSymmetry where
  space : H ≃ₗᵢ[ℂ] H
  plane : PlaneH ≃ₗᵢ[ℂ] PlaneH
  line : LineH ≃ₗᵢ[ℂ] LineH
  tensor : ∀ (g : PlaneH) (v : LineH),
    space (separatedInput g v)=separatedInput (plane g) (line v)

namespace ProductSymmetry

def refl : ProductSymmetry where
  space := LinearIsometryEquiv.refl ℂ H
  plane := LinearIsometryEquiv.refl ℂ PlaneH
  line := LinearIsometryEquiv.refl ℂ LineH
  tensor _ _ := rfl

def trans (a b : ProductSymmetry) : ProductSymmetry where
  space := a.space.trans b.space
  plane := a.plane.trans b.plane
  line := a.line.trans b.line
  tensor g v := by
    change b.space (a.space (separatedInput g v))=separatedInput (b.plane (a.plane g)) (b.line (a.line v))
    rw [a.tensor,b.tensor]

def symm (a : ProductSymmetry) : ProductSymmetry where
  space := a.space.symm
  plane := a.plane.symm
  line := a.line.symm
  tensor g v := by
    apply a.space.injective
    rw [a.space.apply_symm_apply,a.tensor,a.plane.apply_symm_apply,a.line.apply_symm_apply]

def chirp (κ : ℝ) : ProductSymmetry where
  space := RadialCovariance.chirp κ
  plane := RadialCovariance.chirp κ
  line := RadialCovariance.chirp κ
  tensor := RadialCovariance.chirp_tensor κ

def weyl (y p : R3) : ProductSymmetry where
  space := RadialCovariance.weyl y p
  plane := RadialCovariance.weyl y.ofLp.1 p.ofLp.1
  line := RadialCovariance.weyl y.ofLp.2 p.ofLp.2
  tensor := RadialCovariance.weyl_tensor y p

def timeShift (τ : ℝ) : ProductSymmetry where
  space := DimFlow.evolve τ
  plane := DimFlow.evolve τ
  line := DimFlow.evolve τ
  tensor := flow_factor τ

end ProductSymmetry
namespace Decomposition
open Gauss
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

/-- The transformed decomposition belongs to the actual transformed input. -/
def mapSymmetry (S : ProductSymmetry) : Decomposition (S.space F) ι where
  g i := S.plane (d.g i)
  v i := S.line (d.v i)
  a := d.a
  unit := by rw [S.space.norm_map,d.unit]
  plane := d.plane.comp_linearIsometryEquiv S.plane
  line := d.line.comp_linearIsometryEquiv S.line
  positive := d.positive
  leading := d.leading
  mass := d.mass
  expansion := by
    have hs := d.series.map S.space S.space.continuous
    have hs' : HasSum (fun i => (d.a i:ℂ) • separatedInput (S.plane (d.g i)) (S.line (d.v i)))
        (S.space F) := hs.congr_fun fun i => by simp only [Function.comp_apply,map_smul,S.tensor]
    have he := hs'.map joinL2.symm joinL2.symm.continuous
    simpa only [Function.comp_def,map_smul,separatedInput,LinearIsometryEquiv.symm_apply_apply] using he

theorem mapSymmetry_planeHit (S : ProductSymmetry) (p : PlaneH) :
    (d.mapSymmetry S).planeHit (S.plane p)=d.planeHit p := by
  change ‖⟪S.plane (d.g o₁),S.plane p⟫_ℂ‖=‖⟪d.g o₁,p⟫_ℂ‖
  rw [S.plane.inner_map_map]

theorem mapSymmetry_lineHit (S : ProductSymmetry) (p : LineH) :
    (d.mapSymmetry S).lineHit (S.line p)=d.lineHit p := by
  change ‖⟪S.line (d.v o₁),S.line p⟫_ℂ‖=‖⟪d.v o₁,p⟫_ℂ‖
  rw [S.line.inner_map_map]

theorem mapSymmetry_miss (S : ProductSymmetry) (p : LineH) :
    (d.mapSymmetry S).miss (S.line p)=d.miss p := by
  rw [miss,miss,mapSymmetry_lineHit]

theorem mapSymmetry_first (S : ProductSymmetry) : (d.mapSymmetry S).first=d.first := rfl

theorem mapSymmetry_tail (S : ProductSymmetry) : (d.mapSymmetry S).tail=d.tail := rfl

theorem mapSymmetry_t (S : ProductSymmetry) : (d.mapSymmetry S).t=d.t := rfl

theorem mapSymmetry_G (S : ProductSymmetry) : (d.mapSymmetry S).G=S.space d.G :=
  (S.tensor _ _).symm

theorem mapSymmetry_R (S : ProductSymmetry) : (d.mapSymmetry S).R=S.space d.R := by
  rw [R,R,mapSymmetry_tail,mapSymmetry_first,mapSymmetry_G]
  have he (r : ℝ) (u : H) : r • u=(r:ℂ) • u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul r u,Lp.coeFn_smul (r:ℂ) u] with x h₁ h₂
    rw [h₁,h₂,Pi.smul_apply,Pi.smul_apply,Complex.coe_smul]
  have hs (r : ℝ) (u : H) : S.space (r • u)=r • S.space u := by
    rw [he,map_smul,←he]
  symm
  calc
    S.space (d.tail⁻¹ • (F-d.first • d.G)) = d.tail⁻¹ • S.space (F-d.first • d.G) := hs _ _
    _ = d.tail⁻¹ • (S.space F-S.space (d.first • d.G)) :=
      congrArg (fun u : H => d.tail⁻¹ • u) (S.space.map_sub F (d.first • d.G))
    _ = _ := congrArg (fun u : H => d.tail⁻¹ • (S.space F-u)) (hs d.first d.G)

theorem mapSymmetry_bestPlane (S : ProductSymmetry) {a a' : ℂ} {p : PlaneH}
    (hp : d.BestPlane a p) (hw : Width a' (S.plane p))
    (hinv : ∀ {b : ℂ} {q : PlaneH},Width b q → ∃ c : ℂ,Width c (S.plane.symm q)) :
    (d.mapSymmetry S).BestPlane a' (S.plane p) := by
  refine ⟨hw,?_⟩
  intro b q hq
  obtain ⟨c,hc⟩ := hinv hq
  have hh := hp.2 hc
  rw [mapSymmetry_planeHit]
  change ‖⟪S.plane (d.g o₁),q⟫_ℂ‖^2≤d.planeHit p^2
  rw [←S.plane.apply_symm_apply q,S.plane.inner_map_map]
  exact hh

theorem mapSymmetry_bestLine (S : ProductSymmetry) {a a' : ℂ} {p : LineH}
    (hp : d.BestLine a p) (hw : Width a' (S.line p))
    (hinv : ∀ {b : ℂ} {q : LineH},Width b q → ∃ c : ℂ,Width c (S.line.symm q)) :
    (d.mapSymmetry S).BestLine a' (S.line p) := by
  refine ⟨hw,?_,?_⟩
  · change ⟪S.line (d.v o₁),S.line p⟫_ℂ=↑((d.mapSymmetry S).lineHit (S.line p))
    rw [S.line.inner_map_map,mapSymmetry_lineHit]
    exact hp.2.1
  · intro b q hq
    obtain ⟨c,hc⟩ := hinv hq
    have hh := hp.2.2 hc
    rw [mapSymmetry_lineHit]
    change ‖⟪S.line (d.v o₁),q⟫_ℂ‖≤d.lineHit p
    rw [←S.line.apply_symm_apply q,S.line.inner_map_map]
    exact hh

end Decomposition
end Strichartz.Free
