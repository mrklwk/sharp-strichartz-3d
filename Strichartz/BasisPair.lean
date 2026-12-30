module

public import Strichartz.BasisPairTensor
import all Strichartz.BasisPairTensor
public import Strichartz.SignPlaneReflection
import all Strichartz.SignPlaneReflection
public import Strichartz.CubeFourier
import all Strichartz.CubeFourier

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# From scalar Parseval identities to the signed plane decomposition

The two-variable sum needed for parity follows from the one-variable sum.
Likewise scalar completeness on the plane gives the line-valued identity
for the projection of an arbitrary three-dimensional input.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Signed
open ProductL2 Line.Fock Projection.Schur

theorem pair_tight {h : ℕ → LineH} (h₁ : Tight h) (q : Row.K) :
    HasSum (fun k : ℕ × ℕ => ‖⟪q,tensor (h k.2) (h k.1)⟫_ℂ‖^2) (‖q‖^2) :=
  (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (h₁.tensor_product h₁ q)

def hermites {a : ℂ} (ha : 0 < a.re) (h : ℕ → LineH)
    (h₀ : h 0 = unitPacket ha 0)
    (h₁ : ∀ w : LineH, HasSum (fun i => ‖⟪w,h i⟫_ℂ‖^2) (‖w‖^2))
    (hp : ∀ i : ℕ, ∀ᵐ x : ℝ, h i (-x) = (-1:ℂ)^i * h i x) : Hermites ha :=
  hermitesOfParity ha h h₀ h₁ (pair_tight h₁) hp

variable {ι κ : Type}

theorem plane_tight {e : ι → LineH} {v : κ → LineH} (he : Tight e) (hv : Tight v) :
    Tight (fun k : ι × κ => Cube.separatedInput (e k.1) (v k.2)) :=
  (he.tensor_product hv).isometry Cube.joinL2

theorem plane_inner (x y u v : LineH) :
    ⟪Cube.separatedInput x u,Cube.separatedInput y v⟫_ℂ = ⟪x,y⟫_ℂ * ⟪u,v⟫_ℂ :=
  (Cube.joinL2.inner_map_map _ _).trans (inner_tensor x y u v)

theorem project_tight {e : ι → PlaneH} (he : Tight e) (G : H) :
    HasSum (fun i => ‖project (e i) G‖^2) (‖G‖^2) := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ LineH
  have hs := (he.tensor_product (basis_tight b)).isometry joinL2 G
  apply hs.prod_fiberwise
  intro i
  exact (basis_tight b (project (e i) G)).congr_fun (fun j => by rw [project_inner]; rfl)

def frame {p : PlaneH} {v : LineH} (e : Mode → PlaneH)
    (h₀ : e (0,0,0) = p) (h₁ : e (0,0,1) = 0) (hs : Tight e)
    (ht : ∀ d, twice d.1 d.2.1 = 2 →
      ⟪p,e d⟫_ℂ = 0 ∧ Velocity p v (separatedInput (e d) v) ∧
        Velocity p v (Complex.I • separatedInput (e d) v)) : Frame p v :=
  ⟨e,h₀,h₁,project_tight hs,ht⟩

end Strichartz.Free.Gauss.Signed
