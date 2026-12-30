module

public import Strichartz.SixPower
import all Strichartz.SixPower

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Swapping the first two particles and contracting the first slot
against a fixed vector. -/
noncomputable section
open MeasureTheory Submodule
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.Six.Pack
open ProductL2
variable (p : Pack)

def flip (x : Plane₂ × Plane₂ × p.α) := (x.2.1,x.1,x.2.2)

theorem preserving : MeasurePreserving p.flip p.more.more.μ p.more.more.μ := by
  have h := measurePreserving_prodAssoc V V p.μ
  have t : MeasurePreserving Prod.swap (V.prod V) (V.prod V) := Measure.measurePreserving_swap
  exact h.comp ((t.prod (MeasurePreserving.id p.μ)).comp (MeasurePreserving.symm _ h))

def exchange : p.more.more.Space →ₗᵢ[ℂ] p.more.more.Space :=
  Lp.compMeasurePreservingₗᵢ ℂ p.flip p.preserving

theorem exchange_ae (F : p.more.more.Space) :
    ∀ᵐ x ∂p.more.more.μ, p.exchange F x = F (p.flip x) :=
  Lp.coeFn_compMeasurePreserving _ _

theorem twice (F : p.more.more.Space) : p.exchange (p.exchange F) = F := by
  apply Lp.ext
  filter_upwards [p.exchange_ae (p.exchange F),
    p.preserving.quasiMeasurePreserving.ae (p.exchange_ae F)] with x hx h
  exact hx.trans h

theorem symmetry (F G : p.more.more.Space) :
    ⟪p.exchange F,G⟫_ℂ = ⟪F,p.exchange G⟫_ℂ := by
  rw [← p.exchange.inner_map_map F (p.exchange G),twice]

theorem triple (a b : PlaneH) (z : p.Space) :
    ∀ᵐ x ∂(V.prod (V.prod p.μ)),
      tensor a (tensor b z) x = a x.1 * (b x.2.1 * z x.2.2) := by
  filter_upwards [tensor_ae a (tensor b z),
    Measure.quasiMeasurePreserving_snd.ae (tensor_ae b z)] with x h h'
  rw [h,h']

theorem permute (a b : PlaneH) (z : p.Space) :
    p.exchange (tensor a (tensor b z)) = tensor b (tensor a z) := by
  apply Lp.ext
  filter_upwards [p.exchange_ae (tensor a (tensor b z)),
    p.preserving.quasiMeasurePreserving.ae (p.triple a b z),p.triple b a z] with x h h' h''
  exact (h.trans h').trans ((mul_left_comm _ _ _).trans h''.symm)

def insert (g : PlaneH) : p.Space →L[ℂ] p.more.Space :=
  (tensorMap V p.μ g).mkContinuous ‖g‖ (fun z => (norm_tensor g z).le)

def contract (g : PlaneH) := (p.insert g).adjoint

theorem contract_test (g : PlaneH) (z : p.Space) (w : p.more.Space) :
    ⟪z,p.contract g w⟫_ℂ = ⟪tensor g z,w⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem contract_tensor (g b : PlaneH) (z : p.Space) :
    p.contract g (tensor b z) = ⟪g,b⟫_ℂ • z := by
  apply ext_inner_left ℂ
  intro x
  rw [contract_test,inner_tensor,inner_smul_right]

theorem exchange_contract (g : PlaneH) (z w : p.more.Space) :
    ⟪tensor g z,p.exchange (tensor g w)⟫_ℂ =
      ⟪p.contract g z,p.contract g w⟫_ℂ := by
  rw [← p.more.contract_test]
  suffices p.more.contract g (p.exchange (tensor g w)) = tensor g (p.contract g w) by
    rw [this]
    exact (ContinuousLinearMap.adjoint_inner_left (p.insert g) (p.contract g w) z).symm
  apply ext_inner_left ℂ
  intro y
  erw [contract_test,← p.symmetry]
  have hz : y ∈ hull (Set.range (fun s : PlaneH × p.Space => tensor s.1 s.2)) := by
    unfold hull
    rw [total V p.μ]
    exact Submodule.mem_top
  refine extend (P := fun u => ⟪p.exchange (tensor g u),tensor g w⟫_ℂ =
    ⟪u,tensor g (p.contract g w)⟫_ℂ) ?_ ?_ ?_ ?_ ?_ hz
  · change IsClosed {u | ⟪p.exchange (p.more.insert g u),tensor g w⟫_ℂ =
      ⟪u,tensor g (p.contract g w)⟫_ℂ}
    have h₁ : Continuous (fun u : p.more.Space =>
        ⟪p.exchange (p.more.insert g u),tensor g w⟫_ℂ) := by fun_prop
    have h₂ : Continuous (fun u : p.more.Space =>
        ⟪u,tensor g (p.contract g w)⟫_ℂ) := by fun_prop
    exact isClosed_eq h₁ h₂
  · rintro _ ⟨⟨a,b⟩,rfl⟩
    rw [p.permute g a b,
      inner_tensor a g (tensor g b) w,
      inner_tensor a g b (p.contract g w),p.contract_test g b w]
  · simp [← tensorMap_apply]
  · intro u v hu hv
    rw [← tensorMap_apply g (u+v),map_add,map_add,inner_add_left,inner_add_left, tensorMap_apply,tensorMap_apply,hu,hv]
  · intro a u hu
    rw [← tensorMap_apply g (a • u),map_smul,map_smul,inner_smul_left,inner_smul_left,tensorMap_apply,hu]

end Strichartz.Free.Stability.Six.Pack
