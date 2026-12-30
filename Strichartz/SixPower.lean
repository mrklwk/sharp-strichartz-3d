module

public import Strichartz.SixSpan
import all Strichartz.SixSpan

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Gaussian powers on finite products of planes. The projection can be
defined without choosing coordinates for the relative sphere. -/
noncomputable section
open MeasureTheory Submodule
open scoped InnerProductSpace
namespace Strichartz.Free.Stability.Six
open ProductL2
abbrev Phase := Spacetime Plane₂
abbrev V := (volume : Measure Plane₂)
def probe (b : Phase) : PlaneH := (gaussianChar_mem b).toLp _

theorem probe_ae (b : Phase) :
    ∀ᵐ x ∂V, probe b x = gaussianChar b (momentum x) :=
  (gaussianChar_mem b).coeFn_toLp

structure Pack where
  α : Type
  [meas : MeasurableSpace α]
  μ : Measure α
  [sigma : SigmaFinite μ]
  pure : PlaneH → Lp ℂ 2 μ
  moment : α → Phase
  measurable : Measurable moment
  factored : ∀ b, ∀ᵐ x ∂μ, pure (probe b) x = gaussianChar b (moment x)

attribute [instance] Pack.meas Pack.sigma

def base : Pack := ⟨Plane₂,V,id,momentum,
  continuous_momentum.measurable,probe_ae⟩

namespace Pack
variable (p : Pack)

abbrev Space := Lp ℂ 2 p.μ
abbrev more : Pack where
  α := Plane₂ × p.α
  μ := V.prod p.μ
  pure g := tensor g (p.pure g)
  moment x := momentum x.1 + p.moment x.2
  measurable := (continuous_momentum.measurable.comp measurable_fst).add
    (p.measurable.comp measurable_snd)
  factored b := by
    filter_upwards [tensor_ae (probe b) (p.pure (probe b)),
      Measure.quasiMeasurePreserving_fst.ae (probe_ae b),
      Measure.quasiMeasurePreserving_snd.ae (p.factored b)] with x hx h₁ h₂
    rw [hx,h₁,h₂,gaussianChar_add]

def atoms : Set p.Space := Set.range fun b => p.pure (probe b)
def P := (hull p.atoms).starProjection
def projected (g : PlaneH) := p.P (p.pure g)
def mass (g : PlaneH) := ‖p.projected g‖^2

theorem invariant {F : Phase → ℂ} (hf : Measurable F) {u : p.Space}
    (hu : ∀ᵐ x ∂p.μ, u x = F (p.moment x)) : u ∈ hull p.atoms := by
  exact mem_collision_span p.measurable continuous_collisionWeight.measurable
    collisionWeight_pos (fun b => ⟨_,⟨b,rfl⟩,p.factored b⟩) hf hu

theorem atom (b : Phase) : p.pure (probe b) ∈ hull p.atoms := generator ⟨b,rfl⟩
theorem projected_mem (g : PlaneH) : p.projected g ∈ hull p.atoms :=
  starProjection_apply_mem _ _

theorem hit (b : Phase) (g : PlaneH) :
    ⟪p.pure (probe b),p.projected g⟫_ℂ = ⟪p.pure (probe b),p.pure g⟫_ℂ :=
  test_project (p.atom b) _

theorem shrink (g : PlaneH) :
    p.more.P (tensor g (p.projected g)) = p.more.projected g := by
  apply project_eq
  rintro _ ⟨b,rfl⟩
  change ⟪tensor (probe b) (p.pure (probe b)),tensor g (p.projected g)⟫_ℂ =
    ⟪tensor (probe b) (p.pure (probe b)),tensor g (p.pure g)⟫_ℂ
  rw [inner_tensor,inner_tensor,p.hit]

end Pack

def stack : ℕ → Pack
  | 0 => base
  | n+1 => (stack n).more

def C (g : PlaneH) (k : ℕ) := (stack (k-1)).mass g

theorem gram (n : ℕ) (f g : PlaneH) :
    ⟪(stack n).pure f,(stack n).pure g⟫_ℂ = ⟪f,g⟫_ℂ^(n+1) := by
  induction n with
  | zero => rw [pow_one]; rfl
  | succ n ih =>
    change ⟪tensor f ((stack n).pure f),tensor g ((stack n).pure g)⟫_ℂ = _
    rw [inner_tensor,ih,pow_succ' _ (n+1)]

theorem one {g : PlaneH} (hg : ‖g‖ = 1) : C g 1 = 1 := by
  have hm : base.pure g ∈ hull base.atoms :=
    base.invariant (F := fun x => g x.ofLp.1)
      ((Lp.stronglyMeasurable g).measurable.comp (by fun_prop)) (by exact .of_forall fun _ => rfl)
  change ‖(hull base.atoms).starProjection (base.pure g)‖^2 = 1
  rw [starProjection_eq_self_iff.mpr hm]
  change ‖g‖^2 = _
  rw [hg,one_pow]

theorem two {g : PlaneH} (hg : ‖g‖ = 1) : C g 2 = 1-D g := by
  have he : base.more.atoms = gaussianPair Plane₂ := by
    ext u
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨probe b,⟨b,probe_ae b⟩,rfl⟩
    · rintro ⟨f,⟨b,hb⟩,rfl⟩
      have hf : f = probe b := Lp.ext (by filter_upwards [hb,probe_ae b] with x h h' using h.trans h'.symm)
      subst f
      exact ⟨b,rfl⟩
  rw [deficit hg,Smooth.pair_generators_eq,sub_sub_cancel]
  change ‖(hull base.more.atoms).starProjection (tensor g g)‖^2 = _
  rw [he]
  rfl

end Strichartz.Free.Stability.Six
