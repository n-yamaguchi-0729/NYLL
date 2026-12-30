/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Stackification

/-!
# Structural maps before and after stackification

The projection to the base must use the actual point of the underlying
test. Transport along the given equality of functors is part of the
construction. After transport the map on the associated stack restricts
to the original structural map.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory AlgebraicGeometry

universe u v w v' w' v'' w''

section StructuralMap

variable {D : Type w} [Category.{v} D] {E : Type w'} [Category.{v'} E]
  {A : Type w''} [Category.{v''} A] (r : D ⥤ Scheme.{u}) (p : E ⥤ D) (y : A ⥤ E)
  {q : A ⥤ D} (h : y ⋙ p = q) (a : A)
  {Ω : Type u} [Field Ω] (z : Spec (.of Ω) ⟶ r.obj (q.obj a))

/-- Project from a test over the base, retaining the comparison of projections. -/
def projectOver :
    Aut (fiber (p ⋙ r) (y.obj a)
      (imagePoint (r := p ⋙ r) (q := q ⋙ r) y (congrArg (· ⋙ r) h) a z)) →ₜ*
      Aut (fiber r (q.obj a) z) := by
  subst q
  exact map r p (y.obj a) z

theorem projectOver_mapOver (σ : Aut (fiber (q ⋙ r) a z)) :
    projectOver r p y h a z (mapOver (r := p ⋙ r) (q := q ⋙ r) y (congrArg (· ⋙ r) h) a z σ) =
      map r q a z σ := by
  subst q
  exact (map_comp r p y a z σ).symm

end StructuralMap

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {E : Type (u + 1)} [Category.{u + 1} E] {p : E ⥤ BigFppfOver B S hS}
  [p.IsFibered]

local notation "J" => BigFppfOver.topology B S hS
local notation "H" => BigFppfOver.toScheme B S hS

variable (a : E) {Ω : Type u} [Field Ω] (z : Spec (.of Ω) ⟶ (p ⋙ BigFppfOver.toScheme B S hS).obj a)

/-- The map to the fiber group of the base from a point of the associated stack. -/
def associatedProjection :
    Aut (fiber (p.stageThreeProj J ⋙ H) ((p.toStageThree J).obj a)
      (imagePoint _ (associated_over (p := p)) a z)) →ₜ* Aut (fiber H (p.obj a) z) :=
  projectOver H (p.stageThreeProj J) (p.toStageThree J)
    (Functor.toStageThree_comp_stageThreeProj p J) a z

theorem associatedProjection_group (hp : p.IsFiberedInGroupoids) (σ : Aut (fiber (p ⋙ H) a z)) :
    associatedProjection (p := p) a z (associatedGroup hp a z σ) = map H p a z σ := by
  let := restrict_associated hp
  change associatedProjection (p := p) a z
    (mapEquivOver _ (associated_over (p := p)) a z σ) = _
  rw [mapEquivOver_apply]
  exact projectOver_mapOver H (p.stageThreeProj J) (p.toStageThree J)
    (Functor.toStageThree_comp_stageThreeProj p J) a z σ

end Nyll.ModuliOfCurves.Cover
