/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Cech.Extension
public import Nyll.EtaleHomotopy.Hypercover.BaseChange

/-!
# Base change on the Čech index category

A rigid pullback of coverings is obtained by taking vertices after rigid
pullback of their extensions. The extension adjunction implies the universal
property, including factorization over an arbitrary change of bases.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace RC

variable {P : PointFamily.{u}} {X Y Z : SimplicialObject Scheme.{u}}
  [LocallyNoetherianLevels X] [LocallyNoetherianLevels Y] [LocallyNoetherianLevels Z]
  {U : RC P X} {V : RC P Y} {W : RC P Z} {f : X ⟶ Y}

/-- The rigid pullback of a covering. -/
def pull (f : X ⟶ Y) (V : RC P Y) : RC P X :=
  (HRR.pull f V.extend).vertices

/-- The projection of the rigid pullback. -/
def pullMap (f : X ⟶ Y) (V : RC P Y) : (pull f V).OverHom V f :=
  postcomp (HRR.verticesMap (HRR.pullMap f V.extend)) V.extendProj

/-- Factor a rigid map over a composite through a rigid pullback. -/
def pullLift (f : X ⟶ Y) (V : RC P Y) (g : Z ⟶ X) (φ : W.OverHom V (g ≫ f)) :
    W.OverHom (pull f V) g :=
  precomp W.vertexIso.inv (HRR.verticesMap (HRR.pullLift f V.extend g (extendMap φ)))

/-- The refinement of a pullback specified by a morphism over the given map. -/
def toPull (φ : U.OverHom V f) : U ⟶ pull f V :=
  pullLift f V (𝟙 X) (φ.changeBase (Category.id_comp _).symm)

/-- The universal property of the rigid pullback. -/
def pullEquiv (f : X ⟶ Y) (U : RC P X) (V : RC P Y) :
    (U ⟶ pull f V) ≃ U.OverHom V f where
  toFun i := precomp i (pullMap f V)
  invFun := toPull
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- The pullback functor on the Čech categories. -/
def baseChange (P : PointFamily.{u}) (f : X ⟶ Y) : RC P Y ⥤ RC P X :=
  extension P Y ⋙ HRR.baseChange P f ⋙ HRR.vertexFunctor P X

theorem baseChange_obj (f : X ⟶ Y) (V : RC P Y) :
    (baseChange P f).obj V = pull f V := rfl

end RC

end EtaleHomotopy
