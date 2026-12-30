/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Stacks.FundamentalGroup
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Geometric fiber groups of pointed moduli

An object of the category of tests for the product with a scheme `S`
consists of a test `A` and a morphism from its underlying scheme to `S`.
Thus the same cartesian-cover construction works over an arbitrary base
scheme, in particular over the spectrum of an algebraically closed field.
Both changing the ground field and forgetting markings act by restriction.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves

open CategoryTheory AlgebraicGeometry

universe u w v w' v'

namespace Cover

variable {D : Type w} [Category.{v} D] (r : D ⥤ Scheme.{u})
  {E : Type w'} [Category.{v'} E] (j : E ⥤ D)
  (S : Scheme.{u}) {Ω : Type u} [Field Ω]

/-- The test diagram of the product with `S`, carrying the map to `S` as part of every test. -/
abbrev overBase : CostructuredArrow r S ⥤ Scheme.{u} :=
  CostructuredArrow.proj r S ⋙ r

/-- From the group of the product to the original group. -/
def toOriginal (a : CostructuredArrow r S) (z : Spec (.of Ω) ⟶ r.obj a.left) :
    Aut (fiber (overBase r S) a z) →ₜ* Aut (fiber r a.left z) :=
  map r (CostructuredArrow.proj r S) a z

/-- A map of base schemes induces a continuous homomorphism of fiber groups. -/
def changeBase {T : Scheme.{u}} (p : S ⟶ T)
    (a : CostructuredArrow r S) (z : Spec (.of Ω) ⟶ r.obj a.left) :
    Aut (fiber (overBase r S) a z) →ₜ*
      Aut (fiber (overBase r T) ((CostructuredArrow.map p).obj a) z) :=
  map (overBase r T) (CostructuredArrow.map p) a z

theorem changeBase_toOriginal {T : Scheme.{u}} (p : S ⟶ T)
    (a : CostructuredArrow r S) (z : Spec (.of Ω) ⟶ r.obj a.left)
    (σ : Aut (fiber (overBase r S) a z)) :
    toOriginal r T ((CostructuredArrow.map p).obj a) z (changeBase r S p a z σ) =
      toOriginal r S a z σ :=
  (map_comp r (CostructuredArrow.proj r T) (CostructuredArrow.map p) a z σ).symm

/-- The map of groups induced by a functor over schemes after base change. -/
def mapBase (a : CostructuredArrow (j ⋙ r) S) (z : Spec (.of Ω) ⟶ r.obj (j.obj a.left)) :
    Aut (fiber (overBase (j ⋙ r) S) a z) →ₜ*
      Aut (fiber (overBase r S) ((CostructuredArrow.pre j r S).obj a) z) :=
  map (overBase r S) (CostructuredArrow.pre j r S) a z

theorem mapBase_toOriginal (a : CostructuredArrow (j ⋙ r) S)
    (z : Spec (.of Ω) ⟶ r.obj (j.obj a.left))
    (σ : Aut (fiber (overBase (j ⋙ r) S) a z)) :
    toOriginal r S ((CostructuredArrow.pre j r S).obj a) z (mapBase r j S a z σ) =
      map r j a.left z (toOriginal (j ⋙ r) S a z σ) :=
  (map_comp r (CostructuredArrow.proj r S) (CostructuredArrow.pre j r S) a z σ).symm.trans
    (map_comp r j (CostructuredArrow.proj (j ⋙ r) S) a z σ)

theorem mapBase_changeBase {T : Scheme.{u}} (p : S ⟶ T)
    (a : CostructuredArrow (j ⋙ r) S) (z : Spec (.of Ω) ⟶ r.obj (j.obj a.left))
    (σ : Aut (fiber (overBase (j ⋙ r) S) a z)) :
    changeBase r S p ((CostructuredArrow.pre j r S).obj a) z (mapBase r j S a z σ) =
      mapBase r j T ((CostructuredArrow.map p).obj a) z (changeBase (j ⋙ r) S p a z σ) :=
  (map_comp (overBase r T) (CostructuredArrow.map p) (CostructuredArrow.pre j r S)
    a z σ).symm.trans
    (map_comp (overBase r T) (CostructuredArrow.pre j r T) (CostructuredArrow.map p) a z σ)

end Cover

open StackCovers

variable (B : BigFppfSite.{u}) (hZ : B.Contains integerBase) (g n : ℕ)
  (k : Type u) [Field k]

/-- Tests for the base change of the moduli of smooth pointed curves to `k`. -/
abbrev testsOver := CostructuredArrow (base (Mgn B hZ g n)) (Spec (.of k))

/-- Finite étale covers of the stack of pointed curves after base change to `k`. -/
abbrev coversOver := Cover (Cover.overBase (base (Mgn B hZ g n)) (Spec (.of k)))

variable {Ω : Type u} [Field Ω]

/-- The fiber on the stack over `k`, evaluated at a geometric point of a test.
For algebraically closed `k` its automorphism group is geometric. -/
abbrev fiberOver (a : testsOver B hZ g n k)
    (z : Spec (.of Ω) ⟶ (base (Mgn B hZ g n)).obj a.left) :
    coversOver B hZ g n k ⥤ FintypeCat.{u} :=
  Cover.fiber (Cover.overBase (base (Mgn B hZ g n)) (Spec (.of k))) a z

local notation "Y" => Mgn B hZ g (n + 1)
local notation "X" => Mgn B hZ g n
local notation "j" => CatFiberedInGroupoids.homFunctor (forgetLast B hZ g n)

/-- The last-point forgetful map at the level of tests over `k`. -/
abbrev forgetLastOver : testsOver B hZ g (n + 1) k ⥤ testsOver B hZ g n k :=
  CostructuredArrow.pre j (base X) (Spec (.of k))

/-- The homomorphism induced by forgetting one marked point after base change. -/
def forgetLastOverHom (a : testsOver B hZ g (n + 1) k)
    (z : Spec (.of Ω) ⟶ (base Y).obj a.left) :
    Aut (fiberOver B hZ g (n + 1) k a z) →ₜ*
      Aut (fiberOver B hZ g n k ((forgetLastOver B hZ g n k).obj a) z) :=
  Cover.mapBase (base X) j (Spec (.of k)) a z

theorem forgetLastOver_toOriginal (a : testsOver B hZ g (n + 1) k)
    (z : Spec (.of Ω) ⟶ (base Y).obj a.left)
    (σ : Aut (fiberOver B hZ g (n + 1) k a z)) :
    Cover.toOriginal (base X) (Spec (.of k)) ((forgetLastOver B hZ g n k).obj a) z
        (forgetLastOverHom B hZ g n k a z σ) =
      forgetLastHom B hZ g n a.left z (Cover.toOriginal (base Y) (Spec (.of k)) a z σ) :=
  Cover.mapBase_toOriginal (base X) j (Spec (.of k)) a z σ

end Nyll.ModuliOfCurves
