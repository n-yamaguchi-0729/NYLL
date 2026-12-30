/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.FreeAction

/-!
# Two commuting actions on the underlying fiber of a G-object

The automorphisms coming from the base commute with every group arrow
by naturality. Restricting to objects with trivial action recovers the
base automorphism. This identifies the arithmetic projection independently
of the calculation of the full group.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.FiniteActions

open CategoryTheory CategoryTheory.PreGaloisCategory

universe u v w

variable (G : Type u) [Group G] {C : Type w} [Category.{v} C]
  (F : C ⥤ FintypeCat.{u})

/-- Take the ordinary fiber of the underlying object of a G-object. -/
abbrev diagramFiber :=
  (evaluation (SingleObj G) C).obj (SingleObj.star G) ⋙ F

/-- Apply the group arrow on every G-object. -/
def groupAction : G →* Aut (diagramFiber G F) where
  toFun g := Aut.of (Functor.isoWhiskerRight
    ((evaluation (SingleObj G) C).mapIso
      (asIso (show SingleObj.star G ⟶ SingleObj.star G from g))) F)
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    apply NatTrans.ext
    funext X
    exact (X ⋙ F).map_id (SingleObj.star G)
  map_mul' g h := by
    apply Aut.ext
    apply Iso.ext
    apply NatTrans.ext
    funext X
    exact (X ⋙ F).map_comp (show SingleObj.star G ⟶ SingleObj.star G from h) g

/-- The second factor acts on each underlying fiber. -/
def baseAction : Aut F →ₜ* Aut (diagramFiber G F) :=
  autHomOfCompIso ((evaluation (SingleObj G) C).obj (SingleObj.star G)) (Iso.refl _)

/-- Restriction to trivial G-objects reads the automorphism on the base. -/
def baseRestriction : Aut (diagramFiber G F) →ₜ* Aut F :=
  autHomOfCompIso (Functor.const (SingleObj G)) (Iso.refl _)

theorem baseAction_app (σ : Aut F) (X : SingleObj G ⥤ C) :
    (baseAction G F σ).asIso.hom.app X = σ.asIso.hom.app (X.obj (SingleObj.star G)) := by
  change 𝟙 _ ≫ σ.asIso.hom.app (X.obj (SingleObj.star G)) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

theorem baseRestriction_app (σ : Aut (diagramFiber G F)) (A : C) :
    (baseRestriction G F σ).asIso.hom.app A =
      σ.asIso.hom.app ((Functor.const (SingleObj G)).obj A) := by
  change 𝟙 _ ≫ σ.asIso.hom.app ((Functor.const (SingleObj G)).obj A) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

theorem actions_commute (g : G) (σ : Aut F) :
    Commute (groupAction G F g) (baseAction G F σ) := by
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext X
  change (baseAction G F σ).asIso.hom.app X ≫ F.map (X.map g) =
    F.map (X.map g) ≫ (baseAction G F σ).asIso.hom.app X
  rw [baseAction_app]
  exact (σ.asIso.hom.naturality (X.map g)).symm

/-- The two actions give a homomorphism from the direct product. -/
def productAction : G × Aut F →* Aut (diagramFiber G F) where
  toFun x := groupAction G F x.1 * baseAction G F x.2
  map_one' := by
    change groupAction G F 1 * baseAction G F 1 = _
    rw [map_one, map_one, one_mul]
  map_mul' x y := by
    change groupAction G F (x.1 * y.1) * baseAction G F (x.2 * y.2) = _
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc _ (baseAction G F x.2),
      (actions_commute G F y.1 x.2).eq, mul_assoc, mul_assoc]

theorem productAction_app (g : G) (σ : Aut F) (X : SingleObj G ⥤ C) :
    (productAction G F (g, σ)).asIso.hom.app X =
      σ.asIso.hom.app (X.obj (SingleObj.star G)) ≫ F.map (X.map g) := by
  change (baseAction G F σ).asIso.hom.app X ≫ F.map (X.map g) = _
  rw [baseAction_app]

theorem baseRestriction_product (g : G) (σ : Aut F) :
    baseRestriction G F (productAction G F (g, σ)) = σ := by
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext A
  rw [baseRestriction_app, productAction_app]
  change σ.asIso.hom.app A ≫ F.map (𝟙 A) = _
  rw [F.map_id, Category.comp_id]

end Nyll.ModuliOfCurves.FiniteActions
