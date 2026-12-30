/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Configuration.Family
public import Nyll.ModuliOfCurves.Configuration.Size
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf
public import StacksFrontier.CategoryTheory.FiberedCategory.PresheafElementsEquivalence

/-!
# The configuration scheme represents markings over the big fppf site

For a cartesian scheme family on the category of test schemes over S,
take its value at the identity of S. The corresponding configuration
scheme still lies in the chosen big site and represents the markings
on every test scheme, naturally in the test. No sheaf or descent
hypothesis on the markings enters the construction.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Family

open CategoryTheory AlgebraicGeometry Configuration
open CategoryTheory.PresheafOfCategories (PointwiseEquiv)

universe u v

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Site

/-- Include the test schemes in the ordinary category of schemes over S. -/
abbrev toOver (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    BigFppfOver B S hS ⥤ Over S :=
  Over.post B.inclusion

/-- The inclusion identifies the morphism sets in the two slices. -/
def toOverFullyFaithful (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    (toOver B S hS).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful (Over.post (X := B.obj hS) B.inclusion)

/-- An ordinary scheme over S satisfying the size bound defines a test object. -/
abbrev onSite (X : Over S) (hS : B.Contains S) (hX : B.Contains X.left) :
    BigFppfOver B S hS :=
  Over.mk (show B.obj hX ⟶ B.obj hS from ⟨X.hom⟩)

/-- The canonical morphism to the identity test scheme, with its specified base map. -/
def toIdentity (T : BigFppfOver B S hS) : T ⟶ Over.mk (𝟙 (B.obj hS)) :=
  Over.homMk T.hom (Category.comp_id _)

end Site

variable (F : Family (BigFppfOver.toScheme B S hS))

/-- The scheme over S obtained by evaluating the family at the identity. -/
abbrev atIdentity : Over S := Over.mk (F.proj.app (Over.mk (𝟙 (B.obj hS))))

variable [IsSeparated F.atIdentity.hom] (ι : Type v) [Finite ι]

/-- Ordered disjoint sections over T correspond to maps into the configuration
scheme of the original family over S. -/
def classify (T : BigFppfOver B S hS) :
    Marked (F.proj.app T) ι ≃ ((toOver B S hS).obj T ⟶ space F.atIdentity ι) :=
  (markedEquiv (F.cartesian (toIdentity T)) ι).trans
    (tupleEquiv ((toOver B S hS).obj T) F.atIdentity ι).symm

theorem classify_eval (T : BigFppfOver B S hS) (s : Marked (F.proj.app T) ι) (j : ι) :
    (F.classify ι T s ≫ eval F.atIdentity ι j).left =
      (s.val j).left ≫ F.total.map (toIdentity T) := by
  exact congrArg (fun a => a.left)
    (lift_eval (markedEquiv (F.cartesian (toIdentity T)) ι s) j)

theorem classify_natural {T U : BigFppfOver B S hS} (g : T ⟶ U)
    (s : Marked (F.proj.app U) ι) :
    F.classify ι T (pullMarked (F.cartesian g) s) =
      (toOver B S hS).map g ≫ F.classify ι U s := by
  apply Configuration.hom_ext
  intro j
  rw [Category.assoc]
  ext1
  rw [classify_eval, Over.comp_left, classify_eval]
  have he : toIdentity T = g ≫ toIdentity U := Over.mkIdTerminal.hom_ext _ _
  rw [he, F.total.map_comp, ← Category.assoc, pullMarked_comp, Category.assoc]
  rfl

variable (hX : B.Contains F.atIdentity.left)

/-- The representing scheme as an object of the same fppf site. -/
abbrev configurationObject : BigFppfOver B S hS :=
  onSite (space F.atIdentity ι) hS (size_lt F.atIdentity hS hX ι)

/-- Include the cutoff in the representability result. -/
def represented :
    PointwiseEquiv (F.markings ι) (yoneda.obj (F.configurationObject ι hX)) where
  equiv T := (F.classify ι T.unop).trans
    ((toOverFullyFaithful B S hS).homEquiv (X := T.unop)
      (Y := F.configurationObject ι hX)).symm
  naturality {U V} g s := by
    let H := toOver B S hS
    let X := F.configurationObject ι hX
    let e (T : BigFppfOver B S hS) : (T ⟶ X) ≃ (H.obj T ⟶ H.obj X) :=
      (toOverFullyFaithful B S hS).homEquiv
    change (e V.unop).symm (F.classify ι V.unop (pullMarked (F.cartesian g.unop) s)) =
      g.unop ≫ (e U.unop).symm (F.classify ι U.unop s)
    apply (e V.unop).injective
    rw [Equiv.apply_symm_apply]
    refine (F.classify_natural ι g.unop s).trans ?_
    exact (congrArg (H.map g.unop ≫ ·)
      ((e U.unop).apply_symm_apply (F.classify ι U.unop s)).symm).trans
      (H.map_comp g.unop ((e U.unop).symm (F.classify ι U.unop s))).symm

end Nyll.ModuliOfCurves.Family
