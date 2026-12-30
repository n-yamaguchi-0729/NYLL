/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.ApproximateTransitions
public import Nyll.ModuliOfCurves.Comparison.ApproximateMaps

/-!
# Equivalence on cofiltered systems of models

For a cofiltered category of approximations of each test, the
compatible finite étale schemes form a cover on the entire diagram.
The statement applies to large diagrams as well as small ones.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w v' w'

namespace Approximation

variable {D : Type w} [Category.{v} D] {E : Type w'} [Category.{v'} E]
  {r : D ⥤ Scheme.{u}} {j : E ⥤ D}

variable (A : Cover (j ⋙ r)) [∀ d : D, IsCofiltered (StructuredArrow d j)]

/-- Extend a cartesian cover on the models to the full diagram. -/
def extend : Cover r where
  total :=
    { obj := fun d => (value A d).obj
      map := fun {d e} f => (value A d).along (value A e) f
      map_id := fun d => (value A d).along_id
      map_comp := fun {d e t} f g => (value A d).along_comp (value A e) (value A t) f g }
  proj :=
    { app := fun d => (value A d).proj
      naturality := fun d e f => (value A d).along_proj (value A e) f }
  cartesian := fun {d e} f => (value A d).along_cartesian (value A e) f
  finiteEtale := fun d => (value A d).finite

/-- The identity model on a test already in the smaller diagram. -/
abbrev self (j : E ⥤ D) (e : E) : StructuredArrow (j.obj e) j :=
  StructuredArrow.mk (𝟙 _)

/-- The extension has the original values up to canonical isomorphism. -/
def recover (e : E) : (extend A).total.obj (j.obj e) ≅ A.total.obj e := by
  have h : IsIso (r.map (self j e).hom) := by
    change IsIso (r.map (𝟙 (j.obj e)))
    rw [r.map_id]
    infer_instance
  have hi := ((value A _).atModel (self j e)).property.isIso_fst_of_isIso h
  exact @asIso _ _ _ _ _ hi

theorem recover_over (e : E) :
    (recover A e).hom ≫ A.proj.app e = (extend A).proj.app (j.obj e) := by
  have h := ((value A _).atModel (self j e)).property.w
  change (recover A e).hom ≫ A.proj.app e =
    (extend A).proj.app (j.obj e) ≫ r.map (𝟙 (j.obj e)) at h
  rwa [r.map_id, Category.comp_id] at h

theorem recover_natural {d e : E} (f : d ⟶ e) :
    (extend A).total.map (j.map f) ≫ (recover A e).hom = (recover A d).hom ≫ A.total.map f := by
  let i := (StructuredArrow.map (j.map f)).obj (self j e)
  let a : self j d ⟶ i := StructuredArrow.homMk f (by
    change 𝟙 _ ≫ j.map f = j.map f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])
  exact ((value A (j.obj d)).along_model (value A (j.obj e)) (j.map f) (self j e)).trans
    ((value A (j.obj d)).compatible a).symm

/-- Restricting the extension back to the subdiagram recovers the given cover. -/
def recoverIso : (Cover.restrict r j).obj (extend A) ≅ A :=
  Cover.isoMk (NatIso.ofComponents (recover A) (fun f => recover_natural A f)) (recover_over A)

/-- Equivalence of cartesian finite étale covers by approximation on tests. -/
theorem restrict_equivalence (r : D ⥤ Scheme.{u}) (j : E ⥤ D)
    [∀ d : D, IsCofiltered (StructuredArrow d j)] : (Cover.restrict r j).IsEquivalence := by
  have : ∀ d, IsConnected (StructuredArrow d j) := fun _ => IsCofiltered.isConnected _
  exact
    { faithful := (fullyFaithful r j).faithful
      full := (fullyFaithful r j).full
      essSurj := ⟨fun A => ⟨extend A, ⟨recoverIso A⟩⟩⟩ }

end Approximation

end Nyll.ModuliOfCurves.Comparison
