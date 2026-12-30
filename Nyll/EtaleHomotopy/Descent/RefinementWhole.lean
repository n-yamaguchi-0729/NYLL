/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.WholeMap
public import Nyll.EtaleHomotopy.Site.Cohomology

/-!
# Degree zero on the whole simplicial scheme

Testing on a variable abelian group identifies the zeroth cohomology
of cochains on the whole levels with global sections. The identification
is natural in the étale sheaf.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy

variable {X : SimplicialObject Scheme.{u}} {F G : AbelianSheaf X}

/-- Naturality of the representing equivalence in the test group. -/
theorem wholeCochainsHomEquiv_naturality_left {R S : Ab.{u + 1}} (f : R ⟶ S)
    (g : (constantSheaf (etaleTopology X) _).obj S ⟶ F) :
    wholeCochainsHomEquiv R F ((constantSheaf (etaleTopology X) _).map f ≫ g) =
      f ≫ wholeCochainsHomEquiv S F g := by
  let K := wholeCochains F.obj
  let a := sheafificationAdjunction (etaleTopology X) Ab.{u + 1}
  let P := Functor.const (EtaleOpen X)ᵒᵖ (C := Ab.{u + 1})
  apply (cancel_mono (K.isoHomologyπ₀.inv ≫ K.iCycles 0)).mp
  change Sections.vertexClass F.obj
    (a.homEquiv _ F ((presheafToSheaf (etaleTopology X) _).map (P.map f) ≫ g)) ≫ _ =
    (f ≫ Sections.vertexClass F.obj (a.homEquiv _ F g)) ≫ _
  rw [Category.assoc f, Sections.vertexClass_ι, Sections.vertexClass_ι,
    Adjunction.homEquiv_naturality_left]
  rfl

variable (F)

/-- The map from global sections into the cohomology of the whole levels. -/
def wholeCochainsZeroHom :
    (Sheaf.Γ (etaleTopology X) Ab.{u + 1}).obj F ⟶ (wholeCochains F.obj).homology 0 :=
  wholeCochainsHomEquiv _ F ((constantSheafΓAdj (etaleTopology X) _).counit.app F)

theorem comp_wholeCochainsZeroHom {R : Ab.{u + 1}}
    (a : R ⟶ (Sheaf.Γ (etaleTopology X) Ab.{u + 1}).obj F) :
    a ≫ wholeCochainsZeroHom F =
      wholeCochainsHomEquiv R F (((constantSheafΓAdj (etaleTopology X) _).homEquiv _ F).symm a) :=
  (wholeCochainsHomEquiv_naturality_left a
    ((constantSheafΓAdj (etaleTopology X) _).counit.app F)).symm

instance : IsIso (wholeCochainsZeroHom F) := by
  apply isIso_of_yoneda_map_bijective
  intro R
  let e := ((constantSheafΓAdj (etaleTopology X) _).homEquiv R F).symm.trans
    (wholeCochainsHomEquiv R F)
  have h : (fun a : R ⟶ _ ↦ a ≫ wholeCochainsZeroHom F) = e := funext (comp_wholeCochainsZeroHom F)
  rw [h]
  exact e.bijective

/-- The canonical natural identification of degree zero with global sections. -/
def wholeCochainsZeroIso :
    (Sheaf.Γ (etaleTopology X) Ab.{u + 1}).obj F ≅ (wholeCochains F.obj).homology 0 :=
  asIso (wholeCochainsZeroHom F)

variable {F}

@[reassoc]
theorem wholeCochainsZeroIso_naturality (g : F ⟶ G) :
    (Sheaf.Γ (etaleTopology X) Ab.{u + 1}).map g ≫ (wholeCochainsZeroIso G).hom =
      (wholeCochainsZeroIso F).hom ≫ HomologicalComplex.homologyMap (wholeCochainsMap g) 0 := by
  let a := constantSheafΓAdj (etaleTopology X) Ab.{u + 1}
  refine (comp_wholeCochainsZeroHom G _).trans ?_
  exact (congrArg (wholeCochainsHomEquiv _ G) (a.counit.naturality g)).trans
    (wholeCochainsHomEquiv_naturality (a.counit.app F) g)

end EtaleHomotopy
