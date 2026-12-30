/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Small
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Algebra.Category.Grp.AB
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Coverings


/-!
# Cohomology of the small fppf site

Restrict the over-site topology along the full inclusion of flat schemes
locally of finite presentation. The identity of the base represents global
sections. Apply `Sheaf.H.equiv₀` with `fppfTerminalIsTerminal` for degree zero.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme

instance : MorphismProperty.IsMultiplicative @LocallyOfFinitePresentation where
  id_mem _ := inferInstance

/-- The two conditions on the structure map of an object of the small site. -/
abbrev fppfProperty : MorphismProperty Scheme.{u} := @Flat ⊓ @LocallyOfFinitePresentation

@[instance] theorem fppfProperty_isStableUnderBaseChange :
    fppfProperty.{u}.IsStableUnderBaseChange :=
  MorphismProperty.IsStableUnderBaseChange.inf

@[instance] theorem fppfProperty_isMultiplicative :
    fppfProperty.{u}.IsMultiplicative :=
  MorphismProperty.IsMultiplicative.inf

@[instance] theorem fppfProperty_containsIdentities : fppfProperty.{u}.ContainsIdentities :=
  fppfProperty_isMultiplicative.toContainsIdentities

@[instance] theorem fppfProperty_isStableUnderComposition :
    fppfProperty.{u}.IsStableUnderComposition :=
  fppfProperty_isMultiplicative.toIsStableUnderComposition

@[instance] theorem fppfProperty_respectsIso : fppfProperty.{u}.RespectsIso := by
  apply MorphismProperty.respectsIso_of_isStableUnderComposition
  intro X Y f iso
  have : IsIso f := iso
  exact ⟨inferInstanceAs (Flat f), inferInstanceAs (LocallyOfFinitePresentation f)⟩

@[instance] theorem fppfProperty_hasPullbacks : fppfProperty.{u}.HasPullbacks :=
  inferInstanceAs (((@Flat ⊓ @LocallyOfFinitePresentation) :
    MorphismProperty Scheme.{u}).HasPullbacks)

instance : fppfPrecoverage.{u}.HasIsos :=
  ⟨fun f => Hom.singleton_mem_fppfPrecoverage f⟩

instance : fppfPrecoverage.{u}.HasPullbacks :=
  inferInstanceAs (Scheme.precoverage fppfProperty.{u}).HasPullbacks

theorem etale_le_fppfProperty : @Etale ≤ fppfProperty.{u} := by
  intro X Y f hf
  have : Etale f := hf
  exact ⟨inferInstanceAs (Flat f), inferInstanceAs (LocallyOfFinitePresentation f)⟩

theorem etaleTopology_le_fppfTopology : etaleTopology.{u} ≤ fppfTopology :=
  Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage

/-- Zariski covers are fppf covers by the intermediate étale topology. -/
theorem zariskiTopology_le_fppfTopology_via_etale : zariskiTopology.{u} ≤ fppfTopology :=
  zariskiTopology_le_etaleTopology.trans etaleTopology_le_fppfTopology

/-- Full subcategory of the slice on fppf structure maps. -/
protected def Fppf (S : Scheme.{u}) : Type (u + 1) :=
  MorphismProperty.Over fppfProperty ⊤ S

instance (S : Scheme.{u}) : Category.{u} S.Fppf := by
  unfold Scheme.Fppf
  infer_instance

namespace Fppf

variable (S : Scheme.{u})

instance (U : S.Fppf) : Flat U.hom := U.prop.1
instance (U : S.Fppf) : LocallyOfFinitePresentation U.hom := U.prop.2

variable {S} in
/-- View a flat, locally finitely presented morphism as an object of the small fppf site. -/
protected noncomputable def mk {X : Scheme.{u}} (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] : S.Fppf :=
  MorphismProperty.Over.mk ⊤ f ⟨‹_›, ‹_›⟩

/-- Forget the flatness and finite-presentation conditions on a scheme over the base. -/
protected def forget : S.Fppf ⥤ Over S := MorphismProperty.Over.forget fppfProperty ⊤ S

instance : (Fppf.forget S).Full :=
  inferInstanceAs (MorphismProperty.Over.forget fppfProperty ⊤ S).Full

instance : (Fppf.forget S).Faithful :=
  inferInstanceAs (MorphismProperty.Over.forget fppfProperty ⊤ S).Faithful

end Fppf

instance (S : Scheme.{u}) :
    (Fppf.forget S).LocallyCoverDense (fppfTopology.over S) :=
  inferInstanceAs <|
    (MorphismProperty.Over.forget fppfProperty ⊤ S).LocallyCoverDense
      (S.overGrothendieckTopology fppfProperty)

/-- Pull back covering sieves from the over-site. -/
def smallFppfTopology (S : Scheme.{u}) : GrothendieckTopology S.Fppf :=
  (Fppf.forget S).restrictedTopology (fppfTopology.over S)

instance (S : Scheme.{u}) :
    (Fppf.forget S).IsCocontinuous (smallFppfTopology S) (fppfTopology.over S) :=
  inferInstanceAs <|
    (MorphismProperty.Over.forget fppfProperty ⊤ S).IsCocontinuous
      ((MorphismProperty.Over.forget fppfProperty ⊤ S).restrictedTopology
        (S.overGrothendieckTopology fppfProperty))
      (S.overGrothendieckTopology fppfProperty)

/-- The identity morphism, as an object of the small fppf site. -/
noncomputable def fppfTerminal (S : Scheme.{u}) : S.Fppf :=
  Fppf.mk (𝟙 S)

/-- The identity morphism is terminal in the small fppf site. -/
noncomputable def fppfTerminalIsTerminal (S : Scheme.{u}) : IsTerminal (fppfTerminal S) :=
  MorphismProperty.Over.mkIdTerminal fppfProperty S

instance (S : Scheme.{u}) : HasTerminal S.Fppf :=
  (fppfTerminalIsTerminal S).hasTerminal

variable (S : Scheme.{u})

instance hasSheafify_smallFppfTopology : HasSheafify (smallFppfTopology S) Ab.{u + 1} :=
  inferInstance

noncomputable instance abelian_sheaf_smallFppfTopology :
    Abelian (Sheaf (smallFppfTopology S) Ab.{u + 1}) :=
  inferInstance


instance isGrothendieckAbelian_sheaf_smallFppfTopology :
    IsGrothendieckAbelian.{u + 1} (Sheaf (smallFppfTopology S) Ab.{u + 1}) := by
  have : EssentiallySmall.{u + 1} S.Fppf := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall (smallFppfTopology S) Ab.{u + 1}

instance hasExt_sheaf_smallFppfTopology :
    HasExt.{u + 1} (Sheaf (smallFppfTopology S) Ab.{u + 1}) :=
  IsGrothendieckAbelian.hasExt _

end AlgebraicGeometry.Scheme
