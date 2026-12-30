/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.SiteFlat
public import Nyll.EtaleHomotopy.Site.SiteAdjunction
public import Nyll.EtaleHomotopy.Site.LeftExtensionExact

/-!
# Exactness of inverse image for diagrams of schemes

Evaluate the left Kan extension by filtered colimits over the
neighborhoods of étale opens, using the universe of the actual
étale category of the diagram. Sheafification preserves finite limits.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {ι : Type} [SmallCategory ι]

open CategoryTheory.Limits

noncomputable section

variable (A : Type*) [Category* A] [Abelian A] [HasColimitsOfSize.{u, u + 1} A]
  [AB5OfSize.{u, u + 1} A]

/-- Left Kan extension between presheaf categories on large sites preserves
finite limits for flat site functors and AB5 coefficients. -/
theorem lan_preservesFiniteLimits_of_flat {B C : Type (u + 1)} [Category.{u} B]
    [Category.{u} C] (G : B ⥤ C) [RepresentablyFlat G] :
    PreservesFiniteLimits (G.op.lan : (Bᵒᵖ ⥤ A) ⥤ Cᵒᵖ ⥤ A) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation (G.op.lan : (Bᵒᵖ ⥤ A) ⥤ Cᵒᵖ ⥤ A) J
  intro U
  have : IsFiltered (CostructuredArrow G.op U) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence G U.unop)
  exact preservesLimitsOfShape_of_natIso (lanEvaluationIso G.op A U).symm

variable {X Y : ι ⥤ Scheme.{u}} (f : Y ⟶ X)
  [HasSheafify (etaleTopology X) A] [HasSheafify (etaleTopology Y) A]

instance : PreservesFiniteLimits (sitePullback f A) := by
  have := lan_preservesFiniteLimits_of_flat A (siteMap f)
  unfold sitePullback
  infer_instance

instance : (sitePullback f A).Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (sitePullback f A)
  exact Functor.additive_of_preservesBinaryBiproducts _

instance : (sitePushforward f A).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (siteAdjunction f A)

end

end EtaleHomotopy
