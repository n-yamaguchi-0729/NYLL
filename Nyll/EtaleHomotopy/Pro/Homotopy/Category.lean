/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Localization.Opposite
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Topology.Homotopy.Equiv

/-!
# The homotopy category of simplicial sets

Following Friedlander, *Étale Homotopy of Simplicial Schemes*, p. 51,
we localize the category of simplicial sets at those maps whose geometric
realization is a homotopy equivalence.
-/

@[expose] public section

open CategoryTheory ContinuousMap

universe u

namespace EtaleHomotopy

/-- Weak equivalences of simplicial sets, tested by geometric realization. -/
def simplicialWeakEquivalences : MorphismProperty SSet.{u} :=
  fun X Y f ↦ ∃ e : (SSet.toTop.obj X) ≃ₕ (SSet.toTop.obj Y),
    e.toFun = (SSet.toTop.map f).hom

/-- An isomorphism induces a homeomorphism on realization, hence is a
weak equivalence. -/
theorem simplicialWeakEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    simplicialWeakEquivalences f :=
  ⟨(TopCat.homeoOfIso (SSet.toTop.mapIso (asIso f))).toHomotopyEquiv, rfl⟩

instance : simplicialWeakEquivalences.{u}.IsMultiplicative where
  id_mem X := simplicialWeakEquivalence_of_isIso (𝟙 X)
  comp_mem f g hf hg := by
    obtain ⟨e, he⟩ := hf
    obtain ⟨e', he'⟩ := hg
    refine ⟨e.trans e', ?_⟩
    change e'.toFun.comp e.toFun = _
    rw [he', he, SSet.toTop.map_comp]
    rfl

/-- Localization of simplicial sets by weak equivalences. -/
abbrev HoSSet := simplicialWeakEquivalences.{u}.Localization

/-- Send a simplicial set to its homotopy type. -/
noncomputable def simplicialHomotopyType : SSet.{u} ⥤ HoSSet.{u} :=
  simplicialWeakEquivalences.Q

instance : simplicialHomotopyType.{u}.IsLocalization simplicialWeakEquivalences :=
  inferInstanceAs (simplicialWeakEquivalences.Q.IsLocalization simplicialWeakEquivalences)

/-- A weak equivalence becomes an isomorphism of homotopy types. -/
theorem isIso_simplicialHomotopyType_map {X Y : SSet.{u}} {f : X ⟶ Y}
    (h : simplicialWeakEquivalences f) : IsIso (simplicialHomotopyType.map f) :=
  simplicialWeakEquivalences.Q_inverts f h

end EtaleHomotopy
