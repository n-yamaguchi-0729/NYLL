/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportConnectingMap

/-!
# The part of the compact support sequence following the boundary

For an extension of coefficient sheaves the preceding exactness
statement is `Stacks.EtaleCohomology.exact_compactSupportSheafδ`.
Here the image of the same, Frobenius-equivariant boundary is
identified with the kernel of the inclusion in the next degree.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.EtaleCohomology

namespace EtaleCohomology

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] CategoryTheory.Functor.commShiftRightDerivedFunctorPlus
  CategoryTheory.Functor.natTransCommShiftRightDerivedFunctorPlusUnit

variable (Λ : Type) [Ring Λ] {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f))
    (kbar : Type u) [Field kbar] [Algebra k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p]
    (hcard : Fintype.card k = p ^ q)
    {G : ShortComplex (EtaleModules.{u, 0} Λ X)} (hG : G.ShortExact)

include hG hcard

/-- Exactness at cohomology of the subobject, immediately after the boundary. -/
theorem exact_compactSupportSheafδ_map (i i' : ℤ) (hi : i + 1 = i') :
    Function.Exact (compactSupportSheafδ Λ f j kbar p q hcard hG i i' hi).hom
      ((compactSupportSheafCohomology Λ f j kbar i').map G.f).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Λ) 0).homologySequence_exact₁ _
      (compactSupportFrobeniusTriangle_distinguished.{u, 0} Λ f j kbar p q hcard
        (sheafSingleShortComplex_shortExact Λ hG) (plus_single Λ G.X₁) (plus_single Λ G.X₂)
        (plus_single Λ G.X₃)) i i' hi)

/-- Exactness of the two coefficient maps, in arbitrary degree and with
the compactification used for the Frobenius action. -/
theorem exact_compactSupportSheafCohomology_maps (i : ℤ) :
    Function.Exact ((compactSupportSheafCohomology Λ f j kbar i).map G.f).hom
      ((compactSupportSheafCohomology Λ f j kbar i).map G.g).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Λ) 0).homologySequence_exact₂ _
      (compactSupportFrobeniusTriangle_distinguished.{u, 0} Λ f j kbar p q hcard
        (sheafSingleShortComplex_shortExact Λ hG) (plus_single Λ G.X₁) (plus_single Λ G.X₂)
        (plus_single Λ G.X₃)) i)

/-- Vanishing in the next degree gives surjectivity of the map to the
cohomology of the quotient sheaf. -/
theorem surjective_compactSupportSheafCohomology_map (i : ℤ)
    (h : Subsingleton ((compactSupportSheafCohomology Λ f j kbar (i + 1)).obj G.X₁)) :
    Function.Surjective ((compactSupportSheafCohomology Λ f j kbar i).map G.g).hom :=
  fun x => (exact_compactSupportSheafδ Λ f j kbar p q hcard hG i (i + 1) rfl x).mp (h.elim _ _)

end EtaleCohomology
