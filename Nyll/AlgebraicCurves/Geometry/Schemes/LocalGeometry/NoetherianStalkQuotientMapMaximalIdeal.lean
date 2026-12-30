/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Localization.Submodule
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.RingHom.EssFiniteType
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.FibreStalk
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Fibre

/-!
# Scheme is Noetherian Ring stalk quotient map maximal Ideal of locally Of Finite Type
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Scheme_isNoetherianRing_stalk_quotient_map_maximalIdeal_of_locallyOfFiniteType

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace FibreNoethAux

theorem isNoetherianRing_of_essFiniteType (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.EssFiniteType R S] [IsNoetherianRing R] : IsNoetherianRing S := by
  exact Algebra.EssFiniteType.isNoetherianRing R S

theorem essFiniteType_toStalk (A : Type) [CommRing A] (p : PrimeSpectrum A) :
    (StructureSheaf.toStalk A p).hom.EssFiniteType := by
  exact (RingHom.essFiniteType_algebraMap).mpr
    (Algebra.EssFiniteType.of_isLocalization
      ((Spec.structureSheaf A).presheaf.stalk p) p.asIdeal.primeCompl)

theorem const_eq_comp (A : Type) [CommRing A]
    (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of A)) (x : X) :
    (X.presheaf.germ ⊤ x trivial).hom.comp (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of
      A)).inv.hom) =
      (f.stalkMap x).hom.comp (StructureSheaf.toStalk A (f.base x)).hom := by
  let i := (Scheme.ΓSpecIso (CommRingCat.of A)).inv
  have naturality : (Spec (CommRingCat.of A)).presheaf.germ ⊤ (f.base x) trivial ≫
      f.stalkMap x = f.appTop ≫ X.presheaf.germ ⊤ x trivial :=
    Scheme.Hom.germ_stalkMap f ⊤ x trivial
  change (i ≫ (f.appTop ≫ X.presheaf.germ ⊤ x trivial)).hom =
    (StructureSheaf.toStalk A (f.base x) ≫ f.stalkMap x).hom
  apply congrArg CommRingCat.Hom.hom
  rw [← naturality, ← Category.assoc]
  rfl

theorem essFiniteType_const (A : Type) [CommRing A]
    (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of A)) [LocallyOfFiniteType f] (x : X) :
    ((X.presheaf.germ ⊤ x trivial).hom.comp
      (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom)).EssFiniteType := by
  exact (const_eq_comp A X f x).symm ▸
    (RingHom.EssFiniteType.comp (essFiniteType_toStalk A (f.base x))
      (LocallyOfFiniteType.stalkMap f x))

end FibreNoethAux

end Scheme_isNoetherianRing_stalk_quotient_map_maximalIdeal_of_locallyOfFiniteType
end AlgebraicCurves.Geometry.Schemes.Proofs

namespace AlgebraicGeometry.Scheme

open AlgebraicGeometry CategoryTheory IsLocalRing in
theorem isNoetherianRing_stalk_quotient_map_maximalIdeal_of_locallyOfFiniteType
    (A : Type) [CommRing A] [IsLocalRing A]
    (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of A)) [LocallyOfFiniteType f]
    (x : X) (_hx : f.base x = closedPoint A) :
    IsNoetherianRing
      ((X.presheaf.stalk x) ⧸ Ideal.map
        ((X.presheaf.germ ⊤ x trivial).hom.comp (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of
          A)).inv.hom))
        (maximalIdeal A)) := by
  let B := CommRingCat.of A
  have scalarIso (y : Spec B) (hy : y = closedPoint A) :
      ∃ e : B ≅ (Spec B).presheaf.stalk y,
        (Scheme.ΓSpecIso B).inv ≫ (Spec B).presheaf.germ ⊤ y trivial = e.hom := by
    subst y
    refine ⟨(AlgebraicGeometry.stalkClosedPointIso B).symm, ?_⟩
    rw [← AlgebraicGeometry.ΓSpecIso_hom_stalkClosedPointIso_inv, Iso.inv_hom_id_assoc]
    rfl
  obtain ⟨e, he⟩ := scalarIso (f x) _hx
  have hcomp :
      (X.presheaf.germ ⊤ x trivial).hom.comp
        (f.appTop.hom.comp (Scheme.ΓSpecIso B).inv.hom) = (f.stalkMap x).hom.comp e.hom.hom := by
    change ((Scheme.ΓSpecIso B).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x trivial).hom =
      (e.hom ≫ f.stalkMap x).hom
    have naturality : (Spec B).presheaf.germ ⊤ (f x) trivial ≫ f.stalkMap x =
          f.appTop ≫ X.presheaf.germ ⊤ x trivial :=
        Scheme.Hom.germ_stalkMap f ⊤ x trivial
    rw [← naturality, ← Category.assoc, he]
  rw [hcomp, ← Ideal.map_map]
  rw [show (maximalIdeal A).map e.hom.hom = maximalIdeal ((Spec B).presheaf.stalk (f x))
      from IsLocalRing.map_ringEquiv_maximalIdeal e.commRingCatIsoToRingEquiv]
  have : IsLocallyNoetherian (f.fiber (f x)) :=
    isLocallyNoetherian_fiber_of_locallyOfFiniteType f (f x)
  exact isNoetherianRing_of_ringEquiv _ (quotientStalkEquivFiberStalk f x).symm
end AlgebraicGeometry.Scheme
end ProofImplementation
