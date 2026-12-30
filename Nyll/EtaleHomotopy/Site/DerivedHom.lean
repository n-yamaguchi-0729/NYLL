/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.CoupleHom
public import Nyll.EtaleHomotopy.Site.DerivedCouple

/-!
# Naturality of the derived exact couple

The map on the internal terms is the restriction to images. The map
on the pages is induced in homology by the map of complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace ExactCouple

namespace Hom

open HomologicalComplex

noncomputable section

variable {r : ℤ} {C C' : ExactCouple.{u} r} (f : Hom C C') {x y : Grade}

/-- The internal map induced on the image of the preceding internal map. -/
def derivedD (x : Grade) : C.derivedD x →+ C'.derivedD x :=
  ((f.D (lower x)).comp (C.fromDerivedD x)).codRestrict _ (by
    intro a
    obtain ⟨a, rfl⟩ := C.toDerivedD_surjective x a
    exact ⟨f.D x a, (f.comm_i rfl a).symm⟩)

theorem fromDerivedD_derivedD (a : C.derivedD x) :
    C'.fromDerivedD x (f.derivedD x a) = f.D (lower x) (C.fromDerivedD x a) := rfl

theorem derivedD_toDerivedD (a : C.D x) :
    f.derivedD x (C.toDerivedD x a) = C'.toDerivedD x (f.D x a) := by
  apply C'.fromDerivedD_injective
  rw [fromDerivedD_derivedD, from_toDerivedD, from_toDerivedD, f.comm_i]

theorem comm_derivedI (h : lower x = y) (a : C.derivedD x) :
    f.derivedD y (C.derivedI h a) = C'.derivedI h (f.derivedD x a) := by
  obtain ⟨a, rfl⟩ := C.toDerivedD_surjective x a
  rw [derivedI_toDerivedD, derivedD_toDerivedD, derivedD_toDerivedD, derivedI_toDerivedD,
    f.comm_i]

theorem comm_cycles (a : C.page.cycles x) :
    C'.page.iCycles x (cyclesMap f.pageMap x a) = f.E x (C.page.iCycles x a) :=
  ConcreteCategory.congr_hom (cyclesMap_i f.pageMap x) a

theorem comm_liftJ (a : C.D x) :
    cyclesMap f.pageMap x (C.liftJ x a) = C'.liftJ x (f.D x a) := by
  apply (AddCommGrpCat.mono_iff_injective (C'.page.iCycles x)).mp inferInstance
  rw [comm_cycles, iCycles_liftJ, iCycles_liftJ, f.comm_j]

theorem comm_homologyπ (a : C.page.cycles x) :
    homologyMap f.pageMap x (C.page.homologyπ x a) =
      C'.page.homologyπ x (cyclesMap f.pageMap x a) :=
  ConcreteCategory.congr_hom (homologyπ_naturality f.pageMap x) a

theorem comm_derivedJ (a : C.derivedD x) :
    homologyMap f.pageMap x (C.derivedJ x a) = C'.derivedJ x (f.derivedD x a) := by
  obtain ⟨a, rfl⟩ := C.toDerivedD_surjective x a
  rw [derivedJ_toDerivedD, derivedD_toDerivedD, derivedJ_toDerivedD, comm_homologyπ,
    comm_liftJ]

theorem comm_derivedK (h : next (r + 1) x = y) (a : C.page.homology x) :
    f.derivedD y (C.derivedK h a) = C'.derivedK h (homologyMap f.pageMap x a) := by
  obtain ⟨a, rfl⟩ := C.homologyπ_surjective x a
  rw [derivedK_homologyπ, comm_homologyπ, derivedK_homologyπ]
  apply C'.fromDerivedD_injective
  rw [fromDerivedD_derivedD, fromDerivedD_liftK, fromDerivedD_liftK, comm_cycles, f.comm_k]

/-- The induced morphism between the derived couples. -/
def derived : Hom C.derived C'.derived where
  D := f.derivedD
  E x := (homologyMap f.pageMap x).hom
  comm_i := f.comm_derivedI
  comm_j _ := f.comm_derivedJ
  comm_k := f.comm_derivedK

end

end Hom

end ExactCouple

end EtaleHomotopy
