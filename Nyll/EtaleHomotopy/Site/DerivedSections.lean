/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.DerivedComparison

/-!
# Computing higher cohomology from degree zero

The comparison with derived functors applies to any natural realization
of zeroth cohomology as a left exact functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

open CategoryTheory.Abelian

noncomputable section

namespace Resolution

variable {D : Type (u + 1)} [Category.{u} D] {T : GrothendieckTopology D}
  [HasSheafify T Ab.{u + 1}] [HasExt.{u + 1} (Sheaf T Ab.{u + 1})]
  [HasInjectiveResolutions (Sheaf T Ab.{u + 1})]
  {L : Sheaf T Ab.{u + 1} ⥤ Ab.{u + 1}} [L.Additive] [PreservesFiniteLimits L]

/-- A left exact realization of zeroth cohomology computes all higher
cohomology by its right derived functors. -/
def derivedOfZero (e : H T 0 ≅ L) (n : ℕ) : H T n ≅ L.rightDerived n := by
  have : PreservesFiniteLimits (H T 0) := preservesFiniteLimits_of_natIso e.symm
  let v : (H T 0).rightDerived n ≅ L.rightDerived n :=
    { hom := NatTrans.rightDerived e.hom n
      inv := NatTrans.rightDerived e.inv n
      hom_inv_id := by rw [← NatTrans.rightDerived_comp, Iso.hom_inv_id, NatTrans.rightDerived_id]
      inv_hom_id := by rw [← NatTrans.rightDerived_comp, Iso.inv_hom_id, NatTrans.rightDerived_id] }
  exact (derivedIso n).symm ≪≫ v

/-- Thus, after choosing any injective resolution, one can compute
cohomology by taking the homology of its termwise image under `L`. -/
def computedBy (e : H T 0 ≅ L) {F : Sheaf T Ab.{u + 1}} (I : InjectiveResolution F)
    (n : ℕ) : (H T n).obj F ≅ (mapped L I.cocomplex).homology n :=
  (derivedOfZero e n).app F ≪≫ I.isoRightDerivedObj L n

end Resolution

end

end EtaleHomotopy
