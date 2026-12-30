/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.RegularPullback

/-!
# Pullback of the abelian right action

The comparison at the constant coefficient cancels at the common
endpoint of the two extensions. This describes the action on the
original abelian cohomology of a geometric fibre.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Stacks.ExtUnitAction

namespace EtaleCohomology.Classical

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (R : Type u) [CommRing R]

/-- Pullback of the class acting on the right agrees with conjugation
of the pullback of its abelian extension. -/
theorem constantAbelianAction_pullback (i : ℕ)
    (x : etaleCohomology X R (regularCoefficient X R) i) :
    constantAbelianAction Y R i
        (etaleConstantCohomologyPullbackMap f R (ModuleCat.of R R) i x) =
      let v := (etaleAbelianPullbackConstantIso f).app (AddCommGrpCat.of R)
      sandwich v.inv ((constantAbelianAction X R i x).mapExactFunctor
        (etaleAbelianPullback f)) v.hom := by
  let M := ModuleCat.of R R
  let P := etalePullback f R
  let Q := etaleAbelianPullback f
  let F := forgetCoefficients.{u + 1, u, u, u} (J := X.smallEtaleTopology) (R := R)
  let G := forgetCoefficients.{u + 1, u, u, u} (J := Y.smallEtaleTopology) (R := R)
  let τ := etalePullbackForgetCoefficientsIso f R
  let t := (etalePullbackConstantIso f R).app M
  let v := (etaleAbelianPullbackConstantIso f).app (AddCommGrpCat.of R)
  let e := (etaleConstantModuleForgetIso X R).app M
  let d := (etaleConstantModuleForgetIso Y R).app M
  have he : τ.hom.app (regularCoefficient X R) ≫ Q.map e.hom ≫ v.hom = G.map t.hom ≫ d.hom := by
    have hh : τ.inv.app (regularCoefficient X R) ≫ G.map t.hom ≫ d.hom = Q.map e.hom ≫ v.hom :=
      etalePullbackForgetCoefficientsIso_constant R f M
    rw [← hh, Iso.hom_inv_id_app_assoc]
  dsimp only [constantAbelianAction]
  rw [pullback_regular_ext f R i x]
  exact (sandwich_mapExactFunctor_square F G P Q τ.hom e t v d he
    ((etaleConstantModuleExtCohomologyEquiv X R (regularCoefficient X R) i).symm x)).symm

end EtaleCohomology.Classical
