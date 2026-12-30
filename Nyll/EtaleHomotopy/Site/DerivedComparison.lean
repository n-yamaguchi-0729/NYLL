/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.ShiftComparison
public import Nyll.EtaleHomotopy.Site.FirstCohomology

/-!
# The comparison of derived sections with Ext

The comparison is a natural isomorphism on the category of sheaves.
It uses the actual resolution maps computing the derived functor and
the naturality of all successive connecting morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

open CategoryTheory.Abelian HomologicalComplex

noncomputable section

namespace Resolution

variable {D : Type (u + 1)} [Category.{u} D] {T : GrothendieckTopology D}
  [HasSheafify T Ab.{u + 1}] [HasExt.{u + 1} (Sheaf T Ab.{u + 1})]
  {F G : Sheaf T Ab.{u + 1}} (I : InjectiveResolution F) (J : InjectiveResolution G)

variable [PreservesFiniteLimits (H T 0)]

/-- Comparison in positive degree between the cohomology of the
termwise sections complex and Ext. -/
def positiveIso (i : ℕ) :
    (mapped (H T 0) I.cocomplex).homology (i + 1) ≅ (H T (i + 1)).obj F :=
  firstIso I i ≪≫ shift I i 0 (i + 1) (by omega)

theorem positiveIso_naturality (f : F ⟶ G) (g : I.cocomplex ⟶ J.cocomplex)
    (comm : I.ι.f 0 ≫ g.f 0 = f ≫ J.ι.f 0) (i : ℕ) :
    homologyMap (((H T 0).mapHomologicalComplex (.up ℕ)).map g) (i + 1) ≫
      (positiveIso J i).hom = (positiveIso I i).hom ≫ (H T (i + 1)).map f := by
  unfold positiveIso
  rw [Iso.trans_hom, Iso.trans_hom, firstIso_naturality_assoc,
    shift_naturality I J f g comm i 0, Category.assoc]

variable [HasInjectiveResolutions (Sheaf T Ab.{u + 1})]

/-- Right derived sections agree naturally with the Ext groups. -/
def derivedIso : ∀ n : ℕ, (H T 0).rightDerived n ≅ H T n
  | 0 => (H T 0).rightDerivedZeroIsoSelf
  | i + 1 => NatIso.ofComponents (fun F ↦
      (injectiveResolution F).isoRightDerivedObj (H T 0) (i + 1) ≪≫
        positiveIso (injectiveResolution F) i) (by
    intro F G f
    let I := injectiveResolution F
    let J := injectiveResolution G
    let g := InjectiveResolution.desc f J I
    have h := InjectiveResolution.desc_commutes_zero f J I
    rw [Iso.trans_hom, Iso.trans_hom,
      InjectiveResolution.isoRightDerivedObj_hom_naturality_assoc f I J g h,
      Category.assoc]
    exact congrArg ((I.isoRightDerivedObj (H T 0) (i + 1)).hom ≫ ·)
      (positiveIso_naturality I J f g h i))

end Resolution

end

end EtaleHomotopy
