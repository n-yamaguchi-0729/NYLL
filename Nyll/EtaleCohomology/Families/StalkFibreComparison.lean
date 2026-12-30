/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.StalkDelta
public import Nyll.EtaleCohomology.Families.FibreZero

/-!
# Equivariant stalk comparison for Ext cohomology

The two inputs are the comparison on ordinary sections and the
acyclicity on the fibre of injectives from the total space. This
keeps the comparison natural in all coefficient morphisms, even
when the finite coefficient rings vary.
-/

public noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

private theorem paste_equivariance {C : Type*} [Category* C] {A B D E : C}
    {u : A ⟶ A} {v : B ⟶ B} {w : D ⟶ D} {z : E ⟶ E}
    (a : A ≅ B) (b : B ≅ D) (c : E ≅ D)
    (ha : u ≫ a.hom = a.hom ≫ v) (hb : v ≫ b.hom = b.hom ≫ w)
    (hc : z ≫ c.hom = c.hom ≫ w) :
    u ≫ (a ≪≫ b ≪≫ c.symm).hom = (a ≪≫ b ≪≫ c.symm).hom ≫ z := by
  have hd : w ≫ c.inv = c.inv ≫ z := by
    rw [← cancel_mono c.hom, Category.assoc, Category.assoc, hc, Iso.inv_hom_id,
      Category.comp_id, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, reassoc_of% ha, reassoc_of% hb, hd]

variable {X Y T : Scheme.{u}} (g : X ⟶ Y) (p : T ⟶ X)
    (S : Sheaf Y.smallEtaleTopology Ab.{u + 1} ⥤ Ab.{u + 1})
    [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    (e : smallEtalePushforwardAb g ⋙ S ≅ smallEtalePullbackAb p ⋙
      Sheaf.Γ T.smallEtaleTopology Ab.{u + 1})
    (h : ∀ (I : Sheaf X.smallEtaleTopology Ab.{u + 1}) [Injective I] (n : ℕ),
      Subsingleton (Sheaf.H.{u + 1} ((smallEtalePullbackAb p).obj I) (n + 1)))

include h in
/-- Acyclicity of the pulled-back injectives makes the cohomology
of the fibre a universal δ-functor in the original coefficients. -/
theorem fibreDelta_isUniversal : (fibreDelta p).IsUniversal := by
  refine ModuleSheafCohomology.extDeltaFunctor_isUniversal
    (smallEtalePullbackAb p) (sectionSource T) ?_
  intro I hI n x
  have := h I n
  exact Subsingleton.elim x 0

/-- The original stalk and the Ext cohomology of the fibre agree. -/
def stalkFibreIso (n : ℕ) :
    (smallEtalePushforwardAb g).rightDerived n ⋙ S ≅
      smallEtalePullbackAb p ⋙ extFunctorObj (sectionSource T) n :=
  have := stalkDelta_isUniversal g S
  have := fibreDelta_isUniversal p h
  stalkExtension (stalkDelta g S) (fibreDelta p)
    (stalkDeltaZero g S ≪≫ e ≪≫ (fibreDeltaZero p).symm) n

variable (a : S ⟶ S) (f : T ⟶ T)
    (b : smallEtalePullbackAb p ⋙ smallEtalePullbackAb f ⟶ smallEtalePullbackAb p)
    (he : Functor.whiskerLeft (smallEtalePushforwardAb g) a ≫ e.hom =
      e.hom ≫ fibreSectionAction p f b)

include he in
/-- If the stalk automorphism is given by pullback on ordinary sections,
it is given by the actual Ext pullback on higher cohomology. -/
theorem stalkFibreIso_action (n : ℕ) (F : Sheaf X.smallEtaleTopology Ab.{u + 1}) :
    a.app (((smallEtalePushforwardAb g).rightDerived n).obj F) ≫
        (stalkFibreIso g p S e h n).hom.app F =
      (stalkFibreIso g p S e h n).hom.app F ≫
        AddCommGrpCat.ofHom (etaleCohomologyPullback f (b.app F) n) := by
  have := stalkDelta_isUniversal g S
  have := fibreDelta_isUniversal p h
  have hact := stalkExtension_action (stalkDelta g S) (fibreDelta p)
    (stalkDeltaZero g S ≪≫ e ≪≫ (fibreDeltaZero p).symm)
    (stalkDeltaAction g S a) (fibreDeltaAction p f b)
    (paste_equivariance _ _ _ (stalkDeltaZero_action g S a) he (fibreDeltaZero_action p f b)) n
  exact congrArg (fun t => t.app F) hact

end EtaleCohomology.Families
