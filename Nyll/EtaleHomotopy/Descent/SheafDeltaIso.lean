/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.DeltaIso
public import Nyll.EtaleHomotopy.Descent.RefinementExt

/-!
# Comparing maps of sheaf cohomology with maps of δ-functors

For an exact functor between sheaf categories, compare the degreewise
cohomology map with the corresponding map of Ext δ-functors one
coefficient sheaf at a time. This avoids converting whole natural
transformations between the two presentations of cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u

namespace EtaleHomotopy.Resolution

variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasSheafify J Ab.{u + 1}] [HasSheafify K Ab.{u + 1}]
  [HasExt.{u + 1} (Sheaf J Ab.{u + 1})] [HasExt.{u + 1} (Sheaf K Ab.{u + 1})]
  (L : Sheaf J Ab.{u + 1} ⥤ Sheaf K Ab.{u + 1}) [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]

variable (f : ∀ n, H J n ⟶ L ⋙ H K n)
  (hδ : ∀ {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact) (n : ℕ),
    (f n).app S.X₃ ≫ AddCommGrpCat.ofHom (Sheaf.H.δ (hS.map_of_exact L) n (n + 1) rfl) =
      AddCommGrpCat.ofHom (Sheaf.H.δ hS n (n + 1) rfl) ≫ (f (n + 1)).app S.X₁)

/-- Assemble a family of maps on cohomology commuting with
the connecting homomorphisms into a morphism of Ext δ-functors. -/
def sheafDeltaMap :
    sheafDelta J ⟶ ModuleSheafCohomology.extDeltaFunctor L
      ((constantSheaf K _).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) where
  app n :=
    { app F := (f n).app F
      naturality _ _ g := (f n).naturality g }
  comm hS n := hδ hS n

/-- A comparison of universal cohomology theories that is invertible
on global sections gives an isomorphism of δ-functors. -/
def sheafDeltaIso [IsIso (f 0)] [(sheafDelta J).IsUniversal]
    [hE : (ModuleSheafCohomology.extDeltaFunctor L
      ((constantSheaf K _).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))).IsUniversal] :
    sheafDelta J ≅ ModuleSheafCohomology.extDeltaFunctor L
      ((constantSheaf K _).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) := by
  have : ∀ F, IsIso (((sheafDeltaMap L f hδ).app 0).app F) :=
    fun F ↦ inferInstanceAs (IsIso ((f 0).app F))
  have := NatIso.isIso_of_isIso_app ((sheafDeltaMap L f hδ).app 0)
  exact deltaIsoOfMap (sheafDeltaMap L f hδ)

/-- Read an isomorphism of Ext δ-functors as a natural isomorphism
of cohomology functors with the prescribed forward map. -/
def sheafDeltaIsoApp
    (e : sheafDelta J ≅ ModuleSheafCohomology.extDeltaFunctor L
      ((constantSheaf K _).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))))
    (n : ℕ) (f : H J n ⟶ L ⋙ H K n)
    (h : ∀ F, (e.hom.app n).app F = f.app F) : H J n ≅ L ⋙ H K n :=
  NatIso.ofComponents (fun F ↦
    { hom := f.app F
      inv := (e.inv.app n).app F
      hom_inv_id := by
        rw [← h]
        exact (deltaIsoApp e n).hom_inv_id_app F
      inv_hom_id := by
        rw [← h]
        exact (deltaIsoApp e n).inv_hom_id_app F }) (fun g ↦ f.naturality g)

end EtaleHomotopy.Resolution
