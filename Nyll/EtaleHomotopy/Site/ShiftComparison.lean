/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.DimensionShift

/-!
# Iterated dimension shifting

Positive cohomology of the cycles of an injective resolution is
canonically identified with higher cohomology of the resolved sheaf.
This identification respects arbitrary lifts of coefficient maps.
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

/-- Iterate the positive-degree connecting isomorphisms, starting at
the `i`-th cycles. -/
def shift : ∀ (i k m : ℕ), k + 1 + i = m →
    ((H T (k + 1)).obj (I.cocomplex.cycles i) ≅ (H T m).obj F)
  | 0, k, _, rfl => (H T (k + 1)).mapIso (augmentation I).symm
  | i + 1, k, m, h => asIso (δ I i (k + 1)) ≪≫ shift i (k + 1) m (by omega)

@[reassoc]
theorem shift_naturality (f : F ⟶ G) (g : I.cocomplex ⟶ J.cocomplex)
    (comm : I.ι.f 0 ≫ g.f 0 = f ≫ J.ι.f 0) (i k m : ℕ) (h : k + 1 + i = m) :
    (H T (k + 1)).map (cyclesMap g i) ≫ (shift J i k m h).hom =
      (shift I i k m h).hom ≫ (H T m).map f := by
  induction i generalizing k with
  | zero =>
    subst m
    change (H T (k + 1)).map _ ≫ (H T (k + 1)).map (augmentation J).inv =
      (H T (k + 1)).map (augmentation I).inv ≫ (H T (k + 1)).map f
    rw [← Functor.map_comp, ← Functor.map_comp, ← cancel_epi ((H T (k + 1)).map
      (augmentation I).hom), ← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id_assoc,
      ← Category.assoc, augmentation_naturality I J f g comm, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  | succ i ih =>
    simp only [shift, Iso.trans_hom, asIso_hom]
    change (H T (k + 1)).map _ ≫ δ J i (k + 1) ≫ _ =
      (δ I i (k + 1) ≫ _) ≫ _
    rw [δ_naturality_assoc, Category.assoc, ih (k + 1)]

end Resolution

end

end EtaleHomotopy
