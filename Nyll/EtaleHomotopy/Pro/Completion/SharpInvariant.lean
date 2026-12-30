/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.SharpUnit

/-!
# Invariants of the pointed pro-homotopy type

A functor on pointed homotopy types that only sees a fixed finite
part of the derived coskeleton tower inverts pro-weak equivalences
after levelwise extension. The bound depends on the invariant, but
is uniform in the pointed simplicial set.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe w t u v s

namespace EtaleHomotopy.Coskeleton

variable {D : Type s} [Category.{v} D] (G : HoPointedSSet.{u} ⥤ D)

/-- The canonical comparison cone, with an invariant applied to every stage. -/
def invariantCone : G ⋙ Functor.const ℕᵒᵖ ⟶
    onHomotopy ⋙ (Functor.whiskeringRight _ _ _).obj G where
  app X :=
    { app k := G.map ((homotopyCone.app X).app k)
      naturality := by
        intro i j a
        have h := (homotopyCone.app X).naturality a
        change 𝟙 X ≫ _ = _ at h
        rw [Category.id_comp] at h
        exact (Category.id_comp _).trans ((congrArg G.map h).trans (G.map_comp _ _)) }
  naturality _ _ f := NatTrans.ext (funext fun k ↦
    (G.map_comp f _).symm.trans ((congrArg G.map
      (NatTrans.congr_app (homotopyCone.naturality f) k)).trans (G.map_comp _ _)))

variable (n : ℕ)
  (h : ∀ (X : PointedSSet.{u}) (k : ℕᵒᵖ), n ≤ k.unop →
    IsIso (G.map (pointedHomotopyType.map (toDerived X k))))

include h in
/-- Checking the concrete maps suffices to control the cone in the localization. -/
theorem isIso_invariantCone (X : HoPointedSSet.{u}) (k : ℕᵒᵖ) :
    IsIso (((invariantCone G).app X).app ((Pro.Tower.tail n).obj k)) := by
  obtain ⟨Y, rfl⟩ := (Localization.Construction.objEquiv pointedWeakEquivalences).surjective X
  rw [Localization.Construction.objEquiv_apply]
  let j := (Pro.Tower.tail n).obj k
  change IsIso (G.map ((homotopyCone.app (pointedHomotopyType.obj Y)).app j))
  erw [homotopyCone_app, G.map_comp]
  exact IsIso.comp_isIso' (h Y j (Nat.le_add_left _ _))
    (G.mapIso ((onHomotopyIso.symm.app Y).app j)).isIso_hom

/-- The levelwise invariant is unchanged by applying sharp first. -/
def invariantIso
    (stable : ∀ (X : PointedSSet.{u}) (k : ℕᵒᵖ), n ≤ k.unop →
      IsIso (G.map (pointedHomotopyType.map (toDerived X k)))) :
    Pro.map.{w, t} G ≅ sharp ⋙ Pro.map G := by
  have := Pro.Tower.isIso_coneMap.{w, t} (invariantCone G) (Pro.Tower.tail n)
    (isIso_invariantCone G n stable)
  exact asIso (Pro.Tower.coneMap (invariantCone G)) ≪≫ Pro.Tower.extendPost _ G

include h in
/-- Any such invariant sends a pro-weak equivalence to an isomorphism of pro-objects. -/
theorem isIso_map_of_weakEquivalence {X Y : Pro.{w, t} HoPointedSSet.{u}} (f : X ⟶ Y)
    (hf : proWeakEquivalences f) : IsIso ((Pro.map G).map f) := by
  have := (proWeakEquivalences_iff f).mp hf
  exact (NatIso.isIso_map_iff (invariantIso G n h) f).mpr
    (inferInstanceAs (IsIso ((Pro.map G).map (sharp.map f))))

end EtaleHomotopy.Coskeleton
