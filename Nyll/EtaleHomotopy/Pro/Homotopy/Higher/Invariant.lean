/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Singular

/-!
# Invariants of the derived tower computed after singular realization

It suffices that the ordinary coskeleton units on singular realizations
induce isomorphisms from some stage on. This criterion does not make
any assumption about the maps induced by the realization units.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe w t u v s

namespace EtaleHomotopy.Coskeleton

variable {D : Type s} [Category.{v} D] (G : HoPointedSSet.{u} ⥤ D)

/-- Apply an invariant to the cone from the singular realization. -/
def singularInvariantCone : (singularType ⋙ G) ⋙ Functor.const ℕᵒᵖ ⟶
    onHomotopy ⋙ (Functor.whiskeringRight _ _ _).obj G where
  app X :=
    { app k := G.map ((singularCone.app X).app k)
      naturality := by
        intro i j a
        have h := (singularCone.app X).naturality a
        change 𝟙 (singularType.obj X) ≫ _ = _ at h
        rw [Category.id_comp] at h
        exact (Category.id_comp _).trans ((congrArg G.map h).trans (G.map_comp _ _)) }
  naturality _ _ f := NatTrans.ext (funext fun k ↦
    (G.map_comp (singularType.map f) _).symm.trans ((congrArg G.map
      (NatTrans.congr_app (singularCone.naturality f) k)).trans (G.map_comp _ _)))

variable (n : ℕ)

/-- Stability on the ordinary units after singular realization. -/
def StableOnSingular : Prop :=
  ∀ (X : PointedSSet.{u}) (k : ℕᵒᵖ), n ≤ k.unop →
    IsIso (G.map (pointedHomotopyType.map
      ((pointedUnit (k.unop + 1)).app (singularRealization.obj X))))

variable {G n} (h : StableOnSingular G n)

include h in
/-- The cone is levelwise invertible on the tail. -/
theorem isIso_singularInvariantCone (X : HoPointedSSet.{u}) (k : ℕᵒᵖ) :
    IsIso (((singularInvariantCone G).app X).app ((Pro.Tower.tail n).obj k)) := by
  obtain ⟨Y, rfl⟩ := (Localization.Construction.objEquiv pointedWeakEquivalences).surjective X
  rw [Localization.Construction.objEquiv_apply]
  let j := (Pro.Tower.tail n).obj k
  change IsIso (G.map ((singularCone.app (pointedHomotopyType.obj Y)).app j))
  erw [singularCone_app, G.map_comp, G.map_comp]
  exact IsIso.comp_isIso' (G.mapIso (singularTypeIso.app Y)).isIso_hom
    (IsIso.comp_isIso' (h Y j (Nat.le_add_left _ _))
      (G.mapIso ((onHomotopyIso.symm.app Y).app j)).isIso_hom)

/-- The extended singular invariant agrees with applying the invariant after sharp. -/
def singularInvariantIso (stable : StableOnSingular G n) :
    Pro.map.{w, t} (singularType ⋙ G) ≅ sharp ⋙ Pro.map G := by
  have := Pro.Tower.isIso_coneMap.{w, t} (singularInvariantCone G) (Pro.Tower.tail n)
    (isIso_singularInvariantCone stable)
  exact asIso (Pro.Tower.coneMap (singularInvariantCone G)) ≪≫ Pro.Tower.extendPost _ G

include h in
/-- Pro-weak equivalences are inverted by the singular invariant. -/
theorem isIso_singular_map_of_weakEquivalence {X Y : Pro.{w, t} HoPointedSSet.{u}}
    (f : X ⟶ Y) (hf : proWeakEquivalences f) :
    IsIso ((Pro.map (singularType ⋙ G)).map f) := by
  have := (proWeakEquivalences_iff f).mp hf
  exact (NatIso.isIso_map_iff (singularInvariantIso h) f).mpr
    (inferInstanceAs (IsIso ((Pro.map G).map (sharp.map f))))

end EtaleHomotopy.Coskeleton
