/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.Category
public import Nyll.EtaleHomotopy.ArtinMazur.Stage

/-!
# The two projections on relative hypercovers

The condition on the structure morphism in Definition 1.1 is equivalent
to specialness over the original map of schemes. Every source stage
occurs with constant target. Every target stage occurs with its ordinary
pullback as source.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}

namespace Hypercover

open EtaleDiagram

/-- The map to the constant hypercover over any base morphism is special. -/
theorem isSpecial_toConst {U : Hypercover X} (φ : U.Hom (const Y) f) : φ.IsSpecial := by
  apply EtaleDiagram.Hom.isSpecial_of_lift
  intro P i n hn s t ht
  have := U.surjective n
  obtain ⟨u, hu⟩ := exists_geometric_lift (U.comparison n hn) s
  refine ⟨u, hu, ?_⟩
  have h : (u ≫ φ.app n hn) ≫ (const Y).comparison n hn =
      t ≫ (const Y).comparison n hn := by
    rw [Category.assoc, φ.comparison_naturality, ← Category.assoc, hu, ht]
  have e := congrArg (· ≫ ((const Y).prior n hn).matchingπ) h
  rw [Category.assoc (u ≫ φ.app n hn), Category.assoc t, comparison_π] at e
  exact (cancel_mono (𝟙 Y)).mp e

variable {U : Hypercover X} {V : Hypercover Y}

/-- The induced map over the source scheme. -/
def intoPull (φ : U.Hom V f) : U.Hom (pull f V) (𝟙 X) :=
  fiberLift (constMap f) V.toBase U.toBase φ (fun n hn => (φ.w n hn).symm)

/-- Specialness of the comparison to a base change, as used in Definition 1.1. -/
theorem isSpecialSquare_toBase {φ : U.Hom V f} (h : φ.IsSpecial) :
    IsSpecialSquare U.toBase V.toBase φ (constMap f) := by
  refine ⟨fun n hn => (φ.w n hn).symm, ?_⟩
  intro P i n hn s t v ht hv he
  obtain ⟨u, hu, hv'⟩ := h.exists_lift s v hv
  refine ⟨u, hu, ?_, hv'⟩
  have e := congrArg (· ≫ ((EtaleDiagram.const X allDegrees).prior n hn).matchingπ) ht
  rw [Category.assoc, Category.assoc, Hom.matchingMap_π, comparison_π, Category.comp_id] at e
  change u ≫ U.π n hn = t
  rw [← comparison_π, ← Category.assoc, hu, e]
  exact Category.comp_id _

/-- A map is special over a morphism of schemes precisely when its
induced map to the base-changed hypercover is special. -/
theorem isSpecial_intoPull_iff (φ : U.Hom V f) :
    (intoPull (U := U) (V := V) φ).IsSpecial ↔ φ.IsSpecial := by
  have e : ∀ n hn, U.toBase.app n hn ≫ (constMap f).app n hn =
      φ.app n hn ≫ V.toBase.app n hn := fun n hn => (φ.w n hn).symm
  exact (IsSpecialSquare.iff_isSpecial e).symm.trans
    ⟨fun h => h.left (isSpecial_toConst (U := const X) _),
      fun h => isSpecialSquare_toBase (U := U) (V := V) h⟩

/-- The projection over a base change is special. -/
theorem isSpecial_pullMap (f : X ⟶ Y) (V : Hypercover Y) :
    (pullMap f V).IsSpecial := by
  have h : IsSpecialSquare (fiberFst (constMap f) V.toBase) V.toBase
      (pullMap f V) (constMap f) :=
    IsSpecialSquare.of_isPullback (isPullback_fiber _ _)
  exact h.left (isSpecial_toConst (U := const X) _)

end Hypercover

namespace RelativeHypercover

open Hypercover

/-- Every ordinary hypercover of the source occurs in a relative hypercover. -/
def ofSource (f : X ⟶ Y) (U : SpecialHypercover x) : RelativeHypercover x f where
  source := U
  target := .const (x ≫ f)
  map := (U.cover.toBase.comp (constMap f)).changeBase (Category.id_comp _)
  special := isSpecial_toConst (U := U.cover) _
  w := by
    change U.lift ≫ U.cover.π 0 trivial ≫ f = x ≫ f
    rw [← Category.assoc, U.over]

/-- Every ordinary hypercover of the target occurs in a relative hypercover. -/
def ofTarget (x : T ⟶ X) (f : X ⟶ Y) (V : SpecialHypercover (x ≫ f)) :
    RelativeHypercover x f where
  source :=
    { cover := pull f V.cover
      lift := pullback.lift x V.lift V.over.symm
      over := by
        change pullback.lift x V.lift V.over.symm ≫ pullback.fst f (V.cover.π 0 trivial) ≫ 𝟙 X = x
        rw [Category.comp_id, pullback.lift_fst] }
  target := V
  map := pullMap f V.cover
  special := isSpecial_pullMap f V.cover
  w := pullback.lift_snd _ _ _

/-- The pair of constant hypercovers. -/
def const (x : T ⟶ X) (f : X ⟶ Y) : RelativeHypercover x f where
  source := .const x
  target := .const (x ≫ f)
  map := constMap f
  special := isSpecial_toConst (U := Hypercover.const X) _
  w := rfl

/-- The augmentation pair is a morphism in the relative category. -/
def toBase (U : RelativeHypercover x f) : U ⟶ const x f :=
  ⟨U.source.toBase, U.target.toBase,
    isSpecialSquare_toBase (U := U.source.cover) (V := U.target.cover) U.special⟩

end RelativeHypercover

end EtaleHomotopy
