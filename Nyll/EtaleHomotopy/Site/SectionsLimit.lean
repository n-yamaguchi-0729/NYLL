/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.SectionsCone

/-!
# An equalizer computes all sections

The limit of any diagram on the opposite simplicial étale site is given
by the equalizer of its two cofaces. In particular these limits exist
whenever the target category has equalizers, regardless of its universe.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open CategoryTheory.Limits Opposite EtaleOpen
open scoped Simplicial

variable {X : SimplicialObject Scheme.{u}} {C : Type*} [Category* C]

namespace Sections

variable (F : (EtaleOpen X)ᵒᵖ ⥤ C)

/-- Restrict a cone to the two cofaces. -/
def fork (c : Cone F) : Fork (coface F 0) (coface F 1) :=
  Fork.ofι (c.π.app (op ((whole X).obj (op ⦋0⦌))))
    ((c.w (face X 0).op).trans (c.w (face X 1).op).symm)

/-- A limiting cone gives an equalizer of the two cofaces. -/
def isLimitFork {c : Cone F} (hc : IsLimit c) : IsLimit (fork F c) := by
  refine Fork.IsLimit.mk _ (fun s ↦ hc.lift (cone F s)) ?_ ?_
  · intro s
    exact (hc.fac (cone F s) _).trans (cone_π_zero F s)
  intro s m hm
  change s.pt ⟶ c.pt at m
  apply hc.hom_ext
  intro U
  refine Eq.trans ?_ (hc.fac (cone F s) U).symm
  let i := ⦋0⦌.const U.unop.level.unop 0
  change m ≫ c.π.app U = s.ι ≫ F.map (U.unop.toWhole i.op).op
  change m ≫ c.π.app (op ((whole X).obj (op ⦋0⦌))) = s.ι at hm
  rw [← hm, Category.assoc, c.w]

/-- Conversely, a limiting fork gives a limit on the entire simplicial
étale category. -/
def isLimitCone {s : Fork (coface F 0) (coface F 1)} (hs : IsLimit s) :
    IsLimit (cone F s) where
  lift c := hs.lift (fork F c)
  fac c U := by
    let i := ⦋0⦌.const U.unop.level.unop 0
    change hs.lift (fork F c) ≫ s.ι ≫ F.map (U.unop.toWhole i.op).op = c.π.app U
    rw [← Category.assoc, Fork.IsLimit.lift_ι]
    exact c.w (U.unop.toWhole i.op).op
  uniq c m hm := by
    change c.pt ⟶ s.pt at m
    apply Fork.IsLimit.hom_ext hs
    refine Eq.trans ?_ (Fork.IsLimit.lift_ι (t := fork F c) hs).symm
    have e := hm (op ((whole X).obj (op ⦋0⦌)))
    rw [cone_π_zero] at e
    exact e

/-- The canonical limiting cone obtained by taking the equalizer. -/
noncomputable def limitCone [HasEqualizer (coface F 0) (coface F 1)] : LimitCone F :=
  ⟨_, isLimitCone F (equalizerIsEqualizer _ _)⟩

end Sections

instance (priority := 100) [HasEqualizers C] :
    HasLimitsOfShape (EtaleOpen X)ᵒᵖ C where
  has_limit F := HasLimit.mk (Sections.limitCone F)

end EtaleHomotopy
