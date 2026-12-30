/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.CohomologyStage
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.RelativeNaturality

/-!
# Marked classes via a chosen model

We transport cohomology classes from a concrete simplicial model of a pointed
homotopy type. For commutative squares the transport of a restricted system
includes the coefficient identification along the square.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite HomologicalComplex AlgebraicTopology

universe u

namespace EtaleHomotopy.Whitehead

open LocalSystem LocalSystem.Homotopy

variable {M : Ab.{u}} {q : ℕ} {T U : HoPointedSSet.{u}}
  {X Y Z : PointedSSet.{u}} [X.right.IsPreconnected]
  (e : T ≅ pointedHomotopyType.obj X) (a : BasedClass M q X)

/-- A cohomology class on the chosen model with its given coefficient marking. -/
def markedValue (x : a.group) : Classes M q T :=
  action e.hom ((Model.mk X inferInstance rfl a).includeValue x)

theorem markedValue_injective : Function.Injective (markedValue e a) := by
  intro x y h
  have he := congrArg (action e.inv) h
  unfold markedValue at he
  rw [← action_comp, ← action_comp, e.inv_hom_id, action_id, action_id] at he
  exact (Model.mk X inferInstance rfl a).includeValue_injective he

theorem erase_markedValue (x : a.group) :
    (erase M q).app (op T) (markedValue e a x) = markedValue e a 0 := by
  unfold markedValue
  rw [erase_action, Model.erase_includeValue]

theorem exists_markedValue (v : Classes M q T)
    (h : (erase M q).app (op T) v = markedValue e a 0) :
    ∃ x, markedValue e a x = v := by
  let m := Model.mk X inferInstance rfl a
  have he : (erase M q).app (op (pointedHomotopyType.obj X)) (action e.inv v) =
      m.includeValue 0 := by
    rw [erase_action, h]
    unfold markedValue
    rw [← action_comp, e.inv_hom_id, action_id]
  obtain ⟨x, hx⟩ := m.exists_includeValue _ he
  refine ⟨x, (congrArg (action e.hom) hx).trans ?_⟩
  rw [← action_comp, e.hom_inv_id, action_id]

section Naturality

variable [Y.right.IsPreconnected] (d : U ≅ pointedHomotopyType.obj Y)
  (l : T ⟶ U) (g : X ⟶ Y) (h : l ≫ d.hom = e.hom ≫ pointedHomotopyType.map g)
  (b : BasedClass M q Y)

include h in
theorem markedValue_naturality (x : b.group) :
    action l (markedValue d b x) =
      markedValue e (b.pull g) (b.system.pullCohomology q g.right x) := by
  unfold markedValue
  rw [← action_comp, h, action_comp, Model.includeValue_pull g inferInstance]

include h in
theorem markedValue_zero_naturality :
    action l (markedValue d b 0) = markedValue e (b.pull g) 0 := by
  unfold markedValue
  rw [← action_comp, h, action_comp, Model.zero_pull g inferInstance]

end Naturality

variable (f : X ⟶ Y) (g : Y ⟶ Z) (b : BasedClass M q Z)

theorem markedValue_pull_comp (v : (b.pull (f ≫ g)).group) :
    markedValue e (b.pull (f ≫ g)) v = markedValue e ((b.pull g).pull f) v := by
  have he := b.system.fiberPullbackIso_comp f.right g.right
    (map_baseVertex f) (map_baseVertex g) (map_baseVertex (f ≫ g))
  unfold markedValue
  erw [Model.includeValue_mk, Model.includeValue_mk inferInstance ((b.pull g).pull f)]
  apply congrArg (action e.hom)
  apply congrArg (comparison M q X).hom
  unfold BasedClass.valueClass BasedClass.withValue BasedClass.pull
  dsimp only [Under.comp_right]
  erw [he, Iso.trans_assoc]
  rfl

theorem markedValue_pullAlong {l : X ⟶ Z} (h : f ≫ g = l) (y : (b.pull g).group) :
    markedValue e ((b.pull g).pull f)
        ((b.system.pullback g.right).pullCohomology q f.right y) =
      markedValue e (b.pull l) (homologyMap ((alternatingCofaceMapComplex _).map
        (b.system.pullAlong f.right (show f.right ≫ g.right = l.right from
          congrArg (fun k ↦ k.right) h))) q y) := by
  subst l
  exact (markedValue_pull_comp e f g b _).symm

end EtaleHomotopy.Whitehead
