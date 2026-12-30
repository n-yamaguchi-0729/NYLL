/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.SingularMap
public import Nyll.EtaleHomotopy.Pro.Completion.SharpUnit

/-!
# Relative homotopy and the marked singular adjunction

A continuous map homotopic to a realized simplicial map relative to
the marked subspace has a pointed adjoint. Its pointed cylinder class
is the class of the original map followed by the singular unit.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial SSet unitInterval

universe u

namespace EtaleHomotopy.Whitehead

open Coskeleton PointedSSet

variable {A B Y : PointedSSet.{u}}

/-- Adjunction sends a homotopy relative to a pointed map to equality
of pointed homotopy classes. -/
theorem relative_singular (i : A ⟶ B) (b : B ⟶ Y) (d : |B.right| ⟶ |Y.right|)
    (H : d.hom.HomotopicRel (SSet.toTop.map b.right).hom (Set.range (SSet.toTop.map i.right))) :
    ∃ g : B ⟶ singularRealization.obj Y,
      g.right = sSetTopAdj.unit.app B.right ≫ TopCat.toSSet.map d ∧
      quotient.map g = quotient.map (b ≫ singularUnit.app Y) := by
  obtain ⟨K⟩ := H
  have hb : SSet.toTop.map B.hom ≫ SSet.toTop.map b.right = SSet.toTop.map Y.hom := by
    rw [← SSet.toTop.map_comp, Under.w]
  have hi : SSet.toTop.map A.hom ≫ SSet.toTop.map i.right = SSet.toTop.map B.hom := by
    rw [← SSet.toTop.map_comp, Under.w]
  have hm (t : I) (a : |(Δ[0] : SSet.{u})|) :
      K (t, SSet.toTop.map B.hom a) = SSet.toTop.map Y.hom a :=
    (K.eq_snd t ⟨_, ConcreteCategory.congr_hom hi a⟩).trans (ConcreteCategory.congr_hom hb a)
  have hd : SSet.toTop.map B.hom ≫ d = SSet.toTop.map Y.hom :=
    ConcreteCategory.hom_ext _ _ fun a ↦ (K.apply_zero _).symm.trans (hm 0 a)
  let L := singularMapHomotopy (X := B) (Y := Y) hd hb K.toHomotopy hm
  refine ⟨singularUnit.app B ≫ singularMap (X := B) (Y := Y) d hd, rfl, ?_⟩
  refine (L.precomp (singularUnit.app B)).quotient_eq.trans (congrArg quotient.map ?_)
  exact (singularUnit.naturality b).symm

end EtaleHomotopy.Whitehead
