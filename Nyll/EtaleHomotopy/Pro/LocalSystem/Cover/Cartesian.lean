/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Cover.HomCover
public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Basic

/-!
# Unique lifting of labels through simplicial operators

A restriction of labels is a bijection since the transport maps
of a local system are invertible.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u s

namespace EtaleHomotopy.LocalSystem

variable {X : SSet.{u}} {A : Type s} [Category.{u} A] (L : LocalSystem X A) (M : A)

/-- The labeled simplices define a simplicial covering. -/
theorem cartesianCover_homProjection : CartesianCover (L.homProjection M) := by
  intro i j a
  refine (Types.isPullback_iff _ _ _ _).mpr ⟨rfl, ?_, ?_⟩
  · rintro ⟨x, f⟩ ⟨y, g⟩ ⟨h, e⟩
    change x = y at e
    subst y
    change (⟨X.map a x, L.transport a.unop rfl ≫ f⟩ : L.Labeled M j) =
      ⟨_, L.transport a.unop rfl ≫ g⟩ at h
    have ht : L.transport a.unop (y := x) rfl ≫ f = L.transport a.unop (y := x) rfl ≫ g :=
      eq_of_heq (Sigma.mk.inj h).2
    rw [(cancel_epi _).mp ht]
  · rintro ⟨y, g⟩ x h
    change y = X.map a x at h
    subst y
    let t := L.transport a.unop (y := x) rfl
    refine ⟨⟨x, inv t ≫ g⟩, ?_, rfl⟩
    exact congrArg (fun k ↦ (⟨X.map a x, k⟩ : L.Labeled M j)) (IsIso.hom_inv_id_assoc t g)

end EtaleHomotopy.LocalSystem
