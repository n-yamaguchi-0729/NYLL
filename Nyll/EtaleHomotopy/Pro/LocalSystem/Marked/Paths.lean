/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Map

/-!
# Comparing all paths by comparing loops

For groupoids, bijections on automorphism groups give bijections between
arbitrary hom-sets provided the functor reflects existence of paths.
-/

@[expose] public section

open CategoryTheory

namespace EtaleHomotopy

/-- Translate a path of the target into a loop by a fixed path in the source. -/
theorem bijective_paths_of_aut {C D : Type*} [Groupoid C] [Groupoid D] (F : C ⥤ D)
    (x y : C) (h : Function.Bijective (F.mapAut x))
    (hr : Nonempty (F.obj x ≅ F.obj y) → Nonempty (x ≅ y)) :
    Function.Bijective (F.map : (x ⟶ y) → (F.obj x ⟶ F.obj y)) := by
  constructor
  · intro a b e
    have t : Aut.of (asIso a ≪≫ (asIso b).symm) = Aut.of (Iso.refl x) := by
      apply h.injective
      apply Aut.isoEquiv.injective
      apply Iso.ext
      change F.map (a ≫ inv b) = F.map (𝟙 x)
      rw [Functor.map_comp, e, ← Functor.map_comp, IsIso.hom_inv_id]
    have k : a ≫ inv b = 𝟙 x := congrArg (fun k ↦ k.asIso.hom) t
    exact (cancel_mono (inv b)).mp (k.trans (IsIso.hom_inv_id b).symm)
  · intro g
    obtain ⟨e⟩ := hr ⟨asIso g⟩
    obtain ⟨u, hu⟩ := h.surjective (Aut.of (asIso g ≪≫ (F.mapIso e).symm))
    have k : F.map u.asIso.hom = g ≫ F.map e.inv := congrArg (fun k ↦ k.asIso.hom) hu
    exact ⟨u.asIso.hom ≫ e.hom, by
      rw [Functor.map_comp, k, Category.assoc, ← Functor.map_comp, e.inv_hom_id,
        F.map_id, Category.comp_id]⟩

end EtaleHomotopy
