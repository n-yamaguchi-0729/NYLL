/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.GeometricSemisimplicity

/-!
# Semisimplicity and a change of geometric base point

The fibre comparison need only intertwine the action with a group
homomorphism whose image is the geometric subgroup. The kernel has
no effect on the lattice of stable subspaces.
-/

public section

open Representation

namespace EtaleCohomology.Lefschetz

/-- Transfer semisimplicity from a restricted action along an equivariant
linear isomorphism and a homomorphism onto the restricting subgroup. -/
theorem isSemisimple_of_intertwining_range
    {k G H V W : Type*} [Field k] [Group G] [Group H]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (S : Subgroup G) (i : H →* G) (hi : i.range = S)
    (σ : Representation k H W) (e : W ≃ₗ[k] V) (he : ∀ g w, e (σ g w) = ρ (i g) (e w))
    (hs : IsSemisimpleRepresentation (ρ.comp S.subtype)) :
    IsSemisimpleRepresentation σ := by
  let L := Submodule.orderIsoMapComap e
  let push (D : Subrepresentation σ) : Subrepresentation (ρ.comp S.subtype) :=
    { toSubmodule := L D.toSubmodule
      apply_mem_toSubmodule := by
        rintro g _ ⟨w, hw, rfl⟩
        obtain ⟨a, ha⟩ := show g.val ∈ i.range by rw [hi]; exact g.property
        refine ⟨σ a w, D.apply_mem_toSubmodule a hw, ?_⟩
        change e (σ a w) = ρ g.val (e w)
        rw [he, ha] }
  let pull (D : Subrepresentation (ρ.comp S.subtype)) : Subrepresentation σ :=
    { toSubmodule := L.symm D.toSubmodule
      apply_mem_toSubmodule := by
        intro g w hw
        have hg : i g ∈ S := by rw [← hi]; exact ⟨g, rfl⟩
        change e (σ g w) ∈ D.toSubmodule
        rw [he]
        exact D.apply_mem_toSubmodule ⟨i g, hg⟩ hw }
  let E : Subrepresentation σ ≃o Subrepresentation (ρ.comp S.subtype) :=
    { toFun := push
      invFun := pull
      left_inv := fun D => Subrepresentation.ext (L.symm_apply_apply D.toSubmodule)
      right_inv := fun D => Subrepresentation.ext (L.apply_symm_apply D.toSubmodule)
      map_rel_iff' := by
        intro D C
        exact L.map_rel_iff }
  exact E.complementedLattice_iff.mpr hs

end EtaleCohomology.Lefschetz
