/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.FirstVertex
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Monodromy

/-!
# Recovering a representation of the fundamental groupoid

For a vertex, the path from its first vertex to itself identifies the
fiber of the reconstructed local system with the original object.
These identifications commute with transport along every edge.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} {A : Type s} [Category.{v} A]

open SimplexCategory SSet.FundamentalGroupoid

/-- The canonical comparison for a vertex. -/
def vertexPath (x : X _⦋0⦌) :
    SSet.FundamentalGroupoid.mk (vertexAt x 0) ⟶ SSet.FundamentalGroupoid.mk x :=
  homMk (fromFirst (𝟙 ⦋0⦌) (s := x) (x := x) (by rw [op_id, X.map_id]; rfl))

/-- The comparisons for the two vertices of an edge are compatible with
that edge and the paths attached to its faces. -/
theorem vertexPath_edge {x y : X _⦋0⦌} (e : X.Edge x y) :
    homMk (firstPath (δ 1) e.src_eq) ≫ vertexPath x ≫ homMk e =
      homMk (firstPath (δ 0) e.tgt_eq) ≫ vertexPath y := by
  unfold vertexPath
  erw [← Category.assoc, firstPath_fromFirst _ _ _ _ (Category.id_comp _) e.src_eq,
    firstPath_fromFirst _ _ _ _ (Category.id_comp _) e.tgt_eq]
  refine fromFirst_step _ _ _ _ e (Fin.zero_le 1) ?_
  have h : mkOfLe (n := 1) 0 1 (Fin.zero_le _) = 𝟙 _ := Hom.ext_one_left _ _
  change X.map (mkOfLe (n := 1) 0 1 (Fin.zero_le _)).op e.edge = e.edge
  rw [h, op_id, X.map_id]
  rfl

private theorem map_path {D : Type*} [Groupoid D] (F : D ⥤ A)
    {a b c d e : D} (r : a ⟶ b) (s : a ⟶ c) (u : b ⟶ d) (v : c ⟶ e)
    (g : d ⟶ e) (h : r ≫ u ≫ g = s ≫ v) :
    (F.map (inv r) ≫ inv (F.map (inv s))) ≫ F.map v = F.map u ≫ F.map g := by
  rw [← F.map_inv (inv s), IsIso.inv_inv, Category.assoc, ← F.map_comp, ← h,
    ← F.map_comp, IsIso.inv_hom_id_assoc, F.map_comp]

variable (F : X.FundamentalGroupoid ⥤ A)

/-- Transport in the reconstructed system acts as the prescribed map
on an edge after the canonical comparisons at the vertices. -/
theorem along_ofMonodromy {x y : X _⦋0⦌} (e : X.Edge x y) :
    ((ofMonodromy F).along e).hom ≫ F.map (vertexPath y) =
      F.map (vertexPath x) ≫ F.map (homMk e) :=
  map_path F _ _ _ _ _ (vertexPath_edge e)

/-- The monodromy of the system reconstructed from a representation is
canonically isomorphic to the original representation. -/
noncomputable def monodromyOfMonodromyIso : (ofMonodromy F).monodromy ≅ F :=
  SSet.FundamentalGroupoid.natIsoMk (fun x ↦ F.mapIso ((Groupoid.isoEquivHom _ _).symm
    (vertexPath x)))
    (fun {_ _} e ↦ by
      erw [monodromy_homMk]
      exact along_ofMonodromy F e)

end EtaleHomotopy.LocalSystem
