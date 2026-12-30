module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Purity.PointwiseFlatPurity
public import Nyll.SchemeTheory.Morphisms.OpenFlatLocus
public import Nyll.SchemeTheory.RingTheory.RegularLocal.ModuleDepthBound
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityBranchLocus.UnramifiedCodimensionOneFlatAt
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.UnramifiedLocusBaseChange

/-!
# Flatness detects etaleness across a depth-two source boundary

Pointwise flat purity applies because every codimension-one source point
is in the original etale open. Both the local neighborhoods and their
maps are those of the original morphism.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

universe u

/-- An etale open neighborhood makes the original stalk map formally
unramified, after cancelling the actual open-immersion stalk isomorphism. -/
theorem formallyUnramified_stalkMap_of_mem_etale_open
    {X Y : Scheme.{u}} (f : X ⟶ Y) (T : X.Opens) [Etale (T.ι ≫ f)]
    {x : X} (hx : x ∈ T) : (f.stalkMap x).hom.FormallyUnramified := by
  let t : T.toScheme := ⟨x, hx⟩
  have h := FormallyUnramified.stalkMap (T.ι ≫ f) t
  have heq : ((T.ι ≫ f).stalkMap t).hom =
      (T.ι.stalkMap t).hom.comp (f.stalkMap (T.ι t)).hom :=
    congrArg (fun a : Y.presheaf.stalk (f (T.ι t)) ⟶
      T.toScheme.presheaf.stalk t => a.hom) (Scheme.Hom.stalkMap_comp T.ι f t)
  have hc : ((T.ι.stalkMap t).hom.comp (f.stalkMap (T.ι t)).hom).FormallyUnramified :=
    heq ▸ h
  have : IsIso (T.ι.stalkMap t) := inferInstance
  exact (RingHom.FormallyUnramified.respectsIso.cancel_right_isIso
    (f.stalkMap (T.ι t)) (T.ι.stalkMap t)).mp hc

private theorem etaleAt_of_depth_boundary
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [LocallyQuasiFinite f] [LocallyOfFiniteType f]
    (T : X.Opens) [Etale (T.ι ≫ f)]
    (hdepth : ∀ x : X, x ∉ T →
      (2 : ℕ∞) ≤ Module.localDepth (X.presheaf.stalk x) (X.presheaf.stalk x)) (x : X)
    (hf : (f.stalkMap x).hom.Flat) : EtaleAt f x := by
  by_cases hx : x ∈ T
  · let t : T.toScheme := ⟨x, hx⟩
    exact etaleAt_of_open_precomp T.ι f t
      ((etale_iff_forall_etaleAt (T.ι ≫ f)).mp inferInstance t)
  have bound (z : X) (hz : z ∉ T) :
      (2 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk z) :=
    (WithBot.coe_le_coe.mpr (hdepth z hz)).trans Module.localDepth_le_ringKrullDim
  refine etaleAt_of_isFlatAt_of_unramifiedAt_codimensionOne f x
    ⟨finiteTypeAt_of_locallyOfFiniteType f x, f.quasiFiniteAt x⟩ hf ?_ ?_
  · intro hgen
    have h := bound x hx
    rw [(ringKrullDim_stalk_eq_zero_iff_mem_genericPoints X x).mpr hgen] at h
    norm_num at h
  · intro z _ hd
    rw [unramifiedAt_iff_formallyUnramified_stalkMap]
    apply formallyUnramified_stalkMap_of_mem_etale_open f T
    by_contra hz
    have h := bound z hz
    rw [hd] at h
    norm_num at h

/-- A flat quasi-finite morphism is etale if it is already etale away
from a source boundary whose local rings have depth at least two. -/
theorem etale_of_flat_of_boundary_two_le_depth
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [LocallyQuasiFinite f] [LocallyOfFiniteType f] [Flat f]
    (T : X.Opens) [Etale (T.ι ≫ f)]
    (hdepth : ∀ x : X, x ∉ T →
      (2 : ℕ∞) ≤ Module.localDepth (X.presheaf.stalk x) (X.presheaf.stalk x)) : Etale f := by
  exact (etale_iff_forall_etaleAt f).mpr fun x =>
    etaleAt_of_depth_boundary f T hdepth x (Flat.stalkMap f x)

/-- Under the boundary depth bound, flatness at the point supplies an affine
étale neighborhood by pointwise purity. -/
theorem exists_etale_open_iff_flat_stalkMap_of_boundary_two_le_depth
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [LocallyQuasiFinite f] [LocallyOfFiniteType f]
    (T : X.Opens) [Etale (T.ι ≫ f)]
    (hdepth : ∀ x : X, x ∉ T →
      (2 : ℕ∞) ≤ Module.localDepth (X.presheaf.stalk x) (X.presheaf.stalk x)) (x : X) :
    (∃ W : X.Opens, x ∈ W ∧ Etale (W.ι ≫ f)) ↔ (f.stalkMap x).hom.Flat := by
  constructor
  · rintro ⟨W, hx, hW⟩
    exact (exists_flat_open_iff_flat_stalkMap f x).mp ⟨W, hx, inferInstance⟩
  · intro hf
    obtain ⟨W, _, mem, et⟩ := exists_isAffineOpen_etale_comp_ι_of_etaleAt f x
      (etaleAt_of_depth_boundary f T hdepth x hf)
    exact ⟨W, mem, et⟩

/-- At each point, an actual flat open neighborhood is equivalent to an
actual etale open neighborhood under the depth-two boundary condition. -/
theorem exists_etale_open_iff_exists_flat_open_of_boundary_two_le_depth
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [LocallyQuasiFinite f] [LocallyOfFiniteType f]
    (T : X.Opens) [Etale (T.ι ≫ f)]
    (hdepth : ∀ x : X, x ∉ T →
      (2 : ℕ∞) ≤ Module.localDepth (X.presheaf.stalk x) (X.presheaf.stalk x)) (x : X) :
    (∃ W : X.Opens, x ∈ W ∧ Etale (W.ι ≫ f)) ↔
      ∃ W : X.Opens, x ∈ W ∧ Flat (W.ι ≫ f) :=
  (exists_etale_open_iff_flat_stalkMap_of_boundary_two_le_depth f T hdepth x).trans
    (exists_flat_open_iff_flat_stalkMap f x).symm

end AlgebraicGeometry
