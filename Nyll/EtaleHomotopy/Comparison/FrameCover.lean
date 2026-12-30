/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.AbelianFrame
public import Nyll.EtaleHomotopy.Comparison.ComponentOpen
public import Nyll.EtaleHomotopy.Comparison.FrameSystem
public import Nyll.EtaleHomotopy.Descent.RefinementRigid
public import Nyll.EtaleHomotopy.Rigid.Pieces

/-!
# Trivializations over a rigid stage

At the vertex open of an arbitrary rigid stage, take a small disjoint
union of étale neighborhoods on which a locally constant sheaf is
trivial. A rigid refinement through this cover has a trivialization on
each of its vertex components.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleFrame

variable {X : SimplicialObject Scheme.{u}} {C : Type*} [Category* C]

private theorem exists_sigma_factor {I : Type u} {s : SimplexCategoryᵒᵖ}
    (V : I → (X.obj s).Etale) (p : (∐ fun i ↦ (V i).left) ⟶ X.obj s) [Etale p]
    (h : ∀ i, Sigma.ι (fun j ↦ (V j).left) i ≫ p = (V i).hom)
    {T : EtaleOpen X} [ConnectedSpace T.left]
    (f : T ⟶ (levelInclusion X s).obj (Scheme.Etale.mk p)) :
    ∃ i, Nonempty (T ⟶ (levelInclusion X s).obj (V i)) := by
  let A := fun i ↦ (V i).left
  let g : T.left ⟶ ∐ A := f.left
  obtain ⟨x⟩ := (inferInstance : Nonempty T.left)
  obtain ⟨i, z, hz⟩ := (sigmaOpenCover A).exists_eq (g x)
  have hs : Set.range g ⊆ Set.range (Sigma.ι A i) :=
    ((isPreconnected_range g.continuous).subset_connectedComponent ⟨x, rfl⟩).trans
      ((isClopen_range_sigmaι A i).connectedComponent_subset ⟨z, hz⟩)
  let k := IsOpenImmersion.lift (Sigma.ι A i) g hs
  refine ⟨i, ⟨⟨f.base, k, ?_⟩⟩⟩
  change k ≫ (V i).hom = _
  rw [← h i, ← Category.assoc, IsOpenImmersion.lift_fac]
  exact f.w

variable [∀ W : EtaleOpen X, HasWeakSheafify ((etaleTopology X).over W) C]
  (F : Sheaf (etaleTopology X) C)
  [hF : Stacks.ConstantSheaf.IsLocallyConstant (etaleTopology X) F]
  (frame : ∀ (W : EtaleOpen X) (A : C),
    (((etaleTopology X).overPullback C W).obj F ≅
      (constantSheaf ((etaleTopology X).over W) C).obj A) → EtaleFrame F.obj W A)

include frame in
/-- One surjective étale map refines a trivializing family. Every
connected object over its domain carries a frame. -/
theorem exists_frame_cover (U : EtaleOpen X) :
    ∃ (W : (X.obj U.level).Etale) (p : W ⟶ U.obj), Surjective p.left ∧
      ∀ (T : EtaleOpen X) [ConnectedSpace T.left],
        (T ⟶ (levelInclusion X U.level).obj W) → ∃ A, Nonempty (EtaleFrame F.obj T A) := by
  obtain ⟨I, B, b, hb, k⟩ := hF.exists_cover U
  choose V f hf hcov using (mem_etaleTopology_iff _).mp hb
  let i := levelInclusion X U.level
  have a (x : U.left) : ∃ A, Nonempty (EtaleFrame F.obj (i.obj (V x)) A) := by
    obtain ⟨j, g, _⟩ := (Sieve.mem_ofArrows_iff B b _).mp (hf x)
    obtain ⟨A, ⟨t⟩⟩ := (k j).mem_essImage
    exact ⟨A, ⟨(frame _ A t.symm).restrict g⟩⟩
  let q : (∐ fun x ↦ (V x).left) ⟶ U.left := Sigma.desc fun x ↦ (f x).left
  have : Etale q := IsZariskiLocalAtSource.sigmaDesc
    (P := show MorphismProperty Scheme.{u} from @Etale) (fun _ ↦ inferInstance)
  have : Surjective q := Surjective.sigmaDesc_of_union_range_eq_univ
    (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, hcov x⟩)
  let W := Scheme.Etale.mk (q ≫ U.hom)
  let p : W ⟶ U.obj := MorphismProperty.Over.homMk q rfl
  refine ⟨W, p, inferInstanceAs (Surjective q), ?_⟩
  intro T _ g
  have h (x : U.left) : Sigma.ι (fun y ↦ (V y).left) x ≫ q ≫ U.hom = (V x).hom := by
    rw [← Category.assoc, Sigma.ι_comp_desc]
    exact (f x).w
  obtain ⟨x, ⟨m⟩⟩ := exists_sigma_factor V (q ≫ U.hom) h g
  obtain ⟨A, ⟨e⟩⟩ := a x
  exact ⟨A, ⟨e.restrict m⟩⟩

variable {P : PointFamily.{u}} (Y : P.Base)
  [∀ W : EtaleOpen Y.obj, HasWeakSheafify ((etaleTopology Y.obj).over W) C]
  (G : Sheaf (etaleTopology Y.obj) C)
  [Stacks.ConstantSheaf.IsLocallyConstant (etaleTopology Y.obj) G]

/-- Over a suitable refinement every component of the vertex open
carries a trivialization. -/
theorem exists_vertex_part_frames (U : HRR P Y.obj)
    (makeFrame : ∀ (W : EtaleOpen Y.obj) (A : C),
      (((etaleTopology Y.obj).overPullback C W).obj G ≅
        (constantSheaf ((etaleTopology Y.obj).over W) C).obj A) → EtaleFrame G.obj W A) :
    ∃ (V : HRR P Y.obj) (_ : V ⟶ U), ∀ x, ∃ A, Nonempty
      (EtaleFrame G.obj ((HRR.ordinary Y V).vertexOpen.part x) A) := by
  obtain ⟨W, p, hp, h⟩ := exists_frame_cover G makeFrame (HRR.ordinary Y U).vertexOpen
  let W' : (Y.obj.obj (op ⦋0⦌)).Etale := W
  let p' : W' ⟶ ((HRR.ordinary Y U).row (op ⦋0⦌)).levelOpen 0 := p
  have : Surjective p'.left := hp
  obtain ⟨V, i, q, _⟩ := HRR.exists_rigid_level_refinement Y U p'
  let D := (HRR.ordinary Y V).vertexOpen
  exact ⟨V, i, fun x ↦ h (D.part x) (D.partι x ≫ (levelInclusion Y.obj (op ⦋0⦌)).map q)⟩

end EtaleHomotopy.EtaleFrame
