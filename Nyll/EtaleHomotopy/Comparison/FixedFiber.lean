/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.FrameStalk

public import Nyll.EtaleHomotopy.Comparison.MapDescent
/-!
# Locally constant sheaves with fixed stalks

Over a connected simplicial scheme, prescribing the stalks of a locally
constant sheaf and requiring constancy on the vertex open is equivalent
to the existence of a vertex frame with the prescribed model.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  (U : SimplicialHypercover X) {F : SetSheaf X} {S : Type (u + 1)}

/-- Every geometric stalk is isomorphic to the given set. -/
def HasStalks (F : SetSheaf X) (S : Type (u + 1)) : Prop :=
  ∀ a : GeometricPoint X, Nonempty (a.setStalk.obj F ≅ S)

/-- Constancy on the vertex open, expressed in the category of sheaves
on the localized site. -/
def ConstantAtVertices (F : SetSheaf X) : Prop :=
  Sheaf.IsConstant ((etaleTopology X).over U.vertexOpen)
    (((etaleTopology X).overPullback (Type (u + 1)) U.vertexOpen).obj F)

namespace EtaleFrame

variable (e : EtaleFrame F.obj U.vertexOpen S)

include e in
/-- A vertex trivialization makes the sheaf locally constant. -/
theorem locallyConstant :
    Stacks.ConstantSheaf.IsLocallyConstant (etaleTopology X) F where
  exists_cover V := by
    obtain ⟨Z, p, hp, ⟨r⟩⟩ := U.exists_vertex_lift V
    let i := levelInclusion X V.level
    refine ⟨ULift.{u + 1} Unit, fun _ ↦ i.obj Z, fun _ ↦ i.map p, ?_, ?_⟩
    · intro v
      refine ⟨Z, p, ?_, p.left.surjective v⟩
      exact (Sieve.mem_ofArrows_iff _ _ _).mpr
        ⟨ULift.up (), 𝟙 _, (Category.id_comp (i.map p)).symm⟩
    · intro j
      exact ⟨S, ⟨(typeTrivialization (e.restrict r)).symm⟩⟩

include e in
/-- The vertex model gives every geometric stalk, in any degree. -/
theorem hasStalks : HasStalks F S := by
  intro a
  let V := ((U.diagonalOpen a.level).obj)
  have : Surjective V.hom := U.surjective_augmentation a.level
  obtain ⟨x, hx⟩ := V.hom.surjective (a.hom default)
  obtain ⟨t, ht, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed V.hom a.hom x hx
  let v : (Scheme.pointSmallEtale a.hom).fiber.obj V := Over.homMk t ht
  let g := toStalk a e v (U.firstVertexMap a.level)
  have : IsIso g := (isIso_iff_bijective _).mpr
    (toStalk_bijective a e v (U.firstVertexMap a.level))
  exact ⟨(asIso g).symm⟩

variable [(components.obj X).IsConnected]

omit [LocallyNoetherianLevels X] in
/-- A connected simplicial scheme has a geometric point in degree zero. -/
theorem exists_geometricPoint (X : SimplicialObject Scheme.{u}) [(components.obj X).IsConnected] :
    Nonempty (GeometricPoint X) := by
  obtain ⟨c⟩ := (inferInstance : Nonempty ((components.obj X) _⦋0⦌))
  obtain ⟨x, _⟩ := ConnectedComponents.surjective_coe (α := X _⦋0⦌) c
  let L := SeparableClosure ((X _⦋0⦌).residueField x)
  let p := Spec.map (CommRingCat.ofHom (algebraMap ((X _⦋0⦌).residueField x) L)) ≫
    (X _⦋0⦌).fromSpecResidueField x
  exact ⟨⟨op ⦋0⦌, L, p⟩⟩

/-- The customary fixed-stalk condition is precisely the existence
of a frame with the prescribed set as fiber. -/
theorem nonempty_iff :
    Nonempty (EtaleFrame F.obj U.vertexOpen S) ↔
      Stacks.ConstantSheaf.IsLocallyConstant (etaleTopology X) F ∧
        HasStalks F S ∧ ConstantAtVertices U F := by
  constructor
  · rintro ⟨b⟩
    exact ⟨locallyConstant U b, hasStalks U b, ⟨S, ⟨(typeTrivialization b).symm⟩⟩⟩
  · rintro ⟨_, hs, hc⟩
    obtain ⟨A, ⟨t⟩⟩ := (show Sheaf.IsConstant _ _ from hc).mem_essImage
    let b := ofTypeTrivialization t.symm
    obtain ⟨a⟩ := exists_geometricPoint X
    exact ⟨b.changeFiber (((hasStalks U b a).some).symm ≪≫ (hs a).some)⟩

end EtaleFrame

end EtaleHomotopy
