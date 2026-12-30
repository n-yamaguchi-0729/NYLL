/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.TypeFrame
public import Nyll.EtaleHomotopy.Fibration.ComponentLabels

/-!
# The sheaf of locally constant labels

Locally constant functions are a sheaf on the simplicial étale site
even without a local noetherianity hypothesis on the simplicial
scheme. We use this on the total space of a principal fibration.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy

variable (X : SimplicialObject Scheme.{u}) (S : Type u)

/-- Locally constant functions on each étale open. -/
def labelSections : (EtaleOpen X)ᵒᵖ ⥤ Type (u + 1) where
  obj V := ULift.{u + 1} (Labels V.unop.left S)
  map f := ↾fun b ↦ ULift.up (Labels.pull f.unop.left b.down)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X S} {U : EtaleOpen X}

private theorem exists_label_glue {R : Sieve U} (hR : R ∈ etaleTopology X U)
    (b : Presieve.FamilyOfElements (labelSections X S) R.arrows)
    (hb : b.Compatible) :
    ∃ t : U.left → S, ∀ {V : EtaleOpen X} (f : V ⟶ U) (hf : R f) (x : V.left),
      t (f.left x) = (b f hf).down x := by
  choose W p hp y hy using (mem_etaleTopology_iff _).mp hR
  let i := levelInclusion X U.level
  refine ⟨fun x ↦ (b (i.map (p x)) (hp x)).down (y x), ?_⟩
  intro V f hf x
  let a := f.left x
  obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback (f := f.left) (g := (p a).left)
    x (y a) (hy a).symm
  have e := hb _ _ hf (hp a) (EtaleOpen.isPullback_baseChange f (p a)).w
  have e' : (b f hf).down (pullback.fst f.left (p a).left z) =
      (b (i.map (p a)) (hp a)).down (pullback.snd f.left (p a).left z) :=
    congrArg (fun l : ULift.{u + 1} (Labels (pullback f.left (p a).left) S) ↦ l.down z) e
  rw [hz, hz'] at e'
  exact e'.symm

variable (X S)

/-- Local constancy descends because étale maps are open. -/
theorem labelSections_isSheaf : Presheaf.IsSheaf (etaleTopology X) (labelSections X S) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro U R hR b hb
  obtain ⟨t, ht⟩ := exists_label_glue hR b hb
  have h : IsLocallyConstant t := by
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro s
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨V, p, hp, y, rfl⟩ := hR x
    let g := (levelInclusion X U.level).map p
    let A := (b g hp).down
    refine ⟨p.left '' {v | A v = s}, ?_,
      p.left.isOpenMap _ (A.isLocallyConstant.isOpen_fiber s),
      y, (ht g hp y).symm.trans hx, rfl⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (ht g hp v).trans hv
  refine ⟨ULift.up ⟨t, h⟩, ?_, ?_⟩
  · intro V f hf
    exact ULift.ext (LocallyConstant.ext (ht f hf))
  · intro a ha
    apply ULift.ext
    apply LocallyConstant.ext
    intro x
    obtain ⟨V, p, hp, y, rfl⟩ := hR x
    let g := (levelInclusion X U.level).map p
    exact (congrArg (fun l : ULift.{u + 1} (Labels V.left S) ↦ l.down y) (ha g hp)).trans
      (ht g hp y).symm

/-- The sheaf of locally constant labels on a simplicial scheme. -/
def labelSheaf : SetSheaf X := ⟨labelSections X S, labelSections_isSheaf X S⟩

end EtaleHomotopy
