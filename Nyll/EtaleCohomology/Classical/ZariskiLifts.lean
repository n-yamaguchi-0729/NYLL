/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ZariskiH0Ext
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Local lifts of global sections on the small étale site

An étale sheaf may be evaluated on Zariski opens. The comparison with
degree-zero cohomology is compatible with maps of coefficients and
transports actual gluing of local sections back to cohomology.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace

namespace EtaleCohomology.Classical

local instance (X : Scheme.{u}) :
    IsGrothendieckAbelian.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology.{u, u + 1, u} X AddCommGrpCat.{u}

variable {X : Scheme.{u}} {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}

/-- Sections of an abelian étale sheaf on an open subscheme. -/
abbrev openSections (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : X.Opens) :
    AddCommGrpCat.{u} := F.obj.obj (op ((opensToEtale X).obj U))

/-- The coefficient map on an open subscheme. -/
abbrev onOpen (f : F ⟶ G) (U : X.Opens) : openSections F U ⟶ openSections G U :=
  f.hom.app (op ((opensToEtale X).obj U))

/-- Restriction between open subschemes. -/
abbrev restrictOpen (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {U V : X.Opens} (h : V ≤ U) : openSections F U ⟶ openSections F V :=
  F.obj.map ((opensToEtale X).map (homOfLE h)).op

/-- Evaluation of a degree-zero class on an open subscheme. -/
def evaluateOpen (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : X.Opens) :
    Sheaf.H.{u} F 0 →+ openSections F U :=
  let hT := MorphismProperty.Over.mkIdTerminal
    (show MorphismProperty Scheme.{u} from @Etale) X
  (F.obj.map (hT.from ((opensToEtale X).obj U)).op).hom.comp
    (Sheaf.H.equiv₀.{u} F hT).toAddMonoidHom

/-- Restriction commutes with maps of coefficients. -/
theorem restrictOpen_onOpen (f : F ⟶ G) {U V : X.Opens} (h : V ≤ U)
    (x : openSections F U) :
    restrictOpen G h (onOpen f U x) = onOpen f V (restrictOpen F h x) :=
  (ConcreteCategory.congr_hom (f.hom.naturality ((opensToEtale X).map (homOfLE h)).op) x).symm

/-- Restricting the image in degree zero agrees with the image of the restriction. -/
theorem evaluateOpen_map (f : F ⟶ G) (U : X.Opens) (x : Sheaf.H.{u} F 0) :
    evaluateOpen G U (Sheaf.H.map.{u} f 0 x) = onOpen f U (evaluateOpen F U x) := by
  let hT := MorphismProperty.Over.mkIdTerminal
    (show MorphismProperty Scheme.{u} from @Etale) X
  let t := hT.from ((opensToEtale X).obj U)
  change G.obj.map t.op (Sheaf.H.equiv₀.{u} G hT (Sheaf.H.map.{u} f 0 x)) =
    onOpen f U (F.obj.map t.op (Sheaf.H.equiv₀.{u} F hT x))
  refine (congrArg (fun z => G.obj.map t.op z) (Sheaf.H.equiv₀_naturality.{u}
    (J := X.smallEtaleTopology) (F := F) (G := G) hT f x).symm).trans ?_
  exact (ConcreteCategory.congr_hom (f.hom.naturality t.op) (Sheaf.H.equiv₀.{u} F hT x)).symm

/-- Glue sections on open neighbourhoods indexed by points into a class in degree zero. -/
theorem exists_evaluateOpen (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (U : X → X.Opens) (hu : ∀ x, x ∈ U x) (s : ∀ x, openSections F (U x))
    (hs : ∀ x y, restrictOpen F (inf_le_left : U x ⊓ U y ≤ U x) (s x) =
      restrictOpen F (inf_le_right : U x ⊓ U y ≤ U y) (s y)) :
    ∃ a : Sheaf.H.{u} F 0, ∀ x, evaluateOpen F (U x) a = s x := by
  let hT := MorphismProperty.Over.mkIdTerminal
    (show MorphismProperty Scheme.{u} from @Etale) X
  let e := etaleZariskiGlobalSectionsIso X AddCommGrpCat.{u} F
  let ZF : TopCat.Sheaf AddCommGrpCat.{u} X := (etaleZariskiRestriction X AddCommGrpCat.{u}).obj F
  have hcover : (⊤ : X.Opens) ≤ iSup U := fun x _ => Opens.mem_iSup.mpr ⟨x, hu x⟩
  obtain ⟨t, ht, _⟩ := ZF.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hcover s hs
  refine ⟨(Sheaf.H.equiv₀.{u} F hT).symm (e.hom t), fun x => ?_⟩
  have hres : e.inv ≫ ZF.obj.map (homOfLE (show U x ≤ ⊤ from le_top)).op =
      F.obj.map (hT.from ((opensToEtale X).obj (U x))).op := by
    refine (etaleZariskiGlobalSectionsIso_inv_restrict X AddCommGrpCat.{u} F (U x)).trans ?_
    exact congrArg (fun j : (opensToEtale X).obj (U x) ⟶ Scheme.Etale.mk (𝟙 X) =>
      F.obj.map j.op) (hT.hom_ext _ _)
  have ha : e.inv (e.hom t) = t := ConcreteCategory.congr_hom e.hom_inv_id t
  change F.obj.map (hT.from ((opensToEtale X).obj (U x))).op
    (Sheaf.H.equiv₀.{u} F hT ((Sheaf.H.equiv₀.{u} F hT).symm (e.hom t))) = _
  rw [AddEquiv.apply_symm_apply, ← hres]
  change ZF.obj.map _ (e.inv (e.hom t)) = _
  rw [ha]
  exact ht x

end EtaleCohomology.Classical
