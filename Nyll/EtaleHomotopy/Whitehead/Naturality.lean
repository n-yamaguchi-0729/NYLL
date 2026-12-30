/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Refinement

/-!
# Comparing refinements with the original diagrams

The localization of the strict square realizes the given transitions.
These formulas transport both homotopy groups and local systems.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w t u

namespace EtaleHomotopy.Whitehead.Stage.Refinement

open PointedSSet Coskeleton

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q}
  {s r : Stage f} (d : Refinement s r)

@[reassoc]
theorem source_naturality :
    (P.diagram.map d.left).hom ≫ r.sourceIso.hom =
      s.sourceIso.hom ≫ pointedHomotopyType.map d.src :=
  model_naturality d.src_spec

@[reassoc]
theorem target_naturality :
    (Q.diagram.map d.right).hom ≫ r.targetIso.hom =
      s.targetIso.hom ≫ pointedHomotopyType.map d.tgt := by
  have h := congrArg toLocalization.map d.tgt_spec
  erw [toLocalization.map_comp, toLocalization.map_comp] at h
  apply (cancel_mono (toLocalization.mapIso r.projectionIso).hom).mp
  erw [Category.assoc, targetIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Category.assoc, ← toLocalization_quotient, h,
    targetIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  exact comparisonIso.hom.naturality (Q.diagram.map d.right).hom

end EtaleHomotopy.Whitehead.Stage.Refinement
