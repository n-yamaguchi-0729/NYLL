/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.FieldExtensionDescent.Limit
public import StacksFrontier.AlgebraicGeometry.LimitDescentGlueing.Glueing

/-!
# Descending a finitely presented morphism over a given model

Apply the finite presentation limit theorem to the base changes of a
model over the ground field. Both Cartesian squares matter here. The
parameter open is first spread out over a finite field, then the total
space of the smooth family is spread out over that open.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry.SmoothPencil

open FieldExtensionDescent

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {S T X : Scheme.{u}} (f : S ⟶ Spec (.of k))
    (d : T ⟶ S) (p : T ⟶ Spec (.of K))
    (sq : IsPullback d p f (Spec.map (CommRingCat.ofHom (algebraMap k K))))

private theorem stage_fst {a b : Over (Spec (.of k))} (t : a ⟶ b) :
    ((Over.pullback f).map t).left ≫ pullback.fst b.hom f =
      pullback.fst a.hom f ≫ t.left := by
  simp only [Over.pullback_map_left, pullback.lift_fst]

private theorem stage_square (i : (FGSubalgebra k K)ᵒᵖ) :
    let t := (baseChangeLimitCone k K f).cone.extend sq.flip.isoPullback.hom
    t.π.app i ≫ pullback.snd ((specDiagram k K).obj i).hom f = d ∧
    IsPullback (t.π.app i) p (pullback.fst ((specDiagram k K).obj i).hom f)
      (Spec.map (CommRingCat.ofHom (algebraMap (i.unop : Subalgebra k K) K))) := by
  let t := (baseChangeLimitCone k K f).cone.extend sq.flip.isoPullback.hom
  let a := (specLimitCone k K).cone.π.app i
  let b := ((specDiagram k K).obj i).hom
  have hd : t.π.app i ≫ pullback.snd b f = d := by
    exact (Category.assoc _ _ _).trans
      ((congrArg (sq.flip.isoPullback.hom ≫ ·) (Over.w ((Over.pullback f).map a))).trans
        sq.flip.isoPullback_hom_snd)
  have hp : t.π.app i ≫ pullback.fst b f = p ≫ a.left := by
    exact (Category.assoc _ _ _).trans
      ((congrArg (sq.flip.isoPullback.hom ≫ ·) (stage_fst f a)).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ a.left) sq.flip.isoPullback_hom_fst)))
  have ho : IsPullback (t.π.app i ≫ pullback.snd b f) p f (a.left ≫ b) := by
    erw [hd, show a.left ≫ b = (specLimitCone k K).cone.pt.hom from Over.w a]
    exact sq
  exact ⟨hd, ho.of_right hp (IsPullback.of_hasPullback b f).flip⟩

include sq in
/-- A morphism of finite presentation descends over a finitely generated
coefficient subalgebra of the extension field. -/
theorem exists_field_stage [CompactSpace S] [QuasiSeparatedSpace S]
    (g : X ⟶ T) [LocallyOfFinitePresentation g] [QuasiCompact g] [QuasiSeparated g] :
    ∃ (A : Subalgebra k K), A.FG ∧ ∃ (T₀ X₀ : Scheme.{u})
        (a : T₀ ⟶ S) (b : T₀ ⟶ Spec (.of A)) (e : T ⟶ T₀)
        (g₀ : X₀ ⟶ T₀) (r : X ⟶ X₀),
      IsPullback a b f (Spec.map (CommRingCat.ofHom (algebraMap k A))) ∧
      e ≫ a = d ∧ IsPullback e p b (Spec.map (CommRingCat.ofHom (algebraMap A K))) ∧
      FinitePresentation g₀ ∧ IsPullback r g g₀ e := by
  let D := FieldExtensionDescent.baseChangeDiagram k K f
  let c := (baseChangeLimitCone k K f).cone.extend sq.flip.isoPullback.hom
  have hc : IsLimit c :=
    by
      let e : T ≅ (baseChangeLimitCone k K f).cone.pt := sq.flip.isoPullback
      exact IsLimit.extendIso (s := (baseChangeLimitCone k K f).cone) e.hom
        (baseChangeLimitCone k K f).isLimit
  have hg : FinitePresentation g := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨i, X₀, g₀, r, hp, hb⟩ :=
    LimitDescent.exists_isPullback_of_finitePresentation D c hc g hg
  let b := ((specDiagram k K).obj i).hom
  exact ⟨i.unop.val, i.unop.property, D.obj i, X₀, pullback.snd b f, pullback.fst b f,
    c.π.app i, g₀, r, (IsPullback.of_hasPullback b f).flip, (stage_square f d p sq i).1,
    (stage_square f d p sq i).2, hp, hb⟩

end AlgebraicGeometry.SmoothPencil
