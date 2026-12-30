/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Basic

/-!
# Recognition on a terminal test scheme

If the test category has a terminal object, a cartesian cover is determined
up to unique isomorphism by its finite étale scheme there. No choice of
cleavage or functorial pullback is required of a cover.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

variable {D : Type w} [Category.{v} D] {r : D ⥤ Scheme.{u}} {t : D} (h : IsTerminal t)

attribute [local instance] FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong

section Hom

variable {X Y : Cover r} (k : (evaluation r t).obj X ⟶ (evaluation r t).obj Y)

/-- The underlying scheme morphism at the terminal test. -/
def atTerminal : X.total.obj t ⟶ Y.total.obj t := k.hom.left

/-- Pull a map over the terminal scheme back into the chosen fibers of the target. -/
def liftComponent (d : D) : X.total.obj d ⟶ Y.total.obj d :=
  (Y.cartesian (h.from d)).lift (X.total.map (h.from d) ≫ atTerminal k) (X.proj.app d)
    (by
      have hk : atTerminal k ≫ Y.proj.app t = X.proj.app t := MorphismProperty.Over.w k
      rw [Category.assoc, hk, (X.cartesian _).w])

/-- Extend a morphism by the universal property of the transition squares. -/
def lift (k : (evaluation r t).obj X ⟶ (evaluation r t).obj Y) : X ⟶ Y where
  map :=
    { app := liftComponent h k
      naturality := by
        intro d e f
        apply (Y.cartesian (h.from e)).hom_ext
        · rw [Category.assoc, Category.assoc]
          rw [← Y.total.map_comp, h.hom_ext (f ≫ h.from e) (h.from d)]
          unfold liftComponent
          rw [IsPullback.lift_fst, IsPullback.lift_fst, ← Category.assoc,
            ← X.total.map_comp, h.hom_ext (f ≫ h.from e) (h.from d)]
        · rw [Category.assoc, Category.assoc, (Y.cartesian f).w, ← Category.assoc _ _ (r.map f)]
          unfold liftComponent
          rw [IsPullback.lift_snd, IsPullback.lift_snd, (X.cartesian f).w] }
  over d := (Y.cartesian (h.from d)).lift_snd _ _ _

/-- Full faithfulness includes maps of covers that are not invertible. -/
def evaluationFullyFaithful (r : D ⥤ Scheme.{u}) (h : IsTerminal t) :
    (evaluation r t).FullyFaithful where
  preimage := lift h
  map_preimage := by
    intro X Y k
    apply (FiniteEtale.forget (r.obj t)).map_injective
    apply Over.OverMorphism.ext
    change liftComponent h k t = atTerminal k
    have e : liftComponent h k t ≫ Y.total.map (h.from t) =
        X.total.map (h.from t) ≫ atTerminal k := (Y.cartesian (h.from t)).lift_fst _ _ _
    rw [h.hom_ext (h.from t) (𝟙 t), Y.total.map_id, X.total.map_id,
      Category.comp_id, Category.id_comp] at e
    exact e
  preimage_map := by
    intro X Y f
    apply Hom.ext
    apply NatTrans.ext
    funext d
    apply (Y.cartesian (h.from d)).hom_ext
    · exact ((Y.cartesian (h.from d)).lift_fst _ _ _).trans (f.map.naturality _)
    · exact ((Y.cartesian (h.from d)).lift_snd _ _ _).trans (f.over d).symm

end Hom

variable (r : D ⥤ Scheme.{u}) (A : FiniteEtale (r.obj t))

/-- Pull a single finite étale scheme back along all the maps to the terminal test. -/
def fromTerminal (h : IsTerminal t) : Cover r where
  total :=
    { obj := fun d => pullback A.hom (r.map (h.from d))
      map := fun {d e} f => pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ r.map f)
        (by rw [Category.assoc, ← r.map_comp, h.hom_ext (f ≫ h.from e) (h.from d),
          pullback.condition])
      map_id := by
        intro d
        apply pullback.hom_ext
        · rw [pullback.lift_fst, Category.id_comp]
        · rw [pullback.lift_snd, r.map_id, Category.comp_id, Category.id_comp]
      map_comp := by
        intro d e a f g
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc,
            pullback.lift_snd, r.map_comp, Category.assoc] }
  proj :=
    { app := fun _ => pullback.snd _ _
      naturality := fun _ _ _ => pullback.lift_snd _ _ _ }
  cartesian := by
    intro d e f
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback A.hom (r.map (h.from e)))
    rw [pullback.lift_fst, ← r.map_comp, h.hom_ext (f ≫ h.from e) (h.from d)]
    exact IsPullback.of_hasPullback _ _
  finiteEtale d := MorphismProperty.pullback_snd
    (P := @IsFiniteEtale) A.hom (r.map (h.from d)) inferInstance

/-- The map back to the original scheme is an isomorphism over the terminal base. -/
def fromTerminalIso (h : IsTerminal t) :
    (evaluation r t).obj (fromTerminal r A h) ≅ A := by
  have hr : IsIso (r.map (h.from t)) := by
    rw [h.hom_ext (h.from t) (𝟙 t), r.map_id]
    infer_instance
  have hfst : IsIso (pullback.fst A.hom (r.map (h.from t))) :=
    (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso hr
  refine MorphismProperty.Over.isoMk (@asIso _ _ _ _ _ hfst) ?_
  change pullback.fst _ _ ≫ A.hom = pullback.snd A.hom (r.map (h.from t))
  rw [pullback.condition, h.hom_ext (h.from t) (𝟙 t), r.map_id, Category.comp_id]

/-- Evaluation identifies cartesian covers with finite étale schemes at a terminal test. -/
def evaluationEquivalence (h : IsTerminal t) : Cover r ≌ FiniteEtale (r.obj t) := by
  let : (evaluation r t).Full := (evaluationFullyFaithful r h).full
  let : (evaluation r t).Faithful := (evaluationFullyFaithful r h).faithful
  let : (evaluation r t).EssSurj := ⟨fun A => ⟨fromTerminal r A h, ⟨fromTerminalIso r A h⟩⟩⟩
  let : (evaluation r t).IsEquivalence := {}
  exact (evaluation r t).asEquivalence

end Nyll.ModuliOfCurves.Cover
