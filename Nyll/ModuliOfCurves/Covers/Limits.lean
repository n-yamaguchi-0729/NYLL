/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Components

/-!
# Finite limits of cartesian finite étale covers

Construct the universal object over every test. Preservation by base change
makes its transition squares cartesian. Joint uniqueness of the projections
then gives the functor laws and compatibility of all the universal maps.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry BaseChange

universe u v w

variable {D : Type w} [Category.{v} D] {r : D ⥤ Scheme.{u}}
  {J : Type} [SmallCategory J] [FinCategory J] (K : J ⥤ Cover r)

namespace TestLimit

variable {d e : D}

private abbrev value (a : D) : FiniteEtale (r.obj a) := limit (K ⋙ evaluation r a)

private abbrev leg (a : D) (j : J) := limit.π (K ⋙ evaluation r a) j

private def transition (f : d ⟶ e) :
    value K d ≅ (FiniteEtale.pullback (r.map f)).obj (value K e) :=
  lim.mapIso (Functor.isoWhiskerLeft K (evaluationIso r f)) ≪≫
    (preservesLimitIso (FiniteEtale.pullback (r.map f)) (K ⋙ evaluation r e)).symm

private theorem transition_leg (f : d ⟶ e) (j : J) :
    (transition K f).hom ≫ (FiniteEtale.pullback (r.map f)).map (leg K e j) =
      leg K d j ≫ (evaluationIso r f).hom.app (K.obj j) := by
  let P := FiniteEtale.pullback (r.map f)
  let i := Functor.isoWhiskerLeft K (evaluationIso r f)
  let t := preservesLimitIso P (K ⋙ evaluation r e)
  change (limMap i.hom ≫ t.inv) ≫ P.map (limit.π (K ⋙ evaluation r e) j) = _
  rw [← preservesLimitIso_hom_π P (K ⋙ evaluation r e) j, Category.assoc,
    Iso.inv_hom_id_assoc]
  exact limMap_π i.hom j

private def arrow (f : d ⟶ e) : (value K d).left ⟶ (value K e).left :=
  top (r.map f) (transition K f).hom

private theorem over (f : d ⟶ e) :
    arrow K f ≫ (value K e).hom = (value K d).hom ≫ r.map f :=
  top_over (r.map f) (transition K f).hom

private theorem arrow_leg (f : d ⟶ e) (j : J) :
    arrow K f ≫ underlying (leg K e j) =
      underlying (leg K d j) ≫ (K.obj j).total.map f := by
  have h := congrArg (top (r.map f)) (transition_leg K f j)
  rw [top_comp, comp_top, top_evaluation] at h
  exact h

private theorem ext (f : d ⟶ e) (A : FiniteEtale (r.obj d))
    {x y : A.left ⟶ (value K e).left}
    (hx : x ≫ (value K e).hom = A.hom ≫ r.map f)
    (hy : y ≫ (value K e).hom = A.hom ≫ r.map f)
    (h : ∀ j, x ≫ underlying (leg K e j) = y ≫ underlying (leg K e j)) :
    x = y := by
  have ht : BaseChange.lift (A := A) (B := value K e) (r.map f) x hx =
      BaseChange.lift (A := A) (B := value K e) (r.map f) y hy := by
    apply (isLimitOfPreserves (FiniteEtale.pullback (r.map f))
      (limit.isLimit (K ⋙ evaluation r e))).hom_ext
    intro j
    apply top_ext (r.map f)
    change top _ (_ ≫ (FiniteEtale.pullback (r.map f)).map (leg K e j)) =
      top _ (_ ≫ (FiniteEtale.pullback (r.map f)).map (leg K e j))
    rw [top_comp, top_comp, top_lift, top_lift]
    exact h j
  have hh := congrArg (top (r.map f)) ht
  rw [top_lift, top_lift] at hh
  exact hh

private def object : Cover r := by
  refine ofBaseChangeIsos (r := r) (value K) (fun {_ _} f => transition K f) ?_ ?_
  · intro d
    change arrow K (𝟙 d) = 𝟙 (value K d).left
    refine ext K (𝟙 d) (value K d) (over K (𝟙 d)) ?_ ?_
    · erw [Category.id_comp, r.map_id, Category.comp_id]
    · intro j
      exact (arrow_leg K (𝟙 d) j).trans ((congrArg (underlying (leg K d j) ≫ ·)
        ((K.obj j).total.map_id d)).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
  · intro d e k f g
    change arrow K (f ≫ g) = arrow K f ≫ arrow K g
    refine ext K (f ≫ g) (value K d) (over K (f ≫ g)) ?_ ?_
    · rw [Category.assoc, over, ← Category.assoc, over, Category.assoc, r.map_comp]
    · intro j
      let X := (K.obj j).total
      let p := fun a => underlying (leg K a j)
      have sq (a b : D) (q : a ⟶ b) : CommSq (arrow K q) (p a) (p b) (X.map q) :=
        ⟨arrow_leg K q j⟩
      exact (arrow_leg K (f ≫ g) j).trans ((congrArg (p d ≫ ·) (X.map_comp f g)).trans
        ((sq d e f).horiz_comp (sq e k g)).w.symm)

private def cone : Cone K where
  pt := object K
  π :=
    { app := fun j => ofComponents (X := object K) (Y := K.obj j)
        (fun d => leg K d j) (fun {_ _} f => arrow_leg K f j)
      naturality := by
        intro i j a
        erw [Functor.const_obj_map, Category.id_comp]
        apply evaluation_ext
        intro d
        exact (limit.w (K ⋙ evaluation r d) a).symm }

private abbrev atTest (s : Cone K) (a : D) :=
  limit.lift (K ⋙ evaluation r a) ((evaluation r a).mapCone s)

private theorem atTest_leg (s : Cone K) (a : D) (j : J) :
    underlying (atTest K s a) ≫ underlying (leg K a j) = (s.π.app j).map.app a :=
  congrArg underlying (limit.lift_π ((evaluation r a).mapCone s) j)

private def liftCone (s : Cone K) : s.pt ⟶ (cone K).pt := by
  refine ofComponents (fun a => atTest K s a) ?_
  intro d e f
  change s.pt.total.map f ≫ underlying (atTest K s e) = underlying (atTest K s d) ≫ arrow K f
  refine ext K f ((evaluation r d).obj s.pt) ?_ ?_ ?_
  · erw [Category.assoc, underlying_over]
    exact s.pt.proj.naturality f
  · rw [Category.assoc, over, ← Category.assoc, underlying_over]
    rfl
  · intro j
    erw [Category.assoc, atTest_leg, Category.assoc, arrow_leg, ← Category.assoc, atTest_leg]
    exact (s.π.app j).map.naturality f

private def universal : IsLimit (cone K) where
  lift := liftCone K
  fac s j := evaluation_ext (fun d => limit.lift_π ((evaluation r d).mapCone s) j)
  uniq s m hm := by
    apply evaluation_ext
    intro d
    apply limit.hom_ext
    intro j
    exact (congrArg (evaluation r d).map (hm j)).trans
      (limit.lift_π ((evaluation r d).mapCone s) j).symm

end TestLimit

open TestLimit

instance : HasFiniteLimits (Cover r) where
  out _ _ _ := ⟨fun K => ⟨⟨TestLimit.cone K, universal K⟩⟩⟩

instance (d : D) : PreservesFiniteLimits (evaluation r d) where
  preservesFiniteLimits _ _ _ := ⟨fun {K} =>
    preservesLimit_of_preserves_limit_cone (universal K) (limit.isLimit (K ⋙ evaluation r d))⟩

end Nyll.ModuliOfCurves.Cover
