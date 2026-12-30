/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Components

/-!
# Finite colimits of cartesian finite étale covers

Construct the universal object over every test. Preservation by base change
makes its transition squares cartesian. Joint uniqueness of the inclusions
then gives the functor laws and compatibility of all the universal maps.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry BaseChange

universe u v w

variable {D : Type w} [Category.{v} D] {r : D ⥤ Scheme.{u}}
  {J : Type} [SmallCategory J] [FinCategory J] (K : J ⥤ Cover r)

namespace TestColimit

variable {d e : D}

private abbrev value (a : D) : FiniteEtale (r.obj a) := colimit (K ⋙ evaluation r a)

private abbrev leg (a : D) (j : J) := colimit.ι (K ⋙ evaluation r a) j

private def transition (f : d ⟶ e) :
    value K d ≅ (FiniteEtale.pullback (r.map f)).obj (value K e) :=
  colim.mapIso (Functor.isoWhiskerLeft K (evaluationIso r f)) ≪≫
    (preservesColimitIso (FiniteEtale.pullback (r.map f)) (K ⋙ evaluation r e)).symm

private theorem leg_transition (f : d ⟶ e) (j : J) :
    leg K d j ≫ (transition K f).hom =
      (evaluationIso r f).hom.app (K.obj j) ≫ (FiniteEtale.pullback (r.map f)).map (leg K e j) := by
  let P := FiniteEtale.pullback (r.map f)
  let i := Functor.isoWhiskerLeft K (evaluationIso r f)
  let t := preservesColimitIso P (K ⋙ evaluation r e)
  change colimit.ι (K ⋙ evaluation r d) j ≫ colimMap i.hom ≫ t.inv = _
  rw [← Category.assoc, ι_colimMap, Category.assoc]
  exact congrArg (i.hom.app j ≫ ·) (ι_preservesColimitIso_inv P (K ⋙ evaluation r e) j)

private def arrow (f : d ⟶ e) : (value K d).left ⟶ (value K e).left :=
  top (r.map f) (transition K f).hom

private theorem over (f : d ⟶ e) :
    arrow K f ≫ (value K e).hom = (value K d).hom ≫ r.map f :=
  top_over (r.map f) (transition K f).hom

private theorem leg_arrow (f : d ⟶ e) (j : J) :
    underlying (leg K d j) ≫ arrow K f =
      (K.obj j).total.map f ≫ underlying (leg K e j) := by
  have h := congrArg (top (r.map f)) (leg_transition K f j)
  rw [comp_top, top_comp, top_evaluation] at h
  exact h

private theorem ext (f : d ⟶ e) (B : FiniteEtale (r.obj e))
    {x y : (value K d).left ⟶ B.left}
    (hx : x ≫ B.hom = (value K d).hom ≫ r.map f)
    (hy : y ≫ B.hom = (value K d).hom ≫ r.map f)
    (h : ∀ j, underlying (leg K d j) ≫ x = underlying (leg K d j) ≫ y) :
    x = y := by
  have ht : BaseChange.lift (A := value K d) (B := B) (r.map f) x hx =
      BaseChange.lift (A := value K d) (B := B) (r.map f) y hy := by
    apply colimit.hom_ext
    intro j
    apply top_ext (r.map f)
    rw [comp_top, comp_top, top_lift, top_lift]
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
      exact (leg_arrow K (𝟙 d) j).trans ((congrArg (· ≫ underlying (leg K d j))
        ((K.obj j).total.map_id d)).trans ((Category.id_comp _).trans (Category.comp_id _).symm))
  · intro d e k f g
    change arrow K (f ≫ g) = arrow K f ≫ arrow K g
    refine ext K (f ≫ g) (value K k) (over K (f ≫ g)) ?_ ?_
    · rw [Category.assoc, over, ← Category.assoc, over, Category.assoc, r.map_comp]
    · intro j
      let X := (K.obj j).total
      let p := fun a => underlying (leg K a j)
      have sq (a b : D) (q : a ⟶ b) : CommSq (X.map q) (p a) (p b) (arrow K q) :=
        ⟨(leg_arrow K q j).symm⟩
      exact (leg_arrow K (f ≫ g) j).trans ((congrArg (· ≫ p k) (X.map_comp f g)).trans
        ((sq d e f).horiz_comp (sq e k g)).w)

private def cocone : Cocone K where
  pt := object K
  ι :=
    { app := fun j => ofComponents (X := K.obj j) (Y := object K)
        (fun d => leg K d j) (fun {_ _} f => (leg_arrow K f j).symm)
      naturality := by
        intro i j a
        erw [Functor.const_obj_map, Category.comp_id]
        apply evaluation_ext
        intro d
        exact colimit.w (K ⋙ evaluation r d) a }

private abbrev atTest (s : Cocone K) (a : D) :=
  colimit.desc (K ⋙ evaluation r a) ((evaluation r a).mapCocone s)

private theorem leg_atTest (s : Cocone K) (a : D) (j : J) :
    underlying (leg K a j) ≫ underlying (atTest K s a) = (s.ι.app j).map.app a :=
  congrArg underlying (colimit.ι_desc ((evaluation r a).mapCocone s) j)

private def descCocone (s : Cocone K) : (cocone K).pt ⟶ s.pt := by
  refine ofComponents (fun a => atTest K s a) ?_
  intro d e f
  change arrow K f ≫ underlying (atTest K s e) = underlying (atTest K s d) ≫ s.pt.total.map f
  refine ext K f ((evaluation r e).obj s.pt) ?_ ?_ ?_
  · erw [Category.assoc, underlying_over]
    exact over K f
  · change (_ ≫ s.pt.total.map f) ≫ s.pt.proj.app e = _
    erw [Category.assoc, s.pt.proj.naturality, ← Category.assoc, underlying_over]
  · intro j
    erw [← Category.assoc, leg_arrow, Category.assoc, leg_atTest, ← Category.assoc, leg_atTest]
    exact (s.ι.app j).map.naturality f

private def universal : IsColimit (cocone K) where
  desc := descCocone K
  fac s j := evaluation_ext (fun d => colimit.ι_desc ((evaluation r d).mapCocone s) j)
  uniq s m hm := by
    apply evaluation_ext
    intro d
    apply colimit.hom_ext
    intro j
    exact (congrArg (evaluation r d).map (hm j)).trans
      (colimit.ι_desc ((evaluation r d).mapCocone s) j).symm

end TestColimit

open TestColimit

instance : HasFiniteColimits (Cover r) where
  out _ _ _ := ⟨fun K => ⟨⟨TestColimit.cocone K, universal K⟩⟩⟩

instance (d : D) : PreservesFiniteColimits (evaluation r d) where
  preservesFiniteColimits _ _ _ := ⟨fun {K} =>
    preservesColimit_of_preserves_colimit_cocone (universal K)
      (colimit.isColimit (K ⋙ evaluation r d))⟩

/-- For a finite diagram the colimit property can be checked on every test. -/
def isColimitOfEvaluation {K : J ⥤ Cover r} (c : Cocone K)
    (h : ∀ d, IsColimit ((evaluation r d).mapCocone c)) : IsColimit c := by
  let s := colimit.cocone K
  let u : IsColimit s := colimit.isColimit K
  let k := u.desc c
  have hk (d : D) : IsIso ((evaluation r d).map k) := by
    let w := isColimitOfPreserves (evaluation r d) u
    let e := w.coconePointUniqueUpToIso (h d)
    have he : (evaluation r d).map k = e.hom := by
      apply w.hom_ext
      intro j
      change (evaluation r d).map (s.ι.app j) ≫ (evaluation r d).map k = _
      rw [← Functor.map_comp]
      change (evaluation r d).map (s.ι.app j ≫ u.desc c) = _
      rw [u.fac]
      exact (w.fac ((evaluation r d).mapCocone c) j).symm
    rw [he]
    infer_instance
  let : IsIso k := isIso_of_evaluation k hk
  exact IsColimit.ofIsoColimit u (Cocone.ext (asIso k) (u.fac c))

end Nyll.ModuliOfCurves.Cover
