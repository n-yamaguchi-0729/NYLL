/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Spaces.Configuration

/-!
# Cartesian compatibility for configurations of algebraic spaces

A tuple over a fixed base point lifts uniquely through a cartesian square.
The same argument applies to all restrictions of the tuple. Thus formation
of the configuration presheaf commutes with every base change.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Spaces

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

section Points

variable {C : Type (u + 1)} [Category.{u} C] {F G H I : Cᵒᵖ ⥤ Type u}
  {a : F ⟶ H} {p : F ⟶ G} {q : H ⟶ I} {b : G ⟶ I}
  (h : IsPullback a p q b) {T : Cᵒᵖ}

include h

/-- Points of a pullback presheaf are determined by their two images. -/
theorem point_ext {x y : F.obj T} (ha : a.app T x = a.app T y)
    (hp : p.app T x = p.app T y) : x = y := by
  have ht : IsPullback (a.app T) (p.app T) (q.app T) (b.app T) :=
    h.map ((evaluation _ (Type u)).obj T)
  exact ((Types.isPullback_iff _ _ _ _).mp ht).2.1 x y ⟨ha, hp⟩

/-- The pullback condition gives a lift of each compatible pair. -/
theorem point_lift (x : H.obj T) (y : G.obj T) (he : q.app T x = b.app T y) :
    ∃ z, a.app T z = x ∧ p.app T z = y := by
  have ht : IsPullback (a.app T) (p.app T) (q.app T) (b.app T) :=
    h.map ((evaluation _ (Type u)).obj T)
  exact ((Types.isPullback_iff _ _ _ _).mp ht).2.2 x y he

end Points

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F G H I : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {a : F ⟶ H} {p : F ⟶ G} {q : H ⟶ I} {b : G ⟶ I}
  (h : IsPullback a p q b) (ι : Type)

/-- Projection of a configuration to its common base point. -/
def structureMap (p : F ⟶ G) (ι : Type) : (configuration p ι).toFunctor ⟶ G :=
  (configuration p ι).ι ≫ proj p ι

/-- Push the coordinates to the original space. Cartesianity prevents new collisions. -/
def mapTuple {T : (BigFppfOver B S hS)ᵒᵖ} (t : Tuple p ι T) : Tuple q ι T where
  base := b.app T t.base
  coord i := a.app T (t.coord i)
  over i := (ConcreteCategory.congr_hom (NatTrans.congr_app h.w T) (t.coord i)).trans
    (congrArg (b.app T) (t.over i))

include h in
theorem mapTuple_mem {T : (BigFppfOver B S hS)ᵒᵖ} (t : Tuple p ι T)
    (ht : t ∈ (configuration p ι).obj T) :
    mapTuple h ι t ∈ (configuration q ι).obj T := by
  apply (mem_configuration q _).mpr
  intro i j hij W g he
  apply (mem_configuration p _).mp ht i j hij W g
  apply point_ext h
  · exact (a.naturality_apply g (t.coord i)).trans
      (he.trans (a.naturality_apply g (t.coord j)).symm)
  · rw [p.naturality_apply, p.naturality_apply, t.over i, t.over j]

/-- The induced morphism on the two configuration spaces. -/
def configurationMap : (configuration p ι).toFunctor ⟶ (configuration q ι).toFunctor where
  app _ := ↾fun t => ⟨mapTuple h ι t.val, mapTuple_mem h ι t.val t.property⟩
  naturality T U g := by
    apply ConcreteCategory.hom_ext
    intro t
    let s : Tuple p ι T := t.val
    refine Subtype.ext (Tuple.ext ?_ ?_)
    · exact b.naturality_apply g s.base
    · exact funext fun i => a.naturality_apply g (s.coord i)

include h in
/-- The square of configurations is itself cartesian. -/
theorem configuration_isPullback :
    IsPullback (configurationMap h ι) (structureMap p ι) (structureMap q ι) b := by
  refine isPullback_of_existsUnique_app rfl ?_
  intro T t y hy
  choose x hx hp using fun i => point_lift h (t.val.coord i) y ((t.val.over i).trans hy)
  let z : Tuple p ι T := ⟨y, x, hp⟩
  have hz : z ∈ (configuration p ι).obj T := by
    apply (mem_configuration p z).mpr
    intro i j hij W g he
    apply (mem_configuration q t.val).mp t.property i j hij W g
    rw [← hx i, ← hx j, ← a.naturality_apply, ← a.naturality_apply]
    exact congrArg (a.app W) he
  refine ⟨⟨z, hz⟩, ⟨Subtype.ext (Tuple.ext hy.symm (funext hx)), rfl⟩, ?_⟩
  rintro w ⟨hw, hwy⟩
  refine Subtype.ext (Tuple.ext hwy ?_)
  funext i
  refine point_ext h ?_ ((w.val.over i).trans (hwy.trans (hp i).symm))
  exact (congrArg (fun s : (configuration q ι).toFunctor.obj T => s.val.coord i) hw).trans
    (hx i).symm

end Nyll.ModuliOfCurves.Spaces
