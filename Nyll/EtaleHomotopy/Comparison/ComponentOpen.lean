/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.ComponentSections

/-!
# Component opens in the simplicial étale site

Choose the open subscheme associated to each connected component and
record its universal property in the étale category. These opens form
a disjoint covering family.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy.EtaleOpen

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  (V : EtaleOpen X) (x : ConnectedComponents V.left)

/-- The canonical open subscheme for a component label. -/
def partOpen : V.left.Opens :=
  have := ComponentSections.isLocallyNoetherian V
  componentOpen (ConnectedComponents.surjective_coe x).choose

instance : ConnectedSpace (V.partOpen x : Scheme.{u}) := by
  have := ComponentSections.isLocallyNoetherian V
  exact componentOpen_connectedSpace (ConnectedComponents.surjective_coe x).choose

theorem mem_partOpen_iff {v : V.left} :
    v ∈ V.partOpen x ↔ ConnectedComponents.mk v = x := by
  have := ComponentSections.isLocallyNoetherian V
  exact mem_componentOpen_iff.trans
    (by rw [(ConnectedComponents.surjective_coe x).choose_spec])

/-- The connected component viewed as an étale open. -/
def part : EtaleOpen X :=
  (levelInclusion X V.level).obj (Scheme.Etale.mk ((V.partOpen x).ι ≫ V.hom))

instance : ConnectedSpace (V.part x).left :=
  inferInstanceAs (ConnectedSpace (V.partOpen x : Scheme.{u}))

/-- The inclusion of a connected component. -/
def partι : V.part x ⟶ V :=
  (levelInclusion X V.level).map (MorphismProperty.Over.homMk
    (A := (V.part x).obj) (B := V.obj) (V.partOpen x).ι rfl)

instance : Mono (V.partι x) where
  right_cancellation {T} f g h := by
    have a := congrArg (fun r : T ⟶ V ↦ r.base) h
    change f.base ≫ 𝟙 _ = g.base ≫ 𝟙 _ at a
    rw [Category.comp_id, Category.comp_id] at a
    exact EtaleOpen.hom_ext a ((cancel_mono (V.partOpen x).ι).mp
      (congrArg (fun r : T ⟶ V ↦ r.left) h))

theorem component_partι (v : (V.part x).left) :
    ConnectedComponents.mk ((V.partι x).left v) = x :=
  (V.mem_partOpen_iff x).mp v.property

theorem partι_cover : Sieve.ofArrows V.part V.partι ∈ etaleTopology X V := by
  intro v
  let c := ConnectedComponents.mk v
  let p : (V.part c).obj ⟶ V.obj := MorphismProperty.Over.homMk (V.partOpen c).ι rfl
  refine ⟨(V.part c).obj, p, ?_, ⟨v, (V.mem_partOpen_iff c).mpr rfl⟩, rfl⟩
  exact (Sieve.mem_ofArrows_iff V.part V.partι _).mpr ⟨c, 𝟙 _, (Category.id_comp (V.partι c)).symm⟩

variable {V} {W T : EtaleOpen X}

/-- A map landing in a single connected component factors through the
corresponding object of the site. -/
def factorPart (f : T ⟶ V) (x : ConnectedComponents V.left)
    (h : ∀ t : T.left, ConnectedComponents.mk (f.left t) = x) : T ⟶ V.part x :=
  let p := IsOpenImmersion.lift (V.partOpen x).ι f.left (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    exact (V.mem_partOpen_iff x).mpr (h t))
  ⟨f.base, p, by
    change p ≫ (V.partOpen x).ι ≫ V.hom = _
    rw [← Category.assoc, IsOpenImmersion.lift_fac, f.w]
    rfl⟩

@[reassoc]
theorem factorPart_partι (f : T ⟶ V) (x : ConnectedComponents V.left)
    (h : ∀ t : T.left, ConnectedComponents.mk (f.left t) = x) :
    factorPart f x h ≫ V.partι x = f :=
  EtaleOpen.hom_ext (Category.comp_id f.base) (IsOpenImmersion.lift_fac (V.partOpen x).ι f.left _)

/-- The map between corresponding connected components. -/
def partMap (f : T ⟶ V) {x : ConnectedComponents T.left} {y : ConnectedComponents V.left}
    (h : schemeComponents.map f.left x = y) : T.part x ⟶ V.part y :=
  factorPart (T.partι x ≫ f) y (fun t ↦
    (congrArg (schemeComponents.map f.left) (T.component_partι x t)).trans h)

@[reassoc]
theorem partMap_partι (f : T ⟶ V) {x : ConnectedComponents T.left}
    {y : ConnectedComponents V.left} (h : schemeComponents.map f.left x = y) :
    partMap f h ≫ V.partι y = T.partι x ≫ f :=
  factorPart_partι _ _ _

end EtaleHomotopy.EtaleOpen
