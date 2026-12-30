/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Classifier

/-!
# Classifying all cartesian covers of a category fibred in groupoids

On a category fibred in groupoids every arrow is strongly cartesian.
A fibred functor into FÉt therefore recovers pullback squares for all
transitions. This proves essential surjectivity of classification.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory AlgebraicGeometry

universe u v w

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {D : Type w} [Category.{v} D] {r : D ⥤ BigFppfOver B S hS}

section Extract

local notation "π" => finiteEtaleProjection B S hS
local notation "U" => BigFppfOver.toScheme B S hS

variable (G : D ⥤ FiniteEtaleCovers B S hS)
  (hG : Functor.IsFibredOneMorphism (G ⋙ finiteEtaleProjection B S hS)
    (finiteEtaleProjection B S hS) G)
  (hp : (G ⋙ finiteEtaleProjection B S hS).IsFiberedInGroupoids)

include hG hp in
/-- Every transition gives a pullback in the big site. -/
theorem pullback_of_fibred {d e : D} (a : d ⟶ e) :
    IsPullback (G.map a).left (G.obj d).hom (G.obj e).hom (G.map a).right := by
  have : (π).IsStronglyCartesian (G.map a).right (G.map a) :=
    hG.map_isStronglyCartesian _ _ (hp.isStronglyCartesian a)
  have h := finiteEtaleProjection_isPullback_of_isCartesian B S hS
    (G.map a).right (G.map a) rfl rfl inferInstance
  simpa only [eqToHom_refl, Category.comp_id] using h

/-- Take the left side of each finite étale arrow and its structure map to the test. -/
def readClassifier : Cover ((G ⋙ π) ⋙ U) where
  total := G ⋙ MorphismProperty.Arrow.forget _ _ _ ⋙ Arrow.leftFunc ⋙ U
  proj :=
    { app := fun d => (U).map (G.obj d).hom
      naturality := fun _ _ a => by
        change (U).map (G.map a).left ≫ (U).map _ = (U).map _ ≫ (U).map (G.map a).right
        rw [← Functor.map_comp, ← Functor.map_comp, MorphismProperty.Arrow.w] }
  cartesian a := (pullback_of_fibred G hG hp a).map U
  finiteEtale d := IsFiniteEtale.of_stacks (G.obj d).prop

/-- The recovered object differs only by the factorization of its map to S. -/
def readComponent (d : D) :
    (readClassifier G hG hp).classifier.obj d ≅ G.obj d :=
  MorphismProperty.Arrow.isoMk
    (Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ (G.obj d).left.hom = (G.obj d).hom.left ≫ (G.obj d).right.hom
      exact (Category.id_comp _).trans (Over.w (G.obj d).hom).symm))
    (Iso.refl _) (Over.OverMorphism.ext
      ((Category.id_comp (G.obj d).hom.left).trans (Category.comp_id _).symm))

/-- This comparison is natural on the entire test category. -/
def readIso : (readClassifier G hG hp).classifier ≅ G :=
  NatIso.ofComponents (readComponent G hG hp) (by
    intro d e a
    apply MorphismProperty.Arrow.Hom.ext
    · apply Over.OverMorphism.ext
      exact (Category.comp_id (G.map a).left.left).trans (Category.id_comp _).symm
    · exact (Category.comp_id (G.map a).right).trans (Category.id_comp _).symm)

end Extract

/-- A based functor preserving cartesian lifts comes from a cover. -/
theorem exists_cover (hp : r.IsFiberedInGroupoids)
    (A : Functor.FibredMor r (finiteEtaleProjection B S hS)) :
    ∃ X : Cover (r ⋙ BigFppfOver.toScheme B S hS), Nonempty (X.classified ≅ A) := by
  obtain ⟨G, hG⟩ := A
  have h := hG.comp_eq
  subst r
  refine ⟨readClassifier G hG hp, ⟨Functor.FibredMor.isoMk (readIso G hG hp) ?_⟩⟩
  exact fun d => finiteEtaleProjection_isHomLift B S hS ((readIso G hG hp).hom.app d)

/-- Cartesian covers of a category fibred in groupoids are classified by the fppf stack
of finite étale schemes, with based natural transformations as morphisms. -/
def classification (hp : r.IsFiberedInGroupoids) :
    Cover (r ⋙ BigFppfOver.toScheme B S hS) ≌
      Functor.FibredMor r (finiteEtaleProjection B S hS) := by
  let : (classify r).IsEquivalence :=
    { faithful := (classifyFullyFaithful r).faithful
      full := (classifyFullyFaithful r).full
      essSurj := ⟨exists_cover hp⟩ }
  exact (classify r).asEquivalence

end Nyll.ModuliOfCurves.Cover
