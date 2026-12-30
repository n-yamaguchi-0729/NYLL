/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Fiber

/-!
# Invariance of cartesian covers under equivalence of test categories

Restriction along an equivalence is an equivalence of cover categories.
The induced isomorphism of profinite groups has precisely the restriction
homomorphism as its forward map.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory AlgebraicGeometry

universe u v w v' w'

variable {D : Type w} [Category.{v} D] {E : Type w'} [Category.{v'} E]
  {r : D ⥤ Scheme.{u}}

/-- An isomorphism of total diagrams over all tests is an isomorphism of covers. -/
def isoMk {X Y : Cover r} (i : X.total ≅ Y.total)
    (h : ∀ d, i.hom.app d ≫ Y.proj.app d = X.proj.app d) : X ≅ Y where
  hom := ⟨i.hom, h⟩
  inv := ⟨i.inv, fun d => by rw [← h, Iso.inv_hom_id_app_assoc]⟩
  hom_inv_id := Hom.ext i.hom_inv_id
  inv_hom_id := Hom.ext i.inv_hom_id

variable (r : D ⥤ Scheme.{u}) (y : E ⥤ D)

section Equivalences

variable [y.IsEquivalence]

/-- Compatibility over the tests descends along a fully faithful whiskering functor. -/
def restrictFullyFaithful : (restrict r y).FullyFaithful := by
  let W := (Functor.whiskeringLeft E D Scheme.{u}).obj y
  refine
    { preimage := fun {X Y} f => ⟨W.preimage f.map, ?_⟩
      map_preimage := ?_
      preimage_map := ?_ }
  · have he : W.preimage f.map ≫ Y.proj = X.proj := by
      apply W.map_injective
      rw [W.map_comp]
      erw [W.map_preimage]
      exact NatTrans.ext (funext f.over)
    exact fun d => NatTrans.congr_app he d
  · intro X Y f
    exact Hom.ext (W.map_preimage f.map)
  · intro X Y f
    exact Hom.ext (W.preimage_map f.map)

variable (e : E ≌ D) (X : Cover (e.functor ⋙ r))

/-- Evaluate on the inverse equivalence and transport the base by the counit. -/
def extend : Cover r where
  total := e.inverse ⋙ X.total
  proj := Functor.whiskerLeft e.inverse X.proj ≫ Functor.whiskerRight e.counitIso.hom r
  cartesian := by
    intro d d' f
    refine (X.cartesian (e.inverse.map f)).paste_vert ?_
    change IsPullback (r.map (e.functor.map (e.inverse.map f)))
      (r.map (e.counitIso.hom.app d)) (r.map (e.counitIso.hom.app d')) (r.map f)
    apply IsPullback.of_vert_isIso
    constructor
    rw [← r.map_comp, ← r.map_comp]
    exact congrArg (fun a => r.map a) (e.counitIso.hom.naturality f)
  finiteEtale d := by
    change IsFiniteEtale (X.proj.app (e.inverse.obj d) ≫ r.map (e.counitIso.hom.app d))
    exact MorphismProperty.comp_mem (@IsFiniteEtale : MorphismProperty Scheme)
      _ _ (X.finiteEtale _) IsFiniteEtale.mk

/-- The unit identifies a cover with the restriction of its extension. -/
def extendIso : X ≅ (restrict r e.functor).obj (extend r e X) := by
  refine isoMk (Functor.isoWhiskerRight e.unitIso X.total) ?_
  intro a
  change X.total.map (e.unitIso.hom.app a) ≫
    X.proj.app (e.inverse.obj (e.functor.obj a)) ≫ r.map (e.counitIso.hom.app (e.functor.obj a)) =
    X.proj.app a
  have h : X.total.map (e.unitIso.hom.app a) ≫ X.proj.app (e.inverse.obj (e.functor.obj a)) =
      X.proj.app a ≫ r.map (e.functor.map (e.unitIso.hom.app a)) :=
    X.proj.naturality (e.unitIso.hom.app a)
  rw [← Category.assoc, h, Category.assoc, ← r.map_comp, e.functor_unitIso_comp, r.map_id]
  exact Category.comp_id (X.proj.app a)

instance restrict_isEquivalence : (restrict r y).IsEquivalence where
  faithful := (restrictFullyFaithful r y).faithful
  full := (restrictFullyFaithful r y).full
  essSurj := ⟨fun A => ⟨extend r y.asEquivalence A, ⟨(extendIso r y.asEquivalence A).symm⟩⟩⟩

end Equivalences

variable [(restrict r y).IsEquivalence] (a : E) {Ω : Type u} [Field Ω]
  (z : Spec (.of Ω) ⟶ r.obj (y.obj a))

/-- Fiber groups are invariant whenever restriction of covers is an equivalence. -/
def mapEquiv : Aut (fiber (y ⋙ r) a z) ≃ₜ* Aut (fiber r (y.obj a) z) :=
  PreGaloisCategory.autEquivOfCompIsoOfEquivalence (restrict r y) (Iso.refl _)

theorem mapEquiv_apply (σ : Aut (fiber (y ⋙ r) a z)) : mapEquiv r y a z σ = map r y a z σ := rfl

end Nyll.ModuliOfCurves.Cover
