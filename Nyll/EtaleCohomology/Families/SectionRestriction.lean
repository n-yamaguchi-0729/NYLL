/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.PointSections
import Nyll.EtaleCohomology.Families.CyclicMonodromy

/-!
# Image of restriction to a point

For a finite local system on a connected scheme the actual restriction
map on sections realizes precisely the fixed part of the monodromy
module. The comparison of fibre functors is only given up to isomorphism.
We use naturality on a finite constant quotient of the integers to check
both injectivity and containment in the fixed part. Counting sections
then proves equality without choosing an identification of base points.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.ConstantSheaf
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

variable (B : BigEtaleSite.{u}) {X Y : B.Scheme} [ConnectedSpace X.obj] [ConnectedSpace Y.obj]
    (f : Y ⟶ X) (y : GeometricPoint Y.obj)
    {F G : Sheaf X.obj.smallEtaleTopology Ab.{u + 1}}

include y in
/-- Inverse image along a map of connected schemes detects equality
of morphisms between finite local systems. -/
theorem injective_pullback_map (hF : IsFiniteSystem B X F) (hG : IsFiniteSystem B X G) :
    Function.Injective (fun a : F ⟶ G => (smallEtalePullbackAb f.hom).map a) := by
  intro a b hab
  have ha := sectionModulePullbackIso_naturality B f y hF hG a
  have hb := sectionModulePullbackIso_naturality B f y hF hG b
  change (smallEtalePullbackAb (B.inclusion.map f)).map a =
    (smallEtalePullbackAb (B.inclusion.map f)).map b at hab
  rw [hab] at ha
  have he := (cancel_mono (sectionModulePullbackIso B f y hG).hom).mp (ha.trans hb.symm)
  have hm : sectionModuleMap B hF hG a (y.map f.hom) =
      sectionModuleMap B hF hG b (y.map f.hom) := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    exact congrArg (fun z => z.hom.hom.hom.hom) he
  let m (c : F ⟶ G) : boundedSystem B hF ⟶ boundedSystem B hG :=
    ObjectProperty.homMk ((toBoundedSite B X Ab.{u + 1}).map c)
  have h : m a = m b :=
    (geometricFibreAbelianEquivalence B X (y.map f.hom)).functor.map_injective hm
  exact (toBoundedSite B X Ab.{u + 1}).map_injective (congrArg (fun z => z.hom) h)

include y in
/-- Restriction to a nonempty connected scheme is injective on
sections of a finite local system. -/
theorem injective_pullSection (hF : IsFiniteSystem B X F) :
    Function.Injective (pullSection f.hom (K := F)) := by
  obtain ⟨Q, hQ, q, hq, -, h⟩ := exists_constant_section_quotient B X (y.map f.hom) hF
  have : Epi (pullSection f.hom q) := by
    have := (smallEtaleAdjunctionAb f.hom).isLeftAdjoint
    unfold pullSection
    infer_instance
  intro s t hst
  obtain ⟨a, rfl⟩ := h s
  obtain ⟨b, rfl⟩ := h t
  apply congrArg (q ≫ ·)
  apply injective_pullback_map B f y hQ hF
  apply (cancel_epi (pullSection f.hom q)).mp
  simpa only [pullSection, Functor.map_comp, Category.assoc] using hst

variable [Subsingleton (EtaleFundamentalGroup Y.obj y)]

/-- A section coming from the base gives a monodromy-fixed vector in the fibre. -/
theorem fixed_pullSection (hF : IsFiniteSystem B X F) (s : sectionSource X.obj ⟶ F)
    (σ : EtaleFundamentalGroup X.obj (y.map f.hom)) :
    ((sectionModule B X (y.map f.hom) hF).obj.obj.obj.ρ σ).asHom
        (pointSections B f y hF (pullSection f.hom s)) =
      pointSections B f y hF (pullSection f.hom s) := by
  obtain ⟨Q, hQ, q, -, htriv, h⟩ := exists_constant_section_quotient B X (y.map f.hom) hF
  obtain ⟨a, rfl⟩ := h s
  have hq : pullSection f.hom (q ≫ a) =
      pullSection f.hom q ≫ (smallEtalePullbackAb f.hom).map a := by
    rw [pullSection, pullSection, Functor.map_comp, Category.assoc]
  rw [hq, pointSections_naturality B f y hQ hF]
  let g := (sectionModuleMap B hQ hF a (y.map f.hom)).hom.hom.hom
  let v := pointSections B f y hQ (pullSection f.hom q)
  exact (ConcreteCategory.congr_hom (g.comm σ) v).symm.trans (congrArg g.hom (htriv σ v))

/-- The actual restriction to a point with trivial fundamental group has
image exactly the monodromy invariants. -/
theorem mem_range_pullSection_iff (hF : IsFiniteSystem B X F)
    (s : sectionSource Y.obj ⟶ (smallEtalePullbackAb f.hom).obj F) :
    s ∈ Set.range (pullSection f.hom) ↔
      ∀ σ : EtaleFundamentalGroup X.obj (y.map f.hom),
        ((sectionModule B X (y.map f.hom) hF).obj.obj.obj.ρ σ).asHom (pointSections B f y hF s) =
          pointSections B f y hF s := by
  constructor
  · rintro ⟨t, rfl⟩
    exact fixed_pullSection B f y hF t
  intro hs
  let M := sectionModule B X (y.map f.hom) hF
  let u : (sectionSource X.obj ⟶ F) ≃+ M.obj.obj.obj.addInvariants :=
    invariantSections B X (y.map f.hom) hF
  let v := pointSections B f y hF
  let r : (sectionSource X.obj ⟶ F) → M.obj.obj.obj.addInvariants :=
    fun t => ⟨v (pullSection f.hom t), fixed_pullSection B f y hF t⟩
  have hr : Function.Injective r := by
    intro a b h
    exact injective_pullSection B f y hF (v.injective (congrArg Subtype.val h))
  have := finite_sections B X (y.map f.hom) hF
  obtain ⟨t, ht⟩ := Finite.surjective_of_injective (u.symm.injective.comp hr) (u.symm ⟨v s, hs⟩)
  exact ⟨t, v.injective (congrArg Subtype.val (u.symm.injective ht))⟩

end EtaleCohomology.Families
