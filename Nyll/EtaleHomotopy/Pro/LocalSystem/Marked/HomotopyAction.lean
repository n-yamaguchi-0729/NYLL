/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.HomotopyPull

/-!
# Additivity on a fixed marked system in the pointed homotopy category

A zigzag of pointed maps acts on each marked coefficient group by
a group homomorphism. At an inverse arrow we descend the system and
invert the composite of pullback and a change of coefficients. We
do not need the intermediate objects of the zigzag to be connected.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace EtaleHomotopy.LocalSystem

variable {M : AddCommGrpCat.{u}} {q : ℕ} {X Y Z : PointedSSet.{u}}

/-- Cohomology for the fixed marked coefficient system. -/
abbrev BasedClass.group (a : BasedClass M q X) : AddCommGrpCat.{u} :=
  (cohomologyFunctor X.right q).obj a.system

/-- The map of the fixed coefficient group into the set of all marked classes. -/
def BasedClass.valueClass (a : BasedClass M q X) (v : a.group) : MarkedCohomology M q X :=
  (a.withValue v).toClass

theorem BasedClass.valueClass_injective [X.right.IsPreconnected] (a : BasedClass M q X) :
    Function.Injective a.valueClass :=
  BasedClass.injective_of_preconnected a.system a.mark q

namespace Homotopy

/-- On each system in the target, pullback is induced by a homomorphism into
the cohomology of some marked system on the source. -/
def HasPull (M : AddCommGrpCat.{u}) (q : ℕ)
    (f : pointedHomotopyType.obj X ⟶ pointedHomotopyType.obj Y) : Prop :=
  ∀ a : BasedClass M q Y, ∃ (b : BasedClass M q X) (g : a.group ⟶ b.group),
    ∀ x, pull f (a.valueClass x) = b.valueClass (g x)

theorem HasPull.comp {f : pointedHomotopyType.obj X ⟶ pointedHomotopyType.obj Y}
    {g : pointedHomotopyType.obj Y ⟶ pointedHomotopyType.obj Z}
    (hf : HasPull M q f) (hg : HasPull M q g) : HasPull M q (f ≫ g) := by
  intro a
  obtain ⟨b, h, hb⟩ := hg a
  obtain ⟨c, k, hc⟩ := hf b
  refine ⟨c, h ≫ k, fun x ↦ ?_⟩
  rw [pull_comp, ConcreteCategory.comp_apply, hb, hc]
  rfl

theorem hasPull_map (M : AddCommGrpCat.{u}) (q : ℕ) (f : X ⟶ Y) :
    HasPull M q (pointedHomotopyType.map f) := by
  intro a
  refine ⟨a.pull f, a.system.pullCohomology q f.right, fun x ↦ ?_⟩
  rw [pull_map]
  rfl

theorem hasPull_inverse (M : AddCommGrpCat.{u}) (q : ℕ) (f : X ⟶ Y)
    (hf : pointedWeakEquivalences f)
    (g : pointedHomotopyType.obj Y ⟶ pointedHomotopyType.obj X)
    (hg : pointedHomotopyType.map f ≫ g = 𝟙 _) : HasPull M q g := by
  have := isEquivalence_pullback_of_weakEquivalence AddCommGrpCat.{u} f.right hf
  have he := isIso_pullCohomology_of_weakEquivalence q f.right hf
  intro a
  obtain ⟨b, i, hi, _⟩ := a.exists_pull f he
  let k : b.group ⟶ a.group :=
    b.system.pullCohomology q f.right ≫ (cohomologyFunctor X.right q).map i.hom
  have : IsIso k := IsIso.comp_isIso' (he b.system)
    ((cohomologyFunctor X.right q).mapIso i).isIso_hom
  refine ⟨b, inv k, fun x ↦ ?_⟩
  apply (bijective_markedCohomology_pull f he M).injective
  rw [← pull_map, ← ConcreteCategory.comp_apply, ← pull_comp, hg, pull_id]
  symm
  apply BasedClass.toClass_eq_iff.mpr
  exact ⟨i, hi, ConcreteCategory.congr_hom (IsIso.inv_hom_id k) x⟩

end Homotopy

end EtaleHomotopy.LocalSystem
