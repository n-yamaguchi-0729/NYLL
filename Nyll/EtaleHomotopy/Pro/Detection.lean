/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Projection
public import Nyll.EtaleHomotopy.Pro.Coyoneda

/-!
# Detection of pro-isomorphisms by constant targets

We give the test used for connected components in Friedlander, *Étale
Homotopy of Simplicial Schemes*, Proposition 5.2. For a map to a
constant object the criterion reduces to bijectivity of maps from
ordinary hom sets to filtered colimits.
-/

@[expose] public section

open CategoryTheory

universe w t w' t' w'' t'' v u

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C]

variable {X Y : Pro.{w, t} C} {S : C}

/-- A map is an isomorphism if and only if maps to every constant
pro-object pull back bijectively. -/
theorem isIso_iff_bijective_toConst (f : X ⟶ Y) :
    IsIso f ↔ ∀ T : C, Function.Bijective (fun g : Y ⟶ (const C).obj T ↦ f ≫ g) := by
  refine ⟨fun h T ↦ (isIso_iff_coyoneda_map_bijective f).mp h _, fun h ↦ ?_⟩
  apply isIso_of_pull_bijective
  intro T
  exact (toConstEquiv X T).bijective.comp
    ((h T).comp (toConstEquiv Y T).symm.bijective)

/-- It suffices to test a map to a constant object against ordinary
morphisms with that source. -/
theorem isIso_toConst_iff (f : X ⟶ (const C).obj S) :
    IsIso f ↔ ∀ T : C,
      Function.Bijective (fun g : S ⟶ T ↦ f ≫ (const C).map g) := by
  rw [isIso_iff_bijective_toConst]
  refine forall_congr' fun T ↦ ?_
  have h := ((constFullyFaithful.{w, t} C).homEquiv (X := S) (Y := T)).bijective
  exact (Function.Bijective.of_comp_iff _ h).symm

/-- In the colimit description a class defines an isomorphism to the
constant system exactly when it represents the functor of points. -/
theorem isIso_toConst_iff_post (x : X.To S) :
    IsIso ((toConstEquiv X S).symm x) ↔
      ∀ T : C, Function.Bijective (fun g : S ⟶ T ↦ X.post g x) := by
  rw [isIso_toConst_iff]
  refine forall_congr' fun T ↦ ?_
  exact (Function.Bijective.of_comp_iff' (toConstEquiv X T).bijective _).symm

end EtaleHomotopy.Pro
