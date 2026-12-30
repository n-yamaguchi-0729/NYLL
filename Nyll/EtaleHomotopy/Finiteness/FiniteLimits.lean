/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Rigid.FiniteLimits
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Noetherian schemes under finite limits of étale schemes

Quasi-compact and quasi-separated structure maps are preserved by
finite limits in a slice. This applies to a finite diagram of étale
schemes noetherian over a noetherian base.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe w u

namespace EtaleHomotopy

variable {X Y Z : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]

/-- A finite limit of noetherian schemes in a slice is noetherian if
its structure morphism is étale. -/
theorem isNoetherian_limitOver {J : Type w} [SmallCategory J] [FinCategory J]
    {F : J ⥤ Over X} {s : Cone F} (hs : IsLimit s) (hp : Etale s.pt.hom)
    (h : ∀ j, AlgebraicGeometry.IsNoetherian (F.obj j).left) :
    AlgebraicGeometry.IsNoetherian s.pt.left := by
  let P : MorphismProperty Scheme.{u} := @QuasiCompact ⊓ @QuasiSeparated
  have : P.IsMultiplicative :=
    { id_mem := fun _ => ⟨inferInstance, inferInstance⟩
      toIsStableUnderComposition := MorphismProperty.IsStableUnderComposition.inf }
  have : P.IsStableUnderBaseChange := MorphismProperty.IsStableUnderBaseChange.inf
  have : P.HasOfPostcompProperty P :=
    { of_postcomp := fun f g hg hfg =>
        ⟨MorphismProperty.of_postcomp @QuasiCompact (W' := @QuasiSeparated) f g hg.2 hfg.1,
          MorphismProperty.of_postcomp @QuasiSeparated (W' := ⊤) f g trivial hfg.2⟩ }
  have ht : P s.pt.hom := by
    apply LimitOver.prop_of_isLimit P hs
    intro i
    have := h i
    exact ⟨inferInstance, inferInstance⟩
  have : QuasiCompact s.pt.hom := ht.1
  have := QuasiCompact.compactSpace_of_compactSpace s.pt.hom
  have := LocallyOfFiniteType.isLocallyNoetherian s.pt.hom
  exact ⟨⟩

/-- Pullback along a morphism of noetherian schemes preserves noetherian
étale schemes. -/
theorem isNoetherian_pullback [AlgebraicGeometry.IsNoetherian Y]
    [AlgebraicGeometry.IsNoetherian Z] (f : X ⟶ Z) (g : Y ⟶ Z) [Etale g] :
    AlgebraicGeometry.IsNoetherian (pullback f g) := by
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.fst f g)
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f g)
  exact ⟨⟩

end EtaleHomotopy
