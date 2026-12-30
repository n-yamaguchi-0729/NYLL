/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Connected

/-!
# Functoriality of the simplicial fundamental group

A simplicial map carrying the chosen vertex to the chosen vertex induces
a homomorphism of the corresponding automorphism groups in the fundamental
groupoids.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v s

namespace EtaleHomotopy

variable {X Y Z : SSet.{u}}

section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {x : C} {y : D} {z : E}

/-- A functor acts on the automorphism groups at specified objects. -/
def mapAutAt (F : C ⥤ D) (h : F.obj x = y) : Aut x →* Aut y :=
  h ▸ F.mapAut x

/-- Action on automorphism groups is unchanged on rewriting the functor. -/
theorem mapAutAt_congr {F G : C ⥤ D} (e : F = G) (h : F.obj x = y) (k : G.obj x = y) :
    mapAutAt F h = mapAutAt G k := by
  subst G
  rfl

/-- Action on automorphism groups respects composition. -/
theorem mapAutAt_comp (F : C ⥤ D) (G : D ⥤ E) (h : F.obj x = y) (k : G.obj y = z)
    (e : (F ⋙ G).obj x = z) :
    mapAutAt (F ⋙ G) e = (mapAutAt G k).comp (mapAutAt F h) := by
  subst y
  subst z
  rfl

end

variable {x : X _⦋0⦌} {y : Y _⦋0⦌} {z : Z _⦋0⦌}

/-- The homomorphism on fundamental groups induced by a pointed map. -/
def mapFundamentalGroup (f : X ⟶ Y) (h : f.app _ x = y) :
    fundamentalGroup x →* fundamentalGroup y :=
  mapAutAt (SSet.mapFundamentalGroupoid f)
    (congrArg SSet.FundamentalGroupoid.mk h)

/-- The identity acts as the identity on the fundamental group. -/
theorem mapFundamentalGroup_id (x : X _⦋0⦌) (h : (𝟙 X : X ⟶ X).app _ x = x) :
    mapFundamentalGroup (𝟙 X) h = MonoidHom.id _ := by
  have e : SSet.mapFundamentalGroupoid (𝟙 X) = 𝟭 _ :=
    SSet.Truncated.mapFundamentalGroupoid_id ((SSet.truncation 2).obj X)
  refine (mapAutAt_congr e (x := SSet.FundamentalGroupoid.mk x)
    (y := SSet.FundamentalGroupoid.mk x) _ rfl).trans ?_
  rfl

/-- The homomorphism induced by a composite of pointed maps. -/
theorem mapFundamentalGroup_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : f.app _ x = y) (k : g.app _ y = z) (e : (f ≫ g).app _ x = z) :
    mapFundamentalGroup (f ≫ g) e =
      (mapFundamentalGroup g k).comp (mapFundamentalGroup f h) := by
  have hf : SSet.mapFundamentalGroupoid (f ≫ g) =
      SSet.mapFundamentalGroupoid f ⋙ SSet.mapFundamentalGroupoid g :=
    SSet.Truncated.mapFundamentalGroupoid_comp ((SSet.truncation 2).map f)
      ((SSet.truncation 2).map g)
  unfold mapFundamentalGroup
  refine (mapAutAt_congr hf _ (congrArg SSet.FundamentalGroupoid.mk e)).trans ?_
  exact mapAutAt_comp _ _ _ _ _

end EtaleHomotopy
