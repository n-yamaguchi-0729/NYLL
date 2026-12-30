/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Map
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Representation
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Homotopy

/-!
# Pullback of a monodromy representation

The representation of a pulled-back local system is the original
homomorphism precomposed with the induced map of fundamental groups.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} {A : Type s} [Category.{v} A]

variable (L : LocalSystem Y A) (f : X ⟶ Y) {x : X _⦋0⦌} {y : Y _⦋0⦌}

/-- The fiber of the pullback at a vertex mapping to the specified vertex. -/
def fiberPullbackIso (h : f.app _ x = y) : (L.pullback f).fiber x ≅ L.fiber y :=
  eqToIso (congrArg (fun z ↦ L.fiber z) h)

/-- Pullback on representations when the base point of the target is
the image of the chosen vertex. -/
theorem representation_pullback (x : X _⦋0⦌) :
    (L.pullback f).representation x =
      (L.representation (f.app _ x)).comp (mapFundamentalGroup f rfl) := by
  refine MonoidHom.ext fun γ ↦ Aut.ext (Iso.ext ?_)
  have h := (L.monodromyPullbackIso f).hom.naturality γ.asIso.hom
  change (L.pullback f).monodromy.map γ.asIso.hom ≫ 𝟙 _ =
    𝟙 _ ≫ L.monodromy.map ((SSet.mapFundamentalGroupoid f).map γ.asIso.hom) at h
  erw [Category.comp_id, Category.id_comp] at h
  exact h

/-- With fixed identifications of the fibers, pullback acts by
precomposition of the corresponding homomorphisms. -/
theorem representationAt_pullback (h : f.app _ x = y) {T : A} (p : L.fiber y ≅ T) :
    (L.pullback f).representationAt x (L.fiberPullbackIso f h ≪≫ p) =
      (L.representationAt y p).comp (mapFundamentalGroup f h) := by
  subst y
  refine MonoidHom.ext fun γ ↦ ?_
  change (_ ≪≫ p).conjAut ((L.pullback f).representation x γ) =
    p.conjAut (L.representation (f.app _ x) (mapFundamentalGroup f rfl γ))
  rw [representation_pullback]
  have e : L.fiberPullbackIso f (x := x) rfl ≪≫ p = p :=
    Iso.ext (Category.id_comp _)
  rw [e]
  rfl

end EtaleHomotopy.LocalSystem
