/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Homotopy
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Equivalence

/-!
# Invariance of the category of local systems

The monodromy equivalence carries pullback into precomposition by
the map of fundamental groupoids.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} (A : Type s) [Category.{v} A] (f : X ⟶ Y)

/-- The comparison with precomposition is natural in the coefficient system. -/
def monodromyPullbackNatIso :
    pullbackFunctor A f ⋙ monodromyFunctor X A ≅
      monodromyFunctor Y A ⋙
        (Functor.whiskeringLeft X.FundamentalGroupoid Y.FundamentalGroupoid A).obj
          (SSet.mapFundamentalGroupoid f) :=
  NatIso.ofComponents (fun L ↦ L.monodromyPullbackIso f) fun {L M} e ↦ by
    refine NatTrans.ext (funext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := SSet.FundamentalGroupoid.mk_surjective x
    change e.hom.app _ ≫ 𝟙 _ = 𝟙 _ ≫ e.hom.app _
    rw [Category.id_comp, Category.comp_id]

/-- An equivalence on fundamental groupoids induces an equivalence on local systems. -/
theorem isEquivalence_pullbackFunctor [(SSet.mapFundamentalGroupoid f).IsEquivalence] :
    (pullbackFunctor A f).IsEquivalence := by
  let e := (SSet.mapFundamentalGroupoid f).asEquivalence.symm.congrLeft (E := A)
  have : (pullbackFunctor A f ⋙ monodromyFunctor X A).IsEquivalence :=
    (Functor.isEquivalence_iff_of_iso (monodromyPullbackNatIso A f)).mpr
      ((monodromyEquivalence Y A).trans e).isEquivalence_functor
  exact Functor.isEquivalence_of_comp_right _ (monodromyFunctor X A)

end EtaleHomotopy.LocalSystem
