/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Idempotent
public import Nyll.EtaleHomotopy.Whitehead.StageDetection

/-!
# Maps from a pro-object to a fixed pointed coskeleton

Precomposition with the levelwise unit preserves every class into a
coskeletal target. Hence testing just the coskeleta of the original
stages suffices to invert the whole pro-morphism at a fixed degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w t u

namespace EtaleHomotopy.PointedSSet.HomotopyCategory

variable (n : ℕ) (X : Pro.{w, t} HomotopyCategory.{u}) (T : HomotopyCategory.{u})

/-- Extend maps into a fixed coskeleton across the levelwise unit. -/
def extendEquiv : X.To ((coskeleton n).obj T) ≃
    (Pro.mapObj (coskeleton n) X).To ((coskeleton n).obj T) where
  toFun x := (Pro.mapObj (coskeleton n) X).post
    (inv ((toCoskeleton n).app ((coskeleton n).obj T))) (Pro.mapTo (coskeleton n) X x)
  invFun := ((Pro.mapNatTrans (toCoskeleton n)).app X).pull
  left_inv x := by
    obtain ⟨i, a, rfl⟩ := X.exists_stage x
    change X.stage i ((toCoskeleton n).app (X.diagram.obj i) ≫ (coskeleton n).map a ≫
      inv ((toCoskeleton n).app ((coskeleton n).obj T))) = _
    rw [← Category.assoc, ← (toCoskeleton n).naturality a, Functor.id_map, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  right_inv x := by
    obtain ⟨i, a, rfl⟩ := (Pro.mapObj (coskeleton n) X).exists_stage x
    change (Pro.mapObj (coskeleton n) X).stage i
      ((coskeleton n).map ((toCoskeleton n).app (X.diagram.obj i) ≫ a) ≫
        inv ((toCoskeleton n).app ((coskeleton n).obj T))) = _
    erw [Functor.map_comp, coskeleton_toCoskeleton, ← (toCoskeleton n).naturality a,
      Functor.id_map, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

variable {X} {Y : Pro.{w, t} HomotopyCategory.{u}} (f : X ⟶ Y)

theorem extendEquiv_pull (x : Y.To ((coskeleton n).obj T)) :
    extendEquiv n X T (f.pull x) =
      ((Pro.map (coskeleton n)).map f).pull (extendEquiv n Y T x) := by
  change (Pro.mapObj (coskeleton n) X).post _
    (Pro.mapTo (coskeleton n) X (f.pull x)) = (Pro.mapHom (coskeleton n) f).pull
      ((Pro.mapObj (coskeleton n) Y).post _ (Pro.mapTo (coskeleton n) Y x))
  rw [Pro.Hom.pull_post, Pro.mapTo_pull]

/-- If pullback into a coskeletal target is bijective, it stays so
after applying the coskeleton to the whole pro-object. -/
theorem bijective_pull_coskeleton
    (h : Function.Bijective (f.pull : Y.To ((coskeleton n).obj T) → _)) :
    Function.Bijective (((Pro.map (coskeleton n)).map f).pull :
      (Pro.mapObj (coskeleton n) Y).To ((coskeleton n).obj T) → _) := by
  refine (Function.Bijective.of_comp_iff _ (extendEquiv n Y T).bijective).mp ?_
  erw [show ((Pro.map (coskeleton n)).map f).pull ∘ extendEquiv n Y T =
    extendEquiv n X T ∘ f.pull from funext fun x ↦ (extendEquiv_pull n T f x).symm]
  exact (extendEquiv n X T).bijective.comp h

/-- Detection on coskeleta of all stages of the two pro-objects. -/
theorem isIso_coskeleton
    (hX : ∀ i : X.I,
      Function.Bijective (f.pull : Y.To ((coskeleton n).obj (X.diagram.obj i)) → _))
    (hY : ∀ j : Y.I,
      Function.Bijective (f.pull : Y.To ((coskeleton n).obj (Y.diagram.obj j)) → _)) :
    IsIso ((Pro.map (coskeleton n)).map f) :=
  Pro.isIso_of_pull_stages _ (fun i ↦ bijective_pull_coskeleton n _ f (hX i))
    (fun j ↦ (bijective_pull_coskeleton n _ f (hY j)).injective)

end EtaleHomotopy.PointedSSet.HomotopyCategory
