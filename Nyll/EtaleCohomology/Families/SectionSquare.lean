/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.Sections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.SmallEtaleBaseChangePasting
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.DirectImageSystem
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GeometricFibreBaseChangeSections

/-!
# Ordinary sections and a base change square

Take a section on the total space. Restricting it before using the
direct image adjunction gives the same section as using the adjunction
on the original space, pulling back on the base, and applying the
base change map. This also applies to non-Cartesian squares.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

variable {X Y Z : Scheme.{u}}

private theorem pushSection_pull_comp (f : X ⟶ Y) {K : Sheaf (smallEtaleTopology Y) Ab.{u + 1}}
    {L : Sheaf (smallEtaleTopology X) Ab.{u + 1}}
    (x : sectionSource Y ⟶ K)
    (a : (smallEtalePullbackAb f).obj K ⟶ L) :
    pushSection f (pullSection f x ≫ a) = x ≫ (smallEtaleAdjunctionAb f).homEquiv _ _ a := by
  rw [pushSection, pullSection, Category.assoc, Iso.hom_inv_id_app_assoc,
    Adjunction.homEquiv_naturality_left]

private theorem pushSection_pull (f : X ⟶ Y) {K : Sheaf (smallEtaleTopology Y) Ab.{u + 1}}
    (x : sectionSource Y ⟶ K) :
    pushSection f (pullSection f x) = x ≫ (smallEtaleAdjunctionAb f).unit.app K := by
  have h := pushSection_pull_comp f x (𝟙 _)
  rw [Category.comp_id, Adjunction.homEquiv_unit, (smallEtalePushforwardAb f).map_id] at h
  exact h.trans (congrArg (x ≫ ·) (Category.comp_id ((smallEtaleAdjunctionAb f).unit.app K)))

/-- Transposing along a composite amounts to transposing successively. -/
theorem pushSection_comp (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (w : fg = f ≫ g)
    {K : Sheaf (smallEtaleTopology X) Ab.{u + 1}}
    (x : sectionSource X ⟶ K) :
    pushSection fg x = pushSection g (pushSection f x) ≫
      (smallEtalePushforwardAbComp' f g fg w).hom.app K := by
  let A := AddCommGrpCat.of (ULift.{u + 1} ℤ)
  have hc := congrArg (fun t => t.hom.app A) (smallEtalePullbackAbConstantIso_comp f g fg w)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.associator_inv_app, Category.id_comp] at hc
  let v := (smallEtaleAdjunctionAb g).homEquiv _ _ ((smallEtalePullbackAbConstantIso g).hom.app A)
  have h := leftAdjointCompIso_inv_homEquiv_symm (smallEtaleAdjunctionAb g)
    (smallEtaleAdjunctionAb f) (smallEtaleAdjunctionAb fg) (smallEtalePushforwardAbComp' f g fg w)
    v (pushSection f x)
  rw [← smallEtalePullbackAbComp'_eq_leftAdjointCompIso] at h
  dsimp only [v, pushSection] at h ⊢
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← Category.assoc
    ((smallEtalePullbackAb f).map _), ← hc,
    Category.assoc ((smallEtalePullbackAbComp' f g fg w).hom.app _), Iso.inv_hom_id_app_assoc] at h
  rw [(smallEtaleAdjunctionAb g).homEquiv_naturality_right,
    Category.assoc, ← Equiv.eq_symm_apply]
  exact h

variable {T : Scheme.{u}} (b : Z ⟶ Y) (g : X ⟶ Y) (h : T ⟶ Z) (e : T ⟶ X)
    (w : h ≫ b = e ≫ g)

/-- The degree-zero square, expressed using ordinary sections. -/
theorem pushSection_pullSection_baseChange
    {K : Sheaf (smallEtaleTopology X) Ab.{u + 1}}
    (x : sectionSource X ⟶ K) :
    pushSection h (pullSection e x) = pullSection b (pushSection g x) ≫
      (smallEtaleBaseChangeAb b g h e w).app K := by
  have hu := unit_comp_smallEtaleBaseChangeAb_app b g h e w K
  rw [← smallEtaleSquarePushforwardIso_eq b g h e w] at hu
  have he := (pushSection_comp h b (h ≫ b) rfl (pullSection e x)).symm.trans
    (pushSection_comp e g (h ≫ b) w (pullSection e x))
  rw [pushSection_pull e] at he
  have hn : pushSection g (x ≫ (smallEtaleAdjunctionAb e).unit.app K) =
      pushSection g x ≫
        (smallEtalePushforwardAb g).map ((smallEtaleAdjunctionAb e).unit.app K) := by
    rw [pushSection, ← Category.assoc, Adjunction.homEquiv_naturality_right, pushSection]
  rw [hn] at he
  have hi {F : Sheaf (smallEtaleTopology Z) Ab.{u + 1}} :
      Function.Injective (pushSection b (K := F)) := by
    intro y z hy
    exact (cancel_epi ((smallEtalePullbackAbConstantIso b).hom.app _)).mp
      ((smallEtaleAdjunctionAb b).homEquiv _ _ |>.injective hy)
  apply hi
  rw [pushSection_pull_comp, Adjunction.homEquiv_unit, hu]
  rw [← cancel_mono ((smallEtalePushforwardAbComp' h b (h ≫ b) rfl).hom.app _), he]
  simp only [smallEtaleSquarePushforwardIso, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

end EtaleCohomology.Families
