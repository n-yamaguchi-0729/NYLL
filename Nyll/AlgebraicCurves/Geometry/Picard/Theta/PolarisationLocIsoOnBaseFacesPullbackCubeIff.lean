/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationRosati
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Product
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PresheafPullbackMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationLocIsoOnBasePullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationLocIsoOnBaseEquivalence
public import Nyll.SchemeTheory.CategoryTheory.Pullback
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! # Pullback of the three unit faces of a cube -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.Polarisation

namespace LocIsoOnBase

variable {R : Type} [CommRing R] {X Y : Scheme.{0}}
  {x : X ⟶ Spec (.of R)} {y : Y ⟶ Spec (.of R)}
  {M : X.Modules} {N : Y.Modules}

/-- Transport local triviality using an identification of the inverse image. -/
theorem unitAlong (p : X ⟶ Y) (w : p ≫ y = x)
    (i : M ≅ (Scheme.Modules.pullback p).obj N) (h : LocIsoOnBase y N (𝟙_ _)) :
    LocIsoOnBase x M (𝟙_ _) := by
  intro s
  obtain ⟨U, mem, ⟨j⟩⟩ := h.pullback_of_comp_eq x p (𝟙 _) (w.trans (Category.comp_id _).symm) s
  let F := Scheme.Modules.pullback (x ⁻¹ᵁ U).ι
  exact ⟨U, mem, ⟨F.mapIso i ≪≫ j ≪≫ F.mapIso (Scheme.Modules.pullbackUnitIso p)⟩⟩

theorem unitAcrossIso (e : X ≅ Y) (w : e.hom ≫ y = x)
    (i : M ≅ (Scheme.Modules.pullback e.hom).obj N) :
    LocIsoOnBase x M (𝟙_ _) ↔ LocIsoOnBase y N (𝟙_ _) := by
  refine ⟨unitAlong e.inv (by rw [← w, e.inv_hom_id_assoc]) ?_, unitAlong e.hom w i⟩
  exact ((Scheme.Modules.pullbackId Y).app N).symm ≪≫
    Scheme.Modules.pullbackAlongFactorizationIso _ _ _ e.inv_hom_id N ≪≫
    (Scheme.Modules.pullback e.inv).mapIso i.symm

end LocIsoOnBase

namespace Cube

section

variable {R : Type} [CommRing R] {B : Scheme.{0}} {g : B ⟶ Spec (.of R)}
  (G : RelativeGroupLaw R g)

/-- Insert the identity in the first coordinate of the cube. -/
def F1 : pullback g g ⟶ pullback (prodStr g g) g :=
  (prodPairPt (prodPairPt (G.one (prodStr g g)) (prodFst (g := g) (h := g))) prodSnd).val

/-- Insert the identity in the second coordinate of the cube. -/
def F2 : pullback g g ⟶ pullback (prodStr g g) g :=
  (prodPairPt (prodPairPt (prodFst (g := g) (h := g)) (G.one (prodStr g g))) prodSnd).val

/-- Insert the identity in the third coordinate of the cube. -/
def F3 : pullback g g ⟶ pullback (prodStr g g) g :=
  (prodPairPt (schemeHomOverId (prodStr g g)) (G.one (prodStr g g))).val

end

variable {S₁ : Type} [CommRing S₁] {A₁ : Scheme.{0}} {f₁ : A₁ ⟶ Spec (.of S₁)}
  (L₁ : RelativeGroupLaw S₁ f₁) {S : Type} [CommRing S] (φ : S₁ →+* S)
  {A : Scheme.{0}} {f : A ⟶ Spec (.of S)} (L : RelativeGroupLaw S f)
  (a : A ⟶ A₁) (ha : IsPullback a f f₁ (Spec.map (CommRingCat.ofHom φ)))

local notation "σ" => Spec.map (CommRingCat.ofHom φ)

/-- Map on relative squares induced by base change. -/
abbrev aa := pullback.map f f f₁ f₁ a a σ ha.w.symm ha.w.symm

theorem square : IsPullback (aa φ a ha) (prodStr f f) (prodStr f₁ f₁) σ :=
  ha.pullbackMap_of_baseChange ha

/-- Map on relative cubes induced by base change. -/
abbrev aaa := pullback.map (prodStr f f) f (prodStr f₁ f₁) f₁
  (aa φ a ha) a σ (square φ a ha).w.symm ha.w.symm

/-- Compare maps to the cube by their three coordinates. -/
theorem coordinates {T T₁ : Scheme.{0}} (u : T ⟶ T₁)
    {p : T ⟶ pullback (prodStr f f) f} {q : T₁ ⟶ pullback (prodStr f₁ f₁) f₁}
    (first : p ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ a =
      u ≫ q ≫ pullback.fst _ _ ≫ pullback.fst _ _)
    (second : p ≫ pullback.fst _ _ ≫ pullback.snd _ _ ≫ a =
      u ≫ q ≫ pullback.fst _ _ ≫ pullback.snd _ _)
    (third : p ≫ pullback.snd _ _ ≫ a = u ≫ q ≫ pullback.snd _ _) :
    p ≫ aaa φ a ha = u ≫ q := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simpa only [aaa, aa, pullback.map, Category.assoc, pullback.lift_fst_assoc,
        pullback.lift_fst] using first
    · simpa only [aaa, aa, pullback.map, Category.assoc, pullback.lift_fst_assoc,
        pullback.lift_snd] using second
  · simpa only [aaa, pullback.map, Category.assoc, pullback.lift_snd] using third

theorem unit
    (hLa : ∀ (T : Scheme.{0}) (t : T ⟶ Spec (.of S)) (P Q : SchemeHomOver t f),
    (L.mul t P Q).val ≫ a = (L₁.mul (t ≫ Spec.map (CommRingCat.ofHom φ))
      ⟨P.val ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, P.property]⟩
      ⟨Q.val ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, Q.property]⟩).val)
    {T T₁ : Scheme.{0}} {t : T ⟶ Spec (.of S)} {v : T₁ ⟶ Spec (.of S₁)}
    (u : T ⟶ T₁) (w : u ≫ v = t ≫ σ) :
    (L.one t).val ≫ a = u ≫ (L₁.one v).val := by
  let : Group (SchemeHomOver (t ≫ σ) f₁) := L₁.pointGroup _
  let x : SchemeHomOver (t ≫ σ) f₁ :=
    ⟨(L.one t).val ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, (L.one t).property]⟩
  have idempotent : x * x = x := by
    apply Subtype.ext
    have h := hLa T t (L.one t) (L.one t)
    rw [L.one_mul] at h
    exact h.symm
  have neutral : x = 1 := mul_left_cancel (idempotent.trans (mul_one x).symm)
  exact congrArg Subtype.val (neutral.trans (L₁.one_natural v _ u w).symm)

theorem face {p : pullback f f ⟶ pullback (prodStr f f) f}
    {q : pullback f₁ f₁ ⟶ pullback (prodStr f₁ f₁) f₁}
    (N : (pullback (prodStr f₁ f₁) f₁).Modules) (w : p ≫ aaa φ a ha = aa φ a ha ≫ q) :
    LocIsoOnBase (prodStr f f)
      ((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback (aaa φ a ha)).obj N)) (𝟙_ _) ↔
    LocIsoOnBase (pullback.snd (prodStr f₁ f₁) σ)
      ((Scheme.Modules.pullback (pullback.fst (prodStr f₁ f₁) σ)).obj
        ((Scheme.Modules.pullback q).obj N)) (𝟙_ _) :=
  LocIsoOnBase.unitAcrossIso (square φ a ha).isoPullback (square φ a ha).isoPullback_hom_snd
    (Stacks.Cech.pullbackSquareIso _ _ _ _ w N ≪≫
      Scheme.Modules.pullbackAlongFactorizationIso _ _ _ (square φ a ha).isoPullback_hom_fst _)

end Cube

theorem locIsoOnBase_faces_pullback_cube_iff_of_isPullback
    {S₁ : Type} [CommRing S₁] {A₁ : Scheme.{0}} {f₁ : A₁ ⟶ Spec (CommRingCat.of S₁)} (L₁ :
      RelativeGroupLaw S₁ f₁)
    {S : Type} [CommRing S] (φ : S₁ →+* S) {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} (L :
      RelativeGroupLaw S f)
    (a : A ⟶ A₁) (ha : IsPullback a f f₁ (Spec.map (CommRingCat.ofHom φ)))
    (hLa : ∀ (T : Scheme.{0}) (t : T ⟶ Spec (CommRingCat.of S)) (P Q : SchemeHomOver t f),
      (L.mul t P Q).val ≫ a = (L₁.mul (t ≫ Spec.map (CommRingCat.ofHom φ))
        ⟨P.val ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, P.property]⟩
        ⟨Q.val ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, Q.property]⟩).val)
    (N : (pullback (prodStr f₁ f₁) f₁).Modules) :
    (LocIsoOnBase (prodStr f f)
        ((Scheme.Modules.pullback (Cube.F1 L)).obj
          ((Scheme.Modules.pullback (Cube.aaa φ a ha)).obj N)) (𝟙_ _) ↔
      LocIsoOnBase (pullback.snd (prodStr f₁ f₁) (Spec.map (CommRingCat.ofHom φ)))
        ((Scheme.Modules.pullback
          (pullback.fst (prodStr f₁ f₁) (Spec.map (CommRingCat.ofHom φ)))).obj
          ((Scheme.Modules.pullback (Cube.F1 L₁)).obj N)) (𝟙_ _)) ∧
    (LocIsoOnBase (prodStr f f)
        ((Scheme.Modules.pullback (Cube.F2 L)).obj
          ((Scheme.Modules.pullback (Cube.aaa φ a ha)).obj N)) (𝟙_ _) ↔
      LocIsoOnBase (pullback.snd (prodStr f₁ f₁) (Spec.map (CommRingCat.ofHom φ)))
        ((Scheme.Modules.pullback
          (pullback.fst (prodStr f₁ f₁) (Spec.map (CommRingCat.ofHom φ)))).obj
          ((Scheme.Modules.pullback (Cube.F2 L₁)).obj N)) (𝟙_ _)) ∧
    (LocIsoOnBase (prodStr f f)
        ((Scheme.Modules.pullback (Cube.F3 L)).obj
          ((Scheme.Modules.pullback (Cube.aaa φ a ha)).obj N)) (𝟙_ _) ↔
      LocIsoOnBase (pullback.snd (prodStr f₁ f₁) (Spec.map (CommRingCat.ofHom φ)))
        ((Scheme.Modules.pullback
          (pullback.fst (prodStr f₁ f₁) (Spec.map (CommRingCat.ofHom φ)))).obj
          ((Scheme.Modules.pullback (Cube.F3 L₁)).obj N)) (𝟙_ _)) := by
  have e := Cube.unit L₁ φ L a ha hLa (Cube.aa φ a ha) (Cube.square φ a ha).w
  have first : Cube.aa φ a ha ≫ pullback.fst _ _ = pullback.fst _ _ ≫ a :=
    pullback.lift_fst _ _ _
  have second : Cube.aa φ a ha ≫ pullback.snd _ _ = pullback.snd _ _ ≫ a :=
    pullback.lift_snd _ _ _
  refine ⟨Cube.face φ a ha N ?_, Cube.face φ a ha N ?_, Cube.face φ a ha N ?_⟩ <;>
    apply Cube.coordinates φ a ha <;>
    simp only [Cube.F1, Cube.F2, Cube.F3, prodPairPt_coe, prodFst_coe, prodSnd_coe,
      pullback.lift_fst_assoc,
      pullback.lift_fst, pullback.lift_snd_assoc, pullback.lift_snd, schemeHomOverId_coe,
      Category.id_comp, e, first, second]

end AlgebraicGeometry.Polarisation
