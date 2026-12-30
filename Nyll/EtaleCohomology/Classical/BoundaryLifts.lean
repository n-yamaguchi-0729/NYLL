/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ZariskiLifts
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences

/-!
# Comparing connecting classes by local lifts

Two short exact sequences need not be related by a map on their middle
terms. A morphism on their kernels, together with compatible differences
of local lifts, suffices for the corresponding comparison in degree one.
Embed the second kernel in an injective, extend the maps to that common
target and glue the difference. This avoids choosing rational functions
on a closed subscheme by restriction from its ambient scheme.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace EtaleCohomology.Classical

private theorem exists_comparison_to_injective {C : Type*} [Category* C] [Abelian C]
    {S T : ShortComplex C} (hS : S.ShortExact) [Injective T.X₂] (φ : S.X₁ ⟶ T.X₁) :
    ∃ f : S ⟶ T, f.τ₁ = φ := by
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  let k := Injective.factorThru (φ ≫ T.f) S.f
  have hk : S.f ≫ k = φ ≫ T.f := Injective.comp_factorThru _ _
  obtain ⟨r, hr⟩ := hS.exact.desc' (k ≫ T.g)
    (by rw [← Category.assoc, hk, Category.assoc, T.zero, comp_zero])
  exact ⟨⟨φ, k, r, hk.symm, hr.symm⟩, rfl⟩

private theorem exists_injective_presentation {C : Type*} [Category* C] [Abelian C]
    [EnoughInjectives C] (A : C) :
    ∃ (I Z : C) (j : A ⟶ I) (q : I ⟶ Z) (w : j ≫ q = 0),
      (ShortComplex.mk j q w).ShortExact ∧ Injective I := by
  let j := Injective.ι A
  exact ⟨_, _, j, cokernel.π j, cokernel.condition j,
    { exact := ShortComplex.exact_cokernel j }, inferInstance⟩

local instance (X : Scheme.{u}) :
    IsGrothendieckAbelian.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology.{u, u + 1, u} X AddCommGrpCat.{u}

local instance (X : Scheme.{u}) :
    EnoughInjectives (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  IsGrothendieckAbelian.enoughInjectives.{u}

variable {X : Scheme.{u}}
    {S T J : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})}

private theorem first_square (f : S ⟶ J) (V : X.Opens) (z : openSections S.X₁ V) :
    onOpen f.τ₂ V (onOpen S.f V z) = onOpen J.f V (onOpen f.τ₁ V z) :=
  ConcreteCategory.congr_hom (congrArg (fun k => onOpen k V) f.comm₁₂.symm) z

private theorem second_square (f : S ⟶ J) (V : X.Opens) (z : openSections S.X₂ V) :
    onOpen J.g V (onOpen f.τ₂ V z) = onOpen f.τ₃ V (onOpen S.g V z) :=
  ConcreteCategory.congr_hom (congrArg (fun k => onOpen k V) f.comm₂₃) z

private theorem apply_comp_zero {A B C : Type u} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (f : A →+ B) (g : B →+ C)
    (h : AddCommGrpCat.ofHom f ≫ AddCommGrpCat.ofHom g = 0) (a : A) :
    g (f a) = 0 :=
  ConcreteCategory.congr_hom h a

private theorem boundary_zero_of_in_range (hJ : J.ShortExact)
    (x y : Sheaf.H.{u} J.X₃ 0) (c : Sheaf.H.{u} J.X₂ 0)
    (hc : Sheaf.H.map.{u} J.g 0 c = x - y) :
    Sheaf.H.δ.{u} hJ 0 1 rfl x = Sheaf.H.δ.{u} hJ 0 1 rfl y := by
  rw [← sub_eq_zero, ← map_sub, ← hc]
  have hz : AddCommGrpCat.ofHom (Sheaf.H.map.{u} J.g 0) ≫
      AddCommGrpCat.ofHom (Sheaf.H.δ.{u} hJ 0 1 rfl) = 0 :=
    (Sheaf.H.longSequence_exact.{u, u} hJ 0 1 rfl).zero 1
  exact apply_comp_zero (Sheaf.H.map.{u} J.g 0) (Sheaf.H.δ.{u} hJ 0 1 rfl) hz c

variable (φ : S.X₁ ⟶ T.X₁) (U : X → X.Opens)
    (s : ∀ i, openSections S.X₂ (U i)) (t : ∀ i, openSections T.X₂ (U i))
    (hov : ∀ i j, ∃ z : openSections S.X₁ (U i ⊓ U j),
      onOpen S.f _ z = restrictOpen S.X₂ inf_le_left (s i) - restrictOpen S.X₂ inf_le_right (s j) ∧
      onOpen T.f _ (onOpen φ _ z) =
        restrictOpen T.X₂ inf_le_left (t i) - restrictOpen T.X₂ inf_le_right (t j))

include hov

private theorem glue_difference (f : S ⟶ J) (g : T ⟶ J) (hfg : f.τ₁ = φ ≫ g.τ₁)
    (hu : ∀ i, i ∈ U i) :
    ∃ c : Sheaf.H.{u} J.X₂ 0,
      ∀ i, evaluateOpen J.X₂ (U i) c = onOpen f.τ₂ _ (s i) - onOpen g.τ₂ _ (t i) := by
  apply exists_evaluateOpen J.X₂ U hu
  intro i j
  obtain ⟨z, h₁, h₂⟩ := hov i j
  rw [map_sub, map_sub, restrictOpen_onOpen, restrictOpen_onOpen,
    restrictOpen_onOpen, restrictOpen_onOpen, sub_eq_sub_iff_sub_eq_sub,
    ← map_sub, ← map_sub, ← h₁, ← h₂, first_square, first_square, hfg]
  rfl

private theorem difference_in_range (f : S ⟶ J) (g : T ⟶ J) (hfg : f.τ₁ = φ ≫ g.τ₁)
    (hu : ∀ i, i ∈ U i) (a : Sheaf.H.{u} S.X₃ 0) (b : Sheaf.H.{u} T.X₃ 0)
    (ha : ∀ i, onOpen S.g _ (s i) = evaluateOpen S.X₃ (U i) a)
    (hb : ∀ i, onOpen T.g _ (t i) = evaluateOpen T.X₃ (U i) b) :
    ∃ c, Sheaf.H.map.{u} J.g 0 c =
      Sheaf.H.map.{u} f.τ₃ 0 a - Sheaf.H.map.{u} g.τ₃ 0 b := by
  obtain ⟨c, hc⟩ := glue_difference φ U s t hov f g hfg hu
  refine ⟨c, etaleAbelianH0_ext_zariski X J.X₃ _ _ ?_⟩
  intro i
  refine ⟨U i, hu i, ?_⟩
  change evaluateOpen J.X₃ (U i) (Sheaf.H.map.{u} J.g 0 c) =
    evaluateOpen J.X₃ (U i) (Sheaf.H.map.{u} f.τ₃ 0 a - Sheaf.H.map.{u} g.τ₃ 0 b)
  rw [evaluateOpen_map, hc, map_sub, second_square, second_square,
    ha, hb, map_sub, evaluateOpen_map, evaluateOpen_map]

/-- If the differences of two families of local lifts are related by a
coefficient morphism, the same holds for their degree-one boundaries. -/
theorem boundary_eq_of_local_lifts (hS : S.ShortExact) (hT : T.ShortExact)
    (hu : ∀ i, i ∈ U i) (a : Sheaf.H.{u} S.X₃ 0) (b : Sheaf.H.{u} T.X₃ 0)
    (ha : ∀ i, onOpen S.g _ (s i) = evaluateOpen S.X₃ (U i) a)
    (hb : ∀ i, onOpen T.g _ (t i) = evaluateOpen T.X₃ (U i) b) :
    Sheaf.H.map.{u} φ 1 (Sheaf.H.δ.{u} hS 0 1 rfl a) = Sheaf.H.δ.{u} hT 0 1 rfl b := by
  obtain ⟨I, Z, j, q, w, hJ, hI⟩ := exists_injective_presentation T.X₁
  let J := ShortComplex.mk j q w
  have : Injective J.X₂ := hI
  obtain ⟨f, hf⟩ := exists_comparison_to_injective (T := J) hS φ
  obtain ⟨g, hg⟩ := exists_comparison_to_injective (T := J) hT (𝟙 T.X₁)
  obtain ⟨c, hc⟩ := difference_in_range φ U s t hov f g
    (by rw [hf, hg, Category.comp_id]) hu a b ha hb
  have h₁ := Sheaf.H.δ_naturality.{u, u} 0 1 rfl hS hJ f a
  have h₂ := Sheaf.H.δ_naturality.{u, u} 0 1 rfl hT hJ g b
  rw [hf] at h₁
  rw [hg, Sheaf.H.map_id_apply.{u}] at h₂
  exact h₁.symm.trans ((boundary_zero_of_in_range hJ _ _ c hc).trans h₂)

end EtaleCohomology.Classical
