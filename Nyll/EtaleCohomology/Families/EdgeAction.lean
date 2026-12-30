/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.EdgeBoundary

/-!
# A Yoneda class on the total space acts on the direct images

For cup product with a class extending over a family, it suffices to
act on the variable factor by an Ext class on the total space. Decompose
the latter into connecting classes. At each step, the edge section of
the composition is computed by base change of a morphism on the base.
No intermediate sheaves arising from an injective resolution have to be
torsion or locally constant.
-/

public section

universe u v w

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

-- Keep the injective resolution independent of the base change square.
private theorem extensionInduction {C : Type*} [Category* C] [Abelian C]
    [HasExt.{v} C] [EnoughInjectives C] {A E : C}
    (motive : ∀ (B : C) (j : ℕ), Ext.{v} A B j → Prop)
    (zero : ∀ {B} (a : A ⟶ B), motive B 0 (Ext.mk₀ a))
    (step : ∀ {S : ShortComplex C} (hS : S.ShortExact)
      {j : ℕ} (a : Ext.{v} A S.X₃ j), motive S.X₃ j a →
        motive S.X₁ (j + 1) (a.comp hS.extClass rfl))
    {j : ℕ} (x : Ext.{v} A E j) : motive E j x := by
  induction j generalizing E with
  | zero =>
    obtain ⟨a, rfl⟩ := Ext.addEquiv₀.symm.surjective x
    exact zero a
  | succ j ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι E))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    obtain ⟨a, rfl⟩ := Ext.covariant_sequence_exact₁ A hS x (Ext.eq_zero_of_injective _) rfl
    exact step hS a (ih a)

private theorem comp_map_boundary {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasExt.{v} C] [HasExt.{w} D]
    (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {B : C} {H : D} {S : ShortComplex C} (hS : S.ShortExact)
    {i j : ℕ} (a : Ext.{v} B S.X₃ j) (z : Ext.{w} H (P.obj B) i) :
    z.comp ((a.comp hS.extClass rfl).mapExactFunctor P) (rfl : i + (j + 1) = i + j + 1) =
      (z.comp (a.mapExactFunctor P) rfl).comp (hS.map_of_exact P).extClass rfl := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
    ← Ext.comp_assoc _ _ _ (rfl : i + j = i + j) rfl rfl]

-- The two ways to extend a square of sections: by naturality in
-- degree zero, or by adjoining a square of connecting morphisms.
private theorem section_naturality
    {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
    {F : C ⥤ D} {G : C' ⥤ D'} {P : C ⥤ C'} {Q : D ⥤ D'} (τ : F ⋙ Q ⟶ P ⋙ G)
    {A B : C} (a : A ⟶ B) {U : D'} (s : U ⟶ Q.obj (F.obj A))
    {x : U ⟶ G.obj (P.obj A)} (hx : x = s ≫ τ.app A) :
    x ≫ G.map (P.map a) = s ≫ Q.map (F.map a) ≫ τ.app B := by
  have hn := τ.naturality a
  simp only [Functor.comp_map] at hn
  rw [hx, Category.assoc, ← hn]

private theorem section_boundary {D D' : Type*} [Category* D] [Category* D']
    (Q : D ⥤ D') {A B E : D} {U M N : D'} (s : U ⟶ Q.obj A) (φ : A ⟶ B) (δ : B ⟶ E)
    {p : Q.obj B ⟶ M} {q : Q.obj E ⟶ N} {d : M ⟶ N} {x : U ⟶ M}
    (hx : x = s ≫ Q.map φ ≫ p) (hd : p ≫ d = Q.map δ ≫ q) :
    x ≫ d = s ≫ Q.map (φ ≫ δ) ≫ q := by
  rw [hx, Category.assoc, Category.assoc, hd, Q.map_comp, Category.assoc]

-- The action can be chosen before the square is specified. In particular,
-- neither the coefficient object nor the injectives used to compute the
-- action need to satisfy a base change isomorphism.
private theorem exists_derived_action
    {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    {J : GrothendieckTopology C} {L : GrothendieckTopology D}
    [HasSheafify J Ab.{u + 1}] [HasSheafify L Ab.{u + 1}]
    [EnoughInjectives (Sheaf J Ab.{u + 1})] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
    (F : ℕ → Sheaf J Ab.{u + 1} ⥤ Sheaf L Ab.{u + 1})
    (δ : ∀ {S : ShortComplex (Sheaf J Ab.{u + 1})}, S.ShortExact → ∀ n : ℕ,
      (F n).obj S.X₃ ⟶ (F (n + 1)).obj S.X₁)
    {A E : Sheaf J Ab.{u + 1}} (i : ℕ) {j k : ℕ} (x : Ext.{u + 1} A E j) (d : i + j = k) :
    ∃ φ : (F i).obj A ⟶ (F k).obj E,
    ∀ {C' D' : Type (u + 1)} [Category.{u} C'] [Category.{u} D']
      {J' : GrothendieckTopology C'} {L' : GrothendieckTopology D'}
      [HasSheafify J' Ab.{u + 1}] [HasSheafify L' Ab.{u + 1}]
      [HasExt.{u + 1} (Sheaf J' Ab.{u + 1})]
      (G : ℕ → Sheaf J' Ab.{u + 1} ⥤ Sheaf L' Ab.{u + 1})
      (P : Sheaf J Ab.{u + 1} ⥤ Sheaf J' Ab.{u + 1})
      (Q : Sheaf L Ab.{u + 1} ⥤ Sheaf L' Ab.{u + 1})
      [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
      (V : Sheaf L' Ab.{u + 1})
      (δ' : ∀ {S : ShortComplex (Sheaf J' Ab.{u + 1})}, S.ShortExact → ∀ n : ℕ,
        (G n).obj S.X₃ ⟶ (G (n + 1)).obj S.X₁)
      (α : ∀ n : ℕ, F n ⋙ Q ⟶ P ⋙ G n)
      (a : ∀ (n : ℕ) (K : Sheaf J' Ab.{u + 1}), Sheaf.H.{u + 1} K n → (V ⟶ (G n).obj K)),
      (∀ (n : ℕ) {K M : Sheaf J' Ab.{u + 1}} (f : K ⟶ M) (z : Sheaf.H.{u + 1} K n),
        a n M (z.comp (Ext.mk₀ f) (add_zero n)) = a n K z ≫ (G n).map f) →
      (∀ {S : ShortComplex (Sheaf J' Ab.{u + 1})} (hS : S.ShortExact)
        (n : ℕ) (z : Sheaf.H.{u + 1} S.X₃ n),
        a (n + 1) S.X₁ (z.comp hS.extClass rfl) = a n S.X₃ z ≫ δ' hS n) →
      (∀ {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact) (n : ℕ),
        (α n).app S.X₃ ≫ δ' (hS.map_of_exact P) n =
          Q.map (δ hS n) ≫ (α (n + 1)).app S.X₁) →
      ∀ (z : Sheaf.H.{u + 1} (P.obj A) i) (s : V ⟶ Q.obj ((F i).obj A)),
        a i _ z = s ≫ (α i).app A →
        a k _ (z.comp (x.mapExactFunctor P) d) = s ≫ Q.map φ ≫ (α k).app E := by
  subst k
  induction x using extensionInduction with
  | zero f =>
    refine ⟨(F i).map f, ?_⟩
    intro C' D' _ _ J' L' _ _ _ G P Q _ _ _ V δ' α a ha _ _ z s hs
    rw [Ext.mapExactFunctor_mk₀]
    exact (ha i (P.map f) z).trans (section_naturality (α i) f s hs)
  | @step S hS j y ih =>
    obtain ⟨φ, hφ⟩ := ih
    refine ⟨φ ≫ δ hS (i + j), ?_⟩
    intro C' D' _ _ J' L' _ _ _ G P Q _ _ _ V δ' α a ha hb hα z s hs
    refine (congrArg (a (i + j + 1) (P.obj S.X₁)) (comp_map_boundary P hS y z)).trans ?_
    exact (hb (hS.map_of_exact P) (i + j) _).trans
      (section_boundary Q s φ (δ hS (i + j))
        (hφ G P Q V δ' α a ha hb hα z s hs) (hα hS (i + j)))

variable {X Y : Scheme.{u}} (g : X ⟶ Y) {A E : Sheaf (smallEtaleTopology X) Ab.{u + 1}}

/-- A positive-degree class need not preserve the edge degree.
The same morphism increases the degree at every base change. -/
theorem exists_directImageAction (i : ℕ) {j k : ℕ} (x : Ext.{u + 1} A E j)
    (d : i + j = k) :
    ∃ φ : ((smallEtalePushforwardAb g).rightDerived i).obj A ⟶
        ((smallEtalePushforwardAb g).rightDerived k).obj E,
    ∀ {Z T : Scheme.{u}} (b : Z ⟶ Y) (h : T ⟶ Z) (e : T ⟶ X) (w : h ≫ b = e ≫ g)
      (z : Sheaf.H.{u + 1} ((smallEtalePullbackAb e).obj A) i)
      (s : sectionSource Z ⟶ (smallEtalePullbackAb b).obj
        (((smallEtalePushforwardAb g).rightDerived i).obj A)),
      edgeMap h i _ z = s ≫ (higherBaseChangeMapAb b g h e w i).app A →
      edgeMap h k _ (z.comp (x.mapExactFunctor (smallEtalePullbackAb e)) d) =
        s ≫ (smallEtalePullbackAb b).map φ ≫ (higherBaseChangeMapAb b g h e w k).app E := by
  refine Exists.imp ?_ (exists_derived_action (J := X.smallEtaleTopology)
    (L := Y.smallEtaleTopology) (smallEtalePushforwardAb g).rightDerived (directImageδ g) i x d)
  intro φ hφ Z T b h e w
  exact hφ (J' := T.smallEtaleTopology) (L' := Z.smallEtaleTopology)
    (smallEtalePushforwardAb h).rightDerived (smallEtalePullbackAb e)
    (smallEtalePullbackAb b)
    (sectionSource Z) (directImageδ h)
    (higherBaseChangeMapAb b g h e w) (fun n K y => edgeMap h n K y)
    (edgeMap_naturality h) (edgeMap_boundary h) (edgeSquare_directImageδ b g h e w)

end EtaleCohomology.Families
