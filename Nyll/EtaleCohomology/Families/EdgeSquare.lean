/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.EdgeBoundary
public import Nyll.EtaleCohomology.Families.EdgeZero

/-!
# Pullback of Leray edge sections

The comparison is the canonical base change map before any hypotheses
which imply its invertibility. The calculation in degree zero extends to
higher degrees by lifting to the preceding cohomology of a quotient.
-/

public section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

-- Work on the sites throughout. The comparison uses only the
-- connecting morphisms of the two families of direct images.
private theorem edge_of_boundary
    {C D C' D' : Type (u + 1)} [Category.{u} C] [Category.{u} D] [Category.{u} C'] [Category.{u} D']
    {J : GrothendieckTopology C} {L : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {L' : GrothendieckTopology D'}
    [HasSheafify J Ab.{u + 1}] [HasSheafify L Ab.{u + 1}]
    [HasSheafify J' Ab.{u + 1}] [HasSheafify L' Ab.{u + 1}]
    [EnoughInjectives (Sheaf J Ab.{u + 1})]
    [HasExt.{u + 1} (Sheaf J Ab.{u + 1})] [HasExt.{u + 1} (Sheaf J' Ab.{u + 1})]
    (F : ℕ → Sheaf J Ab.{u + 1} ⥤ Sheaf L Ab.{u + 1})
    (G : ℕ → Sheaf J' Ab.{u + 1} ⥤ Sheaf L' Ab.{u + 1})
    (P : Sheaf J Ab.{u + 1} ⥤ Sheaf J' Ab.{u + 1})
    (Q : Sheaf L Ab.{u + 1} ⥤ Sheaf L' Ab.{u + 1})
    [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (δ : ∀ {S : ShortComplex (Sheaf J Ab.{u + 1})}, S.ShortExact → ∀ n : ℕ,
      (F n).obj S.X₃ ⟶ (F (n + 1)).obj S.X₁)
    (δ' : ∀ {S : ShortComplex (Sheaf J' Ab.{u + 1})}, S.ShortExact → ∀ n : ℕ,
      (G n).obj S.X₃ ⟶ (G (n + 1)).obj S.X₁)
    (V : Sheaf L Ab.{u + 1}) (V' : Sheaf L' Ab.{u + 1})
    (α : ∀ n : ℕ, F n ⋙ Q ⟶ P ⋙ G n)
    (a : ∀ (n : ℕ) (K : Sheaf J Ab.{u + 1}),
      Sheaf.H.{u + 1} K n → (V ⟶ (F n).obj K))
    (a' : ∀ (n : ℕ) (K : Sheaf J' Ab.{u + 1}),
      Sheaf.H.{u + 1} K n → (V' ⟶ (G n).obj K))
    (p : ∀ {K : Sheaf J Ab.{u + 1}} {M : Sheaf J' Ab.{u + 1}},
      (P.obj K ⟶ M) → ∀ n : ℕ, Sheaf.H.{u + 1} K n → Sheaf.H.{u + 1} M n)
    (q : ∀ {K : Sheaf L Ab.{u + 1}}, (V ⟶ K) → (V' ⟶ Q.obj K))
    (ha : ∀ {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact)
      (n : ℕ) (x : Sheaf.H.{u + 1} S.X₃ n),
      a (n + 1) S.X₁ (x.comp hS.extClass rfl) = a n S.X₃ x ≫ δ hS n)
    (ha' : ∀ {S : ShortComplex (Sheaf J' Ab.{u + 1})} (hS : S.ShortExact)
      (n : ℕ) (x : Sheaf.H.{u + 1} S.X₃ n),
      a' (n + 1) S.X₁ (x.comp hS.extClass rfl) = a' n S.X₃ x ≫ δ' hS n)
    (hp : ∀ {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact)
      {T : ShortComplex (Sheaf J' Ab.{u + 1})} (hT : T.ShortExact)
      (ψ₁ : P.obj S.X₁ ⟶ T.X₁) (ψ₂ : P.obj S.X₂ ⟶ T.X₂) (ψ₃ : P.obj S.X₃ ⟶ T.X₃),
      P.map S.f ≫ ψ₂ = ψ₁ ≫ T.f → P.map S.g ≫ ψ₃ = ψ₂ ≫ T.g →
      ∀ (n : ℕ) (x : Sheaf.H.{u + 1} S.X₃ n),
        (p ψ₃ n x).comp hT.extClass rfl = p ψ₁ (n + 1) (x.comp hS.extClass rfl))
    (hq : ∀ {K M : Sheaf L Ab.{u + 1}} (s : V ⟶ K) (f : K ⟶ M), q (s ≫ f) = q s ≫ Q.map f)
    (hα : ∀ {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact) (n : ℕ),
      (α n).app S.X₃ ≫ δ' (hS.map_of_exact P) n =
        Q.map (δ hS n) ≫ (α (n + 1)).app S.X₁)
    (h₀ : ∀ (K : Sheaf J Ab.{u + 1}) (x : Sheaf.H.{u + 1} K 0),
      a' 0 (P.obj K) (p (𝟙 (P.obj K)) 0 x) = q (a 0 K x) ≫ (α 0).app K)
    (K : Sheaf J Ab.{u + 1}) (n : ℕ) (x : Sheaf.H.{u + 1} K n) :
    a' n (P.obj K) (p (𝟙 (P.obj K)) n x) = q (a n K x) ≫ (α n).app K := by
  induction n generalizing K with
  | zero => exact h₀ K x
  | succ n ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι K))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁
      ((constantSheaf J Ab.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) hS x
      (Ext.eq_zero_of_injective _) rfl
    have hT := hS.map_of_exact P
    have hc := hp hS hT (𝟙 (P.obj S.X₁)) (𝟙 (P.obj S.X₂)) (𝟙 (P.obj S.X₃))
      (NatTrans.naturality (𝟙 P) S.f) (NatTrans.naturality (𝟙 P) S.g) n y
    have hd : (α n).app S.X₃ ≫ δ' hT n =
        Q.map (δ hS n) ≫ (α (n + 1)).app S.X₁ := hα hS n
    refine (congrArg (a' (n + 1) (P.obj S.X₁)) hc.symm).trans ?_
    refine (ha' hT n (p (𝟙 (P.obj S.X₃)) n y)).trans ?_
    refine (congrArg (· ≫ δ' hT n) (ih S.X₃ y)).trans ?_
    change (q (a n S.X₃ y) ≫ (α n).app S.X₃) ≫ δ' hT n =
      q (a (n + 1) S.X₁ (y.comp hS.extClass rfl)) ≫ (α (n + 1)).app S.X₁
    rw [ha hS n y, hq, Category.assoc, hd, Category.assoc]

variable {X Y Z T : Scheme.{u}}

variable (b : Z ⟶ Y) (g : X ⟶ Y) (h : T ⟶ Z) (e : T ⟶ X)
    (w : h ≫ b = e ≫ g)

/-- The restriction of a class and the restriction of its edge section
agree by the actual comparison on higher direct images. -/
theorem edgeMap_baseChange
    (K : Sheaf (smallEtaleTopology X) Ab.{u + 1}) (n : ℕ) (x : Sheaf.H.{u + 1} K n) :
    edgeMap h n _ (etaleCohomologyPullback e (𝟙 ((smallEtalePullbackAb e).obj K)) n x) =
      pullSection b (edgeMap g n K x) ≫ (higherBaseChangeMapAb b g h e w n).app K :=
  edge_of_boundary (J := smallEtaleTopology X) (L := smallEtaleTopology Y)
    (J' := smallEtaleTopology T) (L' := smallEtaleTopology Z)
    (smallEtalePushforwardAb g).rightDerived (smallEtalePushforwardAb h).rightDerived
    (smallEtalePullbackAb e) (smallEtalePullbackAb b)
    (directImageδ g) (directImageδ h) (sectionSource Y) (sectionSource Z)
    (higherBaseChangeMapAb b g h e w)
    (fun i M y => edgeMap g i M y) (fun i M y => edgeMap h i M y)
    (fun ψ i y => etaleCohomologyPullback e ψ i y) (pullSection b)
    (edgeMap_boundary g) (edgeMap_boundary h)
    (etaleCohomologyPullback_comp_extClass e) (pullSection_comp b)
    (edgeSquare_directImageδ b g h e w) (edgeMap_baseChange_zero b g h e w) K n x

end EtaleCohomology.Families
