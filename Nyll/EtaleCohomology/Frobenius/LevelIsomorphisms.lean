/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.Normality
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Comparing adic sheaves by their finite levels

An isomorphism in one degree descends to the preceding degree by the
adjunction for restriction of scalars. Finite nonempty sets of such
isomorphisms therefore admit a compatible family. No lift of a given
isomorphism to the next level is needed.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Opposite Stacks.EtaleCohomology
open AlgebraicGeometry.SmallEtale

namespace EtaleCohomology

private theorem exists_reduced_iso {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) {X Y : C} {A B : D}
    (p : X ⟶ R.obj A) (q : Y ⟶ R.obj B)
    (hp : IsIso ((a.homEquiv X A).symm p)) (hq : IsIso ((a.homEquiv Y B).symm q))
    (e : X ≅ Y) :
    ∃ d : A ≅ B, e.hom ≫ q = p ≫ R.map d.hom := by
  let s := asIso ((a.homEquiv X A).symm p)
  let t := asIso ((a.homEquiv Y B).symm q)
  let d := s.symm ≪≫ L.mapIso e ≪≫ t
  have h : L.map e.hom ≫ t.hom = s.hom ≫ d.hom := by
    change _ = s.hom ≫ s.inv ≫ L.map e.hom ≫ t.hom
    rw [Iso.hom_inv_id_assoc]
  refine ⟨d, ?_⟩
  have w := congrArg (a.homEquiv X B) h
  rw [a.homEquiv_naturality_left, a.homEquiv_naturality_right] at w
  simpa only [s, t, asIso_hom, Equiv.apply_symm_apply] using w

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ)
    [∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
      ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
        (SmallEtale.topology B S.obj S.property)
        (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
    [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
      HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    [Fact ℓ.Prime] [IsNoetherian X.obj]

/-- Levelwise isomorphism of adic sheaves implies isomorphism when the
sets of isomorphisms are finite. -/
theorem nonempty_adic_iso_of_finite_levels (F G : LAdicSheaf.{u, u + 1} B X ℓ)
    (hf : ∀ n, Finite (F.level n ≅ G.level n)) (hn : ∀ n, Nonempty (F.level n ≅ G.level n)) :
    Nonempty (F ≅ G) := by
  let A := fun n => F.level n ≅ G.level n
  choose t ht using fun n (e : A (n + 1)) =>
    exists_reduced_iso (scalarAdjunction B X ℓ n) (F.transition n) (G.transition n)
      (F.reduction_isIso n) (G.reduction_isIso n) e
  let q : ∀ n, A (n + 1) ⟶ A n := fun n => TypeCat.ofHom (t n)
  let T := Functor.ofOpSequence (X := A) q
  have : ∀ n, Finite (T.obj n) := fun n => hf n.unop
  have : ∀ n, Nonempty (T.obj n) := fun n => hn n.unop
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system T
  have h (n : ℕ) : t n (s (op (n + 1))) = s (op n) := by
    have he := hs (homOfLE (Nat.le_add_right n 1)).op
    rw [show T.map (homOfLE (Nat.le_add_right n 1)).op = q n from
      Functor.ofOpSequence_map_homOfLE_succ q n] at he
    exact he
  let e : ∀ n, F.level n ≅ G.level n := fun n => s (op n)
  let f : F ⟶ G := {
    app n := (e n).hom
    naturality n := by
      have he := ht n (s (op (n + 1)))
      rw [h n] at he
      exact he }
  have : IsIso f := (LAdicSheaf.isIso_iff_app_isIso f).mpr fun n => (e n).isIso_hom
  exact ⟨asIso f⟩

end EtaleCohomology
