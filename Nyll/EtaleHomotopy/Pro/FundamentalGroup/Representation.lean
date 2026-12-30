/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Connected
public import Mathlib.CategoryTheory.Conj

/-!
# Monodromy with a specified fiber

Choosing an identification of the base fiber with a fixed object gives
a homomorphism to its automorphism group. On a connected simplicial set
two systems are isomorphic exactly when these homomorphisms are conjugate.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} {A : Type s} [Category.{v} A]

variable {T : A} (x : X _⦋0⦌) (L M : LocalSystem X A)

/-- The monodromy representation at the given vertex. -/
noncomputable def representation : fundamentalGroup x →* Aut (L.fiber x) :=
  L.monodromy.mapAut (.mk x)

/-- Use an identification of the base fiber with a fixed object. -/
noncomputable def representationAt (e : L.fiber x ≅ T) : fundamentalGroup x →* Aut T :=
  e.conjAut.toMonoidHom.comp (L.representation x)

private theorem conj_iff {B C : A} (e : B ≅ C) (a : Aut B) (b : Aut C) :
    e.conjAut a = b ↔ a.asIso.hom ≫ e.hom = e.hom ≫ b.asIso.hom := by
  constructor
  · intro h
    rw [← h, Iso.conjAut_hom, Iso.conj_apply_asHom, Iso.hom_inv_id_assoc]
    rfl
  · intro h
    apply Aut.ext
    apply Iso.ext
    rw [Iso.conjAut_hom, Iso.conj_apply_asHom]
    exact (Iso.inv_comp_eq e).mpr h

variable [X.IsPreconnected]

/-- The criterion for isomorphism of two systems in terms of transport
around based loops. -/
theorem nonempty_iso_iff_representation :
    Nonempty (L ≅ M) ↔ ∃ e : L.fiber x ≅ M.fiber x, ∀ γ : fundamentalGroup x,
      e.conjAut (L.representation x γ) = M.representation x γ := by
  let E := localSystemsEquivActions x A
  constructor
  · rintro ⟨e⟩
    let φ := E.functor.mapIso e
    exact ⟨(Action.forget A _).mapIso φ, fun γ ↦
      (conj_iff _ _ _).mpr (φ.hom.comm γ)⟩
  · rintro ⟨e, he⟩
    refine ⟨E.fullyFaithfulFunctor.preimageIso (Action.mkIso e ?_)⟩
    exact fun γ ↦ (conj_iff _ _ _).mp (he γ)

/-- Classification by homomorphisms to the automorphism group of a
fixed fiber modulo inner automorphisms. -/
theorem nonempty_iso_iff_conjugate (p : L.fiber x ≅ T) (q : M.fiber x ≅ T) :
    Nonempty (L ≅ M) ↔ ∃ α : T ≅ T, ∀ γ : fundamentalGroup x,
      α.conjAut (L.representationAt x p γ) = M.representationAt x q γ := by
  rw [nonempty_iso_iff_representation x]
  constructor
  · rintro ⟨e, he⟩
    let α := p.symm ≪≫ e ≪≫ q
    have h : p ≪≫ α = e ≪≫ q := by
      apply Iso.ext
      exact p.hom_inv_id_assoc _
    refine ⟨α, fun γ ↦ ?_⟩
    change α.conjAut (p.conjAut (L.representation x γ)) = q.conjAut (M.representation x γ)
    rw [← Iso.trans_conjAut, h, Iso.trans_conjAut, he]
  · rintro ⟨α, hα⟩
    let e := p ≪≫ α ≪≫ q.symm
    have h : e ≪≫ q = p ≪≫ α := by
      apply Iso.ext
      change (p.hom ≫ α.hom ≫ q.inv) ≫ q.hom = p.hom ≫ α.hom
      rw [Category.assoc, Category.assoc, q.inv_hom_id, Category.comp_id]
    refine ⟨e, fun γ ↦ q.conjAut.injective ?_⟩
    rw [← Iso.trans_conjAut, h, Iso.trans_conjAut]
    exact hα γ

/-- Every homomorphism to an automorphism group is realized as the
monodromy of a local system with the indicated base fiber. -/
theorem exists_representationAt (ρ : fundamentalGroup x →* Aut T) :
    ∃ (L : LocalSystem X A) (p : L.fiber x ≅ T), L.representationAt x p = ρ := by
  let E := localSystemsEquivActions x A
  let B : Action A (fundamentalGroup x) := ⟨T, Aut.toEnd.comp ρ⟩
  let φ := E.counitIso.app B
  refine ⟨E.inverse.obj B, (Action.forget A _).mapIso φ, MonoidHom.ext fun γ ↦ ?_⟩
  exact (conj_iff ((Action.forget A _).mapIso φ) _ (ρ γ)).mpr (φ.hom.comm γ)

end EtaleHomotopy.LocalSystem
