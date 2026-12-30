/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Semilinear.UniqueBaseAutEqSmulAlgebraMapEq

/-! # The graph of a semilinear action after extending constants -/

@[expose] public section

namespace AlgebraicCurve.SemilinearAut

theorem existsUnique_monoidHom_baseAut_eq_smul_algebraMap_eq_of_constantFieldExtension
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [IsAlgClosed K] [CharZero K]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)
    (S : Type*) [Group S] (galF : S →* SemilinearAut K F) (τ : S →* (K' ≃+* K'))
    (hτ : ∀ (σ : S) (a : K), τ σ (algebraMap K K' a) = algebraMap K K' (SemilinearAut.baseAut (galF
      σ) a)) :
    ∃! galF' : S →* SemilinearAut K' F',
      (∀ (σ : S) (c : K'), SemilinearAut.baseAut (galF' σ) c = τ σ c) ∧
      ∀ (σ : S) (y : F), galF' σ • algebraMap F F' y = algebraMap F F' (galF σ • y) := by
  let compatible (s : S) (g : SemilinearAut K' F') : Prop :=
    (∀ c, baseAut g c = τ s c) ∧
    ∀ y, g • algebraMap F F' y = algebraMap F F' (galF s • y)
  have unique (s : S) : ∃! g, compatible s g :=
    existsUnique_baseAut_eq_smul_algebraMap_eq_of_constantFieldExtension
      K F K' F' hfg hfg' hgen (galF s) (τ s) (hτ s)
  let G : Submonoid (S × SemilinearAut K' F') :=
    { carrier := {p | compatible p.1 p.2}
      one_mem' := by
        change compatible 1 1
        unfold compatible
        rw [map_one, map_one]
        exact ⟨fun _ => rfl, fun _ => by rw [one_smul, one_smul]⟩
      mul_mem' := by
        rintro ⟨s, g⟩ ⟨t, k⟩ ⟨bg, ag⟩ ⟨bk, ak⟩
        change compatible (s * t) (g * k)
        constructor
        · intro c
          change baseAut g (baseAut k c) = τ (s * t) c
          rw [map_mul, RingAut.mul_apply]
          exact (congrArg (baseAut g) (bk c)).trans (bg _)
        · intro y
          rw [mul_smul, map_mul, mul_smul]
          exact (congrArg (fun z : F' => g • z) (ak y)).trans (ag _) }
  let first : G →* S := (MonoidHom.fst _ _).comp G.subtype
  have bij : Function.Bijective first := by
    constructor
    · rintro ⟨⟨s, g⟩, hg⟩ ⟨⟨t, k⟩, hk⟩ h
      change s = t at h
      subst t
      exact Subtype.ext (Prod.ext rfl ((unique s).unique hg hk))
    · intro s
      obtain ⟨g, hg⟩ := (unique s).exists
      exact ⟨⟨(s, g), hg⟩, rfl⟩
  let e : G ≃* S := MulEquiv.ofBijective first bij
  let lift := ((MonoidHom.snd _ _).comp G.subtype).comp e.symm.toMonoidHom
  have spec (s : S) : compatible s (lift s) := by
    have property : compatible (e (e.symm s)) (lift s) := (e.symm s).property
    rwa [e.apply_symm_apply] at property
  refine ⟨lift, ⟨fun s => (spec s).1, fun s => (spec s).2⟩, ?_⟩
  intro other ho
  exact MonoidHom.ext fun s => (unique s).unique ⟨ho.1 s, ho.2 s⟩ (spec s)

end AlgebraicCurve.SemilinearAut
