/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.SplitCharacters
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Nyll.ProCGroups.ProP.ContinuousH1
import Nyll.ProCGroups.Abelian.PrimeExponentCharacters

/-! # Equivariant maps represented by the finite first wild image -/

public section

noncomputable section

open ClassFieldTower.ProP ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

namespace JannsenWingberg

universe u v w

variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {T : Type v} [Group T] [TopologicalSpace T]
  {B : Type w} [CommGroup B] [TopologicalSpace B] [DiscreteTopology B] [Finite B]

/-- Equivariant wild maps into an elementary abelian coefficient with trivial action
of the tame level factor through the original finite first wild image. Equivariance
on the image is expressed on preimages under its surjective quotient map. -/
noncomputable def firstWildHomEquiv (p : ℕ) [Fact p.Prime]
    (π : E →ₜ* T) (s : T →ₜ* E) (hs : π.comp s = ContinuousMonoidHom.id T)
    (J : Subgroup T) (F : OpenNormalSubgroup E)
    (hF : (F : Subgroup E) =
      (closedPowerCommutator p (J.comap π.toMonoidHom)).map
        (J.comap π.toMonoidHom).subtype)
    (ρ : T → B → B) (hJ : ∀ j : J, ∀ b, ρ j.val b = b) (hB : ∀ b : B, b ^ p = 1) :
    let q := (quotientProj F).toMonoidHom.domRestrict π.toMonoidHom.ker
    let r := q.rangeRestrict
    {f : π.toMonoidHom.ker →ₜ* B // ∀ t x, f (MulAut.conjNormal (s t) x) = ρ t (f x)} ≃
      {g : q.range →* B // ∀ t x, g (r (MulAut.conjNormal (s t) x)) = ρ t (g (r x))} := by
  intro q r
  let P := π.toMonoidHom.ker
  let Γ := J.comap π.toMonoidHom
  let X := {f : P →ₜ* B // ∀ t x, f (MulAut.conjNormal (s t) x) = ρ t (f x)}
  let Y := {g : q.range →* B // ∀ t x, g (r (MulAut.conjNormal (s t) x)) = ρ t (g (r x))}
  let e := splitCharacterEquiv (A := B) π s hs J
  have hP : P ≤ Γ := by
    intro x hx
    change π x ∈ J
    rw [show π x = 1 from MonoidHom.mem_ker.mp hx]
    exact J.one_mem
  let i : P →* Γ := Subgroup.inclusion hP
  have hr : Function.Surjective r := q.rangeRestrict_surjective
  have hkill (f : X) : r.ker ≤ f.val.toMonoidHom.ker := by
    let fJ : {c : P →ₜ* B // ∀ j : J, ∀ x : P, c (MulAut.conjNormal (s j.val) x) = c x} :=
      ⟨f.val, fun j x => (f.property j.val x).trans (hJ j (f.val x))⟩
    let z := (fJ, (1 : J →ₜ* B))
    let d := e.symm z
    have hd (x : P) : d (i x) = f.val x :=
      congrArg (fun y => y.1.val x) (e.apply_symm_apply z)
    intro x hx
    have he : (quotientProj F) (x : E) = 1 :=
      congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    have hxF : (x : E) ∈ (F : Subgroup E) := quotientProj_eq_one_iff.mp he
    rw [hF] at hxF
    obtain ⟨y, hy, hyx⟩ := hxF
    have hyEq : y = i x := Subtype.ext hyx
    have hdy : d y = f.val x := (congrArg d hyEq).trans (hd x)
    apply MonoidHom.mem_ker.mpr
    by_contra hn
    obtain ⟨l, hl⟩ := ProCGroups.Abelian.exists_prime_character_finite hB hn
    let l₀ : B →ₜ* Multiplicative (ZMod p) := ⟨l, continuous_of_discreteTopology⟩
    have h := closedPowerCommutator_le_character_ker (l₀.comp d) hy
    apply hl
    change (l₀.comp d) y = 1 at h
    change l (d y) = 1 at h
    exact (congrArg l hdy).symm.trans h
  let descend (f : X) : q.range →* B :=
    r.liftOfSurjective hr ⟨f.val.toMonoidHom, hkill f⟩
  have hdescend (f : X) (x : P) : descend f (r x) = f.val x := by
    have h := r.liftOfRightInverse_comp (Function.surjInv hr)
      (Function.rightInverse_surjInv hr) ⟨f.val.toMonoidHom, hkill f⟩
    exact DFunLike.congr_fun h x
  let : DiscreteTopology (E ⧸ (F : Subgroup E)) := QuotientGroup.discreteTopology F.isOpen
  let c : P →ₜ* q.range :=
    ⟨r, ((quotientProj F).continuous_toFun.comp continuous_subtypeVal).subtype_mk _⟩
  refine
    { toFun := fun f => ⟨descend f, fun t x => by rw [hdescend, hdescend]; exact f.property t x⟩
      invFun := fun g => ⟨(⟨g.val, continuous_of_discreteTopology⟩ : q.range →ₜ* B).comp c,
        g.property⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    apply Subtype.ext
    apply ContinuousMonoidHom.ext
    exact hdescend f
  · intro g
    apply Subtype.ext
    apply MonoidHom.ext
    intro y
    obtain ⟨x, rfl⟩ := hr y
    exact hdescend _ x

end JannsenWingberg
end
