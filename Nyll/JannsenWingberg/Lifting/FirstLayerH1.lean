/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProP.ContinuousH1
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Algebra.Module.Prod
import Nyll.JannsenWingberg.Lifting.SplitCharacters

/-! # Degree-one classes split into the first wild dual and the tame classes -/

public section

namespace JannsenWingberg

open ClassFieldTower.ProP

universe u v w

variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {T : Type v} [Group T] [TopologicalSpace T]

attribute [local instance] continuousH1ZModModule

/-- On the tame preimage, degree-one classes restrict to a linear functional on
the actual first wild image and a tame degree-one class. These restrictions are
evaluated on the original wild subgroup and on the chosen section, respectively. -/
theorem exists_firstLayerH1LinearEquiv (p : ℕ)
    (π : E →ₜ* T) (s : T →ₜ* E) (hs : π.comp s = ContinuousMonoidHom.id T)
    (J : Subgroup T) (F : Subgroup E)
    (hF : F = (closedPowerCommutator p (J.comap π.toMonoidHom)).map
        (J.comap π.toMonoidHom).subtype)
    {W : Type w} [CommGroup W] [TopologicalSpace W] [DiscreteTopology W]
    [Module (ZMod p) (Additive W)] (r : π.toMonoidHom.ker →ₜ* W) (hr : Function.Surjective r)
    (hKer : ∀ x : π.toMonoidHom.ker, r x = 1 → (x : E) ∈ F)
    (hj : ∀ (j : J) (x : π.toMonoidHom.ker), r (MulAut.conjNormal (s j.val) x) = r x) :
    let Γ := J.comap π.toMonoidHom
    let P := π.toMonoidHom.ker
    let H := ContinuousH1ZMod (p := p) (G := Γ)
    let HJ := ContinuousH1ZMod (p := p) (G := J)
    let Wd := Module.Dual (ZMod p) (Additive W)
    ∃ e : H ≃ₗ[ZMod p] Wd × HJ,
      (∀ (c : H) (x : P) (g : Γ), (g : E) = (x : E) →
        (e c).1 (Additive.ofMul (r x)) = c (Additive.ofMul g)) ∧
      ∀ (c : H) (j : J) (g : Γ), (g : E) = s j.val →
        (e c).2 (Additive.ofMul j) = c (Additive.ofMul g) := by
  intro Γ P H HJ Wd
  let A := Multiplicative (ZMod p)
  let eSplit := splitCharacterEquiv (A := A) π s hs J
  have hP (x : P) : (x : E) ∈ Γ := by
    change π x ∈ J
    rw [show π x = 1 from MonoidHom.mem_ker.mp x.property]
    exact J.one_mem
  let iP (x : P) : Γ := ⟨x.val, hP x⟩
  have hJ (j : J) : s j.val ∈ Γ := by
    change π (s j.val) ∈ J
    rw [show π (s j.val) = j.val from DFunLike.congr_fun hs j.val]
    exact j.property
  let iJ (j : J) : Γ := ⟨s j.val, hJ j⟩
  let cP (c : H) : P →ₜ* A := (eSplit (characterOfH1 c)).1.val
  let cJ (c : H) : J →ₜ* A := (eSplit (characterOfH1 c)).2
  have hcP (c : H) (x : P) : cP c x = Multiplicative.ofAdd (c (Additive.ofMul (iP x))) := rfl
  have hcJ (c : H) (j : J) : cJ c j = Multiplicative.ofAdd (c (Additive.ofMul (iJ j))) := rfl
  have hkill (c : H) : r.toMonoidHom.ker ≤ (cP c).toMonoidHom.ker := by
    intro x hx
    have hxF : (x : E) ∈ F := hKer x (MonoidHom.mem_ker.mp hx)
    rw [hF] at hxF
    obtain ⟨g, hg, he⟩ := hxF
    have hgi : g = iP x := Subtype.ext he
    exact MonoidHom.mem_ker.mpr
      ((hcP c x).trans (hgi ▸ closedPowerCommutator_le_character_ker (characterOfH1 c) hg))
  let l (c : H) : W →* A := r.toMonoidHom.liftOfSurjective hr ⟨(cP c).toMonoidHom, hkill c⟩
  have hl (c : H) (x : P) : l c (r x) = cP c x :=
    DFunLike.congr_fun (r.toMonoidHom.liftOfRightInverse_comp (Function.surjInv hr)
      (Function.rightInverse_surjInv hr) ⟨(cP c).toMonoidHom, hkill c⟩) x
  let u (c : H) : Wd := (MonoidHom.toAdditiveLeft (l c)).toZModLinearMap p
  let v (c : H) : HJ := h1OfCharacter (cJ c)
  have hu (c : H) (x : P) : (u c).toFun (Additive.ofMul (r x)) = c (Additive.ofMul (iP x)) :=
    congrArg Multiplicative.toAdd ((hl c x).trans (hcP c x))
  have hv (c : H) (j : J) : v c (Additive.ofMul j) = c (Additive.ofMul (iJ j)) :=
    congrArg Multiplicative.toAdd (hcJ c j)
  let f : H →+ Wd × HJ :=
    { toFun := fun c => (u c, v c)
      map_zero' := Prod.ext (LinearMap.ext fun w => by
        obtain ⟨x, hx⟩ := hr w.toMul
        have he : Additive.ofMul (r x) = w := congrArg Additive.ofMul hx
        change (u 0).toFun w = 0
        rw [← he, hu]
        rfl) (ContinuousAddMonoidHom.ext fun j => by
          change v 0 j = (0 : HJ) j
          exact hv 0 j.toMul)
      map_add' c d := Prod.ext (LinearMap.ext fun w => by
        obtain ⟨x, hx⟩ := hr w.toMul
        have he : Additive.ofMul (r x) = w := congrArg Additive.ofMul hx
        change (u (c + d)).toFun w = (u c).toFun w + (u d).toFun w
        rw [← he, hu, hu, hu]
        rfl) (ContinuousAddMonoidHom.ext fun j => by
          change v (c + d) j = v c j + v d j
          exact (hv (c + d) j.toMul).trans
            (congrArg₂ (· + ·) (hv c j.toMul) (hv d j.toMul)).symm) }
  have hf : Function.Bijective f := by
    constructor
    · intro c d h
      apply h1CharacterEquiv.injective
      apply eSplit.injective
      apply Prod.ext
      · apply Subtype.ext
        apply ContinuousMonoidHom.ext
        intro x
        apply Multiplicative.toAdd.injective
        have hx := congrArg (fun z : Wd × HJ => z.1.toFun (Additive.ofMul (r x))) h
        change (u c).toFun (Additive.ofMul (r x)) = (u d).toFun (Additive.ofMul (r x)) at hx
        rw [hu, hu] at hx
        exact (congrArg Multiplicative.toAdd (hcP c x)).trans
          (hx.trans (congrArg Multiplicative.toAdd (hcP d x)).symm)
      · apply ContinuousMonoidHom.ext
        intro j
        apply Multiplicative.toAdd.injective
        exact congrArg (fun z : Wd × HJ => z.2 (Additive.ofMul j)) h
    · intro z
      let l₀ : W →ₜ* A :=
        ⟨AddMonoidHom.toMultiplicativeRight z.1.toAddMonoidHom, continuous_of_discreteTopology⟩
      let a : P →ₜ* A := l₀.comp r
      have ha (j : J) (x : P) : a (MulAut.conjNormal (s j.val) x) = a x :=
        congrArg l₀ (hj j x)
      let w : {χ : P →ₜ* A // ∀ j : J, ∀ x : P,
          χ (MulAut.conjNormal (s j.val) x) = χ x} × (J →ₜ* A) :=
        (⟨a, ha⟩, characterOfH1 z.2)
      let c := h1OfCharacter (eSplit.symm w)
      have hSplit : eSplit (characterOfH1 c) = w := eSplit.apply_symm_apply w
      refine ⟨c, Prod.ext (LinearMap.ext fun y => ?_) (ContinuousAddMonoidHom.ext fun j => ?_)⟩
      · obtain ⟨x, hx⟩ := hr y.toMul
        have he : Additive.ofMul (r x) = y := congrArg Additive.ofMul hx
        change (u c).toFun y = z.1.toFun y
        rw [← he]
        exact (congrArg Multiplicative.toAdd (hl c x)).trans
          (congrArg (fun k => (k.1.val x).toAdd) hSplit)
      · exact congrArg (fun k => (k.2 j.toMul).toAdd) hSplit
  let e := LinearEquiv.ofBijective (f.toZModLinearMap p) hf
  refine ⟨e, ?_, ?_⟩
  · intro c x g h
    have he : iP x = g := Subtype.ext h.symm
    exact (hu c x).trans (congrArg (fun a : Γ => c (Additive.ofMul a)) he)
  · intro c j g h
    have he : iJ j = g := Subtype.ext h.symm
    exact (hv c j).trans (congrArg (fun a : Γ => c (Additive.ofMul a)) he)

end JannsenWingberg
