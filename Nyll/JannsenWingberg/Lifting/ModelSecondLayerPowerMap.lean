/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerActions
public import Nyll.JannsenWingberg.Lifting.ClassTwoPowerCommutatorEquivariance
public import Nyll.JannsenWingberg.Lifting.ClassTwoPowerCommutatorMap
public import Nyll.JannsenWingberg.FiniteAlgebra.ProjectiveExteriorSquare
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Mathlib.Algebra.Group.IsCommutative
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.RepresentationTheory.Basic

/-! # The equivariant power and exterior map of the actual second model layer -/

public section

namespace JannsenWingberg

/-- A given automorphism action on a commutative group with a `ZMod p` module
structure acts linearly on that same module. -/
@[expose] noncomputable def zmodRepresentationOfMulAut
    (p : ℕ) {G V : Type*} [Monoid G] [CommGroup V]
    [Module (ZMod p) (Additive V)] (a : G →* MulAut V) :
    Representation (ZMod p) G (Additive V) where
  toFun g := (a g).toMonoidHom.toAdditive.toZModLinearMap p
  map_one' := by
    apply LinearMap.ext
    intro x
    exact congrArg Additive.ofMul (DFunLike.congr_fun (map_one a) x.toMul)
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    exact congrArg Additive.ofMul (DFunLike.congr_fun (map_mul a g h) x.toMul)

/-- Linearization evaluates by the original group automorphism. -/
theorem zmodRepresentationOfMulAut_apply
    (p : ℕ) {G V : Type*} [Monoid G] [CommGroup V]
    [Module (ZMod p) (Additive V)] (a : G →* MulAut V) (g : G) (x : Additive V) :
    zmodRepresentationOfMulAut p a g x = Additive.ofMul (a g x.toMul) := rfl

open scoped IsMulCommutative commutatorElement

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {T : Type v} [Group T] [TopologicalSpace T]
variable (Q : ℕ+) (π : G →ₜ* T) (J : OpenNormalSubgroup T)

/-- The same second-to-first quotient at any odd positive exponent has a
surjective equivariant power and exterior map onto its actual central kernel. Both
tame representations descend from the ambient group through the original marking. -/
theorem exists_integralSecondLayerPowerCommutatorMap
    (hπ : Function.Surjective π) (hp : Odd (Q : ℕ))
    {V : Type*} [CommGroup V] [TopologicalSpace V] [Finite V]
    [Module (ZMod (Q : ℕ)) (Additive V)] :
    let X := (markedPreimage π J).toSubgroup
    ∀ (r : X →ₜ* V), Function.Surjective r →
      r.toMonoidHom.ker = ClassFieldTower.ProP.closedPowerCommutator (Q : ℕ) X →
    let N := (LowerQCentral.term (G := X) (Q : ℕ) 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (q : X ⧸ N →ₜ* V), q.comp j = r →
    let B := q.toMonoidHom.ker
    ∃ hc : IsMulCommutative B,
      let : IsMulCommutative B := hc
      ∃ hpB : ∀ b : B, b ^ (Q : ℕ) = 1,
        let : Module (ZMod (Q : ℕ)) (Additive B) :=
          AddCommGroup.zmodModule (fun x => hpB x.toMul)
        ∃ (ρ : Representation (ZMod (Q : ℕ)) (T ⧸ J.toSubgroup) (Additive V))
          (σ : Representation (ZMod (Q : ℕ)) (T ⧸ J.toSubgroup) (Additive B))
          (θ : (ρ.prod (exteriorSquareRepresentation ρ)).IntertwiningMap σ),
          (∀ (t : G) (x : X ⧸ N),
            ρ (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J (π t)) (Additive.ofMul (q x)) =
              Additive.ofMul (q (secondLayerAmbientConjugation Q π J t x))) ∧
          (∀ (t : G) (b : Additive B),
            ((σ (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J (π t))).toFun b).toMul.val =
              secondLayerAmbientConjugation Q π J t b.toMul.val) ∧
          Function.Surjective θ.toLinearMap.toFun ∧
          (∀ x : X ⧸ N, (θ.toLinearMap.toFun (Additive.ofMul (q x), 0)).toMul.val = x ^ (Q : ℕ)) ∧
          ∀ x y : X ⧸ N,
            (θ.toLinearMap.toFun (0, exteriorPower.ιMulti (ZMod (Q : ℕ)) 2 ![Additive.ofMul (q x),
              Additive.ofMul (q y)])).toMul.val = ⁅x, y⁆ := by
  intro X r hr hKer N inst j q hqr B
  obtain ⟨hDiscrete, hq, hCore, hCentral, hExp⟩ :=
    integralSecondLayerQuotient_properties Q π J r hr hKer q hqr
  let : DiscreteTopology (X ⧸ N) := hDiscrete
  refine ⟨⟨⟨fun x y => Subtype.ext
    (Subgroup.mem_center_iff.mp (hCentral y.property) x.val)⟩⟩, ?_⟩
  intro instComm
  have hpB (b : B) : b ^ (Q : ℕ) = 1 := Subtype.ext (hExp b.val b.property)
  refine ⟨hpB, ?_⟩
  intro instModule
  obtain ⟨aV, haV⟩ := exists_integralSecondLayerFirstTameAction Q π J hπ r hr hKer q hqr
  obtain ⟨aB, haB⟩ := exists_integralSecondLayerKernelTameAction Q π J hπ r hr hKer q hqr
  let ρ := zmodRepresentationOfMulAut (Q : ℕ) aV
  let σ := zmodRepresentationOfMulAut (Q : ℕ) aB
  have hρT (t : G) (x : X ⧸ N) :
      ρ (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J (π t)) (Additive.ofMul (q x)) =
        Additive.ofMul (q (secondLayerAmbientConjugation Q π J t x)) :=
    congrArg Additive.ofMul (haV t x)
  have hσT (t : G) (b : Additive B) :
      (σ (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J (π t)) b).toMul.val =
        secondLayerAmbientConjugation Q π J t b.toMul.val := haB t b.toMul
  let πJ : G →* T ⧸ J.toSubgroup :=
    (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J).toMonoidHom.comp π.toMonoidHom
  have hπJ : Function.Surjective πJ :=
    (ProCGroups.ProC.OpenNormalSubgroup.quotientProj_surjective J).comp hπ
  obtain ⟨s, hs⟩ := hπJ.hasRightInverse
  let τ (δ : T ⧸ J.toSubgroup) :=
    secondLayerAmbientConjugation Q π J (s δ)
  let ι : B →* X ⧸ N := B.subtype
  have hι : Function.Injective ι := Subtype.val_injective
  have hRange : ι.range = q.toMonoidHom.ker := Subgroup.range_subtype B
  have hρ (δ : T ⧸ J.toSubgroup) (x : X ⧸ N) :
      ρ δ (Additive.ofMul (q x)) = Additive.ofMul (q (τ δ x)) :=
    (congrArg (fun d => ρ d (Additive.ofMul (q x))) (hs δ)).symm.trans (hρT (s δ) x)
  have hσ (δ : T ⧸ J.toSubgroup) (b : Additive B) :
      ι (σ δ b).toMul = τ δ (ι b.toMul) :=
    (congrArg (fun d => (σ d b).toMul.val) (hs δ)).symm.trans (hσT (s δ) b)
  obtain ⟨θ, hPow, hComm⟩ := exists_classTwoPowerCommutatorIntertwining hp q.toMonoidHom hq
    ι hι hRange (hRange.le.trans hCentral) τ ρ σ hρ hσ
  refine ⟨ρ, σ, θ, hρT, hσT, ?_, hPow, hComm⟩
  exact classTwoPowerCommutatorLinearMap_surjective q.toMonoidHom ι hι
    (hRange.trans hCore) θ.toLinearMap hPow hComm

namespace Model

open scoped IsMulCommutative commutatorElement

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

/-- The same second-to-first quotient has a surjective equivariant power and
exterior map onto its actual central kernel. The kernel module and both tame
representations are constructed from that quotient and its original conjugation. -/
theorem exists_secondLayerPowerCommutatorMap
    (hp : Odd p) {V : Type*} [CommGroup V] [TopologicalSpace V] [Finite V]
    [Module (ZMod p) (Additive V)] :
    let X := (markedPreimage (tameProjection p h) J).toSubgroup
    ∀ (r : X →ₜ* V), Function.Surjective r →
      r.toMonoidHom.ker = ClassFieldTower.ProP.closedPowerCommutator p X →
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    ∀ (q : X ⧸ N →ₜ* V), q.comp j = r →
    let B := q.toMonoidHom.ker
    ∃ hc : IsMulCommutative B,
      let : IsMulCommutative B := hc
      ∃ hpB : ∀ b : B, b ^ p = 1,
        let : Module (ZMod p) (Additive B) :=
          AddCommGroup.zmodModule (fun x => hpB x.toMul)
        ∃ (ρ : Representation (ZMod p) (TamePresentation.Carrier p ⧸ J.toSubgroup) (Additive V))
          (σ : Representation (ZMod p) (TamePresentation.Carrier p ⧸ J.toSubgroup) (Additive B))
          (θ : (ρ.prod (exteriorSquareRepresentation ρ)).IntertwiningMap σ),
          (∀ (t : TamePresentation.Carrier p) (x : X ⧸ N),
            ρ (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J t) (Additive.ofMul (q x)) =
              Additive.ofMul (q (secondLayerTameConjugation p h J t x))) ∧
          (∀ (t : TamePresentation.Carrier p) (b : Additive B),
            ((σ (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J t)).toFun b).toMul.val =
              secondLayerTameConjugation p h J t b.toMul.val) ∧
          Function.Surjective θ.toLinearMap.toFun ∧
          (∀ x : X ⧸ N, (θ.toLinearMap.toFun (Additive.ofMul (q x), 0)).toMul.val = x ^ p) ∧
          ∀ x y : X ⧸ N,
            (θ.toLinearMap.toFun (0, exteriorPower.ιMulti (ZMod p) 2 ![Additive.ofMul (q x),
              Additive.ofMul (q y)])).toMul.val = ⁅x, y⁆ := by
  intro X r hr hKer N inst j q hqr B
  obtain ⟨hDiscrete, hq, hCore, hCentral, hExp⟩ :=
    secondLayerQuotient_properties p h J r hr hKer q hqr
  let : DiscreteTopology (X ⧸ N) := hDiscrete
  refine ⟨⟨⟨fun x y => Subtype.ext
    (Subgroup.mem_center_iff.mp (hCentral y.property) x.val)⟩⟩, ?_⟩
  intro instComm
  have hpB (b : B) : b ^ p = 1 := Subtype.ext (hExp b.val b.property)
  refine ⟨hpB, ?_⟩
  intro instModule
  obtain ⟨aV, haV⟩ := exists_secondLayerFirstTameAction p h J r hr hKer q hqr
  obtain ⟨aB, haB⟩ := exists_secondLayerKernelTameAction p h J r hr hKer q hqr
  let ρ := zmodRepresentationOfMulAut p aV
  let σ := zmodRepresentationOfMulAut p aB
  have hρT (t : TamePresentation.Carrier p) (x : X ⧸ N) :
      ρ (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J t) (Additive.ofMul (q x)) =
        Additive.ofMul (q (secondLayerTameConjugation p h J t x)) :=
    congrArg Additive.ofMul (haV t x)
  have hσT (t : TamePresentation.Carrier p) (b : Additive B) :
      (σ (ProCGroups.ProC.OpenNormalSubgroup.quotientProj J t) b).toMul.val =
        secondLayerTameConjugation p h J t b.toMul.val := haB t b.toMul
  obtain ⟨s, hs⟩ := (ProCGroups.ProC.OpenNormalSubgroup.quotientProj_surjective J).hasRightInverse
  let τ (δ : TamePresentation.Carrier p ⧸ J.toSubgroup) :=
    secondLayerTameConjugation p h J (s δ)
  let ι : B →* X ⧸ N := B.subtype
  have hι : Function.Injective ι := Subtype.val_injective
  have hRange : ι.range = q.toMonoidHom.ker := Subgroup.range_subtype B
  have hρ (δ : TamePresentation.Carrier p ⧸ J.toSubgroup) (x : X ⧸ N) :
      ρ δ (Additive.ofMul (q x)) = Additive.ofMul (q (τ δ x)) :=
    (congrArg (fun d => ρ d (Additive.ofMul (q x))) (hs δ)).symm.trans (hρT (s δ) x)
  have hσ (δ : TamePresentation.Carrier p ⧸ J.toSubgroup) (b : Additive B) :
      ι (σ δ b).toMul = τ δ (ι b.toMul) :=
    (congrArg (fun d => (σ d b).toMul.val) (hs δ)).symm.trans (hσT (s δ) b)
  obtain ⟨θ, hPow, hComm⟩ := exists_classTwoPowerCommutatorIntertwining hp q.toMonoidHom hq
    ι hι hRange (hRange.le.trans hCentral) τ ρ σ hρ hσ
  refine ⟨ρ, σ, θ, hρT, hσT, ?_, hPow, hComm⟩
  exact classTwoPowerCommutatorLinearMap_surjective q.toMonoidHom ι hι
    (hRange.trans hCore) θ.toLinearMap hPow hComm

end Model

end JannsenWingberg
