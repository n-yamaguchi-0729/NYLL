/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ModelFirstLayerActionCoordinates
public import Nyll.JannsenWingberg.Lifting.ModelScalarExteriorBasis
public import Nyll.JannsenWingberg.FiniteAlgebra.PowerExteriorTransport
public import Nyll.JannsenWingberg.FiniteAlgebra.IntertwiningDescent
public import Nyll.JannsenWingberg.Lifting.MarkedScalarKernelProjectivity
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.RepresentationTheory.Intertwining

/-! # Coordinates for the actual second-model-kernel projectivity argument -/

public section

namespace JannsenWingberg.Model

open scoped commutatorElement MonoidAlgebra

variable (p : ℕ) [Fact p.Prime]

/-- The actual scalar projection is equivariant over any coefficient ring when
its composite with the original power map reads the two marked coordinates. -/
theorem exists_integralSecondLayerScalarIntertwiningMap
    {R Δ F A : Type*} {d : ℕ} [CommRing R] [Group Δ]
    [AddCommGroup F] [Module R F] [AddCommGroup A] [Module R A]
    (ρ : Representation R Δ (Fin d → R)) (σ : Representation R Δ A)
    (ρS : Representation R Δ (R × R)) (ρF : Representation R Δ F)
    (e : ρ.Equiv (ρS.prod ρF)) (i₀ i₁ : Fin d)
    (heScalar : ∀ v, (e v).1 = (v i₀, v i₁))
    (θ : (ρ.prod (exteriorSquareRepresentation ρ)).IntertwiningMap σ)
    (hθ : Function.Surjective θ) (a : A →ₗ[R] R × R)
    (hProjection : a.comp θ.toLinearMap =
      ((LinearMap.proj i₀).prod (LinearMap.proj i₁)).comp
        (LinearMap.fst R (Fin d → R) (⋀[R]^2 (Fin d → R)))) :
    ∃ aI : σ.IntertwiningMap ρS,
      aI.toLinearMap = a ∧
      ∀ s f w, aI (transportPowerExteriorMap e θ ((s, f), w)) = s := by
  let θTuple := transportPowerExteriorMap e θ
  let f : ((ρS.prod ρF).prod
      (exteriorSquareRepresentation (ρS.prod ρF))).IntertwiningMap ρS :=
    (Representation.IntertwiningMap.fst R ρS ρF).comp
      (Representation.IntertwiningMap.fst R (ρS.prod ρF)
        (exteriorSquareRepresentation (ρS.prod ρF)))
  have hValue (s : R × R) (v : F) (w : ⋀[R]^2 ((R × R) × F)) :
      a (θTuple ((s, v), w)) = s := by
    obtain ⟨⟨x, z⟩, hx⟩ := (powerExteriorRepresentationEquiv e).surjective ((s, v), w)
    have hTransport : θTuple ((s, v), w) = θ (x, z) :=
      (congrArg θTuple hx).symm.trans (transportPowerExteriorMap_apply e θ x z)
    have hScalar : (e x).1 = s :=
      congrArg Prod.fst (congrArg Prod.fst
        ((powerExteriorRepresentationEquiv_apply e x z).symm.trans hx))
    have hPower : a (θ (x, z)) = (x i₀, x i₁) :=
      DFunLike.congr_fun hProjection (x, z)
    exact (congrArg a hTransport).trans (hPower.trans ((heScalar x).symm.trans hScalar))
  have hFactor : a.comp θTuple.toLinearMap = f.toLinearMap := by
    apply LinearMap.ext
    rintro ⟨⟨s, v⟩, w⟩
    exact hValue s v w
  have hSurj : Function.Surjective θTuple := transportPowerExteriorMap_surjective e θ hθ
  let aI : σ.IntertwiningMap ρS :=
    intertwiningMap_of_surjective_comp _ σ ρS θTuple hSurj f a hFactor
  refine ⟨aI, ?_, ?_⟩
  · exact intertwiningMap_of_surjective_comp_toLinearMap _ σ ρS
      θTuple hSurj f a hFactor
  · intro s v w
    exact hValue s v w

/-- Transport the original integral second-layer presentation through its marked
first-coordinate chart. The original relation, lifts, and central kernel give
projectivity for every odd positive modulus and every projective regular summand. -/
theorem projective_integralSecondLayerScalarKernel
    (Q : ℕ+) (hQ : Odd (Q : ℕ)) {Δ F C B : Type*} {d : ℕ}
    [Group Δ] [Finite Δ] [AddCommGroup F] [Module (ZMod (Q : ℕ)) F]
    [Group C] [CommGroup B] [Module (ZMod (Q : ℕ)) (Additive B)]
    (ρ : Representation (ZMod (Q : ℕ)) Δ (Fin d → ZMod (Q : ℕ)))
    (σ : Representation (ZMod (Q : ℕ)) Δ (Additive B))
    (ρS : Representation (ZMod (Q : ℕ)) Δ (ZMod (Q : ℕ) × ZMod (Q : ℕ)))
    (ρF : Representation (ZMod (Q : ℕ)) Δ F)
    [Module.Projective (ZMod (Q : ℕ))[Δ] ρF.asModule]
    (e : ρ.Equiv (ρS.prod ρF)) (i₀ i₁ : Fin d) (hOrder : i₀ < i₁)
    (heScalar : ∀ v, (e v).1 = (v i₀, v i₁))
    (θ : (ρ.prod (exteriorSquareRepresentation ρ)).IntertwiningMap σ)
    (hθ : Function.Surjective θ)
    (q₂ : C →* Multiplicative (Fin d → ZMod (Q : ℕ))) (ι : B →* C)
    (hι : Function.Injective ι) (y : Fin d → C)
    (hy : ∀ i, q₂ (y i) = finiteClassTwoBasis i)
    (hPow : ∀ x : C, ι (θ ((q₂ x).toAdd, 0)).toMul = x ^ (Q : ℕ))
    (hComm : ∀ x z : C, ι (θ (0, exteriorPower.ιMulti (ZMod (Q : ℕ)) 2
      ![(q₂ x).toAdd, (q₂ z).toAdd])).toMul = ⁅x, z⁆)
    (v : (Fin d ⊕ {t : Fin d × Fin d // t.1 < t.2}) → ZMod (Q : ℕ))
    (eRel : (((Fin d ⊕ {t : Fin d × Fin d // t.1 < t.2}) → ZMod (Q : ℕ)) ⧸
      Submodule.span (ZMod (Q : ℕ)) {v}) ≃+ Additive B)
    (hEPow : ∀ i, ι (eRel (Submodule.Quotient.mk
      (Pi.single (Sum.inl i) 1))).toMul = y i ^ (Q : ℕ))
    (hEComm : ∀ t : {t : Fin d × Fin d // t.1 < t.2},
      ι (eRel (Submodule.Quotient.mk (Pi.single (Sum.inr t) 1))).toMul =
        ⁅y t.val.1, y t.val.2⁆)
    (hCup : IsUnit (v (Sum.inr ⟨(i₀, i₁), hOrder⟩)))
    (aI : σ.IntertwiningMap ρS)
    (ha : ∀ s f w, aI (transportPowerExteriorMap e θ ((s, f), w)) = s) :
    Module.Projective (ZMod (Q : ℕ))[Δ] aI.ker.toRepresentation.asModule := by
  let R := ZMod (Q : ℕ)
  let V := (R × R) × F
  let qTuple : C →* Multiplicative V :=
    e.toLinearEquiv.toAddEquiv.toMultiplicative.toMonoidHom.comp q₂
  let b : Module.Basis (Fin d) R V := (Pi.basisFun R (Fin d)).map e.toLinearEquiv
  let θTuple := transportPowerExteriorMap e θ
  have hChart (x : C) : e (q₂ x).toAdd = (qTuple x).toAdd := rfl
  have hBasis (i : Fin d) : (qTuple (y i)).toAdd = b i := by
    change e (q₂ (y i)).toAdd = b i
    rw [hy, Module.Basis.map_apply, Pi.basisFun_apply]
    rfl
  have hScalar (i : Fin d) :
      (b i).1 = (if i = i₀ then 1 else 0, if i = i₁ then 1 else 0) := by
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
    change (e (Pi.single i 1)).1 = _
    rw [heScalar]
    simp only [Pi.single_apply, eq_comm]
  have hPowTuple (x : C) :
      ι (θTuple ((qTuple x).toAdd, 0)).toMul = x ^ (Q : ℕ) := by
    have hv := transportPowerExteriorMap_apply_power e θ (q₂ x).toAdd
    have hInput :
        (e (q₂ x).toAdd, (0 : ⋀[R]^2 V)) = ((qTuple x).toAdd, 0) :=
      Prod.ext (hChart x) rfl
    exact (congrArg (fun b : Additive B => ι b.toMul)
      ((congrArg θTuple hInput).symm.trans hv)).trans (hPow x)
  have hCommTuple (x z : C) :
      ι (θTuple (0, exteriorPower.ιMulti R 2
        ![(qTuple x).toAdd, (qTuple z).toAdd])).toMul = ⁅x, z⁆ := by
    have hv := transportPowerExteriorMap_apply_exterior e θ (q₂ x).toAdd (q₂ z).toAdd
    have hWedge := congrArg₂
      (fun u v : V => exteriorPower.ιMulti R 2 ![u, v]) (hChart x) (hChart z)
    have hInput :
        ((0 : V), exteriorPower.ιMulti R 2 ![e (q₂ x).toAdd, e (q₂ z).toAdd]) =
        (0, exteriorPower.ιMulti R 2 ![(qTuple x).toAdd, (qTuple z).toAdd]) :=
      Prod.ext rfl hWedge
    exact (congrArg (fun b : Additive B => ι b.toMul)
      ((congrArg θTuple hInput).symm.trans hv)).trans (hComm x z)
  exact projective_scalarKernel_of_integralMarkedClassTwoPresentation Q hQ
    ρS ρF σ θTuple (transportPowerExteriorMap_surjective e θ hθ) qTuple ι hι b y hBasis
    i₀ i₁ hOrder hScalar hPowTuple hCommTuple v eRel hEPow hEComm hCup aI ha

/-- The original power map splits its scalar projection over any coefficient
ring. Its complement is the actual kernel of that same projection. -/
theorem exists_integralSecondLayerScalarSplit
    {R Δ F A : Type*} [CommRing R] [Group Δ]
    [AddCommGroup F] [Module R F] [AddCommGroup A] [Module R A]
    (ρS : Representation R Δ (R × R)) (ρF : Representation R Δ F)
    (σ : Representation R Δ A)
    (θ : ((ρS.prod ρF).prod
      (exteriorSquareRepresentation (ρS.prod ρF))).IntertwiningMap σ)
    (aI : σ.IntertwiningMap ρS) (ha : ∀ s f w, aI (θ ((s, f), w)) = s) :
    ∃ (i : ρS.IntertwiningMap σ) (c : σ.IntertwiningMap aI.ker.toRepresentation)
      (j : aI.ker.toRepresentation.IntertwiningMap σ),
      (∀ s, i s = θ ((s, 0), 0)) ∧
      (∀ x, (c x).val = x - i (aI x)) ∧ (∀ x, j x = x.val) ∧
      aI.comp i = Representation.IntertwiningMap.id ρS ∧
      i.comp aI + j.comp c = Representation.IntertwiningMap.id σ := by
  let i : ρS.IntertwiningMap σ :=
    θ.comp ((Representation.IntertwiningMap.inl R (ρS.prod ρF)
      (exteriorSquareRepresentation (ρS.prod ρF))).comp
        (Representation.IntertwiningMap.inl R ρS ρF))
  have hi (s : R × R) : aI (i s) = s := ha s 0 0
  let u : σ.IntertwiningMap σ := Representation.IntertwiningMap.id σ - i.comp aI
  have hu (x : A) : u x ∈ aI.ker := by
    change aI (x - i (aI x)) = 0
    rw [map_sub, hi, sub_self]
  let c : σ.IntertwiningMap aI.ker.toRepresentation :=
    { toLinearMap := u.toLinearMap.codRestrict aI.ker.toSubmodule hu
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact DFunLike.congr_fun (u.isIntertwining' g) x }
  let j : aI.ker.toRepresentation.IntertwiningMap σ :=
    { toLinearMap := aI.ker.toSubmodule.subtype
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro x
        rfl }
  refine ⟨i, c, j, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro s
    exact hi s
  · apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change i (aI x) + (x - i (aI x)) = x
    exact (add_comm _ _).trans (sub_add_cancel x (i (aI x)))

/-- Write the same first quotient in the scalar and regular tuple coordinates.
The source second quotient and its central kernel are retained. -/
@[expose] noncomputable def modelSecondLayerTupleQuotient
    {Δ C : Type*} {d : ℕ} [Group C]
    (ν : Fin d ≃ Option (Option Δ)) (q₂ : C →* Multiplicative (Fin d → ZMod p)) :
    C →* Multiplicative ((ZMod p × ZMod p) × (Δ → ZMod p)) :=
  (scalarIndexedCoordinatesLinearEquiv p ν).toAddEquiv.toMultiplicative.toMonoidHom.comp q₂

/-- Tuple coordinates use the same linear chart on the original first quotient. -/
theorem modelSecondLayerTupleQuotient_apply
    {Δ C : Type*} {d : ℕ} [Group C]
    (ν : Fin d ≃ Option (Option Δ)) (q₂ : C →* Multiplicative (Fin d → ZMod p)) (x : C) :
    (modelSecondLayerTupleQuotient p ν q₂ x).toAdd =
      scalarIndexedCoordinatesLinearEquiv p ν (q₂ x).toAdd := rfl

/-- Reindexing the first coordinates leaves the actual subgroup kernel unchanged. -/
theorem modelSecondLayerTupleQuotient_ker
    {Δ C : Type*} {d : ℕ} [Group C]
    (ν : Fin d ≃ Option (Option Δ)) (q₂ : C →* Multiplicative (Fin d → ZMod p)) :
    (modelSecondLayerTupleQuotient p ν q₂).ker = q₂.ker :=
  MonoidHom.ker_comp_of_injective q₂
    (scalarIndexedCoordinatesLinearEquiv p ν).toAddEquiv.toMultiplicative.toMonoidHom
    (scalarIndexedCoordinatesLinearEquiv p ν).toAddEquiv.toMultiplicative.injective

/-- The same marked lifts from the actual coordinate presentation are basis lifts
in tuple coordinates, with the same two ordered scalar indices. -/
theorem exists_modelSecondLayerTupleBasis
    {Δ C : Type*} {d : ℕ} [Group C]
    (ν : Fin d ≃ Option (Option Δ)) (q₂ : C →* Multiplicative (Fin d → ZMod p))
    (y : Fin d → C) (hy : ∀ i, q₂ (y i) = finiteClassTwoBasis i) :
    ∃ b : Module.Basis (Fin d) (ZMod p) ((ZMod p × ZMod p) × (Δ → ZMod p)),
      (∀ i, (modelSecondLayerTupleQuotient p ν q₂ (y i)).toAdd = b i) ∧
      ∀ i, (b i).1 =
        (if i = ν.symm none then 1 else 0, if i = ν.symm (some none) then 1 else 0) := by
  obtain ⟨b, hb, hScalar⟩ := exists_scalarFirstCoordinatesBasis p ν
  refine ⟨b, ?_, hScalar⟩
  intro i
  let L := scalarIndexedCoordinatesLinearEquiv p ν
  calc
    (modelSecondLayerTupleQuotient p ν q₂ (y i)).toAdd = L (q₂ (y i)).toAdd := rfl
    _ = L (finiteClassTwoBasis i).toAdd :=
      congrArg (fun v : Multiplicative (Fin d → ZMod p) => L v.toAdd) (hy i)
    _ = L (scalarFirstCoordinatesPi p ν
        ((scalarFirstCoordinatesTuples p Δ).symm (Multiplicative.ofAdd (b i)))).toAdd :=
      congrArg (fun v : Multiplicative (Fin d → ZMod p) => L v.toAdd) (hb i).symm
    _ = b i := scalarIndexedCoordinatesLinearEquiv_apply p ν
      ((scalarFirstCoordinatesTuples p Δ).symm (Multiplicative.ofAdd (b i)))

/-- In the actual scalar and regular chart, the same scalar projection of the
transported power and exterior map is the first scalar pair. The coordinate
representation equivalence is supplied once by the caller. -/
theorem modelSecondLayerTupleScalarProjection
    {Δ A : Type*} [Group Δ] [AddCommGroup A] [Module (ZMod p) A] {d : ℕ}
    (ν : Fin d ≃ Option (Option Δ)) (β : Δ →* (ZMod (p ^ 2))ˣ)
    (ρ : Representation (ZMod p) Δ (Fin d → ZMod p))
    (σ : Representation (ZMod p) Δ A)
    (e : ρ.Equiv ((scalarCoordinatesRepresentation p β).prod
      (regularCoordinatesRepresentation p Δ)))
    (he : e.toLinearEquiv = scalarIndexedCoordinatesLinearEquiv p ν)
    (θ : (ρ.prod (exteriorSquareRepresentation ρ)).IntertwiningMap σ)
    (a : A →ₗ[ZMod p] ZMod p × ZMod p)
    (hProjection : a.comp θ.toLinearMap =
      ((LinearMap.proj (ν.symm none)).prod (LinearMap.proj (ν.symm (some none)))).comp
        (LinearMap.fst (ZMod p) (Fin d → ZMod p) (⋀[ZMod p]^2 (Fin d → ZMod p)))) :
    ∀ s f w, a (transportPowerExteriorMap e θ ((s, f), w)) = s := by
  intro s f w
  obtain ⟨⟨v, z⟩, hx⟩ := (powerExteriorRepresentationEquiv e).surjective ((s, f), w)
  have hImage : powerExteriorRepresentationEquiv e (v, z) = ((s, f), w) := hx
  have hTransport : transportPowerExteriorMap e θ ((s, f), w) = θ (v, z) :=
    (congrArg (transportPowerExteriorMap e θ) hImage).symm.trans
      (transportPowerExteriorMap_apply e θ v z)
  have hScalar : (e v).1 = s :=
    congrArg Prod.fst (congrArg Prod.fst
      ((powerExteriorRepresentationEquiv_apply e v z).symm.trans hImage))
  have hCoordinates : (e v).1 = (v (ν.symm none), v (ν.symm (some none))) := by
    change (e.toLinearEquiv v).1 = _
    rw [he]
    exact scalarIndexedCoordinatesLinearEquiv_scalar p ν v
  have hPower : a (θ (v, z)) = (v (ν.symm none), v (ν.symm (some none))) :=
    DFunLike.congr_fun hProjection (v, z)
  exact (congrArg a hTransport).trans (hPower.trans (hCoordinates.symm.trans hScalar))

/-- The scalar projection is equivariant because its composite with the same
surjective power and exterior map is the equivariant scalar coordinate map.
The resulting intertwining map has the original linear map as its value. -/
theorem exists_modelSecondLayerScalarIntertwiningMap
    {Δ A : Type*} [Group Δ] [AddCommGroup A] [Module (ZMod p) A] {d : ℕ}
    (ν : Fin d ≃ Option (Option Δ)) (β : Δ →* (ZMod (p ^ 2))ˣ)
    (ρ : Representation (ZMod p) Δ (Fin d → ZMod p))
    (σ : Representation (ZMod p) Δ A)
    (e : ρ.Equiv ((scalarCoordinatesRepresentation p β).prod
      (regularCoordinatesRepresentation p Δ)))
    (he : e.toLinearEquiv = scalarIndexedCoordinatesLinearEquiv p ν)
    (θ : (ρ.prod (exteriorSquareRepresentation ρ)).IntertwiningMap σ)
    (hθ : Function.Surjective θ)
    (a : A →ₗ[ZMod p] ZMod p × ZMod p)
    (hProjection : a.comp θ.toLinearMap =
      ((LinearMap.proj (ν.symm none)).prod (LinearMap.proj (ν.symm (some none)))).comp
        (LinearMap.fst (ZMod p) (Fin d → ZMod p) (⋀[ZMod p]^2 (Fin d → ZMod p)))) :
    ∃ aI : σ.IntertwiningMap (scalarCoordinatesRepresentation p β),
      aI.toLinearMap = a ∧
      ∀ s f w, aI (transportPowerExteriorMap e θ ((s, f), w)) = s := by
  have hScalar (v : Fin d → ZMod p) :
      (e v).1 = (v (ν.symm none), v (ν.symm (some none))) := by
    change (e.toLinearEquiv v).1 = _
    rw [he]
    exact scalarIndexedCoordinatesLinearEquiv_scalar p ν v
  exact exists_integralSecondLayerScalarIntertwiningMap ρ σ
    (scalarCoordinatesRepresentation p β) (regularCoordinatesRepresentation p Δ)
    e (ν.symm none) (ν.symm (some none)) hScalar θ hθ a hProjection

/-- The given second-layer coordinate presentation makes the kernel of its
equivariant scalar projection projective. The original kernel, relation chart,
marked lifts, and power map are retained while the first coordinates are changed. -/
theorem projective_modelSecondLayerScalarKernel (hp : 2 < p)
    {Δ C B : Type*} [Group Δ] [Finite Δ] [Group C] [CommGroup B]
    [Module (ZMod p) (Additive B)] {d : ℕ}
    (ν : Fin d ≃ Option (Option Δ)) (β : Δ →* (ZMod (p ^ 2))ˣ)
    (ρ : Representation (ZMod p) Δ (Fin d → ZMod p))
    (σ : Representation (ZMod p) Δ (Additive B))
    (e : ρ.Equiv ((scalarCoordinatesRepresentation p β).prod
      (regularCoordinatesRepresentation p Δ)))
    (he : e.toLinearEquiv = scalarIndexedCoordinatesLinearEquiv p ν)
    (θ : (ρ.prod (exteriorSquareRepresentation ρ)).IntertwiningMap σ)
    (hθ : Function.Surjective θ)
    (q₂ : C →* Multiplicative (Fin d → ZMod p)) (ι : B →* C)
    (hι : Function.Injective ι) (y : Fin d → C)
    (hy : ∀ i, q₂ (y i) = finiteClassTwoBasis i)
    (hOrder : ν.symm none < ν.symm (some none))
    (hPow : ∀ x : C, ι (θ ((q₂ x).toAdd, 0)).toMul = x ^ p)
    (hComm : ∀ x z : C, ι (θ (0, exteriorPower.ιMulti (ZMod p) 2
      ![(q₂ x).toAdd, (q₂ z).toAdd])).toMul = ⁅x, z⁆)
    (v : (Fin d ⊕ {t : Fin d × Fin d // t.1 < t.2}) → ZMod p)
    (eRel : (((Fin d ⊕ {t : Fin d × Fin d // t.1 < t.2}) → ZMod p) ⧸
      Submodule.span (ZMod p) {v}) ≃+ Additive B)
    (hEPow : ∀ i, ι (eRel (Submodule.Quotient.mk
      (Pi.single (Sum.inl i) 1))).toMul = y i ^ p)
    (hEComm : ∀ t : {t : Fin d × Fin d // t.1 < t.2},
      ι (eRel (Submodule.Quotient.mk (Pi.single (Sum.inr t) 1))).toMul =
        ⁅y t.val.1, y t.val.2⁆)
    (hCup : v (Sum.inr ⟨(ν.symm none, ν.symm (some none)), hOrder⟩) ≠ 0)
    (aI : σ.IntertwiningMap (scalarCoordinatesRepresentation p β))
    (ha : ∀ s f w, aI (transportPowerExteriorMap e θ ((s, f), w)) = s) :
    Module.Projective (ZMod p)[Δ] aI.ker.toRepresentation.asModule := by
  let Q : ℕ+ := ⟨p, (Fact.out : p.Prime).pos⟩
  have hQ : Odd (Q : ℕ) := (Fact.out : p.Prime).odd_of_ne_two (Nat.ne_of_gt hp)
  have hScalar (v : Fin d → ZMod p) :
      (e v).1 = (v (ν.symm none), v (ν.symm (some none))) := by
    change (e.toLinearEquiv v).1 = _
    rw [he]
    exact scalarIndexedCoordinatesLinearEquiv_scalar p ν v
  let mF : Module (ZMod p) (Δ → ZMod p) := inferInstance
  let mB : Module (ZMod p) (Additive B) := inferInstance
  let hProjective :
      Module.Projective (ZMod p)[Δ] (regularCoordinatesRepresentation p Δ).asModule :=
    projective_regularCoordinatesRepresentation p Δ
  exact @projective_integralSecondLayerScalarKernel
    ⟨p, (Fact.out : p.Prime).pos⟩ hQ Δ (Δ → ZMod p) C B d
    inferInstance inferInstance inferInstance mF
    inferInstance inferInstance mB ρ σ
    (scalarCoordinatesRepresentation p β) (regularCoordinatesRepresentation p Δ) hProjective
    e (ν.symm none) (ν.symm (some none)) hOrder hScalar θ hθ q₂ ι hι y hy
    hPow hComm v eRel hEPow hEComm (isUnit_iff_ne_zero.mpr hCup) aI ha

/-- The same power map gives an explicit equivariant section of its scalar
projection and a complementary retraction onto the actual scalar kernel. -/
theorem exists_modelSecondLayerScalarSplit
    {Δ A : Type*} [Group Δ] [AddCommGroup A] [Module (ZMod p) A] {d : ℕ}
    (β : Δ →* (ZMod (p ^ 2))ˣ)
    (ρ : Representation (ZMod p) Δ (Fin d → ZMod p))
    (σ : Representation (ZMod p) Δ A)
    (e : ρ.Equiv ((scalarCoordinatesRepresentation p β).prod
      (regularCoordinatesRepresentation p Δ)))
    (θ : (ρ.prod (exteriorSquareRepresentation ρ)).IntertwiningMap σ)
    (aI : σ.IntertwiningMap (scalarCoordinatesRepresentation p β))
    (ha : ∀ s f w, aI (transportPowerExteriorMap e θ ((s, f), w)) = s) :
    ∃ (i : (scalarCoordinatesRepresentation p β).IntertwiningMap σ)
      (c : σ.IntertwiningMap aI.ker.toRepresentation)
      (j : aI.ker.toRepresentation.IntertwiningMap σ),
      (∀ s, i s = transportPowerExteriorMap e θ ((s, 0), 0)) ∧
      (∀ x, (c x).val = x - i (aI x)) ∧
      (∀ x, j x = x.val) ∧
      aI.comp i = Representation.IntertwiningMap.id (scalarCoordinatesRepresentation p β) ∧
      i.comp aI + j.comp c = Representation.IntertwiningMap.id σ := by
  exact exists_integralSecondLayerScalarSplit
    (scalarCoordinatesRepresentation p β) (regularCoordinatesRepresentation p Δ) σ
    (transportPowerExteriorMap e θ) aI ha

end JannsenWingberg.Model
