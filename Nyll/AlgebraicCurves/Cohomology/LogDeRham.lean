/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.Derivation.MapPowChar
public import Nyll.AlgebraicCurves.Differentials.Regular.Polar

/-!
# Logarithmic de Rham classes of a function field

Take inverse images of the local lattices under the two maps sending
a pair (ω,g) to ω and to ω − dg. The denominator is the sum of the graph
of differentiation off the marked set and the functions integral on it.
A single quotient construction handles linear and semilinear maps.
-/

@[expose] public section

noncomputable section

open KaehlerDifferential

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place

variable (v : Place K F)

/-- The coordinate parameter used for the local pole tests. -/
abbrev unifLDR : F := v.uniformizer

/-- Pole bound for a rational function. -/
def FnPoleOrderLE (n : ℕ) (g : F) : Prop :=
  v.unifLDR ^ n * g ∈ v.toValuationSubring

/-- Pole bound for a differential. -/
def HasPoleOrderLE (n : ℕ) (ω : Ω[F⁄K]) : Prop :=
  ∃ f : F, v.unifLDR ^ n * f ∈ v.toValuationSubring ∧ ω = f • v.dCoord

/-- Prescribed logarithmic residue at a place. -/
def HasLogResidue (ω : Ω[F⁄K]) (a : K) : Prop :=
  ∃ f : F, ω = f • v.dCoord ∧ v.HasValue (v.unifLDR * f) a

variable {v}

theorem HasLogResidue.hasPoleOrderLE {ω : Ω[F⁄K]} {a : K} (h : v.HasLogResidue ω a) :
    v.HasPoleOrderLE 1 ω := by
  rw [HasPoleOrderLE, pow_one]
  exact HasSimpleResidue.hasSimplePoleAt h

end Place

namespace LogDeRham

variable (K F)

/-- Intersection of the valuation rings at the indicated places. -/
def regularOn (S : Set (Place K F)) : Submodule K F :=
  (⨅ v ∈ S, v.integralCoefficients).copy
    {x | ∀ v ∈ S, x ∈ v.toValuationSubring} (by
      ext x
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_iInf] ; exact Iff.rfl)

/-- Local representative on the marked open. -/
def corrected : (Ω[F⁄K] × F) →ₗ[K] Ω[F⁄K] :=
  LinearMap.fst K _ _ - (D K F).toLinearMap.comp (LinearMap.snd K _ _)

/-- Pairs representing logarithmic de Rham cocycles. -/
def cocycles (S : Set (Place K F)) : Submodule K (Ω[F⁄K] × F) :=
  (⨅ v ∈ Sᶜ, v.regularFormImage.comap (LinearMap.fst K Ω[F⁄K] F)) ⊓
  (⨅ v ∈ S, v.simplePoleDifferentials.comap (corrected K F))

theorem mem_cocycles (S : Set (Place K F)) (c : Ω[F⁄K] × F) :
    c ∈ cocycles K F S ↔
      (∀ v ∉ S, v.IsRegularAt c.1) ∧ (∀ v ∈ S, v.HasSimplePoleAt (c.1 - D K F c.2)) := by
  simp only [cocycles, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap,
    Place.mem_regularFormImage] ; exact Iff.rfl

/-- Functions regular on the complement give graph elements (dh,h).
    On the marked set a change of integral tail gives (0,r). -/
def coboundaries (S : Set (Place K F)) : Submodule K (Ω[F⁄K] × F) :=
  (regularOn K F Sᶜ).map ((D K F).toLinearMap.prod LinearMap.id) ⊔
    (⊥ : Submodule K Ω[F⁄K]).prod (regularOn K F S)

theorem mem_coboundaries (S : Set (Place K F)) (c : Ω[F⁄K] × F) :
    c ∈ coboundaries K F S ↔
      ∃ h ∈ regularOn K F Sᶜ, ∃ r ∈ regularOn K F S, (D K F h, h + r) = c := by
  rw [coboundaries, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, ⟨ω, r⟩, ⟨zero, hr⟩, rfl⟩
    change ω = 0 at zero
    subst ω
    exact ⟨h, hh, r, hr, Prod.ext (add_zero _).symm rfl⟩
  · rintro ⟨h, hh, r, hr, rfl⟩
    exact ⟨_, ⟨h, hh, rfl⟩, (0, r), ⟨rfl, hr⟩, Prod.ext (add_zero _) rfl⟩

/-- Coboundaries viewed inside the cocycles. -/
abbrev coboundariesIn (S : Set (Place K F)) : Submodule K ↥(cocycles K F S) :=
  (coboundaries K F S).comap (cocycles K F S).subtype

/-- First logarithmic de Rham cohomology of the pair. -/
abbrev H1 (S : Set (Place K F)) := ↥(cocycles K F S) ⧸ coboundariesIn K F S

/-- First cohomology of the structure sheaf in the two-open presentation. -/
abbrev H1O (S : Set (Place K F)) := F ⧸ (regularOn K F Sᶜ ⊔ regularOn K F S)

namespace H1
variable {K F} (S : Set (Place K F))

/-- Pass from a cocycle to its cohomology class. -/
def mk : ↥(cocycles K F S) →ₗ[K] H1 K F S := (coboundariesIn K F S).mkQ

/-- A polar form defines a class with zero tail. -/
def ofLog : ↥(polarDifferentials K F S) →ₗ[K] H1 K F S :=
  let pair := (polarDifferentials K F S).subtype.prod (0 : ↥(polarDifferentials K F S) →ₗ[K] F)
  (mk S).comp (pair.codRestrict (cocycles K F S) (by
    intro ω
    apply (mem_cocycles K F S _).mpr
    refine ⟨fun v hv => (ω.property v).1 hv, fun v hv => ?_⟩
    change v.HasSimplePoleAt (ω.val - D K F 0)
    rw [map_zero, sub_zero]
    exact (ω.property v).2 hv))

/-- Forget the form. Both kinds of change of representative vanish in the target. -/
def toH1O : H1 K F S →ₗ[K] H1O K F S :=
  (coboundariesIn K F S).mapQ (regularOn K F Sᶜ ⊔ regularOn K F S)
    ((LinearMap.snd K Ω[F⁄K] F).domRestrict (cocycles K F S)) (by
      intro c hc
      obtain ⟨h, hh, r, hr, eq⟩ := (mem_coboundaries K F S c.val).mp hc
      change c.val.2 ∈ regularOn K F Sᶜ ⊔ regularOn K F S
      rw [← eq]
      exact Submodule.mem_sup.mpr ⟨h, hh, r, hr, rfl⟩)

/-- Residue condition on a class at the given place. -/
def HasResidueAt (v : Place K F) (x : H1 K F S) (a : K) : Prop :=
  ∃ c : ↥(cocycles K F S), mk S c = x ∧ v.HasSimpleResidue (corrected K F c.val) a

/-- Classes of the second kind. -/
def IsSecondKind (x : H1 K F S) : Prop :=
  ∀ v ∈ S, HasResidueAt S v x 0

/-- Represent a class by the specified differential and tail. -/
def IsClassOfWithTail (m : ℕ) (ω : Ω[F⁄K]) (x : H1 K F S) : Prop :=
  ∃ c : ↥(cocycles K F S), mk S c = x ∧ c.val.1 = ω ∧ ∀ v ∈ S, v.FnPoleOrderLE m c.val.2

end H1

section Map

variable {K F}
variable {F' : Type*} [Field F'] [Algebra K F']

/-- Descend a map on pairs using its action on the two lattices. -/
def H1.descend (S : Set (Place K F)) (T : Set (Place K F')) {σ : K →+* K}
    (f : (Ω[F⁄K] × F) →ₛₗ[σ] (Ω[F'⁄K] × F'))
    (cycles : ∀ c ∈ cocycles K F S, f c ∈ cocycles K F' T)
    (boundaries : ∀ c ∈ coboundaries K F S, f c ∈ coboundaries K F' T) :
    H1 K F S →ₛₗ[σ] H1 K F' T :=
  (coboundariesIn K F S).mapQ (coboundariesIn K F' T)
    ((f.domRestrict (cocycles K F S)).codRestrict (cocycles K F' T)
      (fun c => cycles c.val c.property))
    (fun c hc => boundaries c.val hc)

/-- Pull back both components of a cocycle. -/
def pullbackPair (φ : F →ₐ[K] F') : (Ω[F⁄K] × F) →ₗ[K] (Ω[F'⁄K] × F') :=
  let : Algebra F F' := φ.toRingHom.toAlgebra
  have : IsScalarTower K F F' := IsScalarTower.of_algebraMap_eq fun k => (φ.commutes k).symm
  ((KaehlerDifferential.map K K F F').restrictScalars K).prodMap φ.toLinearMap

theorem pullbackPair_D (φ : F →ₐ[K] F') (h : F) :
    pullbackPair φ (D K F h, h) = (D K F' (φ h), φ h) := by
  let : Algebra F F' := φ.toRingHom.toAlgebra
  have : IsScalarTower K F F' := IsScalarTower.of_algebraMap_eq fun k => (φ.commutes k).symm
  exact Prod.ext (KaehlerDifferential.map_D K K F F' h) rfl

end Map

section Frobenius
variable {K F} (p : ℕ) [Fact p.Prime] [CharP K p]

/-- On cohomology Frobenius remembers only the p-th power of the tail. -/
def H1.frob (S : Set (Place K F)) : H1 K F S →ₛₗ[frobenius K p] H1 K F S := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  let power : (Ω[F⁄K] × F) →ₛₗ[frobenius K p] (Ω[F⁄K] × F) :=
    { toFun := fun c => (0, frobenius F p c.2)
      map_add' := fun c d => Prod.ext (zero_add 0).symm (map_add (frobenius F p) c.2 d.2)
      map_smul' := fun a c => Prod.ext (smul_zero (frobenius K p a)).symm (by
        change (a • c.2) ^ p = a ^ p • c.2 ^ p
        rw [Algebra.smul_def, Algebra.smul_def, mul_pow, map_pow]) }
  have killed (x : F) : D K F (x ^ p) = 0 := Derivation.map_pow_char_eq_zero (D K F) p x
  refine H1.descend S S power ?_ ?_
  · intro c _
    apply (mem_cocycles K F S _).mpr
    refine ⟨fun v _ => v.isRegularAt_zero, fun v _ => ?_⟩
    change v.HasSimplePoleAt ((0 : Ω[F⁄K]) - D K F (c.2 ^ p))
    rw [killed, sub_zero]
    exact v.hasSimplePoleAt_zero
  · intro c hc
    obtain ⟨h, hh, r, hr, rfl⟩ := (mem_coboundaries K F S c).mp hc
    apply (mem_coboundaries K F S _).mpr
    exact ⟨h ^ p, fun v hv => pow_mem (hh v hv) p, r ^ p, fun v hv => pow_mem (hr v hv) p,
      Prod.ext (killed h) (map_add (frobenius F p) h r).symm⟩

end Frobenius

section Cartier
variable {K F} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

/-- Cartier operators kill exact forms and preserve both local lattices. -/
structure CartierHypotheses (C : Ω[F⁄K] →+ Ω[F⁄K]) : Prop where
  /-- Inverse Frobenius acts on coefficients. -/
  semi : ∀ (a : K) (ω : Ω[F⁄K]), C (a • ω) = (frobeniusEquiv K p).symm a • C ω
  /-- Exact forms are killed. -/
  ker : ∀ f : F, C (D K F f) = 0
  /-- Regularity is preserved. -/
  regular : ∀ (v : Place K F) (ω : Ω[F⁄K]), v.IsRegularAt ω → v.IsRegularAt (C ω)
  /-- At most simple poles remain at most simple. -/
  log : ∀ (v : Place K F) (ω : Ω[F⁄K]), v.HasSimplePoleAt ω → v.HasSimplePoleAt (C ω)

variable {p} {C : Ω[F⁄K] →+ Ω[F⁄K]}

/-- Semilinear Cartier operator on cohomology. -/
def H1.cartier (hC : CartierHypotheses p C) (S : Set (Place K F)) :
    H1 K F S →ₛₗ[((frobeniusEquiv K p).symm : K →+* K)] H1 K F S := by
  let op : (Ω[F⁄K] × F) →ₛₗ[((frobeniusEquiv K p).symm : K →+* K)] (Ω[F⁄K] × F) :=
    { toFun := fun c => (C c.1, 0)
      map_add' := fun c d => Prod.ext (map_add C c.1 d.1) (zero_add 0).symm
      map_smul' := fun a c => Prod.ext (hC.semi a c.1)
        (smul_zero ((frobeniusEquiv K p).symm a)).symm }
  refine H1.descend S S op ?_ ?_
  · intro c hc
    obtain ⟨outside, inside⟩ := (mem_cocycles K F S c).mp hc
    apply (mem_cocycles K F S _).mpr
    refine ⟨fun v hv => hC.regular v _ (outside v hv), fun v hv => ?_⟩
    have pole := hC.log v _ (inside v hv)
    rw [map_sub, hC.ker, sub_zero] at pole
    change v.HasSimplePoleAt (C c.1 - D K F 0)
    rw [map_zero, sub_zero]
    exact pole
  · intro c hc
    obtain ⟨h, _, r, _, rfl⟩ := (mem_coboundaries K F S c).mp hc
    change (C (D K F h), (0 : F)) ∈ coboundaries K F S
    rw [hC.ker]
    exact zero_mem _

end Cartier

end LogDeRham

end AlgebraicCurve

end
