/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import Nyll.JannsenWingberg.Lifting.KernelCharacter
public import Nyll.JannsenWingberg.Lifting.FiniteCentralObstruction

/-!
# Recognizing a marked epimorphism by cofinal characters

The cofinal argument detects the actual closed kernel with invariant characters. Injectivity
of pullback on continuous degree-two cohomology supplies the required character extensions.
-/

@[expose] public section

noncomputable section

namespace JannsenWingberg

open ProCGroups ProCGroups.ProC

universe u v w

section CharacterExtension

variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {T : Type w} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [T2Space T]

/-- The preimage of an open normal subgroup of the marking. -/
abbrev markedPreimage {B : Type*} [Group B] [TopologicalSpace B]
    (π : B →ₜ* T) (J : OpenNormalSubgroup T) : OpenNormalSubgroup B :=
  OpenNormalSubgroup.comap π.toMonoidHom π.continuous_toFun J

/-- The restriction of a marked map to the open preimages of one tame subgroup. -/
def markedRestriction {πE : E →ₜ* T} {πG : G →ₜ* T} (f : E →ₜ* G) (hm : πG.comp f = πE)
    (J : OpenNormalSubgroup T) : markedPreimage πE J →ₜ* markedPreimage πG J := by
  have hmem (x : markedPreimage πE J) : f x.val ∈ (markedPreimage πG J : Subgroup G) := by
    change πG (f x.val) ∈ (J : Subgroup T)
    rw [show πG (f x.val) = πE x.val from DFunLike.congr_fun hm x.val]
    exact x.property
  exact
    { toMonoidHom := (f.toMonoidHom.comp (markedPreimage πE J : Subgroup E).subtype).codRestrict
        (markedPreimage πG J : Subgroup G) hmem
      continuous_toFun := (f.continuous_toFun.comp continuous_subtypeVal).subtype_mk hmem }

omit [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
  [IsTopologicalGroup G] [T2Space G] [IsTopologicalGroup T] [T2Space T] in
/-- A marked surjection remains surjective on the preimages of any open normal subgroup. -/
theorem markedRestriction_surjective {πE : E →ₜ* T} {πG : G →ₜ* T}
    (f : E →ₜ* G) (hf : Function.Surjective f) (hm : πG.comp f = πE)
    (J : OpenNormalSubgroup T) : Function.Surjective (markedRestriction f hm J) := by
  intro y
  obtain ⟨a, ha⟩ := hf y.val
  have hmem : a ∈ (markedPreimage πE J : Subgroup E) := by
    change πE a ∈ (J : Subgroup T)
    rw [← show πG (f a) = πE a from DFunLike.congr_fun hm a, ha]
    exact y.property
  exact ⟨⟨a, hmem⟩, Subtype.ext ha⟩

/-- The actual closed kernel of a continuous homomorphism to a Hausdorff group. -/
def closedKernel (f : E →ₜ* G) : ClosedSubgroup E :=
  ⟨f.toMonoidHom.ker, ContinuousMonoidHom.isClosed_ker f⟩

/-- The actual closed kernel is normal. -/
instance closedKernel_normal (f : E →ₜ* G) : (closedKernel f).Normal :=
  inferInstanceAs f.toMonoidHom.ker.Normal

omit [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
  [IsTopologicalGroup G] [IsTopologicalGroup T] [T2Space T] in
/-- An element of the kernel lies over every open subgroup of the marking. -/
theorem closedKernel_mem_markedPreimage {πE : E →ₜ* T} {πG : G →ₜ* T}
    (f : E →ₜ* G) (hm : πG.comp f = πE) (J : OpenNormalSubgroup T) (r : closedKernel f) :
    r.val ∈ (markedPreimage πE J : Subgroup E) := by
  change πE r.val ∈ (J : Subgroup T)
  rw [← show πG (f r.val) = πE r.val from DFunLike.congr_fun hm r.val,
    show f r.val = 1 from MonoidHom.mem_ker.mp r.property, map_one]
  exact one_mem _

omit [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
  [IsTopologicalGroup G] [T2Space G] in
/-- On finite character spaces of the same size, pullback along a surjection is surjective. -/
theorem character_pullback_surjective_of_nat_card_eq (p : ℕ)
    (f : E →ₜ* G) (hf : Function.Surjective f)
    [Finite (E →ₜ* Multiplicative (ZMod p))]
    (hcard : Nat.card (G →ₜ* Multiplicative (ZMod p)) =
      Nat.card (E →ₜ* Multiplicative (ZMod p))) :
    Function.Surjective (fun χ : G →ₜ* Multiplicative (ZMod p) => χ.comp f) := by
  apply ((Nat.bijective_iff_injective_and_card _).2 ⟨?_, hcard⟩).2
  intro χ ψ h
  apply _root_.ContinuousMonoidHom.ext
  intro g
  obtain ⟨x, rfl⟩ := hf g
  exact DFunLike.congr_fun h x

omit [IsTopologicalGroup G] in
/-- Surjectivity on cofinal characters makes a marked map injective if the invariant
characters of its kernel extend over the corresponding open preimages. -/
theorem injective_of_cofinal_character_extension (p : ℕ) [Fact p.Prime]
    (πE : E →ₜ* T) (πG : G →ₜ* T) (hπE : Function.Surjective πE)
    (hP : HasPGroupOpenNormalBasis p πE.toMonoidHom.ker)
    (f : E →ₜ* G) (hm : πG.comp f = πE)
    (family : Set (OpenNormalSubgroup T))
    (hfamily : ∀ J, ∃ I ∈ family, I ≤ J)
    (hChar : ∀ J ∈ family, ∀ c : markedPreimage πE J →ₜ* Multiplicative (ZMod p),
      ∃ d : markedPreimage πG J →ₜ* Multiplicative (ZMod p),
        d.comp (markedRestriction f hm J) = c)
    (hExtend : ∀ J ∈ family, ∀ χ : closedKernel f →ₜ* Multiplicative (ZMod p),
      (∀ a : markedPreimage πE J, ∀ r : closedKernel f,
        χ (MulAut.conjNormal a.val r) = χ r) →
      ∃ c : markedPreimage πE J →ₜ* Multiplicative (ZMod p),
        ∀ r : closedKernel f, c ⟨r.val, closedKernel_mem_markedPreimage f hm J r⟩ = χ r) :
    Function.Injective f := by
  let R := closedKernel f
  by_contra hnot
  have hne : (R : Subgroup E) ≠ ⊥ :=
    fun h => hnot ((MonoidHom.ker_eq_bot_iff (f := f.toMonoidHom)).mp h)
  have hsub : (R : Subgroup E) ≤ πE.toMonoidHom.ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    change πE x = 1
    rw [← show πG (f x) = πE x from DFunLike.congr_fun hm x,
      show f x = 1 from MonoidHom.mem_ker.mp hx, map_one]
  obtain ⟨χ, hχ, U, hU⟩ := exists_nontrivial_cofinal_kernel_character p πE hπE hP R hsub hne
  obtain ⟨J, hJ, hJU⟩ := hfamily U
  obtain ⟨c, hc⟩ := hExtend J hJ χ (fun a r => hU a.val (hJU a.property) r)
  obtain ⟨d, hd⟩ := hChar J hJ c
  apply hχ
  apply _root_.ContinuousMonoidHom.ext
  intro r
  let a : markedPreimage πE J := ⟨r.val, closedKernel_mem_markedPreimage f hm J r⟩
  have ha : markedRestriction f hm J a = 1 := Subtype.ext (MonoidHom.mem_ker.mp r.property)
  have hda : d (markedRestriction f hm J a) = c a := DFunLike.congr_fun hd a
  rw [ha, map_one, hc r] at hda
  exact hda.symm

end CharacterExtension

open ClassFieldTower.Cohomology

variable {E G : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {T : Type w} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [T2Space T]

local instance {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (π : B →ₜ* T) (J : OpenNormalSubgroup T) : IsTopologicalGroup (markedPreimage π J) :=
  inferInstanceAs (IsTopologicalGroup (↥(markedPreimage π J : Subgroup B)))

/-- If a marked epimorphism induces surjective character pullbacks and injective continuous
degree-two pullbacks on cofinal open preimages of the marking, it is injective. -/
theorem injective_of_cofinal_character_surjective_H2_injective (p : ℕ) [Fact p.Prime]
    (πE : E →ₜ* T) (πG : G →ₜ* T) (hπE : Function.Surjective πE)
    (hP : HasPGroupOpenNormalBasis p πE.toMonoidHom.ker)
    (f : E →ₜ* G) (hf : Function.Surjective f) (hm : πG.comp f = πE)
    (family : Set (OpenNormalSubgroup T))
    (hfamily : ∀ J, ∃ I ∈ family, I ≤ J)
    (hChar : ∀ J ∈ family, ∀ c : markedPreimage πE J →ₜ* Multiplicative (ZMod p),
      ∃ d : markedPreimage πG J →ₜ* Multiplicative (ZMod p),
        d.comp (markedRestriction f hm J) = c)
    (hH2 : ∀ J ∈ family, Function.Injective
      (continuousCohomologyZModPMapLifted p (markedRestriction f hm J) 2).hom) :
    Function.Injective f := by
  apply injective_of_cofinal_character_extension p πE πG hπE hP f hm family hfamily hChar
  intro J hJ χ hχ
  let g := markedRestriction f hm J
  have hg : Function.Surjective g := markedRestriction_surjective f hf hm J
  let k : g.toMonoidHom.ker →ₜ* closedKernel f :=
    { toFun := fun n => ⟨n.val.val, MonoidHom.mem_ker.mpr
          (congrArg Subtype.val (MonoidHom.mem_ker.mp n.property))⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ }
  have hk (a : markedPreimage πE J) (n : g.toMonoidHom.ker) :
      k (MulAut.conjNormal a n) = MulAut.conjNormal a.val (k n) := rfl
  let : CompactSpace (markedPreimage πE J) :=
    isCompact_iff_compactSpace.mp (markedPreimage πE J).toOpenSubgroup.isClosed.isCompact
  let : T2Space (markedPreimage πE J) :=
    inferInstanceAs (T2Space (↥(markedPreimage πE J : Subgroup E)))
  let : T2Space (markedPreimage πG J) :=
    inferInstanceAs (T2Space (↥(markedPreimage πG J : Subgroup G)))
  let : TotallyDisconnectedSpace (markedPreimage πE J) :=
    inferInstanceAs (TotallyDisconnectedSpace (↥(markedPreimage πE J : Subgroup E)))
  obtain ⟨η, hη⟩ := FiniteCentralPushout.exists_extension_of_injective_H2 g hg (hH2 J hJ)
    (χ.comp k) (fun a n => by
      change χ (k (MulAut.conjNormal a n)) = χ (k n)
      rw [hk, hχ])
  refine ⟨η, fun r => ?_⟩
  let a : markedPreimage πE J := ⟨r.val, closedKernel_mem_markedPreimage f hm J r⟩
  have ha : g a = 1 := Subtype.ext (MonoidHom.mem_ker.mp r.property)
  exact hη ⟨a, MonoidHom.mem_ker.mpr ha⟩

/-- Surjectivity of character pullback descends through an injective discrete
coefficient inclusion. Surjectivity of the original group map forces the lifted
character to take values in the same coefficient subgroup. -/
theorem character_pullback_surjective_of_injective_coefficients
    {E₀ G₀ A B : Type*} [Group E₀] [TopologicalSpace E₀]
    [Group G₀] [TopologicalSpace G₀] [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B] [DiscreteTopology B]
    (f : E₀ →ₜ* G₀) (hf : Function.Surjective f)
    (i : A →ₜ* B) (hi : Function.Injective i)
    (h : Function.Surjective (fun c : G₀ →ₜ* B => c.comp f)) :
    Function.Surjective (fun c : G₀ →ₜ* A => c.comp f) := by
  intro a
  obtain ⟨b, hb⟩ := h (i.comp a)
  have hRange (y : G₀) : b y ∈ i.toMonoidHom.range := by
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨a x, (DFunLike.congr_fun hb x).symm⟩
  let e : A ≃* i.toMonoidHom.range := MonoidHom.ofInjective hi
  let bRange : G₀ →ₜ* i.toMonoidHom.range :=
    ⟨b.toMonoidHom.codRestrict i.toMonoidHom.range hRange,
      b.continuous_toFun.subtype_mk hRange⟩
  let eInv : i.toMonoidHom.range →ₜ* A :=
    ⟨e.symm.toMonoidHom, continuous_of_discreteTopology⟩
  let c := eInv.comp bRange
  have hValue (y : G₀) : i (c y) = b y :=
    MonoidHom.apply_ofInjective_symm hi (bRange y)
  refine ⟨c, ?_⟩
  apply _root_.ContinuousMonoidHom.ext
  intro x
  apply hi
  exact (hValue (f x)).trans (DFunLike.congr_fun hb x)

end JannsenWingberg
