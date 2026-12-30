/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Presentation.RelativeFree
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionRelativeFree
public import Nyll.JannsenWingberg.Tame.TameLifting

/-! # Finite lifting with the relative free group as source -/

public section

namespace JannsenWingberg.Model

open ProCGroups ProCGroups.ProC ProCGroups.Presentations

variable {B : Type*} [Group B] [TopologicalSpace B] [Finite B] [DiscreteTopology B]
  {C : Type*} [Group C] [TopologicalSpace C] [DiscreteTopology C]

private theorem exists_relativeFree_lift_of_finite_pGroup_kernel_of_surjective
    (p : ℕ) [Fact p.Prime]
    (f : B →ₜ* C) (hf : Function.Surjective f) (hP : IsPGroup p f.toMonoidHom.ker)
    (u : RelativeFree p →ₜ* C) (hu : Function.Surjective u) :
    ∃ v : RelativeFree p →ₜ* B, f.comp v = u := by
  obtain ⟨s, hs⟩ := TamePresentation.exists_lift_of_finite_pGroup_kernel p f hf hP
    (u.comp (relativeTameSection p))
  let ρ := ProPResidual.mk p wild {freeTameRelator p}
  let W := closedNormalClosure (ρ '' wild)
  let D := W.map u.toMonoidHom
  have hDNormal : D.Normal := Subgroup.Normal.map inferInstance u.toMonoidHom hu
  let E := D.comap f.toMonoidHom
  let : E.Normal := hDNormal.comap f.toMonoidHom
  let q : W →ₜ* D :=
    { toMonoidHom := (u.toMonoidHom.comp W.subtype).codRestrict D
        (fun x => ⟨x.val, x.property, rfl⟩)
      continuous_toFun := (u.continuous_toFun.comp continuous_subtypeVal).subtype_mk _ }
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, hx, hxy⟩ := y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hD : IsPGroup p D := by
    let V := ProC.OpenNormalSubgroup.ker q
    have hW := ProPResidual.closedNormalClosure_image_isProP p wild {freeTameRelator p}
    have hpq := HasOpenNormalBasisInClass.quotient_mem (FiniteGroupClass.pGroup_formation p) hW V
    exact hpq.2.of_equiv (QuotientGroup.quotientKerEquivOfSurjective q.toMonoidHom hq)
  have hE : IsPGroup p E := hD.comap_of_ker_isPGroup f.toMonoidHom hP
  obtain ⟨b₀, h₀⟩ := hf (u (relativeGenerator p .wildZero))
  obtain ⟨b₁, h₁⟩ := hf (u (relativeGenerator p .wildOne))
  have hmem₀ : b₀ ∈ E := by
    change f b₀ ∈ D
    rw [h₀]
    exact ⟨relativeGenerator p .wildZero,
      subset_closedNormalClosure _ ⟨FreeProfinite.of .wildZero, Set.mem_insert _ _, rfl⟩, rfl⟩
  have hmem₁ : b₁ ∈ E := by
    change f b₁ ∈ D
    rw [h₁]
    exact ⟨relativeGenerator p .wildOne, subset_closedNormalClosure _
      ⟨FreeProfinite.of .wildOne, Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl⟩, rfl⟩
  let g : Generator → B
    | .frobenius => s (TamePresentation.sigma p)
    | .inertia => s (TamePresentation.tau p)
    | .wildZero => b₀
    | .wildOne => b₁
  have ht : TamePresentation.relator p (g .frobenius) (g .inertia) = 1 := by
    change TamePresentation.relator p (s (TamePresentation.sigma p))
      (s (TamePresentation.tau p)) = 1
    change TamePresentation.relator p (s.toMonoidHom (TamePresentation.sigma p))
      (s.toMonoidHom (TamePresentation.tau p)) = 1
    rw [← TamePresentation.map_relator,
      (TamePresentation.relator_eq_one_iff p _ _).mpr (TamePresentation.relation p), map_one]
  have hWb : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (closedNormalClosure {g .wildZero, g .wildOne}) := by
    have hsub : closedNormalClosure ({b₀, b₁} : Set B) ≤ E := by
      apply closedNormalClosure_le_closed_normal (isClosed_discrete _)
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact hmem₀
      · obtain rfl := Set.mem_singleton_iff.mp hx
        exact hmem₁
    have hsubP : IsPGroup p (closedNormalClosure ({b₀, b₁} : Set B)) :=
      hE.of_injective (Subgroup.inclusion hsub) (Subgroup.inclusion_injective hsub)
    exact HasOpenNormalBasisInClass.of_finite_discrete
      (FiniteGroupClass.pGroup_formation p).quotientClosed ⟨inferInstance, hsubP⟩
  refine ⟨relativeLift p g ht hWb, relativeHom_ext p ?_⟩
  intro i
  change f (relativeLift p g ht hWb (relativeGenerator p i)) = u (relativeGenerator p i)
  rw [relativeLift_generator]
  cases i
  · change f (s (TamePresentation.sigma p)) = _
    exact (DFunLike.congr_fun hs _).trans (congrArg u (relativeTameSection_sigma p))
  · change f (s (TamePresentation.tau p)) = _
    exact (DFunLike.congr_fun hs _).trans (congrArg u (relativeTameSection_tau p))
  · exact h₀
  · exact h₁

/-- Every map from the relative free source to a finite discrete group lifts through a
finite discrete epimorphism with `p`-group kernel. -/
theorem exists_relativeFree_lift_of_finite_pGroup_kernel (p : ℕ) [Fact p.Prime]
    (f : B →ₜ* C) (hf : Function.Surjective f) (hP : IsPGroup p f.toMonoidHom.ker)
    (u : RelativeFree p →ₜ* C) : ∃ v : RelativeFree p →ₜ* B, f.comp v = u := by
  let C₀ := u.toMonoidHom.range
  let B₀ := C₀.comap f.toMonoidHom
  let j : B₀ →ₜ* B := ⟨B₀.subtype, continuous_subtypeVal⟩
  let f₀ : B₀ →ₜ* C₀ :=
    { toMonoidHom := (f.toMonoidHom.comp B₀.subtype).codRestrict C₀ (fun x => x.property)
      continuous_toFun := (f.continuous_toFun.comp continuous_subtypeVal).subtype_mk _ }
  let u₀ : RelativeFree p →ₜ* C₀ :=
    { toMonoidHom := u.toMonoidHom.codRestrict C₀ (fun x => ⟨x, rfl⟩)
      continuous_toFun := u.continuous_toFun.subtype_mk _ }
  have hf₀ : Function.Surjective f₀ := by
    intro y
    obtain ⟨x, hx⟩ := hf y.val
    exact ⟨⟨x, show f x ∈ C₀ from hx ▸ y.property⟩, Subtype.ext hx⟩
  have hu₀ : Function.Surjective u₀ := by
    intro y
    obtain ⟨x, hx⟩ := y.property
    exact ⟨x, Subtype.ext hx⟩
  let k : f₀.toMonoidHom.ker →* f.toMonoidHom.ker :=
    { toFun := fun x => ⟨x.val.val, MonoidHom.mem_ker.mpr
          (congrArg Subtype.val (MonoidHom.mem_ker.mp x.property))⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hk : Function.Injective k := by
    intro x y h
    have hval : x.val.val = y.val.val :=
      congrArg (fun z : f.toMonoidHom.ker => (z.val : B)) h
    exact Subtype.ext (Subtype.ext hval)
  obtain ⟨v, hv⟩ := exists_relativeFree_lift_of_finite_pGroup_kernel_of_surjective p
    f₀ hf₀ (hP.of_injective k hk) u₀ hu₀
  refine ⟨j.comp v, _root_.ContinuousMonoidHom.ext fun x => ?_⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hv x)

end JannsenWingberg.Model

namespace JannsenWingberg.FiniteExtensionModel

open ProCGroups ProCGroups.ProC ProCGroups.Presentations

variable {B : Type*} [Group B] [TopologicalSpace B] [Finite B] [DiscreteTopology B]
  {C : Type*} [Group C] [TopologicalSpace C] [DiscreteTopology C]

private theorem exists_relativeFree_lift_of_finite_pGroup_kernel_of_surjective
    (p residueDegree n : ℕ) [Fact p.Prime] (hf : 0 < residueDegree)
    (q : B →ₜ* C) (hq : Function.Surjective q) (hP : IsPGroup p q.toMonoidHom.ker)
    (u : RelativeFree p residueDegree n →ₜ* C) (hu : Function.Surjective u) :
    ∃ v : RelativeFree p residueDegree n →ₜ* B, q.comp v = u := by
  obtain ⟨s, hs⟩ := TamePresentation.exists_lift_of_finite_pGroup_kernel_of_dvd
    p (p ^ residueDegree) (dvd_pow_self p hf.ne') q hq hP
      (u.comp (relativeTameSection p residueDegree n))
  let ρ := relativeProjection p residueDegree n
  let W := closedNormalClosure (ρ '' wild n)
  let D := W.map u.toMonoidHom
  have hDNormal : D.Normal := Subgroup.Normal.map inferInstance u.toMonoidHom hu
  let E := D.comap q.toMonoidHom
  let : E.Normal := hDNormal.comap q.toMonoidHom
  let r : W →ₜ* D :=
    { toMonoidHom := (u.toMonoidHom.comp W.subtype).codRestrict D
        (fun x => ⟨x.val, x.property, rfl⟩)
      continuous_toFun := (u.continuous_toFun.comp continuous_subtypeVal).subtype_mk _ }
  have hr : Function.Surjective r := by
    intro y
    obtain ⟨x, hx, hxy⟩ := y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hD : IsPGroup p D := by
    let V := ProC.OpenNormalSubgroup.ker r
    have hW : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) W :=
      ProPResidual.closedNormalClosure_image_isProP p (wild n)
        {freeTameRelator p residueDegree n}
    have hpq := HasOpenNormalBasisInClass.quotient_mem
      (FiniteGroupClass.pGroup_formation p) hW V
    exact hpq.2.of_equiv (QuotientGroup.quotientKerEquivOfSurjective r.toMonoidHom hr)
  have hE : IsPGroup p E := hD.comap_of_ker_isPGroup q.toMonoidHom hP
  choose b hb using fun i : Fin (n + 1) => hq (u (relativeGenerator p residueDegree n (Sum.inr i)))
  have hmem (i : Fin (n + 1)) : b i ∈ E := by
    change q (b i) ∈ D
    rw [hb]
    exact ⟨relativeGenerator p residueDegree n (Sum.inr i), subset_closedNormalClosure _
      ⟨FreeProfinite.of (Sum.inr i), ⟨i, rfl⟩, rfl⟩, rfl⟩
  let g : Generator n → B
    | Sum.inl .frobenius => s (TamePresentation.sigma (p ^ residueDegree))
    | Sum.inl .inertia => s (TamePresentation.tau (p ^ residueDegree))
    | Sum.inr i => b i
  have ht : TamePresentation.relator (p ^ residueDegree)
      (g (Sum.inl .frobenius)) (g (Sum.inl .inertia)) = 1 := by
    change TamePresentation.relator (p ^ residueDegree)
      (s (TamePresentation.sigma (p ^ residueDegree)))
      (s (TamePresentation.tau (p ^ residueDegree))) = 1
    change TamePresentation.relator (p ^ residueDegree)
      (s.toMonoidHom (TamePresentation.sigma (p ^ residueDegree)))
      (s.toMonoidHom (TamePresentation.tau (p ^ residueDegree))) = 1
    rw [← TamePresentation.map_relator,
      (TamePresentation.relator_eq_one_iff (p ^ residueDegree) _ _).mpr
        (TamePresentation.relation (p ^ residueDegree)), map_one]
  have hWb : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (closedNormalClosure (Set.range (fun i : Fin (n + 1) => g (Sum.inr i)))) := by
    have hsub : closedNormalClosure (Set.range b) ≤ E := by
      apply closedNormalClosure_le_closed_normal (isClosed_discrete _)
      rintro _ ⟨i, rfl⟩
      exact hmem i
    have hsubP : IsPGroup p (closedNormalClosure (Set.range b)) :=
      hE.of_injective (Subgroup.inclusion hsub) (Subgroup.inclusion_injective hsub)
    exact HasOpenNormalBasisInClass.of_finite_discrete
      (FiniteGroupClass.pGroup_formation p).quotientClosed ⟨inferInstance, hsubP⟩
  refine ⟨relativeLift p residueDegree n g ht hWb, relativeHom_ext p residueDegree n ?_⟩
  intro i
  change q (relativeLift p residueDegree n g ht hWb
    (relativeGenerator p residueDegree n i)) = u (relativeGenerator p residueDegree n i)
  rw [relativeLift_generator]
  rcases i with i | i
  · cases i
    · change q (s (TamePresentation.sigma (p ^ residueDegree))) = _
      exact (DFunLike.congr_fun hs _).trans
        (congrArg u (relativeTameSection_sigma p residueDegree n))
    · change q (s (TamePresentation.tau (p ^ residueDegree))) = _
      exact (DFunLike.congr_fun hs _).trans
        (congrArg u (relativeTameSection_tau p residueDegree n))
  · exact hb i

/-- For every positive residue degree and every wild rank, the original relative
free source solves each finite lifting problem with p-group kernel. All `n + 1`
wild images and the full tame map are lifted in the same homomorphism. -/
theorem exists_relativeFree_lift_of_finite_pGroup_kernel
    (p residueDegree n : ℕ) [Fact p.Prime] (hf : 0 < residueDegree)
    (q : B →ₜ* C) (hq : Function.Surjective q) (hP : IsPGroup p q.toMonoidHom.ker)
    (u : RelativeFree p residueDegree n →ₜ* C) :
    ∃ v : RelativeFree p residueDegree n →ₜ* B, q.comp v = u := by
  let C₀ := u.toMonoidHom.range
  let B₀ := C₀.comap q.toMonoidHom
  let j : B₀ →ₜ* B := ⟨B₀.subtype, continuous_subtypeVal⟩
  let q₀ : B₀ →ₜ* C₀ :=
    { toMonoidHom := (q.toMonoidHom.comp B₀.subtype).codRestrict C₀ (fun x => x.property)
      continuous_toFun := (q.continuous_toFun.comp continuous_subtypeVal).subtype_mk _ }
  let u₀ : RelativeFree p residueDegree n →ₜ* C₀ :=
    { toMonoidHom := u.toMonoidHom.codRestrict C₀ (fun x => ⟨x, rfl⟩)
      continuous_toFun := u.continuous_toFun.subtype_mk _ }
  have hq₀ : Function.Surjective q₀ := by
    intro y
    obtain ⟨x, hx⟩ := hq y.val
    exact ⟨⟨x, show q x ∈ C₀ from hx ▸ y.property⟩, Subtype.ext hx⟩
  have hu₀ : Function.Surjective u₀ := by
    intro y
    obtain ⟨x, hx⟩ := y.property
    exact ⟨x, Subtype.ext hx⟩
  let k : q₀.toMonoidHom.ker →* q.toMonoidHom.ker :=
    { toFun := fun x => ⟨x.val.val, MonoidHom.mem_ker.mpr
          (congrArg Subtype.val (MonoidHom.mem_ker.mp x.property))⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hk : Function.Injective k := by
    intro x y h
    have hval : x.val.val = y.val.val :=
      congrArg (fun z : q.toMonoidHom.ker => (z.val : B)) h
    exact Subtype.ext (Subtype.ext hval)
  obtain ⟨v, hv⟩ := exists_relativeFree_lift_of_finite_pGroup_kernel_of_surjective
    p residueDegree n hf q₀ hq₀ (hP.of_injective k hk) u₀ hu₀
  refine ⟨j.comp v, _root_.ContinuousMonoidHom.ext fun x => ?_⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hv x)

end JannsenWingberg.FiniteExtensionModel
